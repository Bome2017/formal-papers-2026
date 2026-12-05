module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natham Aguirre, "Asymptotic values of solutions to a periodic linear difference equation modeling
discrimination training", arXiv:2601.07113 (v1), https://arxiv.org/abs/2601.07113. Original paper
copyright (c) 2026 Natham Aguirre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_07113/README.md. -/

public import Papers.arxiv_2601_07113.BiconditionalModels
public import Papers.arxiv_2601_07113.MonodromyIdentity
public import Papers.arxiv_2601_07113.SpectralProjection

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-!
# Floquet Multipliers, Asymptotic Convergence Theorem, and Biconditional Applications

This module formalizes Section 4 (`\label{eigenvalues}`) and Theorem 1 (`\label{main_thm}`) of
Natham Aguirre (arXiv:2601.07113v1), together with the end-to-end asymptotic associative-value
theorems for the P94, IEM, and uniform Rescorla–Wagner biconditional discrimination models
(Section 5, `\label{application}`).

## Main declarations

* `diagExcess`, `diagExcess_coeff_pos`, `diagExcess_nonneg`, `diagExcess_pos_of_ne_zero`: positive
  definite diagonal excess quadratic form `c(x) = ∑_{i=1}^n (d_i r_i⁻¹ - ½ k_{i,i}) x_i^2`.
* `dotProduct_diagonal_mul_effectiveTrainingMatrix_mulVec`: quadratic-form identity
  `x^T D L x = ½ x^T K x + c(x)`.
* `norm_le_one_of_hasEigenvalue_monodromyMatrix`,
  `eq_one_of_hasEigenvalue_monodromyMatrix_of_norm_eq_one`,
  `ker_monodromyMatrix_sub_one_sq_le`,
  `maxGenEigenspace_monodromyMatrix_one_eq_eigenspace`,
  `maxGenEigenspace_complex_monodromyMatrix_one_eq_eigenspace`,
  `eigenspace_monodromyMatrix_one_eq_ker_trainingMatrix`,
  `unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix`,
  `floquet_multiplier_spectrum`: Floquet multiplier theorem proving that every eigenvalue `μ` of
  `M = I - L⁻¹ Σ` satisfies `‖μ‖ ≤ 1`, `‖μ‖ = 1 → μ = 1`, `μ = 1` is non-defective, and the
  unstable subspace and `1`-eigenspace of `M` equal `ker Σ`.
* `monodromyMatrix_eq_one_sub_inv_mul`,
  `stableProjection_one_sub_inv_mul_eq_one_of_isUnit`,
  `tendsto_trainingMatrix_mulVec_solution_period_mul`,
  `main_theorem_part2`,
  `tendsto_solution_period_mul_of_isUnit_trainingMatrix`,
  `tendsto_kernel_mulVec_solution_period_mul`,
  `tendsto_kernel_mulVec_solution_period_mul_of_isUnit`,
  `kernel_limit_eq_diagonal_mulVec_iff_mem_stableSubspace`,
  `tendsto_kernel_mulVec_eq_diagonal_mulVec_iff`,
  `stableProjection_monodromyMatrix_eq_one_sub_minpoly_divByMonic`: main asymptotic convergence
  theorems `lim_{m→∞} Σ w(m T_n) = L P L⁻¹ F`, `lim_{m→∞} w(m T_n) = Σ⁻¹ F` (when `Σ` is
  invertible), `lim_{m→∞} K w(m T_n) = D L P L⁻¹ F` (reducing to `D F` iff `L⁻¹ F` lies in the
  stable subspace), and the minimal-polynomial projection formula when `Σ` is singular.
* `tendsto_p94_biconditional`, `tendsto_iem_biconditional`, `tendsto_rwm_uniform_biconditional`,
  `tendsto_rwm_uniform_biconditional_benchmark`: end-to-end biconditional discrimination
  convergence theorems applying the main convergence theorem to the P94, IEM, and uniform RWM
  kernel-machine schedules.
* `witness_main_theorem_invertible`, `witness_main_theorem_singular`, `witness_iem_biconditional`:
  unconditional non-degenerate joint-hypothesis witnesses for invertible, singular, and asymmetric
  biconditional discrimination schedules.

## Source correspondence

* `AV_arxiv.tex`, Section 4 (`\label{eigenvalues}`, lines 434–529): quadratic form identity
  `\eqref{main_id}`, Theorem 6 (`|μ| ≤ 1`, `|μ| = 1 → μ = 1`, non-defectiveness of `μ = 1`, and
  unstable subspace `ker Σ`), Proof of Theorem 1 (`\label{main_thm}`), and minimal-polynomial
  projection formula `P = I - q(M) / q(1)`.
* `AV_arxiv.tex`, Section 1 (`\label{main_thm}`, lines 130–156): Theorem 1 parts 1 and 2, plus
  the associative-value limit `K w(m T_n) → D L P L⁻¹ F` and `K w(m T_n) → D F`.
* `AV_arxiv.tex`, Section 5 (`\label{application}`, lines 531–669): end-to-end convergence of
  associative values `K w(m T_4)` for P94, IEM, and uniform RWM biconditional discrimination.
-/

@[expose] public section

namespace Papers.arxiv_2601_07113

open scoped Matrix

/-! ### 1. Quadratic Form Identity for `D L` and `K = D Σ` -/

section QuadraticIdentity

/-- Diagonal excess quadratic form `c(x) = ∑_{i=1}^n (d_i r_i⁻¹ - ½ k_{i,i}) x_i^2` measuring the
difference between `x^T D L x` and `½ x^T K x`. -/
noncomputable def diagExcess {n : ℕ} (d : Fin n → ℝ) (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    (d i * (blockGeomSum T A i)⁻¹ - (1 / 2 : ℝ) * (d i * trainingMatrix T A i i)) * x i ^ 2

lemma diagExcess_def {n : ℕ} (d : Fin n → ℝ) (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    diagExcess d T A x =
      ∑ i : Fin n,
        (d i * (blockGeomSum T A i)⁻¹ - (1 / 2 : ℝ) * (d i * trainingMatrix T A i i)) * x i ^ 2 :=
  rfl

/-- Under `IsDiscriminationTraining` and `0 < d i`, every coefficient
`d_i r_i⁻¹ - ½ d_i a_{i,i}` of `diagExcess` is strictly positive. -/
theorem diagExcess_coeff_pos {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (i : Fin n) :
    0 < d i * (blockGeomSum T A i)⁻¹ - (1 / 2 : ℝ) * (d i * trainingMatrix T A i i) := by
  have ha_pos : 0 < trainingMatrix T A i i :=
    trainingMatrix_diag_pos (T := T) (A := A) (F := F) i
  have h1a := one_sub_trainingMatrix_diag_mem_Ioo (T := T) (A := A) (F := F) i
  have hγ_pos : 0 < blockDecay T A i := by
    rw [blockDecay_def]
    exact pow_pos h1a.1 _
  have hden_pos : 0 < 1 - blockDecay T A i :=
    one_sub_blockDecay_pos (T := T) (A := A) (F := F) i
  have hhalf : (1 / 2 : ℝ) * trainingMatrix T A i i < (blockGeomSum T A i)⁻¹ := by
    rw [blockGeomSum_def, inv_div, lt_div_iff₀ hden_pos]
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hhalf (hd i)
  linarith

/-- `diagExcess d T A x` is nonnegative for every vector `x`. -/
theorem diagExcess_nonneg {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (x : Fin n → ℝ) :
    0 ≤ diagExcess d T A x := by
  rw [diagExcess_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hc := (diagExcess_coeff_pos (T := T) (A := A) (F := F) hd i).le
  have hsq : 0 ≤ x i ^ 2 := sq_nonneg (x i)
  positivity

/-- `diagExcess d T A x` is strictly positive for every nonzero vector `x ≠ 0`. -/
theorem diagExcess_pos_of_ne_zero {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {x : Fin n → ℝ}
    (hx : x ≠ 0) : 0 < diagExcess d T A x := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := Function.ne_iff.mp hx
  rw [diagExcess_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hc := (diagExcess_coeff_pos (T := T) (A := A) (F := F) hd i).le
    have hsq : 0 ≤ x i ^ 2 := sq_nonneg (x i)
    positivity
  · have hc := diagExcess_coeff_pos (T := T) (A := A) (F := F) hd i₀
    have hsq : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    positivity

/-- Quadratic-form identity `x^T D L x = ½ x^T K x + c(x)` when `K = D Σ` is symmetric. -/
theorem dotProduct_diagonal_mul_effectiveTrainingMatrix_mulVec {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hK_symm : (Matrix.diagonal d * trainingMatrix T A).IsSymm) (x : Fin n → ℝ) :
    dotProduct x ((Matrix.diagonal d * effectiveTrainingMatrix T A) *ᵥ x) =
      (1 / 2 : ℝ) * dotProduct x ((Matrix.diagonal d * trainingMatrix T A) *ᵥ x) +
        diagExcess d T A x := by
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * trainingMatrix T A
  have hK_entry : ∀ i j : Fin n, K i j = d i * trainingMatrix T A i j := fun i j ↦ by
    simp [K, Matrix.diagonal_mul]
  have hK_ji : ∀ i j : Fin n, K j i = K i j := fun i j ↦ by
    simpa [K, Matrix.transpose_apply] using congr_fun₂ hK_symm i j
  have hDL : dotProduct x ((Matrix.diagonal d * effectiveTrainingMatrix T A) *ᵥ x) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), K i j * x i * x j) +
        ∑ i : Fin n, (d i * (blockGeomSum T A i)⁻¹) * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Finset.mul_sum]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, x i * (d i * effectiveTrainingMatrix T A i j * x j)) =
          (∑ j ∈ Finset.univ.filter (· < i), K i j * x i * x j) +
            (d i * (blockGeomSum T A i)⁻¹) * x i ^ 2 := by
      intro i
      have hterm : ∀ j : Fin n,
          x i * (d i * effectiveTrainingMatrix T A i j * x j) =
            (if j < i then K i j * x i * x j else 0) +
            (if j = i then (d i * (blockGeomSum T A i)⁻¹) * x i ^ 2 else 0) := by
        intro j
        rcases lt_trichotomy j i with hji | rfl | hij
        · rw [effectiveTrainingMatrix_apply_of_lt T A hji, hK_entry]
          simp only [hji, ↓reduceIte, hji.ne, add_zero]
          ring
        · rw [effectiveTrainingMatrix_apply_self]
          simp only [lt_irrefl j, ↓reduceIte, zero_add]
          ring
        · rw [effectiveTrainingMatrix_apply_of_gt T A hij]
          simp [not_lt.mpr hij.le, hij.ne']
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [← Finset.sum_filter]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hK_quad : dotProduct x (K *ᵥ x) =
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), K i j * x i * x j) +
        ∑ i : Fin n, K i i * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, x i * (K i j * x j)) =
          (∑ j ∈ Finset.univ.filter (· < i), K i j * x i * x j) +
          (K i i * x i ^ 2) +
          (∑ j ∈ Finset.univ.filter (i < ·), K i j * x i * x j) := by
      intro i
      have hterm : ∀ j : Fin n,
          x i * (K i j * x j) =
            (if j < i then K i j * x i * x j else 0) +
            (if j = i then K i i * x i ^ 2 else 0) +
            (if i < j then K i j * x i * x j else 0) := by
        intro j
        rcases lt_trichotomy j i with hji | rfl | hij
        · simp only [hji, ↓reduceIte, hji.ne, not_lt.mpr hji.le, add_zero]
          ring
        · simp only [lt_irrefl j, ↓reduceIte, zero_add, add_zero]
          ring
        · simp only [hij, ↓reduceIte, not_lt.mpr hij.le, hij.ne', zero_add]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [← Finset.sum_filter]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), K i j * x i * x j) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), K i j * x i * x j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hji
      · rw [hK_ji i j]
        ring
      · rfl
    rw [hswap]
    simp only [two_mul, Finset.sum_add_distrib, add_right_comm]
  change dotProduct x ((Matrix.diagonal d * effectiveTrainingMatrix T A) *ᵥ x) =
    (1 / 2 : ℝ) * dotProduct x (K *ᵥ x) + diagExcess d T A x
  rw [hDL, hK_quad, diagExcess_def]
  have hdiag : (∑ i : Fin n, (d i * (blockGeomSum T A i)⁻¹) * x i ^ 2) =
      (1 / 2 : ℝ) * (∑ i : Fin n, K i i * x i ^ 2) +
        ∑ i : Fin n,
          (d i * (blockGeomSum T A i)⁻¹ -
            (1 / 2 : ℝ) * (d i * trainingMatrix T A i i)) * x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hK_entry i i]
    ring
  linarith

end QuadraticIdentity

/-! ### 2. Floquet Multiplier Bounds, Non-Defectiveness, and Unstable Subspace -/

section FloquetMultipliers

private lemma complex_eigen_real_imag_parts {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (d : Fin n → ℝ) {μ : ℂ} {z : Fin n → ℂ}
    (hz : (monodromyMatrix T A).map Complex.ofRealHom *ᵥ z = μ • z) :
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * trainingMatrix T A
    let DL : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * effectiveTrainingMatrix T A
    let u : Fin n → ℝ := fun i ↦ (z i).re
    let v : Fin n → ℝ := fun i ↦ (z i).im
    K *ᵥ u = (1 - μ.re) • (DL *ᵥ u) + μ.im • (DL *ᵥ v) ∧
      K *ᵥ v = (1 - μ.re) • (DL *ᵥ v) - μ.im • (DL *ᵥ u) := by
  dsimp only
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * trainingMatrix T A
  let DL : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * effectiveTrainingMatrix T A
  let u : Fin n → ℝ := fun i ↦ (z i).re
  let v : Fin n → ℝ := fun i ↦ (z i).im
  have hK_eq : K = DL * (1 - monodromyMatrix T A) := by
    dsimp only [K, DL]
    rw [Matrix.mul_assoc,
      effectiveTrainingMatrix_mul_one_sub_monodromyMatrix (T := T) (A := A) (F := F)]
  have h1M_z : ((1 - monodromyMatrix T A).map Complex.ofRealHom) *ᵥ z = (1 - μ) • z := by
    ext i
    have hmap : (1 - monodromyMatrix T A).map Complex.ofRealHom =
        1 - (monodromyMatrix T A).map Complex.ofRealHom := by
      ext r s
      by_cases hrs : r = s <;> simp [hrs]
    have hzi := congr_fun hz i
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hzi, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hKz : (K.map Complex.ofRealHom) *ᵥ z = (1 - μ) • ((DL.map Complex.ofRealHom) *ᵥ z) := by
    have hmap : K.map Complex.ofRealHom =
        DL.map Complex.ofRealHom * (1 - monodromyMatrix T A).map Complex.ofRealHom := by
      rw [hK_eq]
      exact (Complex.ofRealHom.mapMatrix :
        Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ).map_mul _ _
    rw [hmap, ← Matrix.mulVec_mulVec, h1M_z, Matrix.mulVec_smul]
  have hLHS_decomp : (K.map Complex.ofRealHom) *ᵥ z =
      ofRealVec (K *ᵥ u) + Complex.I • ofRealVec (K *ᵥ v) := by
    have hz_eq : z = ofRealVec u + Complex.I • ofRealVec v := by
      ext i; simp [u, v, mul_comm Complex.I, Complex.re_add_im]
    conv_lhs => rw [hz_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← ofRealVec_mulVec, ← ofRealVec_mulVec]
  have hDLz_decomp : (DL.map Complex.ofRealHom) *ᵥ z =
      ofRealVec (DL *ᵥ u) + Complex.I • ofRealVec (DL *ᵥ v) := by
    have hz_eq : z = ofRealVec u + Complex.I • ofRealVec v := by
      ext i; simp [u, v, mul_comm Complex.I, Complex.re_add_im]
    conv_lhs => rw [hz_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← ofRealVec_mulVec, ← ofRealVec_mulVec]
  rw [hLHS_decomp, hDLz_decomp] at hKz
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congr_arg Complex.re (congr_fun hKz i)
    simp only [Pi.add_apply, Pi.smul_apply, ofRealVec_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · ext i
    have hi := congr_arg Complex.im (congr_fun hKz i)
    simp only [Pi.add_apply, Pi.smul_apply, ofRealVec_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith

private lemma complex_eigen_quadratic_balance {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {d : Fin n → ℝ}
    (hK_symm : (Matrix.diagonal d * trainingMatrix T A).IsSymm) {μ : ℂ} {z : Fin n → ℂ}
    (hz : (monodromyMatrix T A).map Complex.ofRealHom *ᵥ z = μ • z) :
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * trainingMatrix T A
    let u : Fin n → ℝ := fun i ↦ (z i).re
    let v : Fin n → ℝ := fun i ↦ (z i).im
    ((1 - (μ.re ^ 2 + μ.im ^ 2)) / 2 : ℝ) * (dotProduct u (K *ᵥ u) + dotProduct v (K *ᵥ v)) =
      ((1 - μ.re) ^ 2 + μ.im ^ 2) * (diagExcess d T A u + diagExcess d T A v) := by
  dsimp only
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * trainingMatrix T A
  let DL : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * effectiveTrainingMatrix T A
  let u : Fin n → ℝ := fun i ↦ (z i).re
  let v : Fin n → ℝ := fun i ↦ (z i).im
  obtain ⟨hKu, hKv⟩ := complex_eigen_real_imag_parts (T := T) (A := A) (F := F) d hz
  have hsymm_uv : dotProduct u (K *ᵥ v) = dotProduct v (K *ᵥ u) := by
    calc
      dotProduct u (K *ᵥ v) = dotProduct (Matrix.vecMul u K) v := Matrix.dotProduct_mulVec u K v
      _ = dotProduct (Kᵀ *ᵥ u) v := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (K *ᵥ u) v := by rw [hK_symm.eq]
      _ = dotProduct v (K *ᵥ u) := dotProduct_comm _ _
  have h1 : dotProduct u (K *ᵥ u) =
      (1 - μ.re) * dotProduct u (DL *ᵥ u) + μ.im * dotProduct u (DL *ᵥ v) := by
    rw [hKu, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h2 : dotProduct v (K *ᵥ v) =
      (1 - μ.re) * dotProduct v (DL *ᵥ v) - μ.im * dotProduct v (DL *ᵥ u) := by
    rw [hKv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h3 : dotProduct v (K *ᵥ u) =
      (1 - μ.re) * dotProduct v (DL *ᵥ u) + μ.im * dotProduct v (DL *ᵥ v) := by
    rw [hKu, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h4 : dotProduct v (K *ᵥ u) =
      (1 - μ.re) * dotProduct u (DL *ᵥ v) - μ.im * dotProduct u (DL *ᵥ u) := by
    rw [← hsymm_uv, hKv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcomb : (1 - μ.re) * (dotProduct u (K *ᵥ u) + dotProduct v (K *ᵥ v)) =
      ((1 - μ.re) ^ 2 + μ.im ^ 2) * (dotProduct u (DL *ᵥ u) + dotProduct v (DL *ᵥ v)) := by
    linear_combination (1 - μ.re) * (h1 + h2) + μ.im * (h3 - h4)
  have hDLu := dotProduct_diagonal_mul_effectiveTrainingMatrix_mulVec
    (T := T) (A := A) hK_symm u
  have hDLv := dotProduct_diagonal_mul_effectiveTrainingMatrix_mulVec
    (T := T) (A := A) hK_symm v
  change (1 - μ.re) * (dotProduct u (K *ᵥ u) + dotProduct v (K *ᵥ v)) =
    ((1 - μ.re) ^ 2 + μ.im ^ 2) * (dotProduct u (DL *ᵥ u) + dotProduct v (DL *ᵥ v)) at hcomb
  change dotProduct u (DL *ᵥ u) = (1 / 2 : ℝ) * dotProduct u (K *ᵥ u) + diagExcess d T A u at hDLu
  change dotProduct v (DL *ᵥ v) = (1 / 2 : ℝ) * dotProduct v (K *ᵥ v) + diagExcess d T A v at hDLv
  rw [hDLu, hDLv] at hcomb
  linarith

/-- Every complex Floquet multiplier `μ` of the monodromy matrix `M = I - L⁻¹ Σ` satisfies
`‖μ‖ ≤ 1`, and if `‖μ‖ = 1` then `μ = 1`. -/
theorem norm_le_one_and_eq_one_of_hasEigenvalue_monodromyMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((monodromyMatrix T A).map Complex.ofRealHom).toLin' μ) :
    ‖μ‖ ≤ 1 ∧ (‖μ‖ = 1 → μ = 1) := by
  obtain ⟨d, hd_pos, hK_psd⟩ := ‹IsDiscriminationTraining T A F›.exists_pos_diag_posSemidef
  have hK_symm : (Matrix.diagonal d * trainingMatrix T A).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hK_psd.isHermitian
  obtain ⟨z, hz_mem, hz_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hz_mem
  by_cases hμ1 : μ = 1
  · subst hμ1
    exact ⟨by simp, fun _ ↦ rfl⟩
  · have hμ_re_im : (1 - μ.re) ^ 2 + μ.im ^ 2 > 0 := by
      have hne : μ.re ≠ 1 ∨ μ.im ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hμ1
        exact Complex.ext hall.1 hall.2
      rcases hne with hre | him
      · have : 0 < (1 - μ.re) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hre.symm)
        positivity
      · have : 0 < μ.im ^ 2 := sq_pos_of_ne_zero him
        positivity
    let u : Fin n → ℝ := fun i ↦ (z i).re
    let v : Fin n → ℝ := fun i ↦ (z i).im
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz_ne
      ext i
      exact Complex.ext (congr_fun hall.1 i) (congr_fun hall.2 i)
    have hc_pos : 0 < diagExcess d T A u + diagExcess d T A v := by
      rcases huv_ne with hu | hv
      · linarith [diagExcess_pos_of_ne_zero (T := T) (A := A) (F := F) hd_pos hu,
          diagExcess_nonneg (T := T) (A := A) (F := F) hd_pos v]
      · linarith [diagExcess_nonneg (T := T) (A := A) (F := F) hd_pos u,
          diagExcess_pos_of_ne_zero (T := T) (A := A) (F := F) hd_pos hv]
    have hbal := complex_eigen_quadratic_balance (T := T) (A := A) (F := F) hK_symm hz_mem
    dsimp only at hbal
    have hRHS_pos : 0 < ((1 - μ.re) ^ 2 + μ.im ^ 2) * (diagExcess d T A u + diagExcess d T A v) :=
      mul_pos hμ_re_im hc_pos
    have hLHS_pos : 0 < ((1 - (μ.re ^ 2 + μ.im ^ 2)) / 2 : ℝ) *
        (dotProduct u ((Matrix.diagonal d * trainingMatrix T A) *ᵥ u) +
          dotProduct v ((Matrix.diagonal d * trainingMatrix T A) *ᵥ v)) :=
      hbal ▸ hRHS_pos
    have hK_nn : 0 ≤ dotProduct u ((Matrix.diagonal d * trainingMatrix T A) *ᵥ u) +
        dotProduct v ((Matrix.diagonal d * trainingMatrix T A) *ᵥ v) := by
      have hu_nn : 0 ≤ star u ⬝ᵥ ((Matrix.diagonal d * trainingMatrix T A) *ᵥ u) :=
        hK_psd.dotProduct_mulVec_nonneg u
      have hv_nn : 0 ≤ star v ⬝ᵥ ((Matrix.diagonal d * trainingMatrix T A) *ᵥ v) :=
        hK_psd.dotProduct_mulVec_nonneg v
      simp only [star_trivial] at hu_nn hv_nn
      linarith
    have hK_pos : 0 < dotProduct u ((Matrix.diagonal d * trainingMatrix T A) *ᵥ u) +
        dotProduct v ((Matrix.diagonal d * trainingMatrix T A) *ᵥ v) := by
      rcases eq_or_lt_of_le hK_nn with h0 | hpos
      · rw [← h0, mul_zero] at hLHS_pos
        exact absurd hLHS_pos (lt_irrefl 0)
      · exact hpos
    have hfac_pos : 0 < (1 - (μ.re ^ 2 + μ.im ^ 2)) / 2 :=
      pos_of_mul_pos_left hLHS_pos hK_pos.le
    have hnormSq_lt : Complex.normSq μ < 1 := by
      rw [Complex.normSq_apply]
      nlinarith
    have hnorm_lt : ‖μ‖ < 1 := by
      have hsq : ‖μ‖ ^ 2 < 1 ^ 2 := by
        rw [Complex.sq_norm]
        linarith
      nlinarith [norm_nonneg μ]
    exact ⟨hnorm_lt.le, fun hnorm1 ↦ absurd hnorm1 hnorm_lt.ne⟩

/-- Every complex Floquet multiplier `μ` of `monodromyMatrix T A` satisfies `‖μ‖ ≤ 1`. -/
theorem norm_le_one_of_hasEigenvalue_monodromyMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((monodromyMatrix T A).map Complex.ofRealHom).toLin' μ) :
    ‖μ‖ ≤ 1 :=
  (norm_le_one_and_eq_one_of_hasEigenvalue_monodromyMatrix (T := T) (A := A) (F := F) hμ).1

/-- Any complex Floquet multiplier `μ` of `monodromyMatrix T A` on the unit circle satisfies
`μ = 1`. -/
theorem eq_one_of_hasEigenvalue_monodromyMatrix_of_norm_eq_one {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((monodromyMatrix T A).map Complex.ofRealHom).toLin' μ)
    (hnorm : ‖μ‖ = 1) : μ = 1 :=
  (norm_le_one_and_eq_one_of_hasEigenvalue_monodromyMatrix (T := T) (A := A) (F := F) hμ).2 hnorm

/-- The eigenvalue `μ = 1` of the monodromy matrix `M` is non-defective:
`ker ((M - I)^2) ≤ ker (M - I)`. -/
theorem ker_monodromyMatrix_sub_one_sq_le {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    LinearMap.ker ((monodromyMatrix T A - 1).toLin' ^ 2) ≤
      LinearMap.ker (monodromyMatrix T A - 1).toLin' := by
  obtain ⟨d, hd_pos, hK_psd⟩ := ‹IsDiscriminationTraining T A F›.exists_pos_diag_posSemidef
  have hK_symm : (Matrix.diagonal d * trainingMatrix T A).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hK_psd.isHermitian
  let M : Matrix (Fin n) (Fin n) ℝ := monodromyMatrix T A
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * trainingMatrix T A
  let DL : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * effectiveTrainingMatrix T A
  have hK_eq : K = DL * (1 - M) := by
    dsimp only [K, DL, M]
    rw [Matrix.mul_assoc,
      effectiveTrainingMatrix_mul_one_sub_monodromyMatrix (T := T) (A := A) (F := F)]
  intro y hy
  rw [LinearMap.mem_ker, sq, mul_apply_eq_comp, Matrix.toLin'_apply, Matrix.toLin'_apply] at hy
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  let x : Fin n → ℝ := (1 - M) *ᵥ y
  have hMx_neg : (M - 1) *ᵥ y = -x := by
    dsimp only [x]
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hx_fix : (1 - M) *ᵥ x = 0 := by
    have hy' : (M - 1) *ᵥ (-x) = 0 := by rwa [hMx_neg] at hy
    rw [Matrix.mulVec_neg, neg_eq_zero, Matrix.sub_mulVec, Matrix.one_mulVec] at hy'
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← neg_sub, neg_eq_zero]
    exact hy'
  have hKx : K *ᵥ x = 0 := by
    rw [hK_eq, ← Matrix.mulVec_mulVec, hx_fix, Matrix.mulVec_zero]
  have hKy : K *ᵥ y = DL *ᵥ x := by
    rw [hK_eq, ← Matrix.mulVec_mulVec]
  have hxKy : dotProduct x (K *ᵥ y) = 0 := by
    calc
      dotProduct x (K *ᵥ y) = dotProduct (Matrix.vecMul x K) y := Matrix.dotProduct_mulVec x K y
      _ = dotProduct (Kᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (K *ᵥ x) y := by rw [hK_symm.eq]
      _ = 0 := by rw [hKx, zero_dotProduct]
  have hxKx : dotProduct x (K *ᵥ x) = 0 := by
    rw [hKx, dotProduct_zero]
  have hid := dotProduct_diagonal_mul_effectiveTrainingMatrix_mulVec
    (T := T) (A := A) hK_symm x
  change dotProduct x (DL *ᵥ x) = (1 / 2 : ℝ) * dotProduct x (K *ᵥ x) + diagExcess d T A x at hid
  rw [← hKy, hxKy, hxKx, mul_zero, zero_add] at hid
  have hx0 : x = 0 := by
    by_contra hne
    have hpos := diagExcess_pos_of_ne_zero (T := T) (A := A) (F := F) hd_pos hne
    linarith
  rw [hMx_neg, hx0, neg_zero]

/-- The unstable subspace of the monodromy matrix `M = I - L⁻¹ Σ` coincides with `ker Σ`. -/
theorem unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    unstableSubspace (monodromyMatrix T A) = LinearMap.ker (trainingMatrix T A).toLin' := by
  rw [unstableSubspace_eq_ker_one_sub (monodromyMatrix T A)
    (fun _ hμ ↦ norm_le_one_of_hasEigenvalue_monodromyMatrix (T := T) (A := A) (F := F) hμ)
    (fun _ hμ hn ↦ eq_one_of_hasEigenvalue_monodromyMatrix_of_norm_eq_one
      (T := T) (A := A) (F := F) hμ hn)
    (ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F))]
  have hdet : IsUnit (effectiveTrainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F))
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply,
    one_sub_monodromyMatrix_eq (T := T) (A := A) (F := F), ← Matrix.mulVec_mulVec]
  constructor
  · intro hx
    have hmul := congr_arg (effectiveTrainingMatrix T A).mulVec hx
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  · intro hx
    rw [hx, Matrix.mulVec_zero]

/-- The real maximal generalized eigenspace of `monodromyMatrix T A` at `1` equals its
`1`-eigenspace. -/
theorem maxGenEigenspace_monodromyMatrix_one_eq_eigenspace {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    Module.End.maxGenEigenspace (monodromyMatrix T A).toLin' 1 =
      Module.End.eigenspace (monodromyMatrix T A).toLin' 1 :=
  maxGenEigenspace_toLin'_one_eq_eigenspace (monodromyMatrix T A)
    (ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F))

/-- The complex maximal generalized eigenspace of `(monodromyMatrix T A).map Complex.ofRealHom` at
`1` equals its complex `1`-eigenspace. -/
theorem maxGenEigenspace_complex_monodromyMatrix_one_eq_eigenspace {n : ℕ}
    {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    Module.End.maxGenEigenspace ((monodromyMatrix T A).map Complex.ofRealHom).toLin' 1 =
      Module.End.eigenspace ((monodromyMatrix T A).map Complex.ofRealHom).toLin' 1 :=
  maxGenEigenspace_complex_toLin'_one_eq_eigenspace (monodromyMatrix T A)
    (ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F))

/-- The real `1`-eigenspace of `monodromyMatrix T A` coincides with `ker Σ`. -/
theorem eigenspace_monodromyMatrix_one_eq_ker_trainingMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    Module.End.eigenspace (monodromyMatrix T A).toLin' 1 =
      LinearMap.ker (trainingMatrix T A).toLin' := by
  rw [← unstableSubspace_eq_eigenspace_one (monodromyMatrix T A)
    (fun _ hμ ↦ norm_le_one_of_hasEigenvalue_monodromyMatrix (T := T) (A := A) (F := F) hμ)
    (fun _ hμ hn ↦ eq_one_of_hasEigenvalue_monodromyMatrix_of_norm_eq_one
      (T := T) (A := A) (F := F) hμ hn)
    (ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F))]
  exact unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F)

/-- Unified Floquet multiplier theorem (`Theorem 6`): every complex eigenvalue `μ` of `M` satisfies
`‖μ‖ ≤ 1`, `‖μ‖ = 1 → μ = 1`, `μ = 1` is non-defective, and the unstable subspace of `M`
coincides with `ker Σ`. -/
theorem floquet_multiplier_spectrum {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    (∀ μ : ℂ, Module.End.HasEigenvalue ((monodromyMatrix T A).map Complex.ofRealHom).toLin' μ →
      ‖μ‖ ≤ 1) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue ((monodromyMatrix T A).map Complex.ofRealHom).toLin' μ →
      ‖μ‖ = 1 → μ = 1) ∧
    LinearMap.ker ((monodromyMatrix T A - 1).toLin' ^ 2) ≤
      LinearMap.ker (monodromyMatrix T A - 1).toLin' ∧
    unstableSubspace (monodromyMatrix T A) = LinearMap.ker (trainingMatrix T A).toLin' :=
  ⟨fun _ hμ ↦ norm_le_one_of_hasEigenvalue_monodromyMatrix (T := T) (A := A) (F := F) hμ,
   fun _ hμ hn ↦ eq_one_of_hasEigenvalue_monodromyMatrix_of_norm_eq_one
     (T := T) (A := A) (F := F) hμ hn,
   ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F),
   unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F)⟩

end FloquetMultipliers

/-! ### 3. Main Asymptotic Convergence Theorem -/

section MainConvergence

private lemma trainingMatrix_mulVec_one_sub_stableProjection {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (x : Fin n → ℝ) :
    trainingMatrix T A *ᵥ ((1 - stableProjection (monodromyMatrix T A)) *ᵥ x) = 0 := by
  have hmem : (1 - stableProjection (monodromyMatrix T A)) *ᵥ x ∈
      LinearMap.ker (trainingMatrix T A).toLin' := by
    rw [← unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F)]
    exact one_sub_stableProjection_mulVec_mem (monodromyMatrix T A) x
  simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hmem

private lemma one_sub_mul_geom_sum_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (1 - M) * ∑ s ∈ Finset.range m, M ^ s = 1 - M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]

private lemma trainingMatrix_mulVec_solution_period_mul_eq {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w)
    (m : ℕ) :
    trainingMatrix T A *ᵥ w (m * T (Fin.last n)) =
      trainingMatrix T A *ᵥ ((monodromyMatrix T A ^ m) *ᵥ
        (stableProjection (monodromyMatrix T A) *ᵥ w 0)) -
      effectiveTrainingMatrix T A *ᵥ ((monodromyMatrix T A ^ m) *ᵥ
        (stableProjection (monodromyMatrix T A) *ᵥ
          ((effectiveTrainingMatrix T A)⁻¹ *ᵥ trainingVector T F))) +
      (effectiveTrainingMatrix T A * stableProjection (monodromyMatrix T A) *
        (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F := by
  let M : Matrix (Fin n) (Fin n) ℝ := monodromyMatrix T A
  let L : Matrix (Fin n) (Fin n) ℝ := effectiveTrainingMatrix T A
  let P : Matrix (Fin n) (Fin n) ℝ := stableProjection M
  let b : Fin n → ℝ := L⁻¹ *ᵥ trainingVector T F
  have hpow_decomp : ∀ x : Fin n → ℝ,
      (M ^ m) *ᵥ x = (M ^ m) *ᵥ (P *ᵥ x) + (1 - P) *ᵥ x := by
    intro x
    have hx : x = P *ᵥ x + (1 - P) *ᵥ x := by simp [Matrix.sub_mulVec]
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_add, pow_mulVec_one_sub_stableProjection M
      (fun _ hμ ↦ norm_le_one_of_hasEigenvalue_monodromyMatrix (T := T) (A := A) (F := F) hμ)
      (fun _ hμ hn ↦ eq_one_of_hasEigenvalue_monodromyMatrix_of_norm_eq_one
        (T := T) (A := A) (F := F) hμ hn)
      (ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F)) x m]
  have hdet : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F))
  have hLb : L *ᵥ b = trainingVector T F := by
    dsimp only [b, L]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hgeom : trainingMatrix T A *ᵥ
      (∑ s ∈ Finset.range m, (M ^ s) *ᵥ blockForcingVector T A F) =
      trainingVector T F - L *ᵥ ((M ^ m) *ᵥ b) := by
    have hbf : blockForcingVector T A F = b :=
      blockForcingVector_eq (T := T) (A := A) (F := F)
    rw [hbf, ← Matrix.sum_mulVec,
      ← effectiveTrainingMatrix_mul_one_sub_monodromyMatrix (T := T) (A := A) (F := F)]
    calc
      (L * (1 - M)) *ᵥ ((∑ s ∈ Finset.range m, M ^ s) *ᵥ b) =
          L *ᵥ ((1 - M) *ᵥ ((∑ s ∈ Finset.range m, M ^ s) *ᵥ b)) := by
        rw [← Matrix.mulVec_mulVec]
      _ = L *ᵥ (((1 - M) * ∑ s ∈ Finset.range m, M ^ s) *ᵥ b) := by
        congr 1
        rw [Matrix.mulVec_mulVec]
      _ = trainingVector T F - L *ᵥ ((M ^ m) *ᵥ b) := by
        rw [one_sub_mul_geom_sum_matrix M m, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_sub, hLb]
  rw [solution_period_mul (T := T) (A := A) (F := F) hw m, Matrix.mulVec_add, hgeom,
    hpow_decomp (w 0), Matrix.mulVec_add,
    trainingMatrix_mulVec_one_sub_stableProjection (T := T) (A := A) (F := F) (w 0), add_zero,
    hpow_decomp b, Matrix.mulVec_add]
  have hProj_rhs : trainingVector T F - L *ᵥ ((1 - P) *ᵥ b) =
      (L * P * L⁻¹) *ᵥ trainingVector T F := by
    dsimp only [b]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hLb, sub_sub_cancel,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hsub : trainingMatrix T A *ᵥ ((M ^ m) *ᵥ (P *ᵥ w 0)) +
      (trainingVector T F - (L *ᵥ ((M ^ m) *ᵥ (P *ᵥ b)) + L *ᵥ ((1 - P) *ᵥ b))) =
      trainingMatrix T A *ᵥ ((M ^ m) *ᵥ (P *ᵥ w 0)) - L *ᵥ ((M ^ m) *ᵥ (P *ᵥ b)) +
        (trainingVector T F - L *ᵥ ((1 - P) *ᵥ b)) := by
    abel
  rw [hsub, hProj_rhs]

/-- **Main Convergence Theorem (Part 2)**: Under `IsDiscriminationTraining`, for any solution `w`
of the periodic linear difference equation and `P = stableProjection (monodromyMatrix T A)`, the
sequence `Σ w(m T_n)` converges as `m → ∞` to `L P L⁻¹ F`. -/
theorem tendsto_trainingMatrix_mulVec_solution_period_mul {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    Filter.Tendsto (fun m : ℕ ↦ trainingMatrix T A *ᵥ w (m * T (Fin.last n))) Filter.atTop
      (nhds ((effectiveTrainingMatrix T A * stableProjection (monodromyMatrix T A) *
        (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F)) := by
  let M : Matrix (Fin n) (Fin n) ℝ := monodromyMatrix T A
  let L : Matrix (Fin n) (Fin n) ℝ := effectiveTrainingMatrix T A
  let P : Matrix (Fin n) (Fin n) ℝ := stableProjection M
  let limitVec : Fin n → ℝ := (L * P * L⁻¹) *ᵥ trainingVector T F
  have hlim1 : Filter.Tendsto
      (fun m : ℕ ↦ trainingMatrix T A *ᵥ ((M ^ m) *ᵥ (P *ᵥ w 0))) Filter.atTop (nhds 0) := by
    have h0 := (trainingMatrix T A).toLin'.continuous_of_finiteDimensional.tendsto 0
    rw [map_zero] at h0
    exact h0.comp (tendsto_pow_mulVec_stableProjection M (w 0))
  have hlim2 : Filter.Tendsto
      (fun m : ℕ ↦ L *ᵥ ((M ^ m) *ᵥ (P *ᵥ (L⁻¹ *ᵥ trainingVector T F)))) Filter.atTop (nhds 0) := by
    have h0 := L.toLin'.continuous_of_finiteDimensional.tendsto 0
    rw [map_zero] at h0
    exact h0.comp (tendsto_pow_mulVec_stableProjection M (L⁻¹ *ᵥ trainingVector T F))
  have htot : Filter.Tendsto
      (fun m : ℕ ↦
        trainingMatrix T A *ᵥ ((M ^ m) *ᵥ (P *ᵥ w 0)) -
          L *ᵥ ((M ^ m) *ᵥ (P *ᵥ (L⁻¹ *ᵥ trainingVector T F))) + limitVec)
      Filter.atTop (nhds (0 - 0 + limitVec)) :=
    (hlim1.sub hlim2).add tendsto_const_nhds
  rw [sub_zero, zero_add] at htot
  refine htot.congr fun m ↦ ?_
  exact (trainingMatrix_mulVec_solution_period_mul_eq (T := T) (A := A) (F := F) hw m).symm

/-- **Main Convergence Theorem (Part 1)**: If the training matrix `Σ = trainingMatrix T A` is
invertible, then the weight trajectory `w(m T_n)` converges as `m → ∞` to `Σ⁻¹ F`. -/
theorem tendsto_solution_period_mul_of_isUnit_trainingMatrix {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (hSigma : IsUnit (trainingMatrix T A))
    {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    Filter.Tendsto (fun m : ℕ ↦ w (m * T (Fin.last n))) Filter.atTop
      (nhds ((trainingMatrix T A)⁻¹ *ᵥ trainingVector T F)) := by
  have hker : LinearMap.ker (trainingMatrix T A).toLin' = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact Matrix.mulVec_injective_of_isUnit hSigma hxy
  have hunst : unstableSubspace (monodromyMatrix T A) = ⊥ := by
    rw [unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F), hker]
  have hP : stableProjection (monodromyMatrix T A) = 1 :=
    stableProjection_eq_one_of_unstableSubspace_eq_bot hunst
  have hdetL : IsUnit (effectiveTrainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F))
  have hdetSigma : IsUnit (trainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSigma
  have hSigma_lim := tendsto_trainingMatrix_mulVec_solution_period_mul (T := T) (A := A) (F := F) hw
  rw [hP, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mulVec] at hSigma_lim
  have hcont := (trainingMatrix T A)⁻¹.toLin'.continuous_of_finiteDimensional.tendsto
    (trainingVector T F)
  have hcomp := hcont.comp hSigma_lim
  refine hcomp.congr fun m ↦ ?_
  simp only [Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdetSigma, Matrix.one_mulVec]

/-- Associative-value convergence `K w(m T_n) → (D L P L⁻¹) *ᵥ F` whenever `K = D Σ`. -/
theorem tendsto_kernel_mulVec_solution_period_mul {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {D K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K = D * trainingMatrix T A) {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    Filter.Tendsto (fun m : ℕ ↦ K *ᵥ w (m * T (Fin.last n))) Filter.atTop
      (nhds ((D * effectiveTrainingMatrix T A * stableProjection (monodromyMatrix T A) *
        (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F)) := by
  have hSigma := tendsto_trainingMatrix_mulVec_solution_period_mul (T := T) (A := A) (F := F) hw
  have hcont := D.toLin'.continuous_of_finiteDimensional.tendsto
    ((effectiveTrainingMatrix T A * stableProjection (monodromyMatrix T A) *
      (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F)
  have hcomp := hcont.comp hSigma
  have hlim_eq :
      (D.toLin' ((effectiveTrainingMatrix T A * stableProjection (monodromyMatrix T A) *
        (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F)) =
      (D * effectiveTrainingMatrix T A * stableProjection (monodromyMatrix T A) *
        (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F := by
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hlim_eq] at hcomp
  refine hcomp.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  simp only [Function.comp_apply, Matrix.toLin'_apply, hK, Matrix.mulVec_mulVec]

/-- When `K = D Σ` and `Σ` is invertible, associative values `K w(m T_n)` converge as `m → ∞` to
`D F` (solving the discrimination benchmark). -/
theorem tendsto_kernel_mulVec_solution_period_mul_of_isUnit {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {D K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K = D * trainingMatrix T A) (hSigma : IsUnit (trainingMatrix T A))
    {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    Filter.Tendsto (fun m : ℕ ↦ K *ᵥ w (m * T (Fin.last n))) Filter.atTop
      (nhds (D *ᵥ trainingVector T F)) := by
  have hlim :=
    tendsto_solution_period_mul_of_isUnit_trainingMatrix (T := T) (A := A) (F := F) hSigma hw
  have hdetSigma : IsUnit (trainingMatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSigma
  have hcont := K.toLin'.continuous_of_finiteDimensional.tendsto
    ((trainingMatrix T A)⁻¹ *ᵥ trainingVector T F)
  have hcomp := hcont.comp hlim
  have hlim_eq : K.toLin' ((trainingMatrix T A)⁻¹ *ᵥ trainingVector T F) =
      D *ᵥ trainingVector T F := by
    simp only [Matrix.toLin'_apply, hK, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetSigma, Matrix.mul_one]
  rw [hlim_eq] at hcomp
  refine hcomp.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  simp only [Function.comp_apply, Matrix.toLin'_apply, hK]

/-- Monodromy matrix identity `M = I - L⁻¹ Σ`. -/
theorem monodromyMatrix_eq_one_sub_inv_mul {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    monodromyMatrix T A = 1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A := by
  rw [← one_sub_monodromyMatrix_eq (T := T) (A := A) (F := F)]
  abel

/-- When `Σ` is invertible, the canonical spectral projection of `I - L⁻¹ Σ` onto its stable
subspace along its unstable subspace is the identity matrix. -/
theorem stableProjection_one_sub_inv_mul_eq_one_of_isUnit {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (hSigma : IsUnit (trainingMatrix T A)) :
    stableProjection (1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A) = 1 := by
  rw [← monodromyMatrix_eq_one_sub_inv_mul (T := T) (A := A) (F := F)]
  have hker : LinearMap.ker (trainingMatrix T A).toLin' = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact Matrix.mulVec_injective_of_isUnit hSigma hxy
  have hunst : unstableSubspace (monodromyMatrix T A) = ⊥ := by
    rw [unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F), hker]
  exact stableProjection_eq_one_of_unstableSubspace_eq_bot hunst

/-- **Main Convergence Theorem (Part 2)**: for any idempotent projection matrix `P` whose range
is the stable subspace of `I - L⁻¹ Σ` and whose kernel is the unstable subspace of `I - L⁻¹ Σ`,
`Σ w(m T_n)` converges as `m → ∞` to `L P L⁻¹ F`. -/
theorem main_theorem_part2 {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLin' =
      stableSubspace (1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A))
    (hP_ker : LinearMap.ker P.toLin' =
      unstableSubspace (1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A))
    {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    Filter.Tendsto (fun m : ℕ ↦ trainingMatrix T A *ᵥ w (m * T (Fin.last n))) Filter.atTop
      (nhds ((effectiveTrainingMatrix T A * P * (effectiveTrainingMatrix T A)⁻¹) *ᵥ
        trainingVector T F)) := by
  rw [← monodromyMatrix_eq_one_sub_inv_mul (T := T) (A := A) (F := F)] at hP_range hP_ker
  rw [eq_stableProjection_of_range_of_ker hP_idem hP_range hP_ker]
  exact tendsto_trainingMatrix_mulVec_solution_period_mul (T := T) (A := A) (F := F) hw

/-- For any invertible matrix `D`, the asymptotic limit `(D L P L⁻¹) F` equals `D F` if and only
if `L⁻¹ F` belongs to the stable subspace of `I - L⁻¹ Σ`. -/
theorem kernel_limit_eq_diagonal_mulVec_iff_mem_stableSubspace {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D) :
    (D * effectiveTrainingMatrix T A *
        stableProjection (1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A) *
        (effectiveTrainingMatrix T A)⁻¹) *ᵥ trainingVector T F =
      D *ᵥ trainingVector T F ↔
    (effectiveTrainingMatrix T A)⁻¹ *ᵥ trainingVector T F ∈
      stableSubspace (1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A) := by
  rw [← monodromyMatrix_eq_one_sub_inv_mul (T := T) (A := A) (F := F)]
  let L : Matrix (Fin n) (Fin n) ℝ := effectiveTrainingMatrix T A
  let M : Matrix (Fin n) (Fin n) ℝ := monodromyMatrix T A
  let y : Fin n → ℝ := L⁻¹ *ᵥ trainingVector T F
  have hL : IsUnit L := isUnit_effectiveTrainingMatrix (T := T) (A := A) (F := F)
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hLy : L *ᵥ y = trainingVector T F := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mulVec]
  have hLHS :
      (D * L * stableProjection M * L⁻¹) *ᵥ trainingVector T F =
        (D * L) *ᵥ (stableProjection M *ᵥ y) := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, y]
  have hRHS : D *ᵥ trainingVector T F = (D * L) *ᵥ y := by
    rw [← hLy, Matrix.mulVec_mulVec]
  change (D * L * stableProjection M * L⁻¹) *ᵥ trainingVector T F = D *ᵥ trainingVector T F ↔
    y ∈ stableSubspace M
  rw [hLHS, hRHS, (Matrix.mulVec_injective_of_isUnit (hD.mul hL)).eq_iff]
  exact ⟨fun h ↦ h ▸ stableProjection_mulVec_mem M y,
    fun h ↦ stableProjection_mulVec_of_mem_stableSubspace M h⟩

/-- For `K = D Σ` with `D` invertible, associative values `K w(m T_n)` converge to `D F` if and
only if `L⁻¹ F` belongs to the stable subspace of `I - L⁻¹ Σ`. -/
theorem tendsto_kernel_mulVec_eq_diagonal_mulVec_iff {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {D K : Matrix (Fin n) (Fin n) ℝ} (hD : IsUnit D)
    (hK : K = D * trainingMatrix T A) {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    Filter.Tendsto (fun m : ℕ ↦ K *ᵥ w (m * T (Fin.last n))) Filter.atTop
      (nhds (D *ᵥ trainingVector T F)) ↔
    (effectiveTrainingMatrix T A)⁻¹ *ᵥ trainingVector T F ∈
      stableSubspace (1 - (effectiveTrainingMatrix T A)⁻¹ * trainingMatrix T A) := by
  rw [← kernel_limit_eq_diagonal_mulVec_iff_mem_stableSubspace (T := T) (A := A) (F := F) hD,
    ← monodromyMatrix_eq_one_sub_inv_mul (T := T) (A := A) (F := F)]
  have hlim := tendsto_kernel_mulVec_solution_period_mul (T := T) (A := A) (F := F) hK hw
  exact ⟨fun htend ↦ tendsto_nhds_unique hlim htend, fun heq ↦ heq ▸ hlim⟩

/-- When `Σ` is singular, `1` is an eigenvalue of `M = monodromyMatrix T A` and the minimal
polynomial quotient `q := minpoly ℝ M /ₘ (X - 1)` satisfies `minpoly ℝ M = (X - 1) * q`,
`q(1) ≠ 0`, and `stableProjection M = 1 - q(1)⁻¹ • q(M)`. -/
theorem stableProjection_monodromyMatrix_eq_one_sub_minpoly_divByMonic {n : ℕ}
    {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (hSigma : ¬ IsUnit (trainingMatrix T A)) :
    let q := minpoly ℝ (monodromyMatrix T A) /ₘ (Polynomial.X - 1)
    minpoly ℝ (monodromyMatrix T A) = (Polynomial.X - 1) * q ∧
      Polynomial.eval 1 q ≠ 0 ∧
      stableProjection (monodromyMatrix T A) =
        1 - (Polynomial.eval 1 q)⁻¹ • Polynomial.aeval (monodromyMatrix T A) q := by
  have hnot_unit : ¬ IsUnit (trainingMatrix T A).toLin' :=
    fun h ↦ hSigma (Matrix.isUnit_toLin'_iff.mp h)
  have hker_ne : LinearMap.ker (trainingMatrix T A).toLin' ≠ ⊥ :=
    fun h ↦ hnot_unit ((LinearMap.isUnit_iff_ker_eq_bot _).mpr h)
  have heig : Module.End.HasEigenvalue (monodromyMatrix T A).toLin' 1 := by
    rw [Module.End.hasEigenvalue_iff,
      eigenspace_monodromyMatrix_one_eq_ker_trainingMatrix (T := T) (A := A) (F := F)]
    exact hker_ne
  have hunst : unstableSubspace (monodromyMatrix T A) =
      Module.End.eigenspace (monodromyMatrix T A).toLin' 1 :=
    (unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F)).trans
      (eigenspace_monodromyMatrix_one_eq_ker_trainingMatrix (T := T) (A := A) (F := F)).symm
  exact stableProjection_eq_one_sub_minpoly_divByMonic (monodromyMatrix T A) hunst heig
    (ker_monodromyMatrix_sub_one_sq_le (T := T) (A := A) (F := F))

end MainConvergence

/-! ### 4. End-to-End Biconditional Discrimination Applications -/

section BiconditionalApplications

private lemma diagonal_inv_mulVec_biconditionalForcing (δ : Fin 4 → ℝ) (lam : ℝ)
    (hδ₀ : δ 0 ≠ 0) (hδ₃ : δ 3 ≠ 0) :
    Matrix.diagonal (fun i : Fin 4 ↦ (δ i)⁻¹) *ᵥ biconditionalForcing (δ 0) (δ 3) lam =
      biconditionalTarget lam := by
  rw [biconditionalForcing_def, biconditionalTarget_def]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      inv_mul_cancel_left₀ hδ₀, inv_mul_cancel_left₀ hδ₃]

private lemma biconditionalForcing_eq_kernel_vector (δ : Fin 4 → ℝ) (lam : ℝ) :
    biconditionalForcing (δ 0) (δ 3) lam =
      fun i : Fin 4 ↦ δ i * ![lam, 0, 0, lam] i := by
  rw [biconditionalForcing_def]
  ext i
  fin_cases i <;> simp

/-- **Pearce 1994 (P94) Biconditional Discrimination**: for any strictly increasing schedule
`0 = T_0 < T_1 < T_2 < T_3 < T_4` and positive learning-rate vector `δ : Fin 4 → ℝ` satisfying
`δ_i K_{P94}(i, j) ∈ [0, 1)`, P94 satisfies `IsDiscriminationTraining` and its associative values
`K_{P94} w(m T_4)` converge to `biconditionalTarget lam = ![lam, 0, 0, lam]`. -/
theorem tendsto_p94_biconditional {T : Fin 5 → ℕ} (hT0 : T 0 = 0) (hT : StrictMono T)
    {δ : Fin 4 → ℝ} (hδ : ∀ i : Fin 4, 0 < δ i) {lam : ℝ}
    (hδK : ∀ i j : Fin 4, δ i * p94KernelMatrix i j ∈ Set.Ico (0 : ℝ) 1)
    {w : ℕ → (Fin 4 → ℝ)}
    (hw : IsLinearDiffSolution (kernelTrainingCoeff T p94KernelMatrix δ)
      (kernelTrainingForcing T δ ![lam, 0, 0, lam]) w) :
    Filter.Tendsto (fun m : ℕ ↦ p94KernelMatrix *ᵥ w (m * T (Fin.last 4))) Filter.atTop
      (nhds (biconditionalTarget lam)) := by
  let Λ : Fin 4 → ℝ := ![lam, 0, 0, lam]
  have hdt : IsDiscriminationTraining T (kernelTrainingCoeff T p94KernelMatrix δ)
      (kernelTrainingForcing T δ Λ) :=
    isDiscriminationTraining_kernelTraining hT0 hT posSemidef_p94KernelMatrix
      p94KernelMatrix_diag_pos hδ hδK
  have := hdt
  have hSigma_eq : trainingMatrix T (kernelTrainingCoeff T p94KernelMatrix δ) =
      Matrix.diagonal δ * p94KernelMatrix :=
    trainingMatrix_kernelTraining p94KernelMatrix δ hT
  have hK_eq : p94KernelMatrix =
      Matrix.diagonal (fun i ↦ (δ i)⁻¹) *
        trainingMatrix T (kernelTrainingCoeff T p94KernelMatrix δ) :=
    (diagonal_inv_mul_trainingMatrix_kernelTraining p94KernelMatrix hT hδ).symm
  have hSigma_unit : IsUnit (trainingMatrix T (kernelTrainingCoeff T p94KernelMatrix δ)) := by
    rw [hSigma_eq]
    refine IsUnit.mul ?_ isUnit_p94KernelMatrix
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    exact (hδ i).ne'
  have hlim := tendsto_kernel_mulVec_solution_period_mul_of_isUnit
    (T := T) (A := kernelTrainingCoeff T p94KernelMatrix δ)
    (F := kernelTrainingForcing T δ Λ) hK_eq hSigma_unit hw
  rw [trainingVector_kernelTraining δ Λ hT, ← biconditionalForcing_eq_kernel_vector δ lam,
    diagonal_inv_mulVec_biconditionalForcing δ lam (hδ 0).ne' (hδ 3).ne'] at hlim
  exact hlim

/-- **Inhibited Elements Model (IEM) Biconditional Discrimination**: for any positive salience
parameters `αA, αB, αX, αY > 0` and positive learning-rate vector `δ : Fin 4 → ℝ` with
`δ_i K_{IEM}(i, j) ∈ [0, 1)`, IEM satisfies `IsDiscriminationTraining` and its associative values
`K_{IEM} w(m T_4)` converge to `biconditionalTarget lam = ![lam, 0, 0, lam]`. -/
theorem tendsto_iem_biconditional {T : Fin 5 → ℕ} (hT0 : T 0 = 0) (hT : StrictMono T)
    {αA αB αX αY : ℝ} (hA : 0 < αA) (hB : 0 < αB) (hX : 0 < αX) (hY : 0 < αY)
    {δ : Fin 4 → ℝ} (hδ : ∀ i : Fin 4, 0 < δ i) {lam : ℝ}
    (hδK : ∀ i j : Fin 4, δ i * iemKernelMatrix αA αB αX αY i j ∈ Set.Ico (0 : ℝ) 1)
    {w : ℕ → (Fin 4 → ℝ)}
    (hw : IsLinearDiffSolution
      (kernelTrainingCoeff T (iemKernelMatrix αA αB αX αY) δ)
      (kernelTrainingForcing T δ ![lam, 0, 0, lam]) w) :
    Filter.Tendsto
        (fun m : ℕ ↦ iemKernelMatrix αA αB αX αY *ᵥ w (m * T (Fin.last 4))) Filter.atTop
      (nhds (biconditionalTarget lam)) := by
  let K := iemKernelMatrix αA αB αX αY
  let Λ : Fin 4 → ℝ := ![lam, 0, 0, lam]
  have hdt : IsDiscriminationTraining T (kernelTrainingCoeff T K δ)
      (kernelTrainingForcing T δ Λ) :=
    isDiscriminationTraining_kernelTraining hT0 hT (posSemidef_iemKernelMatrix hA hB hX hY)
      (iemKernelMatrix_diag_pos hA hB hX hY) hδ hδK
  have := hdt
  have hSigma_eq : trainingMatrix T (kernelTrainingCoeff T K δ) = Matrix.diagonal δ * K :=
    trainingMatrix_kernelTraining K δ hT
  have hK_eq : K =
      Matrix.diagonal (fun i ↦ (δ i)⁻¹) * trainingMatrix T (kernelTrainingCoeff T K δ) :=
    (diagonal_inv_mul_trainingMatrix_kernelTraining K hT hδ).symm
  have hSigma_unit : IsUnit (trainingMatrix T (kernelTrainingCoeff T K δ)) := by
    rw [hSigma_eq]
    refine IsUnit.mul ?_ (isUnit_iemKernelMatrix hA hB hX hY)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    exact (hδ i).ne'
  have hlim := tendsto_kernel_mulVec_solution_period_mul_of_isUnit
    (T := T) (A := kernelTrainingCoeff T K δ)
    (F := kernelTrainingForcing T δ Λ) hK_eq hSigma_unit hw
  rw [trainingVector_kernelTraining δ Λ hT, ← biconditionalForcing_eq_kernel_vector δ lam,
    diagonal_inv_mulVec_biconditionalForcing δ lam (hδ 0).ne' (hδ 3).ne'] at hlim
  exact hlim

/-- **Uniform Rescorla–Wagner Model (RWM) Biconditional Discrimination**: for unit-length
consecutive blocks `T i = i`, uniform salience `α > 0`, and learning rate `β > 0` with
`α * β ∈ (0, 1 / 2)`, RWM satisfies `IsDiscriminationTraining` and its associative values
`K_{RWM} w(m T_4)` converge to
`rwmUniformAsymptoticValues (α * β) lam`. -/
theorem tendsto_rwm_uniform_biconditional {T : Fin 5 → ℕ} (hT0 : T 0 = 0) (hT : StrictMono T)
    (hL : ∀ i : Fin 4, blockLength T i = 1) {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : α * β ∈ Set.Ioo (0 : ℝ) (1 / 2)) {w : ℕ → (Fin 4 → ℝ)}
    (hw : IsLinearDiffSolution
      (kernelTrainingCoeff T (rwmKernelMatrix α α α α) (fun _ ↦ β))
      (kernelTrainingForcing T (fun _ ↦ β) ![lam, 0, 0, lam]) w) :
    Filter.Tendsto
        (fun m : ℕ ↦ rwmKernelMatrix α α α α *ᵥ w (m * T (Fin.last 4))) Filter.atTop
      (nhds (rwmUniformAsymptoticValues (α * β) lam)) := by
  let K := rwmKernelMatrix α α α α
  let δ : Fin 4 → ℝ := fun _ ↦ β
  let Λ : Fin 4 → ℝ := ![lam, 0, 0, lam]
  have hδK : ∀ i j : Fin 4, δ i * K i j ∈ Set.Ico (0 : ℝ) 1 := by
    intro i j
    have h0 : 0 ≤ β * K i j :=
      mul_nonneg hβ.le (rwmKernelMatrix_entry_nonneg hα.le hα.le hα.le hα.le i j)
    have h1 : β * K i j < 1 := by
      dsimp only [K]
      rw [rwmKernelMatrix_def]
      fin_cases i <;> fin_cases j <;> simp <;> linarith [hγ.1, hγ.2]
    exact ⟨h0, h1⟩
  have hdt : IsDiscriminationTraining T (kernelTrainingCoeff T K δ)
      (kernelTrainingForcing T δ Λ) :=
    isDiscriminationTraining_kernelTraining hT0 hT
      (posSemidef_rwmKernelMatrix hα.le hα.le hα.le hα.le)
      (rwmKernelMatrix_diag_pos hα hα hα hα) (fun _ ↦ hβ) hδK
  have := hdt
  have hSigma_eq : trainingMatrix T (kernelTrainingCoeff T K δ) =
      rwmUniformTrainingMatrix (α * β) := by
    rw [trainingMatrix_kernelTraining K δ hT, rwmUniformTrainingMatrix_eq_smul α β]
    ext i j
    simp [δ, K, Matrix.diagonal_mul, smul_eq_mul]
  have hL_eq : effectiveTrainingMatrix T (kernelTrainingCoeff T K δ) =
      rwmUniformEffectiveMatrix (α * β) := by
    have hdiag_a : ∀ i : Fin 4, trainingMatrix T (kernelTrainingCoeff T K δ) i i = 2 * (α * β) := by
      intro i
      rw [hSigma_eq, rwmUniformTrainingMatrix_def]
      fin_cases i <;> simp
    have hr_eq : ∀ i : Fin 4, (blockGeomSum T (kernelTrainingCoeff T K δ) i)⁻¹ = 1 := by
      intro i
      rw [blockGeomSum_def, blockDecay_def, hL i, hdiag_a i, pow_one]
      have hγ_ne : α * β ≠ 0 := hγ.1.ne'
      field_simp
      ring
    ext i j
    rw [rwmUniformEffectiveMatrix_def]
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [effectiveTrainingMatrix_apply_of_lt T _ hji, hSigma_eq, rwmUniformTrainingMatrix_def]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [effectiveTrainingMatrix_apply_self, hr_eq j]
      fin_cases j <;> simp
    · rw [effectiveTrainingMatrix_apply_of_gt T _ hij]
      fin_cases i <;> fin_cases j <;> simp_all
  have hM_eq : monodromyMatrix T (kernelTrainingCoeff T K δ) = rwmUniformMonodromy (α * β) := by
    have hsub := one_sub_monodromyMatrix_eq
      (T := T) (A := kernelTrainingCoeff T K δ) (F := kernelTrainingForcing T δ Λ)
    rw [hL_eq, hSigma_eq] at hsub
    calc
      monodromyMatrix T (kernelTrainingCoeff T K δ) =
          1 - (1 - monodromyMatrix T (kernelTrainingCoeff T K δ)) := by abel
      _ = 1 - (rwmUniformEffectiveMatrix (α * β))⁻¹ * rwmUniformTrainingMatrix (α * β) := by
        rw [hsub]
      _ = rwmUniformMonodromy (α * β) :=
        one_sub_inv_mul_rwmUniformTrainingMatrix (α * β)
  have hK_eq : K =
      Matrix.diagonal (fun _ : Fin 4 ↦ β⁻¹) * trainingMatrix T (kernelTrainingCoeff T K δ) :=
    (diagonal_inv_mul_trainingMatrix_kernelTraining K hT (fun _ ↦ hβ)).symm
  have hlim := tendsto_kernel_mulVec_solution_period_mul
    (T := T) (A := kernelTrainingCoeff T K δ) (F := kernelTrainingForcing T δ Λ) hK_eq hw
  rw [hL_eq, hM_eq, trainingVector_kernelTraining δ Λ hT] at hlim
  have hF_eq : (fun i : Fin 4 ↦ δ i * Λ i) = biconditionalForcing β β lam := by
    rw [biconditionalForcing_def]
    ext i
    fin_cases i <;> simp [δ, Λ]
  have hD_smul : ∀ v : Fin 4 → ℝ,
      (Matrix.diagonal (fun _ : Fin 4 ↦ β⁻¹) * rwmUniformEffectiveMatrix (α * β) *
        stableProjection (rwmUniformMonodromy (α * β)) *
        (rwmUniformEffectiveMatrix (α * β))⁻¹) *ᵥ v =
      β⁻¹ • ((rwmUniformEffectiveMatrix (α * β) *
        stableProjection (rwmUniformMonodromy (α * β)) *
        (rwmUniformEffectiveMatrix (α * β))⁻¹) *ᵥ v) := by
    intro v
    have hdiag_smul :
        Matrix.diagonal (fun _ : Fin 4 ↦ β⁻¹) = β⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext r c
      by_cases hrc : r = c <;> simp [hrc]
    rw [hdiag_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Matrix.one_mul, Matrix.smul_mulVec]
  rw [hF_eq, hD_smul,
    smul_rwmUniformEffectiveMatrix_mul_stableProjection_mul_inv_mulVec_forcing hγ lam] at hlim
  exact hlim

/-- Simulation benchmark specialization (`α = 1 / 2`, `β = 1 / 2`, `lam = 1`, `T_i = i`): the
uniform RWM associative values converge to `![1 / 3, 1 / 2, 1 / 2, 2 / 3]`. -/
theorem tendsto_rwm_uniform_biconditional_benchmark {w : ℕ → (Fin 4 → ℝ)}
    (hw : IsLinearDiffSolution
      (kernelTrainingCoeff (fun k : Fin 5 ↦ k.val) (rwmKernelMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2))
        (fun _ ↦ 1 / 2))
      (kernelTrainingForcing (fun k : Fin 5 ↦ k.val) (fun _ ↦ 1 / 2) ![1, 0, 0, 1]) w) :
    Filter.Tendsto
        (fun m : ℕ ↦ rwmKernelMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2) *ᵥ w (m * 4)) Filter.atTop
      (nhds ![1 / 3, 1 / 2, 1 / 2, 2 / 3]) := by
  have hγ : (1 / 2 : ℝ) * (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hlim := tendsto_rwm_uniform_biconditional (T := fun k : Fin 5 ↦ k.val) rfl
    (fun a b hab ↦ hab) (fun i ↦ by simp [blockLength_def])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hγ hw
  have hnorm : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [hnorm, rwmUniformAsymptoticValues_one_fourth_one] at hlim
  simpa using hlim

end BiconditionalApplications

/-! ### 5. Non-Vacuity Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for the invertible-`Σ` main convergence
theorem and P94 biconditional discrimination with non-uniform block lengths (`L₁ = 2`). -/
theorem witness_main_theorem_invertible :
    ∃ (T : Fin 5 → ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (F : ℕ → (Fin 4 → ℝ))
      (w : ℕ → (Fin 4 → ℝ)),
      IsDiscriminationTraining T A F ∧
      IsLinearDiffSolution A F w ∧
      IsUnit (trainingMatrix T A) ∧
      (∃ i : Fin 4, 2 ≤ blockLength T i) ∧
      Filter.Tendsto (fun m : ℕ ↦ w (m * T (Fin.last 4))) Filter.atTop
        (nhds ((trainingMatrix T A)⁻¹ *ᵥ trainingVector T F)) ∧
      Filter.Tendsto (fun m : ℕ ↦ p94KernelMatrix *ᵥ w (m * T (Fin.last 4))) Filter.atTop
        (nhds (biconditionalTarget 1)) := by
  let T : Fin 5 → ℕ := ![0, 1, 3, 4, 6]
  let δ : Fin 4 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let Λ : Fin 4 → ℝ := ![1, 0, 0, 1]
  let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ := kernelTrainingCoeff T p94KernelMatrix δ
  let F : ℕ → (Fin 4 → ℝ) := kernelTrainingForcing T δ Λ
  let w : ℕ → (Fin 4 → ℝ) := linearDiffSolution A F 0
  have hT0 : T 0 = 0 := rfl
  have hT : StrictMono T := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [T]
  have hδ : ∀ i : Fin 4, 0 < δ i := fun _ ↦ by norm_num
  have hδK : ∀ i j : Fin 4, δ i * p94KernelMatrix i j ∈ Set.Ico (0 : ℝ) 1 := by
    intro i j
    rw [p94KernelMatrix_def]
    fin_cases i <;> fin_cases j <;> simp [δ] <;> norm_num
  have hdt : IsDiscriminationTraining T A F :=
    isDiscriminationTraining_kernelTraining hT0 hT posSemidef_p94KernelMatrix
      p94KernelMatrix_diag_pos hδ hδK
  have := hdt
  have hw : IsLinearDiffSolution A F w := isLinearDiffSolution_linearDiffSolution A F 0
  have hSigma_eq : trainingMatrix T A = Matrix.diagonal δ * p94KernelMatrix :=
    trainingMatrix_kernelTraining p94KernelMatrix δ hT
  have hSigma : IsUnit (trainingMatrix T A) := by
    rw [hSigma_eq]
    refine IsUnit.mul ?_ isUnit_p94KernelMatrix
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    exact (hδ i).ne'
  refine ⟨T, A, F, w, hdt, hw, hSigma, ⟨1, by simp [blockLength_def, T]⟩, ?_, ?_⟩
  · exact tendsto_solution_period_mul_of_isUnit_trainingMatrix
      (T := T) (A := A) (F := F) hSigma hw
  · exact tendsto_p94_biconditional hT0 hT hδ hδK hw

/-- Unconditional non-degenerate joint-hypothesis witness for the singular-`Σ` main convergence
theorem and uniform RWM biconditional benchmark (`stableProjection M ≠ 1`). -/
theorem witness_main_theorem_singular :
    ∃ (T : Fin 5 → ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (F : ℕ → (Fin 4 → ℝ))
      (w : ℕ → (Fin 4 → ℝ)),
      IsDiscriminationTraining T A F ∧
      IsLinearDiffSolution A F w ∧
      ¬ IsUnit (trainingMatrix T A) ∧
      stableProjection (monodromyMatrix T A) ≠ 1 ∧
      Filter.Tendsto
        (fun m : ℕ ↦ rwmKernelMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2) *ᵥ w (m * T (Fin.last 4)))
        Filter.atTop (nhds ![1 / 3, 1 / 2, 1 / 2, 2 / 3]) := by
  let T : Fin 5 → ℕ := fun k : Fin 5 ↦ k.val
  let K : Matrix (Fin 4) (Fin 4) ℝ := rwmKernelMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  let δ : Fin 4 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let Λ : Fin 4 → ℝ := ![1, 0, 0, 1]
  let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ := kernelTrainingCoeff T K δ
  let F : ℕ → (Fin 4 → ℝ) := kernelTrainingForcing T δ Λ
  let w : ℕ → (Fin 4 → ℝ) := linearDiffSolution A F 0
  have hT0 : T 0 = 0 := rfl
  have hT : StrictMono T := fun _ _ hab ↦ hab
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hδK : ∀ i j : Fin 4, δ i * K i j ∈ Set.Ico (0 : ℝ) 1 := by
    intro i j
    dsimp only [K]
    rw [rwmKernelMatrix_def]
    fin_cases i <;> fin_cases j <;> simp [δ] <;> norm_num
  have hdt : IsDiscriminationTraining T A F :=
    isDiscriminationTraining_kernelTraining hT0 hT
      (posSemidef_rwmKernelMatrix hα.le hα.le hα.le hα.le)
      (rwmKernelMatrix_diag_pos hα hα hα hα) (fun _ ↦ hα) hδK
  have := hdt
  have hw : IsLinearDiffSolution A F w := isLinearDiffSolution_linearDiffSolution A F 0
  have hSigma_eq : trainingMatrix T A = Matrix.diagonal δ * K :=
    trainingMatrix_kernelTraining K δ hT
  have hdiag : IsUnit (Matrix.diagonal δ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    exact hα.ne'
  have hSigma_not_unit : ¬ IsUnit (trainingMatrix T A) := by
    rw [hSigma_eq, hdiag.mul_left_iff]
    exact not_isUnit_rwmKernelMatrix hα hα hα hα
  have hproj_ne : stableProjection (monodromyMatrix T A) ≠ 1 := by
    intro hproj1
    let v : Fin 4 → ℝ := ![1, -1, -1, 1]
    have hv_ker_Sigma : v ∈ LinearMap.ker (trainingMatrix T A).toLin' := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, hSigma_eq, ← Matrix.mulVec_mulVec,
        rwmKernelMatrix_mulVec_alternating, Matrix.mulVec_zero]
    have hv_unst : v ∈ unstableSubspace (monodromyMatrix T A) := by
      rw [unstableSubspace_monodromyMatrix_eq_ker_trainingMatrix (T := T) (A := A) (F := F)]
      exact hv_ker_Sigma
    have hv_ker_P : v ∈ LinearMap.ker (stableProjection (monodromyMatrix T A)).toLin' := by
      rw [ker_toLin'_stableProjection]
      exact hv_unst
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hproj1, Matrix.one_mulVec] at hv_ker_P
    have hv0 := congr_fun hv_ker_P 0
    norm_num [v] at hv0
  refine ⟨T, A, F, w, hdt, hw, hSigma_not_unit, hproj_ne, ?_⟩
  exact tendsto_rwm_uniform_biconditional_benchmark hw

/-- Unconditional non-degenerate joint-hypothesis witness for asymmetric IEM biconditional
discrimination convergence. -/
theorem witness_iem_biconditional :
    ∃ (T : Fin 5 → ℕ) (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (F : ℕ → (Fin 4 → ℝ))
      (w : ℕ → (Fin 4 → ℝ)),
      IsDiscriminationTraining T A F ∧
      IsLinearDiffSolution A F w ∧
      Filter.Tendsto
        (fun m : ℕ ↦ iemKernelMatrix (1 / 2) (1 / 3) (1 / 4) (1 / 5) *ᵥ w (m * T (Fin.last 4)))
        Filter.atTop (nhds (biconditionalTarget 1)) := by
  let T : Fin 5 → ℕ := fun k : Fin 5 ↦ k.val
  let K : Matrix (Fin 4) (Fin 4) ℝ := iemKernelMatrix (1 / 2) (1 / 3) (1 / 4) (1 / 5)
  let δ : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 3, 1 / 2]
  let Λ : Fin 4 → ℝ := ![1, 0, 0, 1]
  let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ := kernelTrainingCoeff T K δ
  let F : ℕ → (Fin 4 → ℝ) := kernelTrainingForcing T δ Λ
  let w : ℕ → (Fin 4 → ℝ) := linearDiffSolution A F 0
  have hT0 : T 0 = 0 := rfl
  have hT : StrictMono T := fun _ _ hab ↦ hab
  have hA : (0 : ℝ) < 1 / 2 := by norm_num
  have hB : (0 : ℝ) < 1 / 3 := by norm_num
  have hX : (0 : ℝ) < 1 / 4 := by norm_num
  have hY : (0 : ℝ) < 1 / 5 := by norm_num
  have hδ : ∀ i : Fin 4, 0 < δ i := fun i ↦ by fin_cases i <;> norm_num [δ]
  have hδK : ∀ i j : Fin 4, δ i * K i j ∈ Set.Ico (0 : ℝ) 1 := by
    intro i j
    dsimp only [K]
    rw [iemKernelMatrix_def]
    fin_cases i <;> fin_cases j <;> simp [δ] <;> norm_num
  have hdt : IsDiscriminationTraining T A F :=
    isDiscriminationTraining_kernelTraining hT0 hT
      (posSemidef_iemKernelMatrix hA hB hX hY) (iemKernelMatrix_diag_pos hA hB hX hY) hδ hδK
  have hw : IsLinearDiffSolution A F w := isLinearDiffSolution_linearDiffSolution A F 0
  exact ⟨T, A, F, w, hdt, hw, tendsto_iem_biconditional hT0 hT hA hB hX hY hδ hδK hw⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_07113
