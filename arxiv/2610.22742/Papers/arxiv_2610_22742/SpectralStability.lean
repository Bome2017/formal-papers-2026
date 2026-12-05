module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn,
   "Negative-binomial ensemble filtering for discrete-time Hawkes network reconstruction",
   arXiv:2610.22742 (v1), https://arxiv.org/abs/2610.22742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2610_22742.Model
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.SmallGain
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Bounds, Second-Moment Operators, and Affine Convergence

Formalizes the deterministic linear-algebraic and spectral-radius ingredients for the first- and
second-moment stability analysis of the discrete-time negative-binomial Hawkes model under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.22742».exists_vecMul_eq_smul_of_nonneg`: left Perron--Frobenius eigenvector
  `v ≥ 0, v ≠ 0` with `v ᵥ* A = perronRoot A • v` for any entrywise nonnegative matrix `A`.
* `Papers.«arxiv-2610.22742».abs_dotProduct_vec_le_frobenius`,
  `Papers.«arxiv-2610.22742».abs_quadratic_le_frobenius`: Frobenius-norm bounds for vectorizations
  and quadratic forms.
* `Papers.«arxiv-2610.22742».diagEmbedMatrix`, `Papers.«arxiv-2610.22742».secondMomentOp`,
  `Papers.«arxiv-2610.22742».secondMomentOpNode`,
  `Papers.«arxiv-2610.22742».secondMomentMatrix`,
  `Papers.«arxiv-2610.22742».secondMomentMatrixNode`,
  `Papers.«arxiv-2610.22742».vec_secondMomentOp_eq`: diagonal embedding `E`, second-moment
  linear operators `ℒ`, and their Kronecker matrix representations `L`.
* `Papers.«arxiv-2610.22742».perronRoot_hawkesMeanMatrix_lt_one_of_rowSum`,
  `Papers.«arxiv-2610.22742».perronRoot_sq_le_perronRoot_kronecker`,
  `Papers.«arxiv-2610.22742».perronRoot_secondMomentMatrix_lt_one_of_rowSum`,
  `Papers.«arxiv-2610.22742».perronRoot_secondMomentMatrix_fin_one`,
  `Papers.«arxiv-2610.22742».perronRoot_secondMomentMatrixNode_lt_one_of_rowSum`,
  `Papers.«arxiv-2610.22742».row_secondOrder_le_separate_linfty`: spectral-radius comparisons,
  row-sum sufficiency conditions, and `m = 1` exactness.
* `Papers.«arxiv-2610.22742».tendsto_affineVec_of_perronRoot_lt_one`,
  `Papers.«arxiv-2610.22742».tendsto_affineMatrix_of_perronRoot_lt_one`: convergence of affine
  vector and matrix recursions when `perronRoot < 1`.

## Source correspondence

* `arXiv:2610.22742v1`, Section `sec:stability` (`prop:stability`, `eq:first_order`,
  `eq:second_order_exact`, `eq:second_order_row`, `nbhawkes.tex:112-153`).
* `arXiv:2610.22742v1`, Appendix `app:stability_proof` (`eq:app_L_C`, `eq:app_L_operator`,
  `eq:app_row_sum`, `eq:app_cs`, `nbhawkes.tex:641-741`).
-/

public section

namespace Papers.arxiv_2610_22742

open Filter Matrix
open scoped Kronecker NNReal ENNReal Topology

/-! ### Left Perron--Frobenius eigenvectors and positivity pairings -/

/-- Any entrywise nonnegative square matrix on a nonempty finite index type admits a nonzero
nonnegative left Perron--Frobenius eigenvector `v ᵥ* A = perronRoot A • v`. -/
theorem exists_vecMul_eq_smul_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ v ᵥ* A = perronRoot A • v := by
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hATv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (A := Aᵀ) (fun i j ↦ hA j i)
  have hr_eq : perronRoot A = r := by
    rw [← perronRoot_transpose, perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  refine ⟨v, hv0, hvne, ?_⟩
  rw [← Matrix.mulVec_transpose, hATv, hr_eq]

/-- Pairing a nonzero nonnegative vector with a strictly positive vector yields a strictly
positive dot product. -/
theorem dotProduct_pos_of_pos_of_nonneg_ne_zero {ι : Type*} [Fintype ι]
    {v ω : ι → ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0) (hω : ∀ i, 0 < ω i) :
    0 < v ⬝ᵥ ω := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
  have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv i₀) hi₀.symm
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv i) (hω i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hvi₀ (hω i₀)⟩

/-- If `v ≥ 0`, `v ≠ 0` is a left Perron eigenvector of `G = hawkesMeanMatrix β A Δt` with
`1 ≤ perronRoot G`, then `v ᵥ* hawkesScaledExcitation A Δt ≠ 0` (`nbhawkes.tex:702`). -/
theorem vecMul_scaledExcitation_ne_zero_of_perronRoot_ge_one {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (hdom : MemHawkesDomain μ β A Δt)
    (hρ : 1 ≤ perronRoot (hawkesMeanMatrix β A Δt)) {v : Fin m → ℝ} (hvne : v ≠ 0)
    (hvG : v ᵥ* hawkesMeanMatrix β A Δt = perronRoot (hawkesMeanMatrix β A Δt) • v) :
    v ᵥ* hawkesScaledExcitation A Δt ≠ 0 := by
  intro hzero
  have hvB : v ᵥ* hawkesPersistence β Δt = perronRoot (hawkesMeanMatrix β A Δt) • v := by
    have hadd : v ᵥ* (hawkesPersistence β Δt + hawkesScaledExcitation A Δt) =
        perronRoot (hawkesMeanMatrix β A Δt) • v := by
      simpa only [← hawkesMeanMatrix_def] using hvG
    rwa [Matrix.vecMul_add, hzero, add_zero] at hadd
  apply hvne
  funext i
  have hi := congrFun hvB i
  rw [hawkesPersistence_def, Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul] at hi
  have hne : perronRoot (hawkesMeanMatrix β A Δt) - (1 - β i * Δt) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (hdom.one_sub_beta_mul_lt_one i) hρ))
  have hmul : (perronRoot (hawkesMeanMatrix β A Δt) - (1 - β i * Δt)) * v i = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-! ### Frobenius norm bounds for vectorization and quadratic forms -/

section Frobenius

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Cauchy--Schwarz bound `|w ⬝ᵥ X.vec| ≤ √(∑ p, w p ^ 2) * ‖X‖` in the Frobenius norm. -/
theorem abs_dotProduct_vec_le_frobenius {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ × ι → ℝ) (X : Matrix ι κ ℝ) :
    |w ⬝ᵥ X.vec| ≤ √(∑ p : κ × ι, w p ^ 2) * ‖X‖ := by
  let W : Matrix ι κ ℝ := Matrix.of fun i j ↦ w (j, i)
  have hinner : w ⬝ᵥ X.vec = ⟪W, X⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, dotProduct, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  have hnormW : ‖W‖ = √(∑ p : κ × ι, w p ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [W]
  rw [hinner, ← hnormW]
  exact abs_real_inner_le_norm W X

/-- Frobenius norm of a symmetric rank-one matrix `Matrix.vecMulVec u u` equals `u ⬝ᵥ u`. -/
theorem frobenius_norm_vecMulVec_self {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖Matrix.vecMulVec u u‖ = u ⬝ᵥ u := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : ι, ∑ j : ι, ‖Matrix.vecMulVec u u i j‖ ^ (2 : ℝ)) = (u ⬝ᵥ u) ^ 2 := by
    have hsq : ∀ i j : ι, ‖Matrix.vecMulVec u u i j‖ ^ (2 : ℝ) = u i ^ 2 * u j ^ 2 := by
      intro i j
      rw [Matrix.vecMulVec_apply, Real.norm_eq_abs, ← Real.rpow_natCast]
      norm_cast
      rw [sq_abs]
      ring
    simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct]
    refine congrArg (fun x ↦ x * x) (Finset.sum_congr rfl fun i _ ↦ ?_) |>.trans (sq _).symm
    ring
  have h0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  rw [hsum, Real.sqrt_sq h0]

/-- Quadratic-form bound `|v ⬝ᵥ (X *ᵥ v)| ≤ (v ⬝ᵥ v) * ‖X‖` in the Frobenius norm. -/
theorem abs_quadratic_le_frobenius {ι : Type*} [Fintype ι] (v : ι → ℝ) (X : Matrix ι ι ℝ) :
    |v ⬝ᵥ (X *ᵥ v)| ≤ (v ⬝ᵥ v) * ‖X‖ := by
  have hinner : v ⬝ᵥ (X *ᵥ v) = ⟪Matrix.vecMulVec v v, X⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.vecMulVec_apply]
    ring
  rw [hinner, ← frobenius_norm_vecMulVec_self v]
  exact abs_real_inner_le_norm (Matrix.vecMulVec v v) X

end Frobenius

/-! ### Diagonal embedding matrix `E` and second-moment operators -/

/-- Diagonal-embedding matrix `E = [e_1 ⊗ e_1, ..., e_m ⊗ e_m] ∈ ℝ^{(m × m) × m}` mapping
vectors of length `m` to vectorized diagonal `m × m` matrices. -/
def diagEmbedMatrix (m : ℕ) : Matrix (Fin m × Fin m) (Fin m) ℝ :=
  Matrix.of fun p i ↦ if p.1 = i ∧ p.2 = i then 1 else 0

theorem diagEmbedMatrix_def (m : ℕ) :
    diagEmbedMatrix m = Matrix.of fun p i ↦ if p.1 = i ∧ p.2 = i then 1 else 0 := by
  rfl

@[simp]
theorem diagEmbedMatrix_apply (m : ℕ) (p : Fin m × Fin m) (i : Fin m) :
    diagEmbedMatrix m p i = if p.1 = i ∧ p.2 = i then 1 else 0 := by
  rfl

/-- Left multiplication by `(diagEmbedMatrix m)ᵀ` extracts the matrix diagonal from `X.vec`. -/
theorem transpose_diagEmbedMatrix_mulVec_vec {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    (diagEmbedMatrix m)ᵀ *ᵥ X.vec = Matrix.diag X := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, diagEmbedMatrix_apply, Matrix.vec, Matrix.diag_apply]
  have hrow : ∀ a : Fin m,
      (∑ b : Fin m, (if a = i ∧ b = i then (1 : ℝ) else 0) * X b a) =
        if a = i then X i i else 0 := fun a ↦ by
    by_cases ha : a = i
    · subst ha; simp [Finset.sum_ite_eq']
    · simp [ha]
  simp_rw [hrow]
  simp

/-- Weighted diagonal extraction via `E * diag(d) * Eᵀ` on vectorized matrices. -/
theorem diagEmbedMatrix_mul_diagonal_mul_transpose_mulVec_vec {m : ℕ} (d : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (diagEmbedMatrix m * Matrix.diagonal d * (diagEmbedMatrix m)ᵀ) *ᵥ X.vec =
      (Matrix.diagonal fun i ↦ d i * X i i).vec := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transpose_diagEmbedMatrix_mulVec_vec]
  have hmv : Matrix.diagonal d *ᵥ Matrix.diag X = fun i ↦ d i * X i i :=
    funext fun i ↦ by rw [Matrix.mulVec_diagonal, Matrix.diag_apply]
  rw [hmv]
  ext ⟨a, b⟩
  rw [Matrix.mulVec, dotProduct, Matrix.vec, Matrix.diagonal_apply]
  simp only [diagEmbedMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hzero : ∀ i : Fin m, (if a = i ∧ b = i then (1 : ℝ) else 0) * (d i * X i i) = 0 :=
      fun i ↦ by
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hab
        · rw [zero_mul]
    simp_rw [hzero, Finset.sum_const_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hab)]

/-- Unweighted diagonal projection `(E * Eᵀ) *ᵥ X.vec = (diag (diag X)).vec`. -/
theorem diagEmbedMatrix_mul_transpose_mulVec_vec {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    (diagEmbedMatrix m * (diagEmbedMatrix m)ᵀ) *ᵥ X.vec =
      (Matrix.diagonal (Matrix.diag X)).vec := by
  have h := diagEmbedMatrix_mul_diagonal_mul_transpose_mulVec_vec (fun _ : Fin m ↦ (1 : ℝ)) X
  have h1 : Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  have hdiag : (fun i : Fin m ↦ (1 : ℝ) * X i i) = Matrix.diag X :=
    funext fun i ↦ one_mul (X i i)
  rw [h1, Matrix.mul_one, hdiag] at h
  exact h

/-- Linear second-moment operator `ℒ(X) = G * X * Gᵀ + r⁻¹ • (Acal * diag(X) * Acalᵀ)`
(`eq:app_L_C`). -/
noncomputable def secondMomentOp {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  G * X * Gᵀ + r⁻¹ • (Acal * Matrix.diagonal (Matrix.diag X) * Acalᵀ)

theorem secondMomentOp_def {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOp G Acal r X =
      G * X * Gᵀ + r⁻¹ • (Acal * Matrix.diagonal (Matrix.diag X) * Acalᵀ) := by
  rfl

@[simp]
theorem secondMomentOp_apply {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    secondMomentOp G Acal r X i j =
      (G * X * Gᵀ) i j + r⁻¹ * (Acal * Matrix.diagonal (Matrix.diag X) * Acalᵀ) i j := by
  rfl

/-- Node-specific-dispersion linear second-moment operator
`ℒ_node(X) = G * X * Gᵀ + Acal * diag(X_{ii} / r_i) * Acalᵀ` (`nbhawkes.tex:740-741`). -/
noncomputable def secondMomentOpNode {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  G * X * Gᵀ + Acal * Matrix.diagonal (fun i ↦ (r i)⁻¹ * X i i) * Acalᵀ

theorem secondMomentOpNode_def {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOpNode G Acal r X =
      G * X * Gᵀ + Acal * Matrix.diagonal (fun i ↦ (r i)⁻¹ * X i i) * Acalᵀ := by
  rfl

@[simp]
theorem secondMomentOpNode_apply {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    secondMomentOpNode G Acal r X i j =
      (G * X * Gᵀ) i j +
        (Acal * Matrix.diagonal (fun k ↦ (r k)⁻¹ * X k k) * Acalᵀ) i j := by
  rfl

theorem secondMomentOp_eq_secondMomentOpNode {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ)
    (r : ℝ) (X : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOp G Acal r X = secondMomentOpNode G Acal (fun _ ↦ r) X := by
  rw [secondMomentOp_def, secondMomentOpNode_def]
  congr 1
  have hd : Matrix.diagonal (fun i ↦ r⁻¹ * X i i) = r⁻¹ • Matrix.diagonal (Matrix.diag X) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul]

private theorem diagonal_diag_add {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.diagonal (Matrix.diag (X + Y)) =
      Matrix.diagonal (Matrix.diag X) + Matrix.diagonal (Matrix.diag Y) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem diagonal_diag_smul {m : ℕ} (c : ℝ) (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.diagonal (Matrix.diag (c • X)) = c • Matrix.diagonal (Matrix.diag X) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

@[simp]
theorem secondMomentOp_zero {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :
    secondMomentOp G Acal r 0 = 0 := by
  simp [secondMomentOp_def]

theorem secondMomentOp_add {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X Y : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOp G Acal r (X + Y) = secondMomentOp G Acal r X + secondMomentOp G Acal r Y := by
  simp only [secondMomentOp_def, diagonal_diag_add, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

theorem secondMomentOp_smul {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r c : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOp G Acal r (c • X) = c • secondMomentOp G Acal r X := by
  simp only [secondMomentOp_def, diagonal_diag_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_comm r⁻¹ c]

theorem secondMomentOp_sub {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X Y : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOp G Acal r (X - Y) = secondMomentOp G Acal r X - secondMomentOp G Acal r Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y, secondMomentOp_add, secondMomentOp_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem secondMomentOp_nonneg {m : ℕ} {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j) (hr : 0 ≤ r)
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : ∀ i j, 0 ≤ X i j) (i j : Fin m) :
    0 ≤ secondMomentOp G Acal r X i j := by
  rw [secondMomentOp_apply]
  have h1 : 0 ≤ (G * X * Gᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (hG j a)
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hG i b) (hX b a)
  have h2 : 0 ≤ (Acal * Matrix.diagonal (Matrix.diag X) * Acalᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (hA j a)
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (hA i b) ?_
    split_ifs
    · exact hX b b
    · exact le_rfl
  exact add_nonneg h1 (mul_nonneg (inv_nonneg.mpr hr) h2)

theorem secondMomentOp_mono {m : ℕ} {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j) (hr : 0 ≤ r)
    {X Y : Matrix (Fin m) (Fin m) ℝ} (hXY : ∀ i j, X i j ≤ Y i j) (i j : Fin m) :
    secondMomentOp G Acal r X i j ≤ secondMomentOp G Acal r Y i j := by
  have hdiff : 0 ≤ secondMomentOp G Acal r (Y - X) i j :=
    secondMomentOp_nonneg hG hA hr (fun a b ↦ sub_nonneg.mpr (hXY a b)) i j
  rw [secondMomentOp_sub, Matrix.sub_apply] at hdiff
  linarith

@[simp]
theorem secondMomentOpNode_zero {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) :
    secondMomentOpNode G Acal r 0 = 0 := by
  simp [secondMomentOpNode_def]

theorem secondMomentOpNode_add {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (X Y : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOpNode G Acal r (X + Y) =
      secondMomentOpNode G Acal r X + secondMomentOpNode G Acal r Y := by
  have hd : Matrix.diagonal (fun i ↦ (r i)⁻¹ * (X + Y) i i) =
      Matrix.diagonal (fun i ↦ (r i)⁻¹ * X i i) +
        Matrix.diagonal (fun i ↦ (r i)⁻¹ * Y i i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_add]
  simp only [secondMomentOpNode_def, hd, Matrix.mul_add, Matrix.add_mul]
  abel

theorem secondMomentOpNode_smul {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (c : ℝ) (X : Matrix (Fin m) (Fin m) ℝ) :
    secondMomentOpNode G Acal r (c • X) = c • secondMomentOpNode G Acal r X := by
  have hd : Matrix.diagonal (fun i ↦ (r i)⁻¹ * (c • X) i i) =
      c • Matrix.diagonal (fun i ↦ (r i)⁻¹ * X i i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_left_comm]
  simp only [secondMomentOpNode_def, hd, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Quadratic-form pairing identity for `secondMomentOp` (`nbhawkes.tex:706`). -/
theorem dotProduct_secondMomentOp_mulVec {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    v ⬝ᵥ (secondMomentOp G Acal r X *ᵥ v) =
      (v ᵥ* G) ⬝ᵥ (X *ᵥ (v ᵥ* G)) + r⁻¹ * ∑ i : Fin m, (v ᵥ* Acal) i ^ 2 * X i i := by
  rw [secondMomentOp_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  · congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    have hmv : Matrix.diagonal (Matrix.diag X) *ᵥ (v ᵥ* Acal) =
        fun i ↦ X i i * (v ᵥ* Acal) i := funext fun i ↦ by
      rw [Matrix.mulVec_diagonal, Matrix.diag_apply]
    rw [hmv, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Matrix representation `L = G ⊗ₖ G + r⁻¹ • ((Acal ⊗ₖ Acal) * (E * Eᵀ))` of `secondMomentOp`
(`eq:second_order_exact`, `eq:app_L_operator`). -/
noncomputable def secondMomentMatrix {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  G ⊗ₖ G + r⁻¹ • ((Acal ⊗ₖ Acal) * (diagEmbedMatrix m * (diagEmbedMatrix m)ᵀ))

theorem secondMomentMatrix_def {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :
    secondMomentMatrix G Acal r =
      G ⊗ₖ G + r⁻¹ • ((Acal ⊗ₖ Acal) * (diagEmbedMatrix m * (diagEmbedMatrix m)ᵀ)) := by
  rfl

/-- Node-specific-dispersion second-moment matrix
`L_node = G ⊗ₖ G + (Acal ⊗ₖ Acal) * (E * diag(r⁻¹) * Eᵀ)` (`nbhawkes.tex:741`). -/
noncomputable def secondMomentMatrixNode {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  G ⊗ₖ G +
    (Acal ⊗ₖ Acal) *
      (diagEmbedMatrix m * Matrix.diagonal (fun i ↦ (r i)⁻¹) * (diagEmbedMatrix m)ᵀ)

theorem secondMomentMatrixNode_def {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) :
    secondMomentMatrixNode G Acal r =
      G ⊗ₖ G +
        (Acal ⊗ₖ Acal) *
          (diagEmbedMatrix m * Matrix.diagonal (fun i ↦ (r i)⁻¹) * (diagEmbedMatrix m)ᵀ) := by
  rfl

private theorem diagEmbedMatrix_mul_diagonal_mul_transpose_apply {m : ℕ} (d : Fin m → ℝ)
    (p q : Fin m × Fin m) :
    (diagEmbedMatrix m * Matrix.diagonal d * (diagEmbedMatrix m)ᵀ) p q =
      if p = q ∧ q.1 = q.2 then d q.1 else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    diagEmbedMatrix_apply]
  by_cases hq : q.1 = q.2
  · have hterm : ∀ l : Fin m,
        (if p.1 = l ∧ p.2 = l then (1 : ℝ) else 0) *
          (∑ k : Fin m, (if l = k then d l else 0) *
            (if q.1 = k ∧ q.2 = k then 1 else 0)) =
          if l = q.1 ∧ p = q then d q.1 else 0 := fun l ↦ by
      have hinner :
          (∑ k : Fin m, (if l = k then d l else 0) * (if q.1 = k ∧ q.2 = k then 1 else 0)) =
            if l = q.1 then d q.1 else 0 := by
        rw [Finset.sum_eq_single l]
        · by_cases hl : l = q.1
          · subst hl; simp [hq]
          · have hneq : ¬ (q.1 = l ∧ q.2 = l) := fun h ↦ hl h.1.symm
            simp [hl, hneq]
        · intro k _ hkl; simp [hkl.symm]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hinner]
      by_cases hl : l = q.1
      · subst hl
        by_cases hpq : p = q
        · subst hpq; simp [hq]
        · have hnp : ¬ (p.1 = q.1 ∧ p.2 = q.1) := fun ⟨h1, h2⟩ ↦
            hpq (Prod.ext h1 (h2.trans hq))
          simp [hnp, hpq]
      · simp [hl]
    simp_rw [hterm]
    by_cases hpq : p = q
    · subst hpq; simp [hq, Finset.sum_ite_eq']
    · simp [hpq]
  · have hzero : ∀ k : Fin m, (if q.1 = k ∧ q.2 = k then (1 : ℝ) else 0) = 0 := fun k ↦
      ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) hq
    simp_rw [hzero, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
    simp [hq]

@[simp]
theorem secondMomentMatrixNode_apply {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (p q : Fin m × Fin m) :
    secondMomentMatrixNode G Acal r p q =
      G p.1 q.1 * G p.2 q.2 +
        (if q.1 = q.2 then Acal p.1 q.1 * Acal p.2 q.1 * (r q.1)⁻¹ else 0) := by
  rw [secondMomentMatrixNode_def, Matrix.add_apply, Matrix.kronecker_apply, Matrix.mul_apply]
  congr 1
  simp_rw [diagEmbedMatrix_mul_diagonal_mul_transpose_apply]
  by_cases hq : q.1 = q.2
  · rw [Finset.sum_eq_single q]
    · simp [hq]
    · intro x _ hxq; simp [hxq]
    · intro hqu; exact absurd (Finset.mem_univ q) hqu
  · simp [hq]

@[simp]
theorem secondMomentMatrix_apply {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (p q : Fin m × Fin m) :
    secondMomentMatrix G Acal r p q =
      G p.1 q.1 * G p.2 q.2 +
        r⁻¹ * (if q.1 = q.2 then Acal p.1 q.1 * Acal p.2 q.1 else 0) := by
  have hmat : secondMomentMatrix G Acal r = secondMomentMatrixNode G Acal (fun _ ↦ r) := by
    rw [secondMomentMatrix_def, secondMomentMatrixNode_def]
    congr 1
    have hd : Matrix.diagonal (fun _ : Fin m ↦ r⁻¹) = r⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  rw [hmat, secondMomentMatrixNode_apply]
  split_ifs <;> ring

theorem secondMomentMatrix_eq_secondMomentMatrixNode {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ)
    (r : ℝ) : secondMomentMatrix G Acal r = secondMomentMatrixNode G Acal (fun _ ↦ r) := by
  ext p q
  simp only [secondMomentMatrix_apply, secondMomentMatrixNode_apply]
  split_ifs <;> ring

theorem secondMomentMatrix_nonneg {m : ℕ} {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j) (hr : 0 ≤ r)
    (p q : Fin m × Fin m) : 0 ≤ secondMomentMatrix G Acal r p q := by
  rw [secondMomentMatrix_apply]
  refine add_nonneg (mul_nonneg (hG p.1 q.1) (hG p.2 q.2)) (mul_nonneg (inv_nonneg.mpr hr) ?_)
  by_cases hq : q.1 = q.2
  · simp only [hq, ↓reduceIte]
    exact mul_nonneg (hA p.1 q.2) (hA p.2 q.2)
  · simp [hq]

theorem secondMomentMatrixNode_nonneg {m : ℕ} {G Acal : Matrix (Fin m) (Fin m) ℝ}
    {r : Fin m → ℝ} (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j)
    (hr : ∀ i, 0 ≤ r i) (p q : Fin m × Fin m) : 0 ≤ secondMomentMatrixNode G Acal r p q := by
  rw [secondMomentMatrixNode_apply]
  refine add_nonneg (mul_nonneg (hG p.1 q.1) (hG p.2 q.2)) ?_
  by_cases hq : q.1 = q.2
  · simp only [hq, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (hA p.1 q.2) (hA p.2 q.2)) (inv_nonneg.mpr (hr q.2))
  · simp [hq]

/-- Vectorization intertwining `(secondMomentOp G Acal r X).vec = secondMomentMatrix G Acal r *ᵥ
X.vec` (`eq:app_L_operator`). -/
theorem vec_secondMomentOp_eq {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (secondMomentOp G Acal r X).vec = secondMomentMatrix G Acal r *ᵥ X.vec := by
  rw [secondMomentOp_def, secondMomentMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, diagEmbedMatrix_mul_transpose_mulVec_vec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.vec_add, Matrix.vec_smul]

/-- Vectorization intertwining for node-specific dispersion `secondMomentOpNode`. -/
theorem vec_secondMomentOpNode_eq {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (secondMomentOpNode G Acal r X).vec = secondMomentMatrixNode G Acal r *ᵥ X.vec := by
  rw [secondMomentOpNode_def, secondMomentMatrixNode_def, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, diagEmbedMatrix_mul_diagonal_mul_transpose_mulVec_vec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.vec_add]

theorem vec_iterate_secondMomentOp_eq {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    ((secondMomentOp G Acal r)^[k] X).vec = (secondMomentMatrix G Acal r ^ k) *ᵥ X.vec := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', vec_secondMomentOp_eq, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

theorem vec_iterate_secondMomentOpNode_eq {m : ℕ} (G Acal : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) (X : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    ((secondMomentOpNode G Acal r)^[k] X).vec =
      (secondMomentMatrixNode G Acal r ^ k) *ᵥ X.vec := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', vec_secondMomentOpNode_eq, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-! ### Spectral radius comparisons and row-sum sufficiency conditions -/

private theorem perronRoot_lt_of_rowSum_lt {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) {M : ℝ} (hM : 0 < M)
    (hrow : ∀ i : ι, ∑ j : ι, B i j < M) : perronRoot B < M := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => rwa [perronRoot_eq_zero_of_isEmpty]
  | inr _ =>
    have hpow := perronRoot_lt_of_pow_rowSum_lt hB Nat.one_pos (fun i ↦ by simpa using hrow i)
    simpa using hpow

/-- Row-sum sufficiency condition (`eq:first_order`) for `hawkesMeanMatrix`:
`max_i (1 - β_i Δt + Δt ∑_j A_{ij}) < 1` implies `perronRoot G < 1`. -/
theorem perronRoot_hawkesMeanMatrix_lt_one_of_rowSum {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hdom : MemHawkesDomain μ β A Δt)
    (hrow : ∀ i : Fin m, 1 - β i * Δt + Δt * ∑ j : Fin m, A i j < 1) :
    perronRoot (hawkesMeanMatrix β A Δt) < 1 := by
  refine perronRoot_lt_of_rowSum_lt (hawkesMeanMatrix_nonneg hΔt hdom) zero_lt_one fun i ↦ ?_
  rw [hawkesMeanMatrix_rowSum]
  exact hrow i

/-- Kronecker-square spectral inequality `perronRoot G ^ 2 ≤ perronRoot (G ⊗ₖ G)` for any
entrywise nonnegative matrix `G`. -/
theorem perronRoot_sq_le_perronRoot_kronecker {ι : Type*} [Fintype ι]
    {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j) :
    perronRoot G ^ 2 ≤ perronRoot (G ⊗ₖ G) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [perronRoot_eq_zero_of_isEmpty]
  | inr _ =>
    obtain ⟨r, hr0, hspec, v, hv0, hvne, hGv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hG
    have hr_eq : perronRoot G = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    let w : ι × ι → ℝ := fun p ↦ v p.1 * v p.2
    have hw0 : 0 ≤ w := fun p ↦ mul_nonneg (hv0 p.1) (hv0 p.2)
    have hwne : w ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
      intro h0
      have := congrFun h0 (i₀, i₀)
      exact mul_self_ne_zero.mpr hi₀ this
    have hKnn : ∀ p q : ι × ι, 0 ≤ (G ⊗ₖ G) p q := fun p q ↦
      mul_nonneg (hG p.1 q.1) (hG p.2 q.2)
    have hKw : r ^ 2 • w ≤ (G ⊗ₖ G) *ᵥ w := by
      intro ⟨i, j⟩
      have hi := congrFun hGv i
      have hj := congrFun hGv j
      simp only [Pi.smul_apply, smul_eq_mul] at hi hj ⊢
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hmul : (∑ a : ι, ∑ b : ι, (G ⊗ₖ G) (i, j) (a, b) * w (a, b)) =
          (G *ᵥ v) i * (G *ᵥ v) j := by
        simp_rw [Matrix.kronecker_apply, w, Matrix.mulVec, dotProduct, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hmul, hi, hj]
      simp only [w]
      nlinarith
    have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hKnn hw0 hwne hKw
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot (G ⊗ₖ G),
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg _), ← hr_eq] at hle
    exact hle

/-- Monotonicity `perronRoot (G ⊗ₖ G) ≤ perronRoot (secondMomentMatrix G Acal r)` under
entrywise nonnegativity. -/
theorem perronRoot_kronecker_self_le {m : ℕ} {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j) (hr : 0 ≤ r) :
    perronRoot (G ⊗ₖ G) ≤ perronRoot (secondMomentMatrix G Acal r) := by
  refine Matrix.perronRoot_le_of_entrywise_le (fun p q ↦ mul_nonneg (hG p.1 q.1) (hG p.2 q.2))
    fun p q ↦ ?_
  rw [secondMomentMatrix_apply, Matrix.kronecker_apply, le_add_iff_nonneg_right]
  refine mul_nonneg (inv_nonneg.mpr hr) ?_
  by_cases hq : q.1 = q.2
  · simp only [hq, ↓reduceIte]
    exact mul_nonneg (hA p.1 q.2) (hA p.2 q.2)
  · simp [hq]

/-- Second-moment spectral stability implies first-moment spectral stability (`nbhawkes.tex:682`):
`perronRoot (secondMomentMatrix G Acal r) < 1` forces `perronRoot G < 1`. -/
theorem perronRoot_lt_one_of_secondMomentMatrix_perronRoot_lt_one {m : ℕ}
    {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hA : ∀ i j, 0 ≤ Acal i j) (hr : 0 ≤ r)
    (hL : perronRoot (secondMomentMatrix G Acal r) < 1) : perronRoot G < 1 := by
  have hsq : perronRoot G ^ 2 < 1 :=
    (perronRoot_sq_le_perronRoot_kronecker hG).trans_lt
      ((perronRoot_kronecker_self_le hG hA hr).trans_lt hL)
  nlinarith [perronRoot_nonneg G]

/-- Kronecker-square bound for node-specific dispersion `secondMomentMatrixNode`. -/
theorem perronRoot_kronecker_self_le_node {m : ℕ} {G Acal : Matrix (Fin m) (Fin m) ℝ}
    {r : Fin m → ℝ} (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j) (hr : ∀ i, 0 ≤ r i) :
    perronRoot (G ⊗ₖ G) ≤ perronRoot (secondMomentMatrixNode G Acal r) := by
  refine Matrix.perronRoot_le_of_entrywise_le (fun p q ↦ mul_nonneg (hG p.1 q.1) (hG p.2 q.2))
    fun p q ↦ ?_
  rw [secondMomentMatrixNode_apply, Matrix.kronecker_apply, le_add_iff_nonneg_right]
  by_cases hq : q.1 = q.2
  · simp only [hq, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (hA p.1 q.2) (hA p.2 q.2)) (inv_nonneg.mpr (hr q.2))
  · simp [hq]

theorem perronRoot_lt_one_of_secondMomentMatrixNode_perronRoot_lt_one {m : ℕ}
    {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : Fin m → ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hA : ∀ i j, 0 ≤ Acal i j) (hr : ∀ i, 0 ≤ r i)
    (hL : perronRoot (secondMomentMatrixNode G Acal r) < 1) : perronRoot G < 1 := by
  have hsq : perronRoot G ^ 2 < 1 :=
    (perronRoot_sq_le_perronRoot_kronecker hG).trans_lt
      ((perronRoot_kronecker_self_le_node hG hA hr).trans_lt hL)
  nlinarith [perronRoot_nonneg G]

/-- Per-row sufficient second-order stability condition (`eq:second_order_row`, `eq:app_row_sum`,
`eq:app_cs`): `∀ i, (∑_j G_{ij})^2 + (∑_j Acal_{ij})^2 / r < 1` implies `perronRoot L < 1`. -/
theorem perronRoot_secondMomentMatrix_lt_one_of_rowSum {m : ℕ}
    {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ} (hr : 0 < r)
    (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j)
    (hrow : ∀ i : Fin m, (∑ j : Fin m, G i j) ^ 2 + (∑ j : Fin m, Acal i j) ^ 2 / r < 1) :
    perronRoot (secondMomentMatrix G Acal r) < 1 := by
  refine perronRoot_lt_of_rowSum_lt (secondMomentMatrix_nonneg hG hA hr.le) zero_lt_one
    fun ⟨i, j⟩ ↦ ?_
  rw [Fintype.sum_prod_type]
  let g : Fin m → ℝ := fun k ↦ ∑ a : Fin m, G k a
  let s : Fin m → ℝ := fun k ↦ ∑ a : Fin m, Acal k a
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ Finset.sum_nonneg fun a _ ↦ hG k a
  have hs_nonneg : ∀ k, 0 ≤ s k := fun k ↦ Finset.sum_nonneg fun a _ ↦ hA k a
  have hrow_sum :
      (∑ a : Fin m, ∑ b : Fin m, secondMomentMatrix G Acal r (i, j) (a, b)) =
        g i * g j + r⁻¹ * ∑ a : Fin m, Acal i a * Acal j a := by
    simp only [secondMomentMatrix_apply, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
      simp
  have hdiag_le : ∑ a : Fin m, Acal i a * Acal j a ≤ s i * s j := by
    calc (∑ a : Fin m, Acal i a * Acal j a)
        ≤ ∑ a : Fin m, Acal i a * s j := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hA i a)
          exact Finset.single_le_sum (fun b _ ↦ hA j b) (Finset.mem_univ a)
      _ = s i * s j := (Finset.sum_mul Finset.univ (Acal i) (s j)).symm
  have hcs_sq : (g i * g j + s i * s j / r) ^ 2 ≤
      (g i ^ 2 + s i ^ 2 / r) * (g j ^ 2 + s j ^ 2 / r) := by
    have hdiff :
        (g i ^ 2 + s i ^ 2 / r) * (g j ^ 2 + s j ^ 2 / r) - (g i * g j + s i * s j / r) ^ 2 =
          (g i * s j - g j * s i) ^ 2 / r := by
      field_simp [hr.ne']
      ring
    nlinarith [div_nonneg (sq_nonneg (g i * s j - g j * s i)) hr.le]
  have hprod_lt : (g i ^ 2 + s i ^ 2 / r) * (g j ^ 2 + s j ^ 2 / r) < 1 := by
    have hi0 : 0 ≤ g i ^ 2 + s i ^ 2 / r :=
      add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hr.le)
    have hj0 : 0 ≤ g j ^ 2 + s j ^ 2 / r :=
      add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hr.le)
    nlinarith [hrow i, hrow j]
  have hsq_lt : (g i * g j + s i * s j / r) ^ 2 < 1 := hcs_sq.trans_lt hprod_lt
  have hsum_nonneg : 0 ≤ g i * g j + s i * s j / r :=
    add_nonneg (mul_nonneg (hg_nonneg i) (hg_nonneg j))
      (div_nonneg (mul_nonneg (hs_nonneg i) (hs_nonneg j)) hr.le)
  have hlin_lt : g i * g j + s i * s j / r < 1 := by nlinarith
  have hle_lin :
      g i * g j + r⁻¹ * ∑ a : Fin m, Acal i a * Acal j a ≤ g i * g j + s i * s j / r := by
    rw [div_eq_inv_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hdiag_le (inv_nonneg.mpr hr.le)) _
  rw [hrow_sum]
  exact hle_lin.trans_lt hlin_lt

/-- Specialization of `perronRoot_secondMomentMatrix_lt_one_of_rowSum` to the Hawkes matrices
`(hawkesMeanMatrix β A Δt, hawkesScaledExcitation A Δt)` (`eq:second_order_row`). -/
theorem perronRoot_secondMomentMatrix_hawkes_lt_one_of_rowSum {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} (hΔt : 0 ≤ Δt) (hr : 0 < r)
    (hdom : MemHawkesDomain μ β A Δt)
    (hrow : ∀ i : Fin m,
      (1 - β i * Δt + Δt * ∑ j : Fin m, A i j) ^ 2 +
        (Δt ^ 2 / r) * (∑ j : Fin m, A i j) ^ 2 < 1) :
    perronRoot
      (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r) < 1 := by
  refine perronRoot_secondMomentMatrix_lt_one_of_rowSum hr
    (hawkesMeanMatrix_nonneg hΔt hdom) (hawkesScaledExcitation_nonneg hΔt hdom) fun i ↦ ?_
  rw [hawkesMeanMatrix_rowSum]
  have hs : (∑ j : Fin m, hawkesScaledExcitation A Δt i j) = Δt * ∑ j : Fin m, A i j := by
    simp [hawkesScaledExcitation_apply, Finset.mul_sum]
  rw [hs]
  have halg : (Δt * ∑ j : Fin m, A i j) ^ 2 / r = (Δt ^ 2 / r) * (∑ j : Fin m, A i j) ^ 2 := by
    ring
  rw [halg]
  exact hrow i

/-- The per-row second-order bound never exceeds the bound obtained by maximizing `g_i` and `s_i`
separately, and agrees with it when the same row attains both maxima (`nbhawkes.tex:740`). -/
theorem row_secondOrder_le_separate_linfty {m : ℕ} [NeZero m]
    {G Acal : Matrix (Fin m) (Fin m) ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hA : ∀ i j, 0 ≤ Acal i j) {r : ℝ} (hr : 0 ≤ r) :
    (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ (∑ j : Fin m, G i j) ^ 2 + (∑ j : Fin m, Acal i j) ^ 2 / r) ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin m, G i j)) ^ 2 +
        (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin m, Acal i j)) ^ 2 /
          r) ∧
      ((∃ i₀ : Fin m,
        (∑ j : Fin m, G i₀ j) =
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin m, G i j) ∧
        (∑ j : Fin m, Acal i₀ j) =
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin m, Acal i j)) →
      Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin m ↦ (∑ j : Fin m, G i j) ^ 2 + (∑ j : Fin m, Acal i j) ^ 2 / r) =
        (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin m, G i j)) ^ 2 +
          (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin m, Acal i j)) ^ 2 /
            r) := by
  let g : Fin m → ℝ := fun i ↦ ∑ j : Fin m, G i j
  let s : Fin m → ℝ := fun i ↦ ∑ j : Fin m, Acal i j
  let Mg := Finset.univ.sup' Finset.univ_nonempty g
  let Ms := Finset.univ.sup' Finset.univ_nonempty s
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hG i j
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hA i j
  have hle : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i ^ 2 + s i ^ 2 / r) ≤
      Mg ^ 2 + Ms ^ 2 / r := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hgi : g i ≤ Mg := Finset.le_sup' g (Finset.mem_univ i)
    have hsi : s i ≤ Ms := Finset.le_sup' s (Finset.mem_univ i)
    have hsq1 : g i ^ 2 ≤ Mg ^ 2 := by nlinarith [hg_nonneg i]
    have hsq2 : s i ^ 2 ≤ Ms ^ 2 := by nlinarith [hs_nonneg i]
    exact add_le_add hsq1 (div_le_div_of_nonneg_right hsq2 hr)
  refine ⟨hle, ?_⟩
  rintro ⟨i₀, hi₀g, hi₀s⟩
  refine le_antisymm hle ?_
  have hge : g i₀ ^ 2 + s i₀ ^ 2 / r ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i ^ 2 + s i ^ 2 / r) :=
    Finset.le_sup' (fun i ↦ g i ^ 2 + s i ^ 2 / r) (Finset.mem_univ i₀)
  simpa [g, s, hi₀g, hi₀s] using hge

/-- Exact `m = 1` spectral radius (`prop:stability(ii)`, `nbhawkes.tex:148, 734`):
`perronRoot (secondMomentMatrix G Acal r) = (G 0 0) ^ 2 + (Acal 0 0) ^ 2 / r`. -/
theorem perronRoot_secondMomentMatrix_fin_one {G Acal : Matrix (Fin 1) (Fin 1) ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    perronRoot (secondMomentMatrix G Acal r) = (G 0 0) ^ 2 + (Acal 0 0) ^ 2 / r := by
  let L := secondMomentMatrix G Acal r
  have hL00 : L (0, 0) (0, 0) = (G 0 0) ^ 2 + (Acal 0 0) ^ 2 / r := by
    simp only [L, secondMomentMatrix_apply, ↓reduceIte]
    rw [div_eq_inv_mul]
    ring
  have hLnn : ∀ p q : Fin 1 × Fin 1, 0 ≤ L p q := fun p q ↦ by
    have hp : p = (0, 0) := Subsingleton.elim p (0, 0)
    have hq : q = (0, 0) := Subsingleton.elim q (0, 0)
    rw [hp, hq, hL00]
    exact add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hr)
  have hsum :
      ∀ p : Fin 1 × Fin 1, ∑ q : Fin 1 × Fin 1, L p q = (G 0 0) ^ 2 + (Acal 0 0) ^ 2 / r :=
    fun p ↦ by
      have hp : p = (0, 0) := Subsingleton.elim p (0, 0)
      rw [hp, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, hL00]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    exact perronRoot_lt_of_rowSum_lt hLnn (add_pos_of_nonneg_of_pos
      (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hr)) hε)
      fun p ↦ by rw [hsum p]; linarith
  · refine Matrix.le_perronRoot_of_le_rowSum hLnn
      (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hr)) fun p ↦ ?_
    rw [hsum p]

/-- Exact `m = 1` Hawkes specialization (`prop:stability(ii)`, `nbhawkes.tex:148`). -/
theorem perronRoot_secondMomentMatrix_hawkes_fin_one (β : Fin 1 → ℝ)
    (A : Matrix (Fin 1) (Fin 1) ℝ) (Δt : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    perronRoot
        (secondMomentMatrix (hawkesMeanMatrix β A Δt) (hawkesScaledExcitation A Δt) r) =
      (1 - β 0 * Δt + Δt * A 0 0) ^ 2 + (Δt * A 0 0) ^ 2 / r := by
  rw [perronRoot_secondMomentMatrix_fin_one hr, hawkesMeanMatrix_apply,
    hawkesScaledExcitation_apply]
  simp

/-- Node-specific-dispersion row-sum sufficiency bound (`nbhawkes.tex:740-741`):
`∀ i, (∑_j G_{ij})^2 + ∑_l Acal_{il}^2 / r_l < 1` implies
`perronRoot (secondMomentMatrixNode G Acal r) < 1`. -/
theorem perronRoot_secondMomentMatrixNode_lt_one_of_rowSum {m : ℕ}
    {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : Fin m → ℝ} (hr : ∀ l, 0 < r l)
    (hG : ∀ i j, 0 ≤ G i j) (hA : ∀ i j, 0 ≤ Acal i j)
    (hrow : ∀ i : Fin m, (∑ j : Fin m, G i j) ^ 2 + ∑ l : Fin m, Acal i l ^ 2 / r l < 1) :
    perronRoot (secondMomentMatrixNode G Acal r) < 1 := by
  refine perronRoot_lt_of_rowSum_lt
    (secondMomentMatrixNode_nonneg hG hA (fun l ↦ (hr l).le)) zero_lt_one fun ⟨i, j⟩ ↦ ?_
  rw [Fintype.sum_prod_type]
  let g : Fin m → ℝ := fun k ↦ ∑ a : Fin m, G k a
  let d : Fin m → ℝ := fun k ↦ ∑ l : Fin m, Acal k l ^ 2 / r l
  let q : ℝ := ∑ l : Fin m, Acal i l * Acal j l / r l
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ Finset.sum_nonneg fun a _ ↦ hG k a
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦
    Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _) (hr l).le
  have hq_nonneg : 0 ≤ q :=
    Finset.sum_nonneg fun l _ ↦ div_nonneg (mul_nonneg (hA i l) (hA j l)) (hr l).le
  have hrow_sum :
      (∑ a : Fin m, ∑ b : Fin m, secondMomentMatrixNode G Acal r (i, j) (a, b)) =
        g i * g j + q := by
    simp only [secondMomentMatrixNode_apply, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
    · simp [q, div_eq_mul_inv]
  have hq_sq : q ^ 2 ≤ d i * d j := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun l ↦ Acal i l / √(r l)) (fun l ↦ Acal j l / √(r l))
    have hq_eq : q = ∑ l : Fin m, (Acal i l / √(r l)) * (Acal j l / √(r l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      calc Acal i l * Acal j l / r l
          = Acal i l * Acal j l / (√(r l) * √(r l)) := by rw [Real.mul_self_sqrt (hr l).le]
        _ = (Acal i l / √(r l)) * (Acal j l / √(r l)) := by ring
    have hdi_eq : d i = ∑ l : Fin m, (Acal i l / √(r l)) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hr l).le]
    have hdj_eq : d j = ∑ l : Fin m, (Acal j l / √(r l)) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (hr l).le]
    rw [hq_eq, hdi_eq, hdj_eq]
    exact hcs
  have hcross : 2 * (g i * g j) * q ≤ g i ^ 2 * d j + g j ^ 2 * d i := by
    have hcross_sq : (2 * (g i * g j) * q) ^ 2 ≤ (g i ^ 2 * d j + g j ^ 2 * d i) ^ 2 := by
      calc (2 * (g i * g j) * q) ^ 2
          = 4 * g i ^ 2 * g j ^ 2 * q ^ 2 := by ring
        _ ≤ 4 * g i ^ 2 * g j ^ 2 * (d i * d j) := by
            refine mul_le_mul_of_nonneg_left hq_sq ?_
            positivity
        _ ≤ (g i ^ 2 * d j + g j ^ 2 * d i) ^ 2 := by
            have hsq : 0 ≤ (g i ^ 2 * d j - g j ^ 2 * d i) ^ 2 := sq_nonneg _
            linarith
    have hL0 : 0 ≤ 2 * (g i * g j) * q :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (hg_nonneg i) (hg_nonneg j))) hq_nonneg
    have hR0 : 0 ≤ g i ^ 2 * d j + g j ^ 2 * d i :=
      add_nonneg (mul_nonneg (sq_nonneg _) (hd_nonneg j)) (mul_nonneg (sq_nonneg _) (hd_nonneg i))
    nlinarith
  have htot_sq : (g i * g j + q) ^ 2 ≤ (g i ^ 2 + d i) * (g j ^ 2 + d j) := by
    have hexp : (g i * g j + q) ^ 2 = g i ^ 2 * g j ^ 2 + 2 * (g i * g j) * q + q ^ 2 := by ring
    have hfac : (g i ^ 2 + d i) * (g j ^ 2 + d j) =
        g i ^ 2 * g j ^ 2 + (g i ^ 2 * d j + g j ^ 2 * d i) + d i * d j := by ring
    linarith [hcross, hq_sq]
  have hprod_lt : (g i ^ 2 + d i) * (g j ^ 2 + d j) < 1 := by
    have hi0 : 0 ≤ g i ^ 2 + d i := add_nonneg (sq_nonneg _) (hd_nonneg i)
    have hj0 : 0 ≤ g j ^ 2 + d j := add_nonneg (sq_nonneg _) (hd_nonneg j)
    nlinarith [hrow i, hrow j]
  have hsum_nonneg : 0 ≤ g i * g j + q :=
    add_nonneg (mul_nonneg (hg_nonneg i) (hg_nonneg j)) hq_nonneg
  rw [hrow_sum]
  nlinarith [htot_sq.trans_lt hprod_lt]

/-! ### Deterministic affine recursion convergence when `perronRoot < 1` -/

private theorem affine_error_unroll {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) {e d : ℕ → ι → ℝ} (hstep : ∀ k, e (k + 1) = T *ᵥ e k + d k)
    (N n : ℕ) :
    e (N + n) = (T ^ n) *ᵥ e N + ∑ j ∈ Finset.range n, (T ^ (n - 1 - j)) *ᵥ d (N + j) := by
  induction n with
  | zero => simp only [pow_zero, Matrix.one_mulVec, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [show N + (n + 1) = (N + n) + 1 by omega, hstep, ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ]
    have hshift :
        (∑ j ∈ Finset.range n, T *ᵥ ((T ^ (n - 1 - j)) *ᵥ d (N + j))) =
          ∑ j ∈ Finset.range n, (T ^ (n - j)) *ᵥ d (N + j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ', ← hexp]
    simp only [Nat.add_sub_cancel]
    rw [hshift, add_assoc]
    congr 1
    simp only [Nat.sub_self, pow_zero, Matrix.one_mulVec]

/-- Convergence of the deterministic affine vector recursion `x (k + 1) = T *ᵥ x k + u k`
with `u k → u_inf` and `perronRoot T < 1` to the unique fixed point `(1 - T)⁻¹ *ᵥ u_inf`. -/
theorem tendsto_affineVec_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : perronRoot T < 1) {x u : ℕ → ι → ℝ} {u_inf : ι → ℝ}
    (hu : Tendsto u atTop (𝓝 u_inf)) (hrec : ∀ k, x (k + 1) = T *ᵥ x k + u k) :
    Tendsto x atTop (𝓝 ((1 - T)⁻¹ *ᵥ u_inf)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact tendsto_pi_nhds.mpr fun i ↦ isEmptyElim i
  | inr _ =>
    let x_inf : ι → ℝ := (1 - T)⁻¹ *ᵥ u_inf
    have hu_inv : IsUnit ((1 : Matrix ι ι ℝ) - T) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hT
    have hmul : (1 - T) * (1 - T)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv)
    have hx_fp : x_inf = T *ᵥ x_inf + u_inf := by
      have h1 : (1 - T) *ᵥ x_inf = u_inf := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
      linarith
    let e : ℕ → ι → ℝ := fun k ↦ x k - x_inf
    let d : ℕ → ι → ℝ := fun k ↦ u k - u_inf
    have hstep : ∀ k, e (k + 1) = T *ᵥ e k + d k := fun k ↦ by
      ext i
      have h1 := congrFun (hrec k) i
      have h2 := congrFun hx_fp i
      have h3 := congrFun (Matrix.mulVec_sub T (x k) x_inf) i
      dsimp only [e, d]
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3 ⊢
      linarith
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      simpa [d, sub_self] using hu.sub (tendsto_const_nhds (x := u_inf))
    obtain ⟨C, hC, ρ, ⟨hρ0, hρ1⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hT
    have he_lim : Tendsto e atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [Metric.tendsto_atTop]
      intro ε hε
      let m_real : ℝ := (Fintype.card ι : ℝ)
      have hm_pos : 0 < m_real := Nat.cast_pos.mpr Fintype.card_pos
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
      let δ : ℝ := ε * (1 - ρ) / (4 * m_real * C)
      have hδ_pos : 0 < δ := by positivity
      have hd_coord : ∀ l : ι, ∃ Nl : ℕ, ∀ k ≥ Nl, |d k l| < δ := fun l ↦ by
        have hl := (tendsto_pi_nhds.mp hd_lim) l
        rw [Metric.tendsto_atTop] at hl
        simpa [Real.dist_eq, sub_zero] using hl δ hδ_pos
      choose Nl hNl using hd_coord
      let N : ℕ := Finset.univ.sup Nl
      have hN_bound : ∀ k ≥ N, ∀ l : ι, |d k l| ≤ δ := fun k hk l ↦
        (hNl l k ((Finset.le_sup (Finset.mem_univ l)).trans hk)).le
      let B₀ : ℝ := C * ∑ l : ι, |e N l| + 1
      have hB₀_pos : 0 < B₀ := by
        have hsum0 : 0 ≤ C * ∑ l : ι, |e N l| :=
          mul_nonneg hC.le (Finset.sum_nonneg fun l _ ↦ abs_nonneg _)
        linarith
      have hρ_lim : Tendsto (fun n : ℕ ↦ B₀ * ρ ^ n) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul B₀
      rw [Metric.tendsto_atTop] at hρ_lim
      obtain ⟨N₁, hN₁⟩ := hρ_lim (ε / 2) (half_pos hε)
      refine ⟨N + N₁, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, Pi.zero_apply, sub_zero]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N N₁) hk)
      have hn : N₁ ≤ n := by omega
      have hform := congrFun (affine_error_unroll T hstep N n) i
      rw [Pi.add_apply, Finset.sum_apply] at hform
      rw [hform]
      have hterm1 : |((T ^ n) *ᵥ e N) i| < ε / 2 := by
        have h1 : |((T ^ n) *ᵥ e N) i| ≤ ∑ l : ι, (C * ρ ^ n) * |e N l| := by
          rw [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hpow n i l) (abs_nonneg _)
        have h2 : ∑ l : ι, (C * ρ ^ n) * |e N l| = (C * ∑ l : ι, |e N l|) * ρ ^ n := by
          rw [← Finset.mul_sum]
          ring
        have h3 : (C * ∑ l : ι, |e N l|) * ρ ^ n ≤ B₀ * ρ ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0.le n)
        have h4 : B₀ * ρ ^ n < ε / 2 := by
          have h := hN₁ n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB₀_pos.le (pow_nonneg hρ0.le n))]
            at h
          exact h
        exact h1.trans_lt ((h2 ▸ h3).trans_lt h4)
      have hterm2 :
          |∑ j ∈ Finset.range n, ((T ^ (n - 1 - j)) *ᵥ d (N + j)) i| ≤ ε / 4 := by
        have h1 : |∑ j ∈ Finset.range n, ((T ^ (n - 1 - j)) *ᵥ d (N + j)) i| ≤
            ∑ j ∈ Finset.range n, ∑ l : ι, (C * ρ ^ (n - 1 - j)) * δ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul (hpow (n - 1 - j) i l) (hN_bound (N + j) (Nat.le_add_right N j) l)
            (abs_nonneg _) (mul_nonneg hC.le (pow_nonneg hρ0.le _))
        have h2 : (∑ j ∈ Finset.range n, ∑ l : ι, (C * ρ ^ (n - 1 - j)) * δ) =
            (m_real * C * δ) * ∑ j ∈ Finset.range n, ρ ^ (n - 1 - j) := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [m_real]
          ring
        have hreflect :
            (∑ j ∈ Finset.range n, ρ ^ (n - 1 - j)) = ∑ j ∈ Finset.range n, ρ ^ j := by
          simpa using Finset.sum_range_reflect (fun j ↦ ρ ^ j) n
        have hgeom : ∑ j ∈ Finset.range n, ρ ^ j ≤ (1 - ρ)⁻¹ := by
          rw [geom_sum_eq hρ1.ne]
          have hnum : ρ ^ n - 1 ≤ 0 := sub_nonpos.mpr (pow_le_one₀ hρ0.le hρ1.le)
          have hden : ρ - 1 < 0 := sub_neg.mpr hρ1
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr h1ρ.le)
            (sub_le_self 1 (pow_nonneg hρ0.le n))
        have hcalc : (m_real * C * δ) * (1 - ρ)⁻¹ = ε / 4 := by
          simp only [δ]
          field_simp [hm_pos.ne', hC.ne', h1ρ.ne']
        calc |∑ j ∈ Finset.range n, ((T ^ (n - 1 - j)) *ᵥ d (N + j)) i|
            ≤ (m_real * C * δ) * ∑ j ∈ Finset.range n, ρ ^ (n - 1 - j) := h1.trans_eq h2
          _ = (m_real * C * δ) * ∑ j ∈ Finset.range n, ρ ^ j := by rw [hreflect]
          _ ≤ (m_real * C * δ) * (1 - ρ)⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = ε / 4 := hcalc
      have htri := abs_add_le (((T ^ n) *ᵥ e N) i)
        (∑ j ∈ Finset.range n, ((T ^ (n - 1 - j)) *ᵥ d (N + j)) i)
      linarith
    have hx_eq : x = fun k ↦ e k + x_inf := by
      funext k
      simp [e]
    rw [hx_eq]
    simpa using he_lim.add tendsto_const_nhds

private theorem tendsto_vec_iff_tendsto_matrix {m : ℕ} {S : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {S_inf : Matrix (Fin m) (Fin m) ℝ} :
    Tendsto (fun k ↦ (S k).vec) atTop (𝓝 S_inf.vec) ↔ Tendsto S atTop (𝓝 S_inf) := by
  constructor
  · intro h
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact (tendsto_pi_nhds.mp h) (j, i)
  · intro h
    refine tendsto_pi_nhds.mpr fun p ↦ ?_
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h p.2) p.1

/-- Convergence of the affine matrix recursion `S (k + 1) = secondMomentOp G Acal r (S k) + C k`
when `perronRoot (secondMomentMatrix G Acal r) < 1` and `C k → C_inf`, with unique fixed-point
characterization. -/
theorem tendsto_affineMatrix_of_perronRoot_lt_one {m : ℕ}
    {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (hL : perronRoot (secondMomentMatrix G Acal r) < 1)
    {S C : ℕ → Matrix (Fin m) (Fin m) ℝ} {C_inf : Matrix (Fin m) (Fin m) ℝ}
    (hC : Tendsto C atTop (𝓝 C_inf))
    (hrec : ∀ k, S (k + 1) = secondMomentOp G Acal r (S k) + C k) :
    ∃ S_inf : Matrix (Fin m) (Fin m) ℝ,
      Tendsto S atTop (𝓝 S_inf) ∧
      S_inf = secondMomentOp G Acal r S_inf + C_inf ∧
      S_inf.vec = (1 - secondMomentMatrix G Acal r)⁻¹ *ᵥ C_inf.vec ∧
      ∀ S' : Matrix (Fin m) (Fin m) ℝ,
        S' = secondMomentOp G Acal r S' + C_inf → S' = S_inf := by
  let L := secondMomentMatrix G Acal r
  let v_inf : Fin m × Fin m → ℝ := (1 - L)⁻¹ *ᵥ C_inf.vec
  let S_inf : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ v_inf (j, i)
  have hS_vec : S_inf.vec = v_inf := by
    ext ⟨j, i⟩; rfl
  have hC_vec : Tendsto (fun k ↦ (C k).vec) atTop (𝓝 C_inf.vec) :=
    tendsto_vec_iff_tendsto_matrix.mpr hC
  have hrec_vec : ∀ k, (S (k + 1)).vec = L *ᵥ (S k).vec + (C k).vec := fun k ↦ by
    rw [hrec k, Matrix.vec_add, vec_secondMomentOp_eq]
  have hlim_vec := tendsto_affineVec_of_perronRoot_lt_one (T := L)
    (x := fun k ↦ (S k).vec) hL hC_vec hrec_vec
  change Tendsto (fun k ↦ (S k).vec) atTop (𝓝 v_inf) at hlim_vec
  rw [← hS_vec] at hlim_vec
  have hu_inv : IsUnit ((1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) - L) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hL
  have hmul : (1 - L) * (1 - L)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv)
  have hmul' : (1 - L)⁻¹ * (1 - L) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv)
  have hfp_vec : S_inf.vec = L *ᵥ S_inf.vec + C_inf.vec := by
    have h1 : (1 - L) *ᵥ S_inf.vec = C_inf.vec := by
      rw [hS_vec]
      dsimp only [v_inf]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    ext p
    have hp := congrFun h1 p
    simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
    linarith
  have hfp : S_inf = secondMomentOp G Acal r S_inf + C_inf := by
    apply Matrix.vec_inj.mp
    rw [Matrix.vec_add, vec_secondMomentOp_eq]
    exact hfp_vec
  refine ⟨S_inf, tendsto_vec_iff_tendsto_matrix.mp hlim_vec, hfp, hS_vec, fun S' hS' ↦ ?_⟩
  apply Matrix.vec_inj.mp
  have hvec' : S'.vec = L *ᵥ S'.vec + C_inf.vec := by
    have h := congrArg Matrix.vec hS'
    rwa [Matrix.vec_add, vec_secondMomentOp_eq] at h
  have h1 : (1 - L) *ᵥ S'.vec = C_inf.vec := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext p
    have hp := congrFun hvec' p
    simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
    linarith
  calc S'.vec = ((1 - L)⁻¹ * (1 - L)) *ᵥ S'.vec := by rw [hmul', Matrix.one_mulVec]
    _ = (1 - L)⁻¹ *ᵥ ((1 - L) *ᵥ S'.vec) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - L)⁻¹ *ᵥ C_inf.vec := by rw [h1]
    _ = S_inf.vec := hS_vec.symm

/-- Convergence of the node-specific-dispersion affine matrix recursion
`S (k + 1) = secondMomentOpNode G Acal r (S k) + C k` when
`perronRoot (secondMomentMatrixNode G Acal r) < 1`. -/
theorem tendsto_affineMatrixNode_of_perronRoot_lt_one {m : ℕ}
    {G Acal : Matrix (Fin m) (Fin m) ℝ} {r : Fin m → ℝ}
    (hL : perronRoot (secondMomentMatrixNode G Acal r) < 1)
    {S C : ℕ → Matrix (Fin m) (Fin m) ℝ} {C_inf : Matrix (Fin m) (Fin m) ℝ}
    (hC : Tendsto C atTop (𝓝 C_inf))
    (hrec : ∀ k, S (k + 1) = secondMomentOpNode G Acal r (S k) + C k) :
    ∃ S_inf : Matrix (Fin m) (Fin m) ℝ,
      Tendsto S atTop (𝓝 S_inf) ∧
      S_inf = secondMomentOpNode G Acal r S_inf + C_inf ∧
      S_inf.vec = (1 - secondMomentMatrixNode G Acal r)⁻¹ *ᵥ C_inf.vec := by
  let L := secondMomentMatrixNode G Acal r
  let v_inf : Fin m × Fin m → ℝ := (1 - L)⁻¹ *ᵥ C_inf.vec
  let S_inf : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ v_inf (j, i)
  have hS_vec : S_inf.vec = v_inf := by
    ext ⟨j, i⟩; rfl
  have hC_vec : Tendsto (fun k ↦ (C k).vec) atTop (𝓝 C_inf.vec) :=
    tendsto_vec_iff_tendsto_matrix.mpr hC
  have hrec_vec : ∀ k, (S (k + 1)).vec = L *ᵥ (S k).vec + (C k).vec := fun k ↦ by
    rw [hrec k, Matrix.vec_add, vec_secondMomentOpNode_eq]
  have hlim_vec := tendsto_affineVec_of_perronRoot_lt_one (T := L)
    (x := fun k ↦ (S k).vec) hL hC_vec hrec_vec
  change Tendsto (fun k ↦ (S k).vec) atTop (𝓝 v_inf) at hlim_vec
  rw [← hS_vec] at hlim_vec
  have hu_inv : IsUnit ((1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) - L) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hL
  have hmul : (1 - L) * (1 - L)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv)
  have hfp_vec : S_inf.vec = L *ᵥ S_inf.vec + C_inf.vec := by
    have h1 : (1 - L) *ᵥ S_inf.vec = C_inf.vec := by
      rw [hS_vec]
      dsimp only [v_inf]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    ext p
    have hp := congrFun h1 p
    simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
    linarith
  have hfp : S_inf = secondMomentOpNode G Acal r S_inf + C_inf := by
    apply Matrix.vec_inj.mp
    rw [Matrix.vec_add, vec_secondMomentOpNode_eq]
    exact hfp_vec
  exact ⟨S_inf, tendsto_vec_iff_tendsto_matrix.mp hlim_vec, hfp, hS_vec⟩

end Papers.arxiv_2610_22742
