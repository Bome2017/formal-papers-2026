module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Hannes Gernandt, Maria C.
   Honecker, Karl Worthmann, "Data informativity for feedback rectification of switched linear
   systems", arXiv:2607.19578, https://arxiv.org/abs/2607.19578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19578.Defs
public import Papers.arxiv_2607_19578.Lyapunov
public import Papers.arxiv_2607_19578.MooreRectification
public import Papers.arxiv_2607_19578.WillemsData
public import Papers.arxiv_2607_19578.DataRectification
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Nonlinear Program Formulation, Conditioning Bound, and End-to-End Synthesis Witness

Formalization of Section 3.3 (`ssec:nonlinear_program`, Equations `eq:opt` and `eq:aug_lagr`,
Algorithm `alg:2`, and the complex-conjugate slack-variable remark) of Schmitz, Gernandt,
Honecker, and Worthmann, *Data informativity for feedback rectification of switched linear
systems* (`arXiv:2607.19578v2`), together with a concrete non-degenerate end-to-end non-vacuity
witness for data-driven stabilizing feedback rectification and common quadratic Lyapunov function
construction. All results are proved under standard Lean axioms.

## Main declarations

- `realFrobeniusNormSq`, `nlpObjective`, `realFrobeniusNormSq_eq_sum_singularValue_sq`,
  `realFrobeniusNormSq_inv_eq_sum_singularValue_inv_sq`,
  `nlpObjective_eq_half_sum_singularValue_sq_add_inv_sq`, `nlpObjective_ge_cond_bound`:
  squared Frobenius norm, conditioning objective `(1/2)(‖V‖_F² + ‖W‖_F²)`, exact singular-value
  expansions, and condition-number lower bound.
- `nlpConstraint₁`, `nlpConstraint₂`, `nlpConstraint`, `card_nlpConstraint_domain`,
  `card_nlpConstraint_domain_of_isLeftAnnihilator`, `IsNLPFeasible`, `augLagrangian`,
  `augLagrangian_eq_objective_of_feasible`, `objective_le_augLagrangian_zero_mult`: bilinear
  constraints, dimension count `η = n² + n ∑ r_q`, feasibility, and augmented Lagrangian.
- `nlp_feasible_implies_informative`, `nlp_feasible_yields_stabilizing_cqlf`: Algorithm `alg:2`
  synthesis guarantees from any feasible point with `α < 1`.
- `complexBlockDiskFeasible`, `exists_complexBlockDiskFeasible_iff_norm_le`,
  `reducedDataPencil_complex_pair_iff_realBlock`: complex-conjugate disk slack remark.
- `switched_data_rectification_witness`: non-degenerate two-mode end-to-end witness.
-/

public section

namespace Papers.arxiv_2607_19578

open Matrix

/-! ### Section 1: Frobenius norm, NLP objective, and singular-value conditioning bound -/

section SingularValueConditioning

/-- Squared Frobenius norm `‖M‖_F² = ∑_{i, j} M_{i, j}²` of a real `r × c` matrix. -/
def realFrobeniusNormSq {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin c, (M i j) ^ 2

/-- Definitional unfolding of `realFrobeniusNormSq`. -/
theorem realFrobeniusNormSq_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    realFrobeniusNormSq M = ∑ i : Fin r, ∑ j : Fin c, (M i j) ^ 2 := by
  rw [realFrobeniusNormSq]

/-- The squared Frobenius norm of any real matrix is nonnegative. -/
theorem realFrobeniusNormSq_nonneg {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    0 ≤ realFrobeniusNormSq M := by
  rw [realFrobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace representation of the squared Frobenius norm: `‖M‖_F² = tr(M Mᵀ)`. -/
theorem realFrobeniusNormSq_eq_trace_mul_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    realFrobeniusNormSq M = (M * Mᵀ).trace := by
  rw [realFrobeniusNormSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Agreement of `realFrobeniusNormSq` with the squared complex `frobeniusNorm`. -/
theorem realFrobeniusNormSq_eq_frobeniusNorm_sq_map_ofReal {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    realFrobeniusNormSq M = frobeniusNorm (M.map Complex.ofReal) ^ 2 := by
  rw [realFrobeniusNormSq_def, frobeniusNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.map_apply, Complex.norm_real, sq_abs]

/-- Conditioning-promoting objective `(1/2) (‖V‖_F² + ‖W‖_F²)` (`eq:opta`). -/
noncomputable def nlpObjective {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (realFrobeniusNormSq V + realFrobeniusNormSq W)

/-- Definitional unfolding of `nlpObjective`. -/
theorem nlpObjective_def {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℝ) :
    nlpObjective V W = (1 / 2 : ℝ) * (realFrobeniusNormSq V + realFrobeniusNormSq W) := by
  rw [nlpObjective]

/-- The nonlinear program objective is always nonnegative. -/
theorem nlpObjective_nonneg {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ nlpObjective V W := by
  rw [nlpObjective_def]
  linarith [realFrobeniusNormSq_nonneg V, realFrobeniusNormSq_nonneg W]

private lemma isUnit_and_inv_of_mul_eq_one {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hVW : V * W = 1) : IsUnit V ∧ W = V⁻¹ := by
  have hdet_mul : V.det * W.det = 1 := by
    simpa [Matrix.det_mul] using congr_arg Matrix.det hVW
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet_mul
  exact ⟨(Matrix.isUnit_iff_isUnit_det V).mpr hdet, (Matrix.inv_eq_right_inv hVW).symm⟩

private lemma unitary_real_mul_transpose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have hstar : star (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    ext i j; simp
  simpa [hstar] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_real_transpose_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hstar : star (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    ext i j; simp
  simpa [hstar] using Matrix.mem_unitaryGroup_iff'.mp U.2

/-- Exact singular-value identity `‖V‖_F² = ∑ k, σ_k(V)²`. -/
theorem realFrobeniusNormSq_eq_sum_singularValue_sq {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℝ) :
    realFrobeniusNormSq V = ∑ k : Fin n, (V.toEuclideanLin.singularValues k) ^ 2 := by
  obtain ⟨U, W, hV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary V
  let U₀ : Matrix (Fin n) (Fin n) ℝ := U
  let W₀ : Matrix (Fin n) (Fin n) ℝ := W
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun k : Fin n ↦ V.toEuclideanLin.singularValues k
  have hU'U : U₀ᵀ * U₀ = 1 := unitary_real_transpose_mul U
  have hWW' : W₀ * W₀ᵀ = 1 := unitary_real_mul_transpose W
  have hV' : V = U₀ * D * W₀ := by
    simpa only [U₀, W₀, D, RCLike.ofReal_real_eq_id, id_eq] using hV
  have hVVt : V * Vᵀ = U₀ * (D * D) * U₀ᵀ := by
    calc
      V * Vᵀ = (U₀ * D * W₀) * (U₀ * D * W₀)ᵀ := by rw [hV']
      _ = U₀ * D * (W₀ * W₀ᵀ) * D * U₀ᵀ := by
        simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = U₀ * (D * D) * U₀ᵀ := by simp only [hWW', Matrix.mul_one, Matrix.mul_assoc]
  rw [realFrobeniusNormSq_eq_trace_mul_transpose, hVVt,
    Matrix.trace_mul_comm (U₀ * (D * D)) U₀ᵀ, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any invertible real square matrix `V`, all `n` singular values are strictly positive and
`‖V⁻¹‖_F² = ∑ k, σ_k(V)⁻²`. -/
theorem realFrobeniusNormSq_inv_eq_sum_singularValue_inv_sq {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsUnit V) :
    (∀ k : Fin n, 0 < V.toEuclideanLin.singularValues k) ∧
      realFrobeniusNormSq V⁻¹ = ∑ k : Fin n, (V.toEuclideanLin.singularValues k)⁻¹ ^ 2 := by
  obtain ⟨U, W, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary V
  let U₀ : Matrix (Fin n) (Fin n) ℝ := U
  let W₀ : Matrix (Fin n) (Fin n) ℝ := W
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun k : Fin n ↦ V.toEuclideanLin.singularValues k
  have hUU' : U₀ * U₀ᵀ = 1 := unitary_real_mul_transpose U
  have hU'U : U₀ᵀ * U₀ = 1 := unitary_real_transpose_mul U
  have hWW' : W₀ * W₀ᵀ = 1 := unitary_real_mul_transpose W
  have hW'W : W₀ᵀ * W₀ = 1 := unitary_real_transpose_mul W
  have hV' : V = U₀ * D * W₀ := by
    simpa only [U₀, W₀, D, RCLike.ofReal_real_eq_id, id_eq] using hSVD
  have hD_eq : D = U₀ᵀ * V * W₀ᵀ := by
    rw [hV']
    simp only [← Matrix.mul_assoc, hU'U, Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  have hU' : IsUnit U₀ᵀ := ⟨⟨U₀ᵀ, U₀, hU'U, hUU'⟩, rfl⟩
  have hW' : IsUnit W₀ᵀ := ⟨⟨W₀ᵀ, W₀, hW'W, hWW'⟩, rfl⟩
  have hD_unit : IsUnit D := hD_eq ▸ (hU'.mul hV).mul hW'
  have hpos : ∀ k : Fin n, 0 < V.toEuclideanLin.singularValues k := fun k ↦ by
    have hdet_ne : D.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit)
    rw [Matrix.det_diagonal] at hdet_ne
    have hne := (Finset.prod_ne_zero_iff.mp hdet_ne) k (Finset.mem_univ k)
    exact lt_of_le_of_ne (LinearMap.singularValues_nonneg V.toEuclideanLin k) (Ne.symm hne)
  let Dinv : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun k : Fin n ↦ (V.toEuclideanLin.singularValues k)⁻¹
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hpos i))]
    · simp [hij]
  have hVinv : V⁻¹ = W₀ᵀ * Dinv * U₀ᵀ := by
    apply Matrix.inv_eq_right_inv
    calc
      V * (W₀ᵀ * Dinv * U₀ᵀ) = U₀ * D * (W₀ * W₀ᵀ) * Dinv * U₀ᵀ := by
        rw [hV']; simp only [Matrix.mul_assoc]
      _ = U₀ * (D * Dinv) * U₀ᵀ := by simp only [hWW', Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hUU']
  have hVinv_prod : V⁻¹ * (V⁻¹)ᵀ = W₀ᵀ * (Dinv * Dinv) * W₀ := by
    calc
      V⁻¹ * (V⁻¹)ᵀ = (W₀ᵀ * Dinv * U₀ᵀ) * (W₀ᵀ * Dinv * U₀ᵀ)ᵀ := by rw [hVinv]
      _ = W₀ᵀ * Dinv * (U₀ᵀ * U₀) * Dinv * W₀ := by
        simp only [Dinv, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = W₀ᵀ * (Dinv * Dinv) * W₀ := by simp only [hU'U, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨hpos, ?_⟩
  rw [realFrobeniusNormSq_eq_trace_mul_transpose, hVinv_prod,
    Matrix.trace_mul_comm (W₀ᵀ * (Dinv * Dinv)) W₀, ← Matrix.mul_assoc, hWW', Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact singular-value expansion of the NLP objective when `V * W = 1`:
`2 * nlpObjective V W = ∑ k, (σ_k(V)² + σ_k(V)⁻²)`. -/
theorem nlpObjective_eq_half_sum_singularValue_sq_add_inv_sq {n : ℕ}
    {V W : Matrix (Fin n) (Fin n) ℝ} (hVW : V * W = 1) :
    2 * nlpObjective V W =
      ∑ k : Fin n,
        ((V.toEuclideanLin.singularValues k) ^ 2 + (V.toEuclideanLin.singularValues k)⁻¹ ^ 2) := by
  rcases isUnit_and_inv_of_mul_eq_one hVW with ⟨hV, hW⟩
  rw [nlpObjective_def, hW]
  have h2 : 2 * ((1 / 2 : ℝ) * (realFrobeniusNormSq V + realFrobeniusNormSq V⁻¹)) =
      realFrobeniusNormSq V + realFrobeniusNormSq V⁻¹ := by ring
  rw [h2, realFrobeniusNormSq_eq_sum_singularValue_sq V,
    (realFrobeniusNormSq_inv_eq_sum_singularValue_inv_sq hV).2, ← Finset.sum_add_distrib]

/-- Condition-number lower bound promoted by the NLP objective when `1 ≤ n` and `V * W = 1`:
`IsUnit V`, `W = V⁻¹`, `0 < σ_{n-1}(V)`, and
`2 σ₀(V) σ_{n-1}(V)⁻¹ ≤ σ₀(V)² + σ_{n-1}(V)⁻² ≤ ‖V‖_F² + ‖W‖_F²`. -/
theorem nlpObjective_ge_cond_bound {n : ℕ} (hn : 1 ≤ n)
    {V W : Matrix (Fin n) (Fin n) ℝ} (hVW : V * W = 1) :
    IsUnit V ∧ W = V⁻¹ ∧ 0 < V.toEuclideanLin.singularValues (n - 1) ∧
      2 * (V.toEuclideanLin.singularValues 0 * (V.toEuclideanLin.singularValues (n - 1))⁻¹) ≤
        (V.toEuclideanLin.singularValues 0) ^ 2 +
          (V.toEuclideanLin.singularValues (n - 1))⁻¹ ^ 2 ∧
      (V.toEuclideanLin.singularValues 0) ^ 2 +
          (V.toEuclideanLin.singularValues (n - 1))⁻¹ ^ 2 ≤
        realFrobeniusNormSq V + realFrobeniusNormSq W := by
  rcases isUnit_and_inv_of_mul_eq_one hVW with ⟨hV, hW⟩
  have hinv := realFrobeniusNormSq_inv_eq_sum_singularValue_inv_sq hV
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hpos_last : 0 < V.toEuclideanLin.singularValues (n - 1) := hinv.1 ilast
  have hamgm : 2 * (V.toEuclideanLin.singularValues 0 *
      (V.toEuclideanLin.singularValues (n - 1))⁻¹) ≤
      (V.toEuclideanLin.singularValues 0) ^ 2 +
        (V.toEuclideanLin.singularValues (n - 1))⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (V.toEuclideanLin.singularValues 0 -
      (V.toEuclideanLin.singularValues (n - 1))⁻¹)]
  have hle_V : (V.toEuclideanLin.singularValues 0) ^ 2 ≤ realFrobeniusNormSq V := by
    rw [realFrobeniusNormSq_eq_sum_singularValue_sq V]
    exact Finset.single_le_sum (f := fun k : Fin n ↦ (V.toEuclideanLin.singularValues k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0)
  have hle_W : (V.toEuclideanLin.singularValues (n - 1))⁻¹ ^ 2 ≤ realFrobeniusNormSq W := by
    rw [hW, hinv.2]
    exact Finset.single_le_sum (f := fun k : Fin n ↦ (V.toEuclideanLin.singularValues k)⁻¹ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ilast)
  exact ⟨hV, hW, hpos_last, hamgm, add_le_add hle_V hle_W⟩

end SingularValueConditioning

/-! ### Section 2: Bilinear constraints, dimension count, feasibility, and augmented Lagrangian -/

section ConstraintsAndLagrangian

variable {Q : Type*} {n : ℕ} {r : Q → ℕ}

/-- Second bilinear equality constraint `c₂(V, W) = V W - I` (`eq:optd`). -/
def nlpConstraint₂ (V W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := V * W - 1

/-- Definitional unfolding of `nlpConstraint₂`. -/
theorem nlpConstraint₂_def (V W : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint₂ V W = V * W - 1 := by rw [nlpConstraint₂]

/-- Entrywise evaluation of `nlpConstraint₂`. -/
@[simp]
lemma nlpConstraint₂_apply (V W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nlpConstraint₂ V W i j = (V * W - 1) i j := by rw [nlpConstraint₂_def]

/-- Vanishing of `nlpConstraint₂` is equivalent to `V * W = 1`. -/
theorem nlpConstraint₂_eq_zero_iff (V W : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint₂ V W = 0 ↔ V * W = 1 := by rw [nlpConstraint₂_def, sub_eq_zero]

/-- Vanishing of `nlpConstraint₂` is equivalent to `IsUnit V ∧ W = V⁻¹`. -/
theorem nlpConstraint₂_eq_zero_iff_isUnit_inv (V W : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint₂ V W = 0 ↔ IsUnit V ∧ W = V⁻¹ := by
  rw [nlpConstraint₂_eq_zero_iff]
  exact ⟨isUnit_and_inv_of_mul_eq_one,
    fun ⟨hV, hW⟩ ↦ by
      rw [hW]; exact Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV)⟩

section PencilConstraints

variable (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ)

/-- First bilinear equality constraint `c₁({λ_i}, V)` (`eq:optc`), evaluating `Φ(λ_i) v_i` on each
column of `V`. -/
def nlpConstraint₁ (lam : Fin n → Q → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → (Σ q : Q, Fin (r q)) → ℝ :=
  fun i ↦ reducedDataPencilReal L₀ L₁ (lam i) *ᵥ V.col i

/-- Definitional unfolding of `nlpConstraint₁`. -/
theorem nlpConstraint₁_def (lam : Fin n → Q → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint₁ L₀ L₁ lam V = fun i ↦ reducedDataPencilReal L₀ L₁ (lam i) *ᵥ V.col i := by
  funext i; rw [nlpConstraint₁]

/-- Entrywise evaluation of `nlpConstraint₁`. -/
@[simp]
lemma nlpConstraint₁_apply (lam : Fin n → Q → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (row : Σ q : Q, Fin (r q)) :
    nlpConstraint₁ L₀ L₁ lam V i row = (reducedDataPencilReal L₀ L₁ (lam i) *ᵥ V.col i) row := by
  rw [nlpConstraint₁_def]

/-- Vanishing of `nlpConstraint₁` is equivalent to `Φ(λ_i) v_i = 0` for every column `i`. -/
theorem nlpConstraint₁_eq_zero_iff (lam : Fin n → Q → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint₁ L₀ L₁ lam V = 0 ↔
      ∀ i : Fin n, reducedDataPencilReal L₀ L₁ (lam i) *ᵥ V.col i = 0 :=
  ⟨fun h i ↦ by rw [nlpConstraint₁_def] at h; exact congr_fun h i,
    fun h ↦ by rw [nlpConstraint₁_def]; exact funext h⟩

/-- Modewise characterization of `nlpConstraint₁ = 0`: `(L_{q,0} + λ_{q,i} L_{q,1}) v_i = 0`. -/
theorem nlpConstraint₁_eq_zero_iff_forall_mode (lam : Fin n → Q → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint₁ L₀ L₁ lam V = 0 ↔
      ∀ (i : Fin n) (q : Q), (L₀ q + lam i q • L₁ q) *ᵥ V.col i = 0 := by
  rw [nlpConstraint₁_eq_zero_iff]
  refine forall_congr' fun i ↦ ⟨fun h q ↦ ?_, fun h ↦ ?_⟩
  · ext k
    simpa [Matrix.mulVec, dotProduct, reducedDataPencilReal_apply] using congr_fun h ⟨q, k⟩
  · ext ⟨q, k⟩
    simpa [Matrix.mulVec, dotProduct, reducedDataPencilReal_apply] using congr_fun (h q) k

/-- Stacked equality constraint `c({λ_i}, V, W) = [c₁({λ_i}, V); vec(c₂(V, W))]` (`eq:opt`). -/
def nlpConstraint (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n × (Σ q : Q, Fin (r q))) ⊕ (Fin n × Fin n) → ℝ :=
  Sum.elim (fun p ↦ nlpConstraint₁ L₀ L₁ lam V p.1 p.2) (fun p ↦ nlpConstraint₂ V W p.1 p.2)

/-- Definitional unfolding of `nlpConstraint`. -/
theorem nlpConstraint_def (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint L₀ L₁ lam V W =
      Sum.elim (fun p ↦ nlpConstraint₁ L₀ L₁ lam V p.1 p.2)
        (fun p ↦ nlpConstraint₂ V W p.1 p.2) := by rw [nlpConstraint]

/-- Evaluation of `nlpConstraint` on the reduced-pencil block `c₁`. -/
@[simp]
lemma nlpConstraint_apply_inl (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × (Σ q : Q, Fin (r q))) :
    nlpConstraint L₀ L₁ lam V W (Sum.inl p) = nlpConstraint₁ L₀ L₁ lam V p.1 p.2 := by
  rw [nlpConstraint_def, Sum.elim_inl]

/-- Evaluation of `nlpConstraint` on the matrix-inverse block `c₂`. -/
@[simp]
lemma nlpConstraint_apply_inr (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin n) :
    nlpConstraint L₀ L₁ lam V W (Sum.inr p) = nlpConstraint₂ V W p.1 p.2 := by
  rw [nlpConstraint_def, Sum.elim_inr]

/-- Vanishing of the stacked constraint `c` is equivalent to vanishing of both `c₁` and `c₂`. -/
theorem nlpConstraint_eq_zero_iff (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) :
    nlpConstraint L₀ L₁ lam V W = 0 ↔
      nlpConstraint₁ L₀ L₁ lam V = 0 ∧ nlpConstraint₂ V W = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ funext fun row ↦ ?_, ?_⟩
    · have h' := congr_fun h (Sum.inl (i, row)); rw [nlpConstraint_apply_inl] at h'; exact h'
    · ext i j; have h' := congr_fun h (Sum.inr (i, j)); rw [nlpConstraint_apply_inr] at h'; exact h'
  · rintro ⟨h1, h2⟩
    funext k
    rcases k with ⟨i, row⟩ | ⟨i, j⟩
    · rw [nlpConstraint_apply_inl, h1]; rfl
    · rw [nlpConstraint_apply_inr, h2]; rfl

/-- Feasibility of `({λ_i}, V, W)` for the nonlinear program (`eq:optb`–`eq:optd`). -/
def IsNLPFeasible (α : ℝ) (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i q, lam i q ∈ Set.Icc (-α) α) ∧
    nlpConstraint₁ L₀ L₁ lam V = 0 ∧ nlpConstraint₂ V W = 0

/-- Definitional unfolding of `IsNLPFeasible`. -/
theorem isNLPFeasible_def (α : ℝ) (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) :
    IsNLPFeasible L₀ L₁ α lam V W =
      ((∀ i q, lam i q ∈ Set.Icc (-α) α) ∧
        nlpConstraint₁ L₀ L₁ lam V = 0 ∧ nlpConstraint₂ V W = 0) := by rw [IsNLPFeasible]

/-- Equivalence unfolding of `IsNLPFeasible`. -/
@[simp]
lemma isNLPFeasible_iff (α : ℝ) (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) :
    IsNLPFeasible L₀ L₁ α lam V W ↔
      (∀ i q, lam i q ∈ Set.Icc (-α) α) ∧
        nlpConstraint₁ L₀ L₁ lam V = 0 ∧ nlpConstraint₂ V W = 0 := Iff.rfl

/-- Characterization of `IsNLPFeasible` via box bounds and stacked constraint `c = 0`. -/
theorem isNLPFeasible_iff_constraint_eq_zero (α : ℝ) (lam : Fin n → Q → ℝ)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    IsNLPFeasible L₀ L₁ α lam V W ↔
      (∀ i q, lam i q ∈ Set.Icc (-α) α) ∧ nlpConstraint L₀ L₁ lam V W = 0 := by
  rw [isNLPFeasible_iff, nlpConstraint_eq_zero_iff]

/-- Augmented Lagrangian `L({λ_i}, V, W, μ; β) = (1/2)(‖V‖_F² + ‖W‖_F²) + μᵀ c + (β/2) ‖c‖₂²`
(`eq:aug_lagr`). -/
noncomputable def augLagrangian [Fintype Q] (lam : Fin n → Q → ℝ)
    (V W : Matrix (Fin n) (Fin n) ℝ)
    (μ : (Fin n × (Σ q : Q, Fin (r q))) ⊕ (Fin n × Fin n) → ℝ) (β : ℝ) : ℝ :=
  nlpObjective V W + dotProduct μ (nlpConstraint L₀ L₁ lam V W) +
    (β / 2 : ℝ) * ∑ k, (nlpConstraint L₀ L₁ lam V W k) ^ 2

/-- Definitional unfolding of `augLagrangian`. -/
theorem augLagrangian_def [Fintype Q] (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ)
    (μ : (Fin n × (Σ q : Q, Fin (r q))) ⊕ (Fin n × Fin n) → ℝ) (β : ℝ) :
    augLagrangian L₀ L₁ lam V W μ β =
      nlpObjective V W + dotProduct μ (nlpConstraint L₀ L₁ lam V W) +
        (β / 2 : ℝ) * ∑ k, (nlpConstraint L₀ L₁ lam V W k) ^ 2 := by rw [augLagrangian]

end PencilConstraints

/-- Total number of scalar equality constraints `η = n² + n ∑_{q ∈ Q} r_q`. -/
theorem card_nlpConstraint_domain [Fintype Q] (n : ℕ) (r : Q → ℕ) :
    Fintype.card ((Fin n × (Σ q : Q, Fin (r q))) ⊕ (Fin n × Fin n)) =
      n ^ 2 + n * ∑ q : Q, r q := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, sq, add_comm]

/-- Left-annihilator dimension formula `η = n² + n ∑_{q ∈ Q} (2 n - rank [X_q; X_+^q])`. -/
theorem card_nlpConstraint_domain_of_isLeftAnnihilator [Fintype Q] {T : Q → ℕ}
    {X XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q)) :
    Fintype.card ((Fin n × (Σ q : Q, Fin (r q))) ⊕ (Fin n × Fin n)) =
      n ^ 2 + n * ∑ q : Q, (2 * n - (Matrix.fromRows (X q) (XPlus q)).rank) := by
  rw [card_nlpConstraint_domain]
  congr 2
  exact Finset.sum_congr rfl fun q _ ↦ isLeftAnnihilator_rank_eq (hL q)

/-- At any feasible point, the augmented Lagrangian equals the NLP objective for all `μ`, `β`. -/
theorem augLagrangian_eq_objective_of_feasible [Fintype Q]
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ} {α : ℝ}
    {lam : Fin n → Q → ℝ} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hFeas : IsNLPFeasible L₀ L₁ α lam V W)
    (μ : (Fin n × (Σ q : Q, Fin (r q))) ⊕ (Fin n × Fin n) → ℝ) (β : ℝ) :
    augLagrangian L₀ L₁ lam V W μ β = nlpObjective V W := by
  have hc := ((isNLPFeasible_iff_constraint_eq_zero L₀ L₁ α lam V W).mp hFeas).2
  rw [augLagrangian_def, hc]; simp

/-- For `μ = 0` and `β > 0`, the augmented Lagrangian dominates `nlpObjective V W`, with equality
iff `nlpConstraint L₀ L₁ lam V W = 0`. -/
theorem objective_le_augLagrangian_zero_mult [Fintype Q]
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ)
    (lam : Fin n → Q → ℝ) (V W : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) :
    nlpObjective V W ≤ augLagrangian L₀ L₁ lam V W 0 β ∧
      (augLagrangian L₀ L₁ lam V W 0 β = nlpObjective V W ↔
        nlpConstraint L₀ L₁ lam V W = 0) := by
  have hpen_nn : 0 ≤ ∑ k, (nlpConstraint L₀ L₁ lam V W k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hval : augLagrangian L₀ L₁ lam V W 0 β =
      nlpObjective V W + (β / 2 : ℝ) * ∑ k, (nlpConstraint L₀ L₁ lam V W k) ^ 2 := by
    rw [augLagrangian_def]; simp
  refine ⟨by rw [hval]; linarith [mul_nonneg (show 0 ≤ β / 2 by linarith) hpen_nn], ?_⟩
  rw [hval, add_eq_left, mul_eq_zero]
  have hβ2 : (β / 2 : ℝ) ≠ 0 := by linarith
  simp only [hβ2, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun k ↦ sq_eq_zero_iff.mp (h k (Finset.mem_univ k)),
    fun h k _ ↦ by simp [h]⟩

end ConstraintsAndLagrangian

/-! ### Section 3: Algorithm `alg:2` synthesis and complex-conjugate slack-variable remark -/

section AlgorithmSynthesisAndComplexRemark

private lemma map_ofReal_mul_mat {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext r k; simp [Matrix.mul_apply]

private lemma map_ofReal_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma map_re_conjTranspose_mul_ofReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (((M.map Complex.ofReal)ᴴ * M.map Complex.ofReal).map Complex.re) = Mᵀ * M := by
  have hH : (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hH, ← map_ofReal_mul_mat]; ext i j; simp

private lemma fromCols_mulVec_sumElim_smul {r n : ℕ} (L₀ L₁ : Matrix (Fin r) (Fin n) ℝ)
    (lam : ℝ) (v : Fin n → ℝ) :
    Matrix.fromCols L₀ L₁ *ᵥ Sum.elim v (lam • v) = (L₀ + lam • L₁) *ᵥ v := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply, add_mul]
  rw [Finset.sum_add_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Any feasible point `({λ_i}, V, W)` of the nonlinear program certifies that the trajectory data
are informative for feedback rectification with the real eigenvalues `{λ_i}`. -/
theorem nlp_feasible_implies_informative {Q : Type*} {n m : ℕ} {T r : Q → ℕ}
    {X : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {U : (q : Q) → Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ} {α : ℝ}
    {lam : Fin n → Q → ℝ} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hFeas : IsNLPFeasible L₀ L₁ α lam V W) :
    IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) := by
  rcases (isNLPFeasible_iff L₀ L₁ α lam V W).mp hFeas with ⟨_, hc1, hc2⟩
  have hV : IsUnit V := ((nlpConstraint₂_eq_zero_iff_isUnit_inv V W).mp hc2).1
  let v : Fin n → Fin n → ℂ := fun i j ↦ (V j i : ℂ)
  have hv_cols : vecCols v = V.map Complex.ofReal := by ext j i; simp [vecCols_apply, v]
  have hv_lin : LinearIndependent ℂ v := by
    rw [← isUnit_vecCols_iff_linearIndependent, hv_cols]; exact isUnit_map_ofReal_iff.mpr hV
  have hinv : IsTupleConjugateInvolution id (fun i q ↦ (lam i q : ℂ)) v := by
    rw [isTupleConjugateInvolution_iff]
    exact ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun i ↦ by ext j; simp [v]⟩
  have hker : ∀ i, reducedDataPencil L₀ L₁ (fun q ↦ (lam i q : ℂ)) *ᵥ v i = 0 := fun i ↦ by
    have hi := (nlpConstraint₁_eq_zero_iff L₀ L₁ lam V).mp hc1 i
    rw [← reducedDataPencilReal_map_ofReal]
    ext row
    simpa [Matrix.mulVec, dotProduct, v, Matrix.col_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] using congr_arg Complex.ofReal (congr_fun hi row)
  exact (fixed_poles_informativity_iff_reducedDataPencil hCons hL).mpr ⟨id, v, hv_lin, hinv, hker⟩

/-- **Algorithm `alg:2` synthesis guarantee**: any feasible point `({λ_i}, V, W)` of (`eq:opt`)
with `α < 1` gives `IsUnit V`, `W = V⁻¹`, data informativity, real recovery matrices `G_q`
(`eq:G_recovery`), and for any such `G`, gains `F_q = U_q G_q V⁻¹` and `P = (V⁻¹)ᵀ V⁻¹`
simultaneously diagonalizing every consistent `(A, B)` to `diag(λ_q)` with spectral radius `< 1`,
feedback rectifiability, CQLF, and uniform exponential/asymptotic stability. -/
theorem nlp_feasible_yields_stabilizing_cqlf {Q : Type*} [Finite Q] {n m : ℕ} {T r : Q → ℕ}
    {X : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {U : (q : Q) → Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ} {α : ℝ} (hα1 : α < 1)
    {lam : Fin n → Q → ℝ} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hFeas : IsNLPFeasible L₀ L₁ α lam V W) :
    IsUnit V ∧ W = V⁻¹ ∧
      IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) ∧
      (∀ q, ∃ Gq : Matrix (Fin (T q)) (Fin n) ℝ,
        X q * Gq = V ∧ XPlus q * Gq = V * Matrix.diagonal (fun i ↦ lam i q)) ∧
      ∀ (G : (q : Q) → Matrix (Fin (T q)) (Fin n) ℝ),
        (∀ q, X q * G q = V) →
        (∀ q, XPlus q * G q = V * Matrix.diagonal (fun i ↦ lam i q)) →
        let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ U q * G q * V⁻¹
        let P : Matrix (Fin n) (Fin n) ℝ := (V⁻¹)ᵀ * V⁻¹
        ∀ (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ),
          (∀ q, (A q, B q) ∈ consistentSet (X q) (U q) (XPlus q)) →
            (∀ q, V⁻¹ * (A q + B q * F q) * V = Matrix.diagonal (fun i ↦ lam i q)) ∧
            (∀ q, spectralRadius ℂ ((A q + B q * F q).map Complex.ofReal) < 1) ∧
            IsFeedbackRectifiable A B (fun i q ↦ (lam i q : ℂ)) ∧
            IsFeedbackRectifiableOver A B {μ : Q → ℂ | ∀ q, ‖μ q‖ ≤ α} ∧
            IsCQLF (fun q ↦ A q + B q * F q) P ∧
            IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
            IsAsymptoticallyStable (fun q ↦ A q + B q * F q) := by
  rcases (isNLPFeasible_iff L₀ L₁ α lam V W).mp hFeas with ⟨hlam_Icc, hc1, hc2⟩
  rcases (nlpConstraint₂_eq_zero_iff_isUnit_inv V W).mp hc2 with ⟨hV, hW⟩
  have hInf := nlp_feasible_implies_informative hCons hL hFeas
  have hG_ex : ∀ q, ∃ Gq : Matrix (Fin (T q)) (Fin n) ℝ,
      X q * Gq = V ∧ XPlus q * Gq = V * Matrix.diagonal (fun i ↦ lam i q) := by
    intro q
    have hcol : ∀ i : Fin n, ∃ g : Fin (T q) → ℝ,
        X q *ᵥ g = V.col i ∧ XPlus q *ᵥ g = lam i q • V.col i := fun i ↦ by
      have hmem : Sum.elim (V.col i) (lam i q • V.col i) ∈
          LinearMap.ker (Matrix.fromCols (L₀ q) (L₁ q)).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, fromCols_mulVec_sumElim_smul]
        exact (nlpConstraint₁_eq_zero_iff_forall_mode L₀ L₁ lam V).mp hc1 i q
      rw [((isLeftAnnihilator_def (X q) (XPlus q) (L₀ q) (L₁ q)).mp (hL q)).2.2] at hmem
      rcases LinearMap.mem_range.mp hmem with ⟨g, hg⟩
      refine ⟨g, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inl j)
      · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inr j)
    choose g hgX hgXP using hcol
    refine ⟨Matrix.of fun t i ↦ g i t, ?_, ?_⟩
    · ext j i
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply] using congr_fun (hgX i) j
    · ext j i
      rw [Matrix.mul_diagonal]
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun (hgXP i) j
  refine ⟨hV, hW, hInf, hG_ex, fun G hXG hXPlusG ↦ ?_⟩
  intro F P A B hAB
  have hVinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  have hcl_mul : ∀ q, (A q + B q * F q) * V = V * Matrix.diagonal (fun i ↦ lam i q) := fun q ↦ by
    have hDyn : XPlus q = A q * X q + B q * U q := (mem_consistentSet_iff ..).mp (hAB q)
    calc
      (A q + B q * F q) * V = A q * (X q * G q) + B q * U q * G q * (V⁻¹ * V) := by
        rw [Matrix.add_mul, hXG q]; simp only [F, Matrix.mul_assoc]
      _ = (A q * X q + B q * U q) * G q := by
        rw [hVinvV, Matrix.mul_one, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ lam i q) := by rw [← hDyn, hXPlusG q]
  have hdiag : ∀ q, V⁻¹ * (A q + B q * F q) * V = Matrix.diagonal (fun i ↦ lam i q) := fun q ↦ by
    rw [Matrix.mul_assoc, hcl_mul q, ← Matrix.mul_assoc, hVinvV, Matrix.one_mul]
  let V_ℂ : Matrix (Fin n) (Fin n) ℂ := V.map Complex.ofReal
  have hV_ℂ : IsUnit V_ℂ := isUnit_map_ofReal_iff.mpr hV
  have hV_ℂ_inv : V_ℂ⁻¹ = V⁻¹.map Complex.ofReal := inv_map_ofReal hV
  have hdiag_ℂ : ∀ q,
      V_ℂ⁻¹ * (A q + B q * F q).map Complex.ofReal * V_ℂ =
        Matrix.diagonal (fun i ↦ (lam i q : ℂ)) := fun q ↦ by
    rw [hV_ℂ_inv, ← map_ofReal_mul_mat, ← map_ofReal_mul_mat, hdiag q, map_ofReal_diagonal]
  have hlam_norm : ∀ i q, ‖(lam i q : ℂ)‖ ≤ α := fun i q ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hlam_Icc i q
  have hρ : ∀ q, spectralRadius ℂ ((A q + B q * F q).map Complex.ofReal) < 1 := fun q ↦ by
    rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
    intro μ w hw hmw
    let z : Fin n → ℂ := V_ℂ⁻¹ *ᵥ w
    have hdetC : IsUnit V_ℂ.det := (Matrix.isUnit_iff_isUnit_det V_ℂ).mp hV_ℂ
    have hz_ne : z ≠ 0 := fun hz0 ↦ hw <| by
      calc w = (V_ℂ * V_ℂ⁻¹) *ᵥ w := by rw [Matrix.mul_nonsing_inv V_ℂ hdetC, Matrix.one_mulVec]
        _ = V_ℂ *ᵥ z := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hz0, Matrix.mulVec_zero]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    have hdz : Matrix.diagonal (fun j ↦ (lam j q : ℂ)) *ᵥ z = μ • z := by
      calc Matrix.diagonal (fun j ↦ (lam j q : ℂ)) *ᵥ z
          = (V_ℂ⁻¹ * (A q + B q * F q).map Complex.ofReal) *ᵥ ((V_ℂ * V_ℂ⁻¹) *ᵥ w) := by
            rw [← hdiag_ℂ q]; simp only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V_ℂ⁻¹ *ᵥ ((A q + B q * F q).map Complex.ofReal *ᵥ w) := by
            rw [Matrix.mul_nonsing_inv V_ℂ hdetC, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
        _ = μ • z := by rw [hmw, Matrix.mulVec_smul]
    have hcoord := congr_fun hdz i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [(mul_right_cancel₀ hi hcoord).symm]
    exact lt_of_le_of_lt (hlam_norm i q) hα1
  have hRect : IsFeedbackRectifiable A B (fun i q ↦ (lam i q : ℂ)) := by
    rw [isFeedbackRectifiable_def]
    let v : Fin n → Fin n → ℂ := fun i j ↦ (V j i : ℂ)
    have hv_cols : vecCols v = V.map Complex.ofReal := by ext j i; simp [vecCols_apply, v]
    have hv_lin : LinearIndependent ℂ v := by
      rw [← isUnit_vecCols_iff_linearIndependent, hv_cols]; exact hV_ℂ
    refine ⟨F, v, hv_lin, fun i q ↦ ?_⟩
    have hcol := congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.col i) <| by
      simpa only [map_ofReal_mul_mat, map_ofReal_diagonal] using
        congr_arg (Matrix.map · Complex.ofReal) (hcl_mul q)
    simpa only [← hv_cols, mul_vecCols_col, vecCols_mul_diagonal_col] using hcol
  have hRectOver : IsFeedbackRectifiableOver A B {μ : Q → ℂ | ∀ q, ‖μ q‖ ≤ α} := by
    rw [isFeedbackRectifiableOver_def]
    exact ⟨fun i q ↦ (lam i q : ℂ), fun i q ↦ hlam_norm i q, hRect⟩
  have hCQLF : IsCQLF (fun q ↦ A q + B q * F q) P := by
    have hP_eq : ((V_ℂ⁻¹ᴴ * V_ℂ⁻¹).map Complex.re) = P := by
      rw [hV_ℂ_inv, map_re_conjTranspose_mul_ofReal V⁻¹]
    rw [← hP_eq]
    exact (isCQLF_of_simultaneous_diagonal_eq hV_ℂ hdiag_ℂ
      (fun q i ↦ lt_of_le_of_lt (hlam_norm i q) hα1)).1
  exact ⟨hdiag, hρ, hRect, hRectOver, hCQLF, hCQLF.isExponentiallyStable,
    hCQLF.isExponentiallyStable.isAsymptoticallyStable⟩

/-- Slack-variable formulation of the disk constraint `a² + b² ≤ α²`:
`a² + b² = s²` with `s ∈ [0, α]`. -/
def complexBlockDiskFeasible (a b s α : ℝ) : Prop :=
  a ^ 2 + b ^ 2 = s ^ 2 ∧ s ∈ Set.Icc 0 α

/-- Definitional unfolding of `complexBlockDiskFeasible`. -/
theorem complexBlockDiskFeasible_def (a b s α : ℝ) :
    complexBlockDiskFeasible a b s α = (a ^ 2 + b ^ 2 = s ^ 2 ∧ s ∈ Set.Icc 0 α) := by
  rw [complexBlockDiskFeasible]

/-- Equivalence unfolding of `complexBlockDiskFeasible`. -/
@[simp]
lemma complexBlockDiskFeasible_iff (a b s α : ℝ) :
    complexBlockDiskFeasible a b s α ↔ a ^ 2 + b ^ 2 = s ^ 2 ∧ s ∈ Set.Icc 0 α := Iff.rfl

/-- Equivalence between slack-variable disk feasibility and `0 ≤ α ∧ ‖a + b i‖ ≤ α`. -/
theorem exists_complexBlockDiskFeasible_iff_norm_le (a b α : ℝ) :
    (∃ s : ℝ, complexBlockDiskFeasible a b s α) ↔
      0 ≤ α ∧ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ α := by
  have hnsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  constructor
  · rintro ⟨s, hsq, hs0, hsα⟩
    have hnorm_eq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = s := by
      have heq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = s ^ 2 := hnsq.trans hsq
      nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I), hs0]
    exact ⟨hs0.trans hsα, hnorm_eq.le.trans hsα⟩
  · rintro ⟨_, hle⟩
    exact ⟨‖(a : ℂ) + (b : ℂ) * Complex.I‖, hnsq.symm, norm_nonneg _, hle⟩

/-- Real–imaginary block decoupling of `(L₀ + (a + b i) L₁)(v_R + i v_I) = 0`. -/
theorem reducedDataPencil_complex_pair_iff_realBlock {r n : ℕ}
    (L₀ L₁ : Matrix (Fin r) (Fin n) ℝ) (a b : ℝ) (vR vI : Fin n → ℝ) :
    (L₀.map Complex.ofReal + ((a : ℂ) + (b : ℂ) * Complex.I) • L₁.map Complex.ofReal) *ᵥ
        (fun j ↦ (vR j : ℂ) + (vI j : ℂ) * Complex.I) = 0 ↔
      (L₀ + a • L₁) *ᵥ vR - (b • L₁) *ᵥ vI = 0 ∧
        (b • L₁) *ᵥ vR + (L₀ + a • L₁) *ᵥ vI = 0 := by
  have hre : ∀ k : Fin r,
      (((L₀.map Complex.ofReal + ((a : ℂ) + (b : ℂ) * Complex.I) • L₁.map Complex.ofReal) *ᵥ
          (fun j ↦ (vR j : ℂ) + (vI j : ℂ) * Complex.I)) k).re =
        ((L₀ + a • L₁) *ᵥ vR - (b • L₁) *ᵥ vI) k := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Pi.sub_apply, smul_eq_mul, Complex.re_sum, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have him : ∀ k : Fin r,
      (((L₀.map Complex.ofReal + ((a : ℂ) + (b : ℂ) * Complex.I) • L₁.map Complex.ofReal) *ᵥ
          (fun j ↦ (vR j : ℂ) + (vI j : ℂ) * Complex.I)) k).im =
        ((b • L₁) *ᵥ vR + (L₀ + a • L₁) *ᵥ vI) k := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Pi.add_apply, smul_eq_mul, Complex.im_sum, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro h
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · simpa [hre k] using congr_arg Complex.re (congr_fun h k)
    · simpa [him k] using congr_arg Complex.im (congr_fun h k)
  · rintro ⟨h1, h2⟩
    ext k
    apply Complex.ext
    · rw [hre k]; simpa using congr_fun h1 k
    · rw [him k]; simpa using congr_fun h2 k

end AlgorithmSynthesisAndComplexRemark

/-! ### Section 4: Concrete non-degenerate end-to-end non-vacuity witness -/

section NonVacuityWitness

private def witnessA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![2, 1; 0, 2]
  | 1 => !![2, 0; 1, 2]

private def witnessB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 1 => !![1, 1; 0, 1]

private def witnessU : Fin 2 → ℕ → Fin 2 → ℝ
  | 0, 0 => ![1, 0]
  | 0, 1 => ![-2, 1]
  | 0, 2 => ![-1, -2]
  | 0, 3 => ![0, 1]
  | 0, _ => ![0, 0]
  | 1, 0 => ![1, 0]
  | 1, 1 => ![-2, 0]
  | 1, 2 => ![2, -2]
  | 1, 3 => ![0, 1]
  | 1, _ => ![0, 0]

private def witnessX (q : Fin 2) : ℕ → Fin 2 → ℝ :=
  Matrix.controlTrajectory (witnessA q) (witnessB q) 0 (witnessU q)

private noncomputable def witnessLam : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1 / 4
  | 1, 0 => -1 / 4
  | 0, 1 => -1 / 4
  | 1, 1 => 1 / 2

private noncomputable def witnessV : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 4; 0, 1]

private noncomputable def witnessW : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1 / 4; 0, 1]

private noncomputable def witnessG : Fin 2 → Fin 2 → Fin 4 → ℝ
  | 0, 0 => ![1 / 4, 1, 0, -1]
  | 1, 0 => ![-1 / 16, 1 / 4, 1, -1 / 2]
  | 0, 1 => ![3 / 4, 1, 0, -1]
  | 1, 1 => ![-1 / 8, 1 / 4, 1, 1 / 4]

private lemma witnessX_step (q : Fin 2) (k : ℕ) :
    witnessX q (k + 1) = witnessA q *ᵥ witnessX q k + witnessB q *ᵥ witnessU q k :=
  Matrix.controlTrajectory_succ (witnessA q) (witnessB q) 0 (witnessU q) k

private lemma witnessX_zero (q : Fin 2) : witnessX q 0 = ![0, 0] := by
  ext i; fin_cases i <;> simp [witnessX, Matrix.controlTrajectory_zero]
private lemma witnessX_one (q : Fin 2) : witnessX q 1 = ![1, 0] := by
  rw [witnessX_step q 0, witnessX_zero]
  fin_cases q <;> ext i <;> fin_cases i <;> simp [witnessA, witnessB, witnessU]
private lemma witnessX_two (q : Fin 2) : witnessX q 2 = ![0, 1] := by
  rw [witnessX_step q 1, witnessX_one]
  fin_cases q <;> ext i <;> fin_cases i <;> simp [witnessA, witnessB, witnessU]
private lemma witnessX_three (q : Fin 2) : witnessX q 3 = ![0, 0] := by
  rw [witnessX_step q 2, witnessX_two]
  fin_cases q <;> ext i <;> fin_cases i <;> simp [witnessA, witnessB, witnessU]
private lemma witnessX_four_zero : witnessX 0 4 = ![0, 1] := by
  rw [witnessX_step 0 3, witnessX_three]; ext i; fin_cases i <;> simp [witnessA, witnessB, witnessU]
private lemma witnessX_four_one : witnessX 1 4 = ![1, 1] := by
  rw [witnessX_step 1 3, witnessX_three]; ext i; fin_cases i <;> simp [witnessA, witnessB, witnessU]

private lemma witness_controllable (q : Fin 2) :
    Matrix.IsControllable (witnessA q) (witnessB q) := by
  rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
  fin_cases q
  · simpa [witnessB] using Matrix.mulVec_mem_reachableSubmodule (witnessA 0) (witnessB 0) v
  · have hv : witnessB 1 *ᵥ (!![(1 : ℝ), -1; 0, 1] *ᵥ v) = v := by
      ext i; fin_cases i <;> simp [witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hv]; exact Matrix.mulVec_mem_reachableSubmodule (witnessA 1) (witnessB 1) _

private lemma witness_fullRowRankData (q : Fin 2) :
    IsFullRowRankData (dataX (witnessX q) 4) (dataU (witnessU q) 4) := by
  rw [isFullRowRankData_iff]
  have hinj : Function.Injective
      (Matrix.fromRows (dataX (witnessX q) 4) (dataU (witnessU q) 4)).vecMul := by
    intro w₁ w₂ hw
    have h0 := congr_fun hw ⟨0, by omega⟩; have h1 := congr_fun hw ⟨1, by omega⟩
    have h2 := congr_fun hw ⟨2, by omega⟩; have h3 := congr_fun hw ⟨3, by omega⟩
    fin_cases q <;> (
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, dataX_apply, dataU_apply,
        witnessX_zero, witnessX_one, witnessX_two, witnessX_three, witnessU] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      ext (i | j)
      · fin_cases i <;> dsimp <;> linarith
      · fin_cases j <;> dsimp <;> linarith)
  simpa only [Fintype.card_sum, Fintype.card_fin] using
    (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj

private lemma witness_data_matching (i q : Fin 2) :
    dataX (witnessX q) 4 *ᵥ witnessG i q = witnessV.col i ∧
      dataXPlus (witnessX q) 4 *ᵥ witnessG i q = witnessLam i q • witnessV.col i := by
  constructor
  · ext r
    fin_cases i <;> fin_cases q <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dataX_apply, witnessX_zero,
        witnessX_one, witnessX_two, witnessX_three, witnessV, witnessG, Matrix.col_apply]
  · ext r
    fin_cases i <;> fin_cases q <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dataXPlus_apply, witnessX_one,
        witnessX_two, witnessX_three, witnessX_four_zero, witnessX_four_one, witnessLam,
        witnessV, witnessG] <;>
      norm_num

private lemma witness_VW_mul : witnessV * witnessW = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessV, witnessW, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- Concrete non-degenerate end-to-end non-vacuity witness for data-driven feedback rectification:
exhibits a two-mode, two-state, two-input switched linear system with distinct non-diagonal
unstable open-loop modes, controllable pairs, full-row-rank trajectory data, left annihilators,
distinct closed-loop mode eigenvalues, and a non-diagonal feasible point `(λ, V, W)` of (`eq:opt`),
certifying the augmented Lagrangian identity, conditioning bound, data informativity, feedback
rectifiability, CQLF, uniform exponential stability, and asymptotic stability. -/
theorem switched_data_rectification_witness :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (u : Fin 2 → ℕ → Fin 2 → ℝ)
      (x : Fin 2 → ℕ → Fin 2 → ℝ)
      (r : Fin 2 → ℕ)
      (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin 2) ℝ)
      (lam : Fin 2 → Fin 2 → ℝ)
      (V W : Matrix (Fin 2) (Fin 2) ℝ)
      (G : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ),
      A 0 ≠ A 1 ∧
      (∀ q, ¬ ((A q).map Complex.ofReal).IsDiag) ∧
      (∀ q, ¬ spectralRadius ℂ ((A q).map Complex.ofReal) < 1) ∧
      (∀ q, Matrix.IsControllable (A q) (B q)) ∧
      (∀ q k, x q (k + 1) = A q *ᵥ x q k + B q *ᵥ u q k) ∧
      (∀ q, IsFullRowRankData (dataX (x q) 4) (dataU (u q) 4)) ∧
      (∀ q, IsLeftAnnihilator (dataX (x q) 4) (dataXPlus (x q) 4) (L₀ q) (L₁ q)) ∧
      lam 0 0 ≠ lam 0 1 ∧
      ¬ (V.map Complex.ofReal).IsDiag ∧
      IsNLPFeasible L₀ L₁ (1 / 2 : ℝ) lam V W ∧
      (∀ μ β, augLagrangian L₀ L₁ lam V W μ β = nlpObjective V W) ∧
      (2 * (V.toEuclideanLin.singularValues 0 * (V.toEuclideanLin.singularValues 1)⁻¹) ≤
        (V.toEuclideanLin.singularValues 0) ^ 2 + (V.toEuclideanLin.singularValues 1)⁻¹ ^ 2 ∧
        (V.toEuclideanLin.singularValues 0) ^ 2 + (V.toEuclideanLin.singularValues 1)⁻¹ ^ 2 ≤
          realFrobeniusNormSq V + realFrobeniusNormSq W) ∧
      (∀ q, dataX (x q) 4 * G q = V ∧
        dataXPlus (x q) 4 * G q = V * Matrix.diagonal (fun i ↦ lam i q)) ∧
      let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ dataU (u q) 4 * G q * V⁻¹
      let P : Matrix (Fin 2) (Fin 2) ℝ := (V⁻¹)ᵀ * V⁻¹
      IsUnit V ∧ W = V⁻¹ ∧
      IsInformativeForRectification (fun q ↦ dataX (x q) 4) (fun q ↦ dataU (u q) 4)
        (fun q ↦ dataXPlus (x q) 4) (fun i q ↦ (lam i q : ℂ)) ∧
      IsFeedbackRectifiable A B (fun i q ↦ (lam i q : ℂ)) ∧
      IsFeedbackRectifiableOver A B {μ : Fin 2 → ℂ | ∀ q, ‖μ q‖ ≤ (1 / 2 : ℝ)} ∧
      IsCQLF (fun q ↦ A q + B q * F q) P ∧
      IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
      IsAsymptoticallyStable (fun q ↦ A q + B q * F q) := by
  have hDyn : ∀ q : Fin 2,
      dataXPlus (witnessX q) 4 =
        witnessA q * dataX (witnessX q) 4 + witnessB q * dataU (witnessU q) 4 := fun q ↦
    dataXPlus_eq_mul_add_mul (witnessA q) (witnessB q) (witnessU q) (witnessX q) 4
      (fun k _ ↦ witnessX_step q k)
  have hCons : ∀ q : Fin 2,
      (consistentSet (dataX (witnessX q) 4) (dataU (witnessU q) 4)
        (dataXPlus (witnessX q) 4)).Nonempty := fun q ↦
    ⟨(witnessA q, witnessB q), (mem_consistentSet_iff ..).mpr (hDyn q)⟩
  have hAnn_ex : ∀ q : Fin 2,
      ∃ (rq : ℕ) (L₀q L₁q : Matrix (Fin rq) (Fin 2) ℝ),
        IsLeftAnnihilator (dataX (witnessX q) 4) (dataXPlus (witnessX q) 4) L₀q L₁q := fun q ↦ by
    obtain ⟨rq, L₀q, L₁q, _, hL⟩ :=
      exists_isLeftAnnihilator (dataX (witnessX q) 4) (dataXPlus (witnessX q) 4)
    exact ⟨rq, L₀q, L₁q, hL⟩
  choose r L₀ L₁ hL using hAnn_ex
  have hFeas : IsNLPFeasible L₀ L₁ (1 / 2 : ℝ) witnessLam witnessV witnessW := by
    rw [isNLPFeasible_iff, nlpConstraint₁_eq_zero_iff_forall_mode, nlpConstraint₂_eq_zero_iff]
    refine ⟨fun i q ↦ ?_, fun i q ↦ ?_, witness_VW_mul⟩
    · fin_cases i <;> fin_cases q <;> simp [witnessLam] <;> norm_num
    · have hker_eq :=
        ((isLeftAnnihilator_def (dataX (witnessX q) 4) (dataXPlus (witnessX q) 4)
          (L₀ q) (L₁ q)).mp (hL q)).2.2
      have hmem : Sum.elim (witnessV.col i) (witnessLam i q • witnessV.col i) ∈
          LinearMap.range
            (Matrix.fromRows (dataX (witnessX q) 4) (dataXPlus (witnessX q) 4)).mulVecLin := by
        refine LinearMap.mem_range.mpr ⟨witnessG i q, ?_⟩
        ext (j | j)
        · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
            congr_fun (witness_data_matching i q).1 j
        · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
            congr_fun (witness_data_matching i q).2 j
      rw [← hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        fromCols_mulVec_sumElim_smul] at hmem
      exact hmem
  let G : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ := fun q ↦ Matrix.of fun t i ↦ witnessG i q t
  have hXG : ∀ q, dataX (witnessX q) 4 * G q = witnessV := fun q ↦ by
    ext j i
    simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply] using congr_fun (witness_data_matching i q).1 j
  have hXPlusG : ∀ q, dataXPlus (witnessX q) 4 * G q =
      witnessV * Matrix.diagonal (fun i ↦ witnessLam i q) := fun q ↦ by
    ext j i
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congr_fun (witness_data_matching i q).2 j
  have hCond := nlpObjective_ge_cond_bound (n := 2) (by decide) witness_VW_mul
  have hSynth := nlp_feasible_yields_stabilizing_cqlf (α := (1 / 2 : ℝ))
    (by norm_num) hCons hL hFeas
  have hAB : ∀ q : Fin 2,
      (witnessA q, witnessB q) ∈
        consistentSet (dataX (witnessX q) 4) (dataU (witnessU q) 4)
          (dataXPlus (witnessX q) 4) := fun q ↦ (mem_consistentSet_iff ..).mpr (hDyn q)
  have hMode := hSynth.2.2.2.2 G hXG hXPlusG witnessA witnessB hAB
  refine ⟨witnessA, witnessB, witnessU, witnessX, r, L₀, L₁, witnessLam, witnessV, witnessW, G,
    ?_, ?_, ?_, witness_controllable, witnessX_step, witness_fullRowRankData, hL, ?_, ?_, hFeas,
    fun μ β ↦ augLagrangian_eq_objective_of_feasible hFeas μ β,
    ⟨hCond.2.2.2.1, hCond.2.2.2.2⟩, fun q ↦ ⟨hXG q, hXPlusG q⟩,
    hSynth.1, hSynth.2.1, hSynth.2.2.1,
    hMode.2.2.1, hMode.2.2.2.1, hMode.2.2.2.2.1, hMode.2.2.2.2.2.1, hMode.2.2.2.2.2.2⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [witnessA] at h01
  · intro q hdiag
    fin_cases q
    · have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide); simp [witnessA] at h01
    · have h10 := hdiag (show (1 : Fin 2) ≠ 0 by decide); simp [witnessA] at h10
  · intro q hρ
    rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one] at hρ
    fin_cases q
    · have hlt := hρ (2 : ℂ) ![1, 0] (fun h ↦ by have := congr_fun h 0; simp at this)
        (by ext i; fin_cases i <;> simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      norm_num at hlt
    · have hlt := hρ (2 : ℂ) ![0, 1] (fun h ↦ by have := congr_fun h 1; simp at this)
        (by ext i; fin_cases i <;> simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      norm_num at hlt
  · simp [witnessLam]; norm_num
  · intro hdiag; have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide); simp [witnessV] at h01

/-- Concrete non-degenerate non-vacuity witness with strictly positive left-annihilator row count
`0 < r q` (`n = 2`, `m = 2`, `T = 2`, `r = 2`), ensuring non-trivial `c₁` constraints alongside
open-loop instability, non-diagonal `A q` and `V`, NLP feasibility, augmented Lagrangian equality,
and CQLF-certified exponential and asymptotic stability. -/
theorem nlp_nontrivial_annihilator_witness :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (X U XPlus : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (r : Fin 2 → ℕ)
      (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin 2) ℝ)
      (lam : Fin 2 → Fin 2 → ℝ)
      (V W : Matrix (Fin 2) (Fin 2) ℝ)
      (G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ q, 0 < r q) ∧
      A 0 ≠ A 1 ∧
      (∀ q, ¬ ((A q).map Complex.ofReal).IsDiag) ∧
      (∀ q, ¬ spectralRadius ℂ ((A q).map Complex.ofReal) < 1) ∧
      ¬ (V.map Complex.ofReal).IsDiag ∧
      (∀ q, (A q, B q) ∈ consistentSet (X q) (U q) (XPlus q)) ∧
      (∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q)) ∧
      IsNLPFeasible L₀ L₁ (1 / 2 : ℝ) lam V W ∧
      (∀ μ β, augLagrangian L₀ L₁ lam V W μ β = nlpObjective V W) ∧
      (∀ q, X q * G q = V ∧ XPlus q * G q = V * Matrix.diagonal (fun i ↦ lam i q)) ∧
      let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ U q * G q * V⁻¹
      let P : Matrix (Fin 2) (Fin 2) ℝ := (V⁻¹)ᵀ * V⁻¹
      IsCQLF (fun q ↦ A q + B q * F q) P ∧
      IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
      IsAsymptoticallyStable (fun q ↦ A q + B q * F q) := by
  let Binv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    if q = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else !![1, -1; 0, 1]
  have hBBinv : ∀ q : Fin 2, witnessB q * Binv q = 1 := fun q ↦ by
    fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [witnessB, Binv, Matrix.mul_apply, Fin.sum_univ_two]
  have hWV : witnessW * witnessV = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessV, witnessW, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessV
  let XPlus : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun q ↦ witnessV * Matrix.diagonal (fun i ↦ witnessLam i q)
  let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun q ↦ Binv q * (XPlus q - witnessA q * X q)
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ XPlus q * witnessW
  let L₀ : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ -K q
  let L₁ : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hAB : ∀ q : Fin 2, (witnessA q, witnessB q) ∈ consistentSet (X q) (U q) (XPlus q) := by
    intro q
    rw [mem_consistentSet_iff]
    simp only [U, ← Matrix.mul_assoc, hBBinv q, Matrix.one_mul, add_sub_cancel]
  have hCons : ∀ q : Fin 2, (consistentSet (X q) (U q) (XPlus q)).Nonempty :=
    fun q ↦ ⟨(witnessA q, witnessB q), hAB q⟩
  have hKV : ∀ q : Fin 2, K q * witnessV = XPlus q := fun q ↦ by
    simp only [K, Matrix.mul_assoc, hWV, Matrix.mul_one]
  have hL : ∀ q : Fin 2, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q) := by
    intro q
    have hLM : Matrix.fromCols (L₀ q) (L₁ q) * Matrix.fromRows (X q) (XPlus q) = 0 := by
      ext i j
      have h0 : L₀ q * X q + L₁ q * XPlus q = 0 := by
        simp only [L₀, L₁, X, Matrix.neg_mul, hKV q, Matrix.one_mul, neg_add_cancel]
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using congr_fun (congr_fun h0 i) j
    rw [isLeftAnnihilator_def]
    refine ⟨?_, hLM, ?_⟩
    · have hinj : Function.Injective (Matrix.fromCols (L₀ q) (L₁ q)).vecMul := by
        intro w₁ w₂ hw
        ext j
        simpa [Matrix.vecMul, dotProduct, L₁, Matrix.one_apply] using congr_fun hw (Sum.inr j)
      simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj
    · ext z
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hz
        refine ⟨witnessW *ᵥ (z ∘ Sum.inl), ?_⟩
        ext (j | j)
        · have h1 : (witnessV * witnessW) *ᵥ (z ∘ Sum.inl) = z ∘ Sum.inl := by
            rw [witness_VW_mul, Matrix.one_mulVec]
          simpa [Matrix.mulVecLin_apply, X, Matrix.mulVec_mulVec] using congr_fun h1 j
        · have hz' := congr_fun hz j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, L₀, L₁, Matrix.neg_apply,
            neg_mul, Finset.sum_neg_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hz'
          have h2 : (Matrix.fromRows (X q) (XPlus q) *ᵥ (witnessW *ᵥ (z ∘ Sum.inl))) (Sum.inr j) =
              (K q *ᵥ (z ∘ Sum.inl)) j := by
            change (XPlus q *ᵥ (witnessW *ᵥ (z ∘ Sum.inl))) j = _
            rw [Matrix.mulVec_mulVec]
          rw [Matrix.mulVecLin_apply, h2]
          simpa only [Matrix.mulVec, dotProduct, Function.comp_apply] using neg_add_eq_zero.mp hz'
      · rintro ⟨g, rfl⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hLM, Matrix.zero_mulVec]
  have hFeas : IsNLPFeasible L₀ L₁ (1 / 2 : ℝ) witnessLam witnessV witnessW := by
    rw [isNLPFeasible_iff, nlpConstraint₁_eq_zero_iff_forall_mode, nlpConstraint₂_eq_zero_iff]
    refine ⟨fun i q ↦ ?_, fun i q ↦ ?_, witness_VW_mul⟩
    · fin_cases i <;> fin_cases q <;> simp [witnessLam] <;> norm_num
    · have hKv : K q *ᵥ witnessV.col i = witnessLam i q • witnessV.col i := by
        ext j
        have hj := congr_fun (congr_fun (hKV q) j) i
        simp only [XPlus, Matrix.mul_diagonal] at hj
        simpa [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
      rw [Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [L₀, L₁, Matrix.neg_mulVec, Matrix.one_mulVec, hKv, neg_add_cancel]
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hXG : ∀ q, X q * G q = witnessV := fun _ ↦ Matrix.mul_one witnessV
  have hXPlusG : ∀ q, XPlus q * G q = witnessV * Matrix.diagonal (fun i ↦ witnessLam i q) :=
    fun q ↦ Matrix.mul_one (XPlus q)
  have hSynth := nlp_feasible_yields_stabilizing_cqlf (α := (1 / 2 : ℝ))
    (by norm_num) hCons hL hFeas
  have hMode := hSynth.2.2.2.2 G hXG hXPlusG witnessA witnessB hAB
  refine ⟨witnessA, witnessB, X, U, XPlus, fun _ ↦ 2, L₀, L₁, witnessLam, witnessV, witnessW, G,
    fun _ ↦ Nat.zero_lt_two, ?_, ?_, ?_, ?_, hAB, hL, hFeas,
    fun μ β ↦ augLagrangian_eq_objective_of_feasible hFeas μ β,
    fun q ↦ ⟨hXG q, hXPlusG q⟩, hMode.2.2.2.2.1, hMode.2.2.2.2.2.1, hMode.2.2.2.2.2.2⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [witnessA] at h01
  · intro q hdiag
    fin_cases q
    · have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide); simp [witnessA] at h01
    · have h10 := hdiag (show (1 : Fin 2) ≠ 0 by decide); simp [witnessA] at h10
  · intro q hρ
    rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one] at hρ
    fin_cases q
    · have hlt := hρ (2 : ℂ) ![1, 0] (fun h ↦ by have := congr_fun h 0; simp at this)
        (by ext i; fin_cases i <;> simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      norm_num at hlt
    · have hlt := hρ (2 : ℂ) ![0, 1] (fun h ↦ by have := congr_fun h 1; simp at this)
        (by ext i; fin_cases i <;> simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      norm_num at hlt
  · intro hdiag; have h01 := hdiag (show (0 : Fin 2) ≠ 1 by decide); simp [witnessV] at h01

end NonVacuityWitness

end Papers.arxiv_2607_19578
