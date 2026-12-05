module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.Defs

import PaperLib.Analysis.Matrix.GrassmannMultiplier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Grassmannian Geodesic Triangle Inequality and Cosine-Law Inequality

Formalization of the triangle inequality for Grassmannian geodesic distance and the three-point
cosine-law inequality on `Gr(d, k)` from
`grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `grassmannGeodesicDist_triangle`: triangle inequality
  `dist_Gr(X, Z) ≤ dist_Gr(X, Y) + dist_Gr(Y, Z)` on `St(d, k)`.
* `grassmannGeodesicDist_le_norm_grassmannLog_sub`: non-expansiveness of the Grassmannian
  exponential map within the injectivity domain (`dist_Gr(Z, Y) ≤ ‖Log_X(Y) - Log_X(Z)‖_F`).
* `grassmann_cosine_law`: three-point cosine-law inequality
  `dist_Gr^2(Z, Y) ≤ ‖Log_X(Y)‖_F^2 + ‖Log_X(Z)‖_F^2 - 2 ⟪Log_X(Z), Log_X(Y)⟫_F`.

## Source correspondence

Corresponds to `grassia-arxiv.tex` (`\label{lem:3-point}`,
Appendix C).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

/-! ### Private Matrix, Frobenius, and Derivative Helpers -/

section PrivateHelpers

private lemma frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_transpose_mul]

private lemma frobenius_norm_sq_eq_sum_entries {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_sq_mul_orthogonal_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQQt : Q * Qᵀ = 1) :
    ‖A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul]
  calc
    (Qᵀ * Aᵀ * (A * Q)).trace = (Qᵀ * ((Aᵀ * A) * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * A) * Q * Qᵀ).trace := Matrix.trace_mul_comm Qᵀ _
    _ = (Aᵀ * A).trace := by rw [Matrix.mul_assoc (Aᵀ * A) Q Qᵀ, hQQt, Matrix.mul_one]

private lemma frobenius_norm_sq_mul_orthogonal_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) {Q : Matrix m m ℝ} (hQtQ : Qᵀ * Q = 1) :
    ‖Q * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul]

private lemma frobenius_norm_mul_orthogonal_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℝ) {Q : Matrix m m ℝ} (hQtQ : Qᵀ * Q = 1) :
    ‖Q * A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (frobenius_norm_sq_mul_orthogonal_left A hQtQ)

private lemma frobenius_norm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_transpose,
    Matrix.trace_mul_comm]

private lemma norm_complProj_mul_sq_add_stiefel_eq {d k m : ℕ}
    {X : Matrix (Fin d) (Fin k) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (M : Matrix (Fin d) (Fin m) ℝ) :
    ‖(1 - X * Xᵀ) * M‖ ^ 2 + ‖Xᵀ * M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
  have hsym : (1 - X * Xᵀ)ᵀ = 1 - X * Xᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hidem : (1 - X * Xᵀ) * (1 - X * Xᵀ) = 1 - X * Xᵀ := by
    calc
      (1 - X * Xᵀ) * (1 - X * Xᵀ)
          = 1 - X * Xᵀ + X * (Xᵀ * X) * Xᵀ - X * Xᵀ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel_nf
      _ = 1 - X * Xᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hX, Matrix.mul_one]
            abel
  rw [Matrix.transpose_mul, hsym, Matrix.mul_assoc _ (1 - X * Xᵀ),
    ← Matrix.mul_assoc (1 - X * Xᵀ) (1 - X * Xᵀ), hidem,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.trace_sub]
  simp only [Matrix.mul_assoc, sub_add_cancel]

private lemma norm_complProj_mul_le {d k m : ℕ}
    {X : Matrix (Fin d) (Fin k) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (M : Matrix (Fin d) (Fin m) ℝ) : ‖(1 - X * Xᵀ) * M‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_complProj_mul_sq_add_stiefel_eq hX M, sq_nonneg ‖Xᵀ * M‖]

private lemma norm_mul_stiefel_le {d k m : ℕ}
    {X : Matrix (Fin d) (Fin k) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (M : Matrix (Fin m) (Fin d) ℝ) : ‖M * X‖ ≤ ‖M‖ := by
  have h1 := norm_complProj_mul_le hX Mᵀ
  rw [frobenius_norm_transpose_eq] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hid := norm_complProj_mul_sq_add_stiefel_eq hX Mᵀ
  rw [frobenius_norm_transpose_eq, ← Matrix.transpose_mul, frobenius_norm_transpose_eq] at hid
  linarith [sq_nonneg ‖(1 - X * Xᵀ) * Mᵀ‖]

private lemma hasDerivAt_matrix_mul {l m n : ℕ}
    {f : ℝ → Matrix (Fin l) (Fin m) ℝ} {g : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f' : Matrix (Fin l) (Fin m) ℝ} {g' : Matrix (Fin m) (Fin n) ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  let B₀ : Matrix (Fin l) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      Matrix (Fin l) (Fin n) ℝ :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ X * Y
          map_add' := fun Y₁ Y₂ ↦ Matrix.mul_add X Y₁ Y₂
          map_smul' := fun c Y ↦ Matrix.mul_smul X c Y }
      map_add' := fun X₁ X₂ ↦ by ext i j; simp [Matrix.add_mul]
      map_smul' := fun c X ↦ by ext i j; simp [Matrix.smul_mul] }
  let B : Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ]
      Matrix (Fin l) (Fin n) ℝ :=
    B₀.mkContinuous₂ 1 fun X Y ↦ by
      rw [one_mul]; exact Matrix.frobenius_norm_mul X Y
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_matrix_diagonal {n : Type*} [Finite n] [DecidableEq n]
    {f : n → ℝ → ℝ} {f' : n → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ Matrix.diagonal fun i ↦ f i s) (Matrix.diagonal f') t := by
  cases nonempty_fintype n
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hf i).smul_const (Matrix.single i i (1 : ℝ))
  have hdiag (g : n → ℝ) : ∑ i : n, g i • Matrix.single i i (1 : ℝ) = Matrix.diagonal g := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_boole, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hdiag _).symm)
    |>.congr_deriv (hdiag _)

private lemma transpose_exp_smul_mul_exp_smul_of_skew {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : Bᵀ = -B) (t : ℝ) :
    (NormedSpace.exp (t • B))ᵀ * NormedSpace.exp (t • B) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hB, smul_neg,
    ← Matrix.exp_add_of_commute (-(t • B)) (t • B) (Commute.refl (t • B)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

private lemma exp_smul_mul_transpose_exp_smul_of_skew {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : Bᵀ = -B) (t : ℝ) :
    NormedSpace.exp (t • B) * (NormedSpace.exp (t • B))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hB, smul_neg,
    ← Matrix.exp_add_of_commute (t • B) (-(t • B)) (Commute.refl (t • B)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

private lemma norm_exp_smul_sub_exp_smul_le {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (u : ℝ) :
    ‖NormedSpace.exp (u • A) - NormedSpace.exp (u • B)‖ ≤ |u| * ‖A - B‖ := by
  let E₁ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ NormedSpace.exp (r • (-(u • A)))
  let E₂ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ NormedSpace.exp (r • (u • B))
  let φ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ E₁ r * E₂ r
  have huA_skew : (-(u • A))ᵀ = -(-(u • A)) := by
    simp only [Matrix.transpose_neg, Matrix.transpose_smul, hA, smul_neg, neg_neg]
  have huB_skew : (u • B)ᵀ = -(u • B) := by
    simp only [Matrix.transpose_smul, hB, smul_neg]
  have hφ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (E₁ r * (u • (B - A)) * E₂ r) (Set.Icc 0 1) r := by
    intro r _
    have hd1 : HasDerivAt E₁ (E₁ r * (-(u • A))) r := hasDerivAt_exp_smul_const (-(u • A)) r
    have hd2 : HasDerivAt E₂ (E₂ r * (u • B)) r := hasDerivAt_exp_smul_const (u • B) r
    have hcomm2 : E₂ r * (u • B) = (u • B) * E₂ r :=
      ((Commute.refl (u • B)).smul_left r).exp_left.eq
    refine ((hasDerivAt_matrix_mul hd1 hd2).congr_deriv ?_).hasDerivWithinAt
    rw [hcomm2, ← Matrix.mul_assoc (E₁ r) (u • B) (E₂ r), ← Matrix.add_mul, ← Matrix.mul_add]
    congr 1
    rw [smul_sub, sub_eq_neg_add]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ‖E₁ r * (u • (B - A)) * E₂ r‖ ≤ |u| * ‖A - B‖ := by
    intro r _
    have horth1 : (E₁ r)ᵀ * E₁ r = 1 := transpose_exp_smul_mul_exp_smul_of_skew huA_skew r
    have horth2 : E₂ r * (E₂ r)ᵀ = 1 := exp_smul_mul_transpose_exp_smul_of_skew huB_skew r
    have hsq : ‖(E₁ r * (u • (B - A))) * E₂ r‖ ^ 2 = ‖E₁ r * (u • (B - A))‖ ^ 2 :=
      frobenius_norm_sq_mul_orthogonal_right _ horth2
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq,
      frobenius_norm_mul_orthogonal_left _ horth1, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ hbound
  have hφ0 : φ 0 = 1 := by simp [φ, E₁, E₂]
  have hφ1 : φ 1 = NormedSpace.exp (-(u • A)) * NormedSpace.exp (u • B) := by simp [φ, E₁, E₂]
  have hmul : NormedSpace.exp (u • A) * (φ 1 - φ 0) =
      NormedSpace.exp (u • B) - NormedSpace.exp (u • A) := by
    rw [hφ1, hφ0, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.exp_add_of_commute (u • A) (-(u • A)) (Commute.refl (u • A)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]
  have horthA : (NormedSpace.exp (u • A))ᵀ * NormedSpace.exp (u • A) = 1 :=
    transpose_exp_smul_mul_exp_smul_of_skew hA u
  rw [norm_sub_rev, ← hmul, frobenius_norm_mul_orthogonal_left _ horthA]
  exact hmv

end PrivateHelpers


/-! ### 3. Grassmannian Triangle Inequality and Cosine-Law Inequality (`lem:3-point`) -/

section GrassmannCosineLaw

private lemma norm_le_add_cube_of_sin_sq_sum_le {k : ℕ} {α : Fin k → ℝ} {δ : ℝ}
    (hα0 : ∀ i : Fin k, 0 ≤ α i) (hαpi : ∀ i : Fin k, α i ≤ Real.pi / 2)
    (hδ : 0 ≤ δ) (hsin_sum : ∑ i : Fin k, Real.sin (α i) ^ 2 ≤ δ ^ 2) :
    ‖(WithLp.toLp 2 α : EuclideanSpace ℝ (Fin k))‖ ≤ δ + (Real.pi ^ 3 / 48) * δ ^ 3 := by
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 α
  let vs : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ Real.sin (α i)
  let vr : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦
    (Real.pi ^ 3 / 48) * δ * Real.sin (α i) ^ 2
  have hvs_norm : ‖vs‖ ≤ δ := by
    refine (sq_le_sq₀ (norm_nonneg _) hδ).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]; exact hsin_sum
  have hvs_entry : ∀ i : Fin k, Real.sin (α i) ≤ δ := fun i ↦ by
    have hle : (vs.ofLp i) ^ 2 ≤ ‖vs‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hnn : 0 ≤ vs.ofLp i :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hα0 i) ((hαpi i).trans (by linarith [Real.pi_pos]))
    exact ((sq_le_sq₀ hnn (norm_nonneg _)).mp hle).trans hvs_norm
  have hvr_norm : ‖vr‖ ≤ (Real.pi ^ 3 / 48) * δ ^ 3 := by
    have hl1 : ∑ i : Fin k, |vr.ofLp i| ≤ (Real.pi ^ 3 / 48) * δ ^ 3 := by
      have h1 : ∑ i : Fin k, |vr.ofLp i| =
          (Real.pi ^ 3 / 48) * δ * ∑ i : Fin k, Real.sin (α i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [vr]; rw [abs_of_nonneg (by positivity)]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hsin_sum (by positivity)).trans_eq (by ring)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin k, (vr.ofLp i) ^ 2 = ∑ i : Fin k, |vr.ofLp i| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
      _ ≤ (∑ i : Fin k, |vr.ofLp i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      _ ≤ ((Real.pi ^ 3 / 48) * δ ^ 3) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hl1 2
  have hv_le : ‖v‖ ≤ ‖vs + vr‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcube : α i ≤ Real.sin (α i) + (α i) ^ 3 / 6 := by
      linarith [Real.sin_ge_sub_cube (hα0 i)]
    have hjordan : α i ≤ (Real.pi / 2) * Real.sin (α i) := by
      have h1 := Real.mul_le_sin (hα0 i) (hαpi i)
      have hpi := Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hpi.le two_pos.le)
      have hcancel : (Real.pi / 2) * (2 / Real.pi * α i) = α i := by field_simp [hpi.ne']
      linarith
    have hsin_nn : 0 ≤ Real.sin (α i) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hα0 i) ((hαpi i).trans (by linarith [Real.pi_pos]))
    have hα3 : (α i) ^ 3 ≤ (Real.pi ^ 3 / 8) * Real.sin (α i) ^ 3 :=
      (pow_le_pow_left₀ (hα0 i) hjordan 3).trans_eq (by ring)
    have hsin3 : Real.sin (α i) ^ 3 ≤ δ * Real.sin (α i) ^ 2 :=
      (show Real.sin (α i) ^ 3 = Real.sin (α i) * Real.sin (α i) ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_right (hvs_entry i) (sq_nonneg _))
    have hα3_bound : (α i) ^ 3 / 6 ≤ (Real.pi ^ 3 / 48) * δ * Real.sin (α i) ^ 2 := by
      calc
        (α i) ^ 3 / 6 ≤ ((Real.pi ^ 3 / 8) * Real.sin (α i) ^ 3) / 6 := by linarith
        _ = (Real.pi ^ 3 / 48) * Real.sin (α i) ^ 3 := by ring
        _ ≤ (Real.pi ^ 3 / 48) * (δ * Real.sin (α i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsin3 (by positivity)
        _ = (Real.pi ^ 3 / 48) * δ * Real.sin (α i) ^ 2 := by ring
    have hα_bound : v.ofLp i ≤ (vs + vr).ofLp i := by
      dsimp only [v, vs, vr, PiLp.add_apply]; linarith
    exact pow_le_pow_left₀ (hα0 i) hα_bound 2
  calc
    ‖v‖ ≤ ‖vs + vr‖ := hv_le
    _ ≤ ‖vs‖ + ‖vr‖ := norm_add_le vs vr
    _ ≤ δ + (Real.pi ^ 3 / 48) * δ ^ 3 := add_le_add hvs_norm hvr_norm

private lemma grassmannGeodesicDist_sub_le_of_norm_sub_le {d k : ℕ}
    {A B C : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hB : B ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hC : C ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {δ : ℝ} (hδ : 0 ≤ δ) (hBC : ‖B - C‖ ≤ δ) :
    Matrix.grassmannGeodesicDist A B - Matrix.grassmannGeodesicDist A C ≤
      δ + (Real.pi ^ 3 / 192) * δ ^ 3 := by
  have hmir := Matrix.sum_four_mul_sin_half_sub_principalAngle_sq_le hA hB hC
    (Q := 1) (by simp) (by simp)
  rw [Matrix.mul_one] at hmir
  let α : Fin k → ℝ := fun i ↦ |Matrix.principalAngle A B i - Matrix.principalAngle A C i| / 2
  have hsin_sum : ∑ i : Fin k, Real.sin (α i) ^ 2 ≤ (δ / 2) ^ 2 := by
    have heq : ∑ i : Fin k, 4 * Real.sin (α i) ^ 2 =
        ∑ i : Fin k, 4 * Real.sin ((Matrix.principalAngle A B i -
        Matrix.principalAngle A C i) / 2) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [α]
      rcases abs_cases (Matrix.principalAngle A B i - Matrix.principalAngle A C i) with
        ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, neg_div, Real.sin_neg, neg_sq]
    have h4 : 4 * ∑ i : Fin k, Real.sin (α i) ^ 2 ≤ δ ^ 2 := by
      rw [Finset.mul_sum, heq]
      exact hmir.trans (pow_le_pow_left₀ (norm_nonneg _) hBC 2)
    linarith
  have hα0 : ∀ i : Fin k, 0 ≤ α i := fun i ↦ by dsimp [α]; positivity
  have hαpi : ∀ i : Fin k, α i ≤ Real.pi / 2 := fun i ↦ by
    dsimp [α]
    have h1 := Matrix.principalAngle_nonneg A B i
    have h2 := Matrix.principalAngle_le_pi_div_two A B i
    have h3 := Matrix.principalAngle_nonneg A C i
    have h4 := Matrix.principalAngle_le_pi_div_two A C i
    rw [div_le_iff₀ two_pos, abs_le]; constructor <;> linarith
  let φ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦
    Matrix.principalAngle A B i - Matrix.principalAngle A C i
  let vα : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 α
  have hφ_norm : ‖φ‖ = 2 * ‖vα‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [φ, vα, α]
    rw [← sq_abs (Matrix.principalAngle A B i - Matrix.principalAngle A C i)]
    ring
  let vB : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ Matrix.principalAngle A B i
  let vC : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ Matrix.principalAngle A C i
  have hvB_norm : ‖vB‖ = Matrix.grassmannGeodesicDist A B := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.grassmannGeodesicDist_nonneg A B)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Matrix.sq_grassmannGeodesicDist,
      Matrix.grassmannGeodesicDistSq_fin]
  have hvC_norm : ‖vC‖ = Matrix.grassmannGeodesicDist A C := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.grassmannGeodesicDist_nonneg A C)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Matrix.sq_grassmannGeodesicDist,
      Matrix.grassmannGeodesicDistSq_fin]
  have hvBC : vB - vC = φ := rfl
  have hvα_le := norm_le_add_cube_of_sin_sq_sum_le hα0 hαpi (div_nonneg hδ zero_le_two) hsin_sum
  calc
    Matrix.grassmannGeodesicDist A B - Matrix.grassmannGeodesicDist A C
        = ‖vB‖ - ‖vC‖ := by rw [hvB_norm, hvC_norm]
    _ ≤ ‖vB - vC‖ := norm_sub_norm_le vB vC
    _ = 2 * ‖vα‖ := by rw [hvBC, hφ_norm]
    _ ≤ 2 * (δ / 2 + (Real.pi ^ 3 / 48) * (δ / 2) ^ 3) := by linarith
    _ = δ + (Real.pi ^ 3 / 192) * δ ^ 3 := by ring


/-- **Triangle inequality for Grassmannian geodesic distance**: for any `X, Y, Z ∈ St(d, k)`,
`dist_Gr(X, Z) ≤ dist_Gr(X, Y) + dist_Gr(Y, Z)`. -/
theorem grassmannGeodesicDist_triangle {d k : ℕ}
    {X Y Z : Matrix (Fin d) (Fin k) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hY : Y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Matrix.grassmannGeodesicDist X Z ≤
      Matrix.grassmannGeodesicDist X Y + Matrix.grassmannGeodesicDist Y Z := by
  obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hYU, hUtU, hframe⟩ :=
    Matrix.exists_grassmann_geodesic_frame hY hZ
  let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle Y Z i
  let γ : ℝ → Matrix (Fin d) (Fin k) ℝ := fun t ↦
    (Y * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (t * θ i)) +
      U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (t * θ i))) * Q₁ᵀ
  have hγ_mem : ∀ t : ℝ, γ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
    intro t
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    let Dc := Matrix.diagonal fun i : Fin k ↦ Real.cos (t * θ i)
    let Ds := Matrix.diagonal fun i : Fin k ↦ Real.sin (t * θ i)
    have hDct : Dcᵀ = Dc := Matrix.diagonal_transpose _
    have hDst : Dsᵀ = Ds := Matrix.diagonal_transpose _
    have hUtU_Ds : Ds * (Uᵀ * U) * Ds = Ds * Ds := by
      ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hUtU]
      by_cases hij : i = j
      · subst hij; simp only [true_and]
        by_cases hpos : 0 < θ i
        · have hpos' : 0 < Matrix.principalAngle Y Z i := hpos
          simp [Ds, hpos']
        · have hθ0 : θ i = 0 := le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg Y Z i)
          simp [Ds, hθ0]
      · simp [Ds, hij]
    have hpyth : Dc * Dc + Ds * Ds = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simpa [Dc, Ds, Matrix.mul_apply, sq] using Real.cos_sq_add_sin_sq (t * θ i)
      · simp [Dc, Ds, hij]
    calc
      (γ t)ᵀ * γ t
          = Q₁ * (Dc * (Q₁ᵀ * (Yᵀ * Y) * Q₁) * Dc + Dc * (Q₁ᵀ * (Yᵀ * U)) * Ds +
              Ds * ((Uᵀ * Y) * Q₁) * Dc + Ds * (Uᵀ * U) * Ds) * Q₁ᵀ := by
            simp only [γ, Dc, Ds, Matrix.transpose_mul, Matrix.transpose_add,
              Matrix.transpose_transpose, hDct, hDst, Matrix.add_mul, Matrix.mul_add,
              Matrix.mul_assoc]
            abel
      _ = 1 := by
            have hUY : Uᵀ * Y = 0 := by
              have h := congrArg Matrix.transpose hYU
              simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.transpose_zero] using h
            rw [Matrix.isOrthonormalCols_iff.mp hY, Matrix.mul_one, hQ₁t, hYU, hUY, hUtU_Ds]
            simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
            rw [hpyth, Matrix.mul_one, hQ₁]
  have hγ0 : γ 0 = Y := by
    simp [γ, Matrix.mul_assoc, hQ₁]
  have hγ1_dist : Matrix.grassmannGeodesicDist X (γ 1) = Matrix.grassmannGeodesicDist X Z := by
    have hγ1_eq : γ 1 = Z * (R * Q₁ᵀ) := by
      have h1 : γ 1 = (Y * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i)) +
          U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (θ i))) * Q₁ᵀ := by
        simp [γ]
      rw [h1, ← hframe, Matrix.mul_assoc]
    have hRQ_orth : (R * Q₁ᵀ) * (R * Q₁ᵀ)ᵀ = 1 := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul, hR]
    have hRQ_orth' : (R * Q₁ᵀ)ᵀ * (R * Q₁ᵀ) = 1 := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul, hQ₁]
    rw [hγ1_eq]
    exact Matrix.grassmannGeodesicDist_mul_orthogonal_right X Z hRQ_orth' hRQ_orth
  have hγ_lip : ∀ t s : ℝ, ‖γ t - γ s‖ ≤ |t - s| * Matrix.grassmannGeodesicDist Y Z := by
    intro t s
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (Matrix.grassmannGeodesicDist_nonneg Y Z))).mp ?_
    rw [mul_pow, sq_abs, Matrix.sq_grassmannGeodesicDist, Matrix.grassmannGeodesicDistSq_fin]
    let Dc := Matrix.diagonal fun i : Fin k ↦ Real.cos (t * θ i) - Real.cos (s * θ i)
    let Ds := Matrix.diagonal fun i : Fin k ↦ Real.sin (t * θ i) - Real.sin (s * θ i)
    have hdiff : γ t - γ s = (Y * Q₁ * Dc + U * Ds) * Q₁ᵀ := by
      dsimp only [γ, Dc, Ds]
      rw [← Matrix.diagonal_sub, ← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.mul_sub,
        ← Matrix.sub_mul]
      abel_nf
    rw [hdiff, frobenius_norm_sq_mul_orthogonal_right _ hQ₁t, frobenius_norm_sq_eq_trace]
    have hUY : Uᵀ * Y = 0 := by
      have h := congrArg Matrix.transpose hYU
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
    have hDct : Dcᵀ = Dc := Matrix.diagonal_transpose _
    have hDst : Dsᵀ = Ds := Matrix.diagonal_transpose _
    have hgram : (Y * Q₁ * Dc + U * Ds)ᵀ * (Y * Q₁ * Dc + U * Ds) =
        Dc * Dc + Ds * (Uᵀ * U) * Ds := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, hDct, hDst, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Yᵀ Y, Matrix.isOrthonormalCols_iff.mp hY, Matrix.one_mul,
        ← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul,
        ← Matrix.mul_assoc Yᵀ U, hYU, ← Matrix.mul_assoc Uᵀ Y, hUY]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hgram, Matrix.trace_add]
    have htr_c : (Dc * Dc).trace =
        ∑ i : Fin k, (Real.cos (t * θ i) - Real.cos (s * θ i)) ^ 2 := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Dc, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [ite_true]; ring
    have htr_s : (Ds * (Uᵀ * U) * Ds).trace ≤
        ∑ i : Fin k, (Real.sin (t * θ i) - Real.sin (s * θ i)) ^ 2 := by
      rw [Matrix.trace]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Ds, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [ite_true, ← Matrix.mul_apply]
      dsimp only [θ]
      rw [hUtU]
      by_cases hpos : 0 < Matrix.principalAngle Y Z i
      · simp only [hpos, and_self, ↓reduceIte]; exact le_of_eq (by ring)
      · simp only [hpos, and_false, ↓reduceIte, mul_zero, zero_mul]
        exact sq_nonneg _
    refine (add_le_add_right htr_s _).trans ?_
    rw [htr_c, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htrig : (Real.cos (t * θ i) - Real.cos (s * θ i)) ^ 2 +
        (Real.sin (t * θ i) - Real.sin (s * θ i)) ^ 2 =
        4 * Real.sin ((t * θ i - s * θ i) / 2) ^ 2 := by
      have h1 : (Real.cos (t * θ i) - Real.cos (s * θ i)) ^ 2 +
          (Real.sin (t * θ i) - Real.sin (s * θ i)) ^ 2 =
          2 - 2 * Real.cos (t * θ i - s * θ i) := by
        rw [Real.cos_sub]
        linear_combination Real.cos_sq_add_sin_sq (t * θ i) + Real.cos_sq_add_sin_sq (s * θ i)
      have h2 : Real.cos (t * θ i - s * θ i) =
          1 - 2 * Real.sin ((t * θ i - s * θ i) / 2) ^ 2 := by
        conv_lhs => rw [show t * θ i - s * θ i =
          (t * θ i - s * θ i) / 2 + (t * θ i - s * θ i) / 2 by ring, Real.cos_add]
        linear_combination Real.cos_sq_add_sin_sq ((t * θ i - s * θ i) / 2)
      rw [h1, h2]; ring
    rw [htrig]
    have hsin_sq := Real.sin_sq_le_sq (x := (t * θ i - s * θ i) / 2)
    calc
      4 * Real.sin ((t * θ i - s * θ i) / 2) ^ 2
          ≤ 4 * ((t * θ i - s * θ i) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_sq (by norm_num)
      _ = (t - s) ^ 2 * θ i ^ 2 := by ring
  let dYZ := Matrix.grassmannGeodesicDist Y Z
  have hdYZ_nn : 0 ≤ dYZ := Matrix.grassmannGeodesicDist_nonneg Y Z
  have hN_bound : ∀ N : ℕ,
      Matrix.grassmannGeodesicDist X Z - Matrix.grassmannGeodesicDist X Y ≤
        dYZ + ((Real.pi ^ 3 / 192) * dYZ ^ 3) / (N + 1 : ℝ) := by
    intro N
    have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    let h : ℝ := 1 / (N + 1 : ℝ)
    have hh_nn : 0 ≤ h := by positivity
    let δ : ℝ := h * dYZ
    have hδ_nn : 0 ≤ δ := mul_nonneg hh_nn hdYZ_nn
    have hstep : ∀ m : ℕ,
        Matrix.grassmannGeodesicDist X (γ (((m + 1 : ℕ) : ℝ) * h)) -
          Matrix.grassmannGeodesicDist X (γ ((m : ℝ) * h)) ≤
          δ + (Real.pi ^ 3 / 192) * δ ^ 3 := by
      intro m
      refine grassmannGeodesicDist_sub_le_of_norm_sub_le hX (hγ_mem _) (hγ_mem _) hδ_nn ?_
      have hsub : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
      exact (hγ_lip _ _).trans_eq (by rw [hsub, abs_of_nonneg hh_nn])
    have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range (N + 1)) ↦ hstep m
    rw [Finset.sum_range_sub (fun m ↦ Matrix.grassmannGeodesicDist X (γ ((m : ℝ) * h))),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h0 : ((0 : ℕ) : ℝ) * h = 0 := by simp
    have h1 : ((N + 1 : ℕ) : ℝ) * h = 1 := by
      dsimp only [h]; push_cast; field_simp [hN_pos.ne']
    rw [h0, h1, hγ0, hγ1_dist] at hsum
    have hrhs : ((N + 1 : ℕ) : ℝ) * (δ + (Real.pi ^ 3 / 192) * δ ^ 3) ≤
        dYZ + ((Real.pi ^ 3 / 192) * dYZ ^ 3) / (N + 1 : ℝ) := by
      dsimp only [δ, h]; push_cast
      have hne : (N : ℝ) + 1 ≠ 0 := hN_pos.ne'
      have hlin : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) * dYZ) = dYZ := by
        rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
      have hcub : ((N : ℝ) + 1) * (Real.pi ^ 3 / 192 * (1 / ((N : ℝ) + 1) * dYZ) ^ 3) ≤
          (Real.pi ^ 3 / 192 * dYZ ^ 3) / ((N : ℝ) + 1) := by
        have heq : ((N : ℝ) + 1) * (Real.pi ^ 3 / 192 * (1 / ((N : ℝ) + 1) * dYZ) ^ 3) =
            (Real.pi ^ 3 / 192 * dYZ ^ 3) / ((N : ℝ) + 1) ^ 2 := by
          field_simp [hne]
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) hN_pos (by nlinarith)
      linarith [show ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) * dYZ +
        Real.pi ^ 3 / 192 * (1 / ((N : ℝ) + 1) * dYZ) ^ 3) =
        ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) * dYZ) +
        ((N : ℝ) + 1) * (Real.pi ^ 3 / 192 * (1 / ((N : ℝ) + 1) * dYZ) ^ 3) by ring]
    exact hsum.trans hrhs
  by_contra hgt
  push Not at hgt
  let ε := (Matrix.grassmannGeodesicDist X Z -
    (Matrix.grassmannGeodesicDist X Y + dYZ)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((Real.pi ^ 3 / 192) * dYZ ^ 3) / ε)
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hdiv_lt : ((Real.pi ^ 3 / 192) * dYZ ^ 3) / (N + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (Real.pi ^ 3 / 192) * dYZ ^ 3 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith [hε]
  dsimp only [ε] at hdiv_lt
  linarith [hN_bound N]

private def skewGen {d k : ℕ} (X V : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  V * Xᵀ - X * Vᵀ

private lemma skewGen_transpose {d k : ℕ} (X V : Matrix (Fin d) (Fin k) ℝ) :
    (skewGen X V)ᵀ = -skewGen X V := by
  simp only [skewGen, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  abel

private lemma exp_skewGen_mul_eq_of_geodesic_frame {d k : ℕ}
    {X Y U : Matrix (Fin d) (Fin k) ℝ} {Q₁ R : Matrix (Fin k) (Fin k) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hQ₁t : Q₁ᵀ * Q₁ = 1) (hQ₁ : Q₁ * Q₁ᵀ = 1)
    (hRt : Rᵀ * R = 1) (hR : R * Rᵀ = 1)
    (hXU : Xᵀ * U = 0)
    (hUtU : ∀ i j : Fin k,
      (Uᵀ * U) i j = if i = j ∧ 0 < Matrix.principalAngle X Y i then 1 else 0)
    (hframe : Y * R =
      X * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (Matrix.principalAngle X Y i)) +
      U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (Matrix.principalAngle X Y i)))
    (hlt : ∀ i : Fin k, Matrix.principalAngle X Y i < Real.pi / 2) :
    NormedSpace.exp (skewGen X (grassmannLog X Y)) * X = Y * (R * Q₁ᵀ) := by
  let θ : Fin k → ℝ := fun i ↦ Matrix.principalAngle X Y i
  let B := skewGen X (grassmannLog X Y)
  have hlog : grassmannLog X Y = U * Matrix.diagonal θ * Q₁ᵀ :=
    grassmannLog_eq_of_geodesic_frame hX hQ₁t hQ₁ hRt hR hXU hUtU hframe hlt
  have hUX : Uᵀ * X = 0 := by
    have h := congrArg Matrix.transpose hXU
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
  let γ : ℝ → Matrix (Fin d) (Fin k) ℝ := fun t ↦
    (X * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (t * θ i)) +
      U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (t * θ i))) * Q₁ᵀ
  have hBγ : ∀ t : ℝ, B * γ t =
      (-X * Q₁ * Matrix.diagonal (fun i : Fin k ↦ θ i * Real.sin (t * θ i)) +
        U * Matrix.diagonal (fun i : Fin k ↦ θ i * Real.cos (t * θ i))) * Q₁ᵀ := by
    intro t
    let Dc := Matrix.diagonal fun i : Fin k ↦ Real.cos (t * θ i)
    let Ds := Matrix.diagonal fun i : Fin k ↦ Real.sin (t * θ i)
    let Dθ := Matrix.diagonal θ
    have hXγ : Xᵀ * γ t = Q₁ * Dc * Q₁ᵀ := by
      dsimp only [γ, Dc]
      rw [Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Xᵀ X, Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mul,
        ← Matrix.mul_assoc Xᵀ U, hXU, Matrix.zero_mul, add_zero]
    have hLγ : grassmannLog X Y * (Xᵀ * γ t) =
        U * Matrix.diagonal (fun i : Fin k ↦ θ i * Real.cos (t * θ i)) * Q₁ᵀ := by
      rw [hlog, hXγ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul,
        ← Matrix.mul_assoc Dθ Dc, Matrix.diagonal_mul_diagonal]
    have hUtU_Ds : Uᵀ * U * Ds = Ds := by
      ext i j; rw [Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [hUtU, true_and]
        by_cases hpos : 0 < θ i
        · have hpos' : 0 < Matrix.principalAngle X Y i := hpos
          simp [Ds, hpos']
        · have hθ0 : θ i = 0 := le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg X Y i)
          simp [Ds, hθ0]
      · simp [Ds, hUtU, hij]
    have hLtγ : (grassmannLog X Y)ᵀ * γ t =
        Q₁ * Matrix.diagonal (fun i : Fin k ↦ θ i * Real.sin (t * θ i)) * Q₁ᵀ := by
      rw [hlog]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        γ, Matrix.mul_assoc]
      rw [Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ X, hUX]
      simp only [Matrix.zero_mul, zero_add]
      change Q₁ * (Dθ * (Uᵀ * (U * (Ds * Q₁ᵀ)))) =
        Q₁ * ((Matrix.diagonal fun i ↦ θ i * Real.sin (t * θ i)) * Q₁ᵀ)
      rw [← Matrix.mul_assoc Uᵀ U (Ds * Q₁ᵀ), ← Matrix.mul_assoc (Uᵀ * U) Ds Q₁ᵀ, hUtU_Ds,
        ← Matrix.mul_assoc Dθ Ds Q₁ᵀ, Matrix.diagonal_mul_diagonal]
    dsimp only [B, skewGen]
    rw [Matrix.sub_mul, Matrix.mul_assoc _ Xᵀ, hLγ, Matrix.mul_assoc X, hLtγ, Matrix.add_mul,
      add_comm]
    simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (B * γ t) t := by
    intro t
    have hdc : HasDerivAt (fun s : ℝ ↦ Matrix.diagonal fun i : Fin k ↦ Real.cos (s * θ i))
        (Matrix.diagonal fun i : Fin k ↦ -(θ i * Real.sin (t * θ i))) t := by
      refine hasDerivAt_matrix_diagonal fun i ↦ ?_
      refine (((hasDerivAt_id t).mul_const (θ i)).cos).congr_deriv ?_
      simp [mul_comm]
    have hds : HasDerivAt (fun s : ℝ ↦ Matrix.diagonal fun i : Fin k ↦ Real.sin (s * θ i))
        (Matrix.diagonal fun i : Fin k ↦ θ i * Real.cos (t * θ i)) t := by
      refine hasDerivAt_matrix_diagonal fun i ↦ ?_
      refine (((hasDerivAt_id t).mul_const (θ i)).sin).congr_deriv ?_
      simp [mul_comm]
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_const t (X * Q₁)) hdc
    have h2 := hasDerivAt_matrix_mul (hasDerivAt_const t U) hds
    have h3 := hasDerivAt_matrix_mul (h1.add h2) (hasDerivAt_const t Q₁ᵀ)
    rw [hBγ t]
    refine h3.congr_deriv ?_
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
      Matrix.mul_assoc]
    ext r j; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  let ψ : ℝ → Matrix (Fin d) (Fin k) ℝ := fun t ↦ NormedSpace.exp (t • (-B)) * γ t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := by
    intro t
    refine (hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (-B) t) (hγ_deriv t)).congr_deriv ?_
    simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc]
    exact neg_add_cancel _
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hψ_deriv t).differentiableAt)
    (fun t ↦ (hψ_deriv t).deriv) 1 0
  have hψ1 : ψ 1 = NormedSpace.exp (-B) * γ 1 := by simp [ψ]
  have hψ0 : ψ 0 = X := by simp [ψ, γ, Matrix.mul_assoc, hQ₁]
  rw [hψ1, hψ0] at hconst
  have hγ1 : γ 1 = Y * (R * Q₁ᵀ) := by
    have h1 : γ 1 = (X * Q₁ * Matrix.diagonal (fun i : Fin k ↦ Real.cos (θ i)) +
        U * Matrix.diagonal (fun i : Fin k ↦ Real.sin (θ i))) * Q₁ᵀ := by simp [γ]
    rw [h1, ← hframe, Matrix.mul_assoc]
  calc
    NormedSpace.exp B * X = NormedSpace.exp B * (NormedSpace.exp (-B) * γ 1) := by rw [hconst]
    _ = (NormedSpace.exp B * NormedSpace.exp (-B)) * γ 1 := by simp only [Matrix.mul_assoc]
    _ = Y * (R * Q₁ᵀ) := by
          rw [← Matrix.exp_add_of_commute B (-B) (Commute.refl B).neg_right, add_neg_cancel,
            NormedSpace.exp_zero, Matrix.one_mul, hγ1]

private lemma norm_complProj_conj_skewGen_mul_le {d k : ℕ}
    {X V D : Matrix (Fin d) (Fin k) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hXV : Xᵀ * V = 0) (hXD : Xᵀ * D = 0) (u : ℝ) :
    ‖(1 - X * Xᵀ) *
        ((NormedSpace.exp (u • skewGen X V))ᵀ * skewGen X D * NormedSpace.exp (u • skewGen X V)) *
        X‖ ≤ ‖D‖ := by
  have hkd : k ≤ d := by simpa using hX.card_le
  let Svd := (Matrix.canonicalThinSVD V).castRank (Nat.min_eq_right hkd)
  have hSvd : Svd.IsCompactSVD V := (Matrix.isOrderedThinSVD_canonicalThinSVD V).1.castRank _
  have hSU : Svd.Uᵀ * Svd.U = 1 := Matrix.isOrthonormalCols_iff.mp hSvd.1
  have hSVt : Svd.Vᵀ * Svd.V = 1 := Matrix.isOrthonormalCols_iff.mp hSvd.2.1
  have hSV : Svd.V * Svd.Vᵀ = 1 := mul_eq_one_comm.mp hSVt
  have hSs : ∀ i : Fin k, 0 ≤ Svd.s i := hSvd.2.2.1
  have hV_svd : V = Svd.U * Matrix.diagonal Svd.s * Svd.Vᵀ := hSvd.2.2.2
  let Q : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun r i ↦ if 0 < Svd.s i then Svd.U r i else 0
  have hQ_diag_s : Q * Matrix.diagonal Svd.s = Svd.U * Matrix.diagonal Svd.s := by
    ext r i; rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    by_cases hpos : 0 < Svd.s i
    · simp [Q, hpos]
    · have hs0 : Svd.s i = 0 := le_antisymm (not_lt.mp hpos) (hSs i)
      simp [hs0]
  have hV_Q : V = Q * Matrix.diagonal Svd.s * Svd.Vᵀ := by rw [hQ_diag_s, ← hV_svd]
  have hXQ : Xᵀ * Q = 0 := by
    ext j i
    by_cases hpos : 0 < Svd.s i
    · have hprod : Xᵀ * (Svd.U * Matrix.diagonal Svd.s) = 0 := by
        calc
          Xᵀ * (Svd.U * Matrix.diagonal Svd.s)
              = (Xᵀ * V) * Svd.V := by
                rw [hV_svd]; simp only [Matrix.mul_assoc, hSVt, Matrix.mul_one]
          _ = 0 := by rw [hXV, Matrix.zero_mul]
      have he := congrFun (congrFun hprod j) i
      rw [← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.zero_apply] at he
      have hxu : (Xᵀ * Svd.U) j i = 0 := (mul_eq_zero.mp he).resolve_right hpos.ne'
      rw [Matrix.mul_apply] at hxu ⊢
      simpa [Q, hpos] using hxu
    · simp [Q, hpos, Matrix.mul_apply]
  have hQX : Qᵀ * X = 0 := by
    have h := congrArg Matrix.transpose hXQ
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
  have hQtQ : ∀ i j : Fin k, (Qᵀ * Q) i j = if i = j ∧ 0 < Svd.s i then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hpos : 0 < Svd.s i
      · have h := congrFun (congrFun hSU i) i
        simpa [Q, hpos, Matrix.mul_apply, Matrix.transpose_apply] using h
      · simp [Q, hpos, Matrix.mul_apply]
    · by_cases hpos : 0 < Svd.s i
      · by_cases hposj : 0 < Svd.s j
        · have h := congrFun (congrFun hSU i) j
          simpa [Q, hpos, hposj, hij, Matrix.mul_apply, Matrix.transpose_apply] using h
        · simp [Q, hposj, hij, Matrix.mul_apply]
      · simp [Q, hpos, hij, Matrix.mul_apply]
  have hQ_proj : Q * (Qᵀ * Q) = Q := by
    ext r i; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [hQtQ, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hpos : 0 < Svd.s i
    · simp [hQtQ, hpos]
    · simp [Q, hpos]
  let P : Matrix (Fin d) (Fin k) ℝ := X * Svd.V
  have hPtP : Pᵀ * P = 1 := by
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᵀ X, Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mul, hSVt]
  have hPtQ : Pᵀ * Q = 0 := by
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc, hXQ, Matrix.mul_zero]
  have hQtP : Qᵀ * P = 0 := by
    simp only [P, ← Matrix.mul_assoc, hQX, Matrix.zero_mul]
  let B := skewGen X V
  have hB_PQ : B = Q * Matrix.diagonal Svd.s * Pᵀ - P * Matrix.diagonal Svd.s * Qᵀ := by
    dsimp only [B, skewGen]
    rw [hV_Q]
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  let F : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦
    1 - P * (Matrix.diagonal fun i ↦ 1 - Real.cos (t * Svd.s i)) * Pᵀ -
      Q * (Matrix.diagonal fun i ↦ 1 - Real.cos (t * Svd.s i)) * Qᵀ +
      Q * (Matrix.diagonal fun i ↦ Real.sin (t * Svd.s i)) * Pᵀ -
      P * (Matrix.diagonal fun i ↦ Real.sin (t * Svd.s i)) * Qᵀ
  have hBF : ∀ t : ℝ, B * F t =
      -P * (Matrix.diagonal fun i ↦ Svd.s i * Real.sin (t * Svd.s i)) * Pᵀ -
        Q * (Matrix.diagonal fun i ↦ Svd.s i * Real.sin (t * Svd.s i)) * Qᵀ +
        Q * (Matrix.diagonal fun i ↦ Svd.s i * Real.cos (t * Svd.s i)) * Pᵀ -
        P * (Matrix.diagonal fun i ↦ Svd.s i * Real.cos (t * Svd.s i)) * Qᵀ := by
    intro t
    let OmC := Matrix.diagonal fun i : Fin k ↦ 1 - Real.cos (t * Svd.s i)
    let Ds := Matrix.diagonal fun i : Fin k ↦ Real.sin (t * Svd.s i)
    let Dsig := Matrix.diagonal Svd.s
    have hQ_OmC : Qᵀ * Q * OmC = OmC := by
      ext i j; rw [Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [hQtQ, true_and]
        by_cases hpos : 0 < Svd.s i
        · simp [OmC, hpos]
        · have hs0 : Svd.s i = 0 := le_antisymm (not_lt.mp hpos) (hSs i)
          simp [OmC, hs0]
      · simp [OmC, hij, hQtQ]
    have hQ_Ds : Qᵀ * Q * Ds = Ds := by
      ext i j; rw [Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [hQtQ, true_and]
        by_cases hpos : 0 < Svd.s i
        · simp [Ds, hpos]
        · have hs0 : Svd.s i = 0 := le_antisymm (not_lt.mp hpos) (hSs i)
          simp [Ds, hs0]
      · simp [Ds, hij, hQtQ]
    have h1 : Q * Dsig * Pᵀ * F t =
        Q * (Dsig - Dsig * OmC) * Pᵀ - Q * (Dsig * Ds) * Qᵀ := by
      change Q * Dsig * Pᵀ * (1 - P * OmC * Pᵀ - Q * OmC * Qᵀ + Q * Ds * Pᵀ - P * Ds * Qᵀ) = _
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᵀ P (OmC * Pᵀ), ← Matrix.mul_assoc Pᵀ P (Ds * Qᵀ), hPtP,
        Matrix.one_mul, ← Matrix.mul_assoc Pᵀ Q (OmC * Qᵀ),
        ← Matrix.mul_assoc Pᵀ Q (Ds * Pᵀ), hPtQ]
      simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero,
        ← Matrix.mul_assoc Dsig OmC, ← Matrix.mul_sub Q, ← Matrix.sub_mul]
    have h2 : P * Dsig * Qᵀ * F t =
        P * (Dsig - Dsig * OmC) * Qᵀ + P * (Dsig * Ds) * Pᵀ := by
      change P * Dsig * Qᵀ * (1 - P * OmC * Pᵀ - Q * OmC * Qᵀ + Q * Ds * Pᵀ - P * Ds * Qᵀ) = _
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ P (OmC * Pᵀ), ← Matrix.mul_assoc Qᵀ P (Ds * Qᵀ), hQtP,
        ← Matrix.mul_assoc Qᵀ Q (OmC * Qᵀ), ← Matrix.mul_assoc (Qᵀ * Q) OmC Qᵀ, hQ_OmC,
        ← Matrix.mul_assoc Qᵀ Q (Ds * Pᵀ), ← Matrix.mul_assoc (Qᵀ * Q) Ds Pᵀ, hQ_Ds]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        ← Matrix.mul_assoc Dsig OmC, ← Matrix.mul_assoc Dsig Ds, ← Matrix.mul_sub P,
        ← Matrix.sub_mul]
    have h3 : Dsig - Dsig * OmC =
        Matrix.diagonal fun i : Fin k ↦ Svd.s i * Real.cos (t * Svd.s i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Dsig, OmC]; ring
      · simp [Dsig, OmC, hij]
    have h4 : Dsig * Ds = Matrix.diagonal fun i : Fin k ↦ Svd.s i * Real.sin (t * Svd.s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    rw [hB_PQ, Matrix.sub_mul, h1, h2, h3, h4]
    simp only [Matrix.neg_mul]
    abel_nf
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (B * F t) t := by
    intro t
    have hdomc : HasDerivAt (fun r : ℝ ↦ Matrix.diagonal fun i ↦ 1 - Real.cos (r * Svd.s i))
        (Matrix.diagonal fun i ↦ Svd.s i * Real.sin (t * Svd.s i)) t := by
      refine hasDerivAt_matrix_diagonal fun i ↦ ?_
      refine ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id t).mul_const (Svd.s i)).cos)).congr_deriv ?_
      simp [mul_comm]
    have hds : HasDerivAt (fun r : ℝ ↦ Matrix.diagonal fun i ↦ Real.sin (r * Svd.s i))
        (Matrix.diagonal fun i ↦ Svd.s i * Real.cos (t * Svd.s i)) t := by
      refine hasDerivAt_matrix_diagonal fun i ↦ ?_
      refine (((hasDerivAt_id t).mul_const (Svd.s i)).sin).congr_deriv ?_
      simp [mul_comm]
    have hP1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hasDerivAt_const t P) hdomc)
      (hasDerivAt_const t Pᵀ)
    have hQ1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hasDerivAt_const t Q) hdomc)
      (hasDerivAt_const t Qᵀ)
    have hQP := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hasDerivAt_const t Q) hds)
      (hasDerivAt_const t Pᵀ)
    have hPQ := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hasDerivAt_const t P) hds)
      (hasDerivAt_const t Qᵀ)
    rw [hBF t]
    refine ((((hasDerivAt_const t (1 : Matrix (Fin d) (Fin d) ℝ)).sub hP1).sub hQ1).add hQP).sub hPQ
      |>.congr_deriv ?_
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, zero_sub]
  have hexp_F : NormedSpace.exp (u • B) = F u := by
    let ψ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ NormedSpace.exp (t • (-B)) * F t
    have hψ_d : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
      refine (hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (-B) t) (hF_deriv t)).congr_deriv ?_
      simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc]
      exact neg_add_cancel _
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hψ_d t).differentiableAt)
      (fun t ↦ (hψ_d t).deriv) u 0
    have h0 : ψ 0 = 1 := by simp [ψ, F]
    have hu : ψ u = NormedSpace.exp (-(u • B)) * F u := by simp [ψ, smul_neg]
    rw [hu, h0] at hc
    calc
      NormedSpace.exp (u • B) = NormedSpace.exp (u • B) * (NormedSpace.exp (-(u • B)) * F u) := by
        rw [hc, Matrix.mul_one]
      _ = (NormedSpace.exp (u • B) * NormedSpace.exp (-(u • B))) * F u := by
        simp only [Matrix.mul_assoc]
      _ = F u := by
        rw [← Matrix.exp_add_of_commute (u • B) (-(u • B)) (Commute.refl (u • B)).neg_right,
          add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]
  rw [hexp_F]
  let C := Matrix.diagonal fun i : Fin k ↦ Real.cos (u * Svd.s i)
  let S := Matrix.diagonal fun i : Fin k ↦ Real.sin (u * Svd.s i)
  let OmC := Matrix.diagonal fun i : Fin k ↦ 1 - Real.cos (u * Svd.s i)
  let C_X := Svd.V * C * Svd.Vᵀ
  have hSt : Sᵀ = S := Matrix.diagonal_transpose _
  have hCt : Cᵀ = C := Matrix.diagonal_transpose _
  have hC_Xt : C_Xᵀ = C_X := by
    simp only [C_X, Matrix.transpose_mul, Matrix.transpose_transpose, hCt, Matrix.mul_assoc]
  have hFu_X : F u * X = X * C_X + Q * S * Svd.Vᵀ := by
    change (1 - P * OmC * Pᵀ - Q * OmC * Qᵀ + Q * S * Pᵀ - P * S * Qᵀ) * X = _
    dsimp only [P]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [Matrix.isOrthonormalCols_iff.mp hX, Matrix.mul_one, hQX]
    simp only [Matrix.mul_zero, sub_zero]
    have hCX : X - X * (Svd.V * OmC * Svd.Vᵀ) = X * C_X := by
      have hid : 1 - Svd.V * OmC * Svd.Vᵀ = C_X := by
        have h1 : OmC + C = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [OmC, C]
          · simp [OmC, C, hij]
        calc
          1 - Svd.V * OmC * Svd.Vᵀ
              = Svd.V * (1 - OmC) * Svd.Vᵀ := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSV]
          _ = C_X := by
                have h1' : 1 - OmC = C := sub_eq_iff_eq_add'.mpr h1.symm
                rw [h1']
      rw [← hid, Matrix.mul_sub, Matrix.mul_one]
    rw [← Matrix.mul_assoc Svd.V OmC Svd.Vᵀ, hCX]
  have hcompl_Fut : (1 - X * Xᵀ) * (F u)ᵀ =
      1 - X * Xᵀ - Q * OmC * Qᵀ - Q * S * Svd.Vᵀ * Xᵀ := by
    have hcompl_X : (1 - X * Xᵀ) * X = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hX,
        Matrix.mul_one, sub_self]
    have hcompl_Q : (1 - X * Xᵀ) * Q = Q := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hXQ, Matrix.mul_zero, sub_zero]
    have hcompl_P (M : Matrix (Fin k) (Fin d) ℝ) : (1 - X * Xᵀ) * (P * M) = 0 := by
      simp only [P, ← Matrix.mul_assoc, hcompl_X, Matrix.zero_mul]
    have hcompl_QM (M : Matrix (Fin k) (Fin d) ℝ) : (1 - X * Xᵀ) * (Q * M) = Q * M := by
      simp only [← Matrix.mul_assoc, hcompl_Q]
    have hFut : (F u)ᵀ = 1 - P * (OmC * Pᵀ) - Q * (OmC * Qᵀ) - Q * (S * Pᵀ) + P * (S * Qᵀ) := by
      dsimp only [F, OmC, S]
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      abel_nf
    rw [hFut, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      hcompl_P, hcompl_P, hcompl_QM, hcompl_QM, sub_zero, add_zero]
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
  have hDX : Dᵀ * X = 0 := by
    have h := congrArg Matrix.transpose hXD
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
  have hprod : (1 - X * Xᵀ) * ((F u)ᵀ * skewGen X D * F u) * X =
      ((1 - Q * Qᵀ) * D) * C_X +
        Q * (C * (Qᵀ * D) * C_X + S * Svd.Vᵀ * (Qᵀ * D)ᵀ * S * Svd.Vᵀ) := by
    have h1 : (1 - X * Xᵀ) * ((F u)ᵀ * skewGen X D * F u) * X =
        ((1 - X * Xᵀ) * (F u)ᵀ) * skewGen X D * (F u * X) := by simp only [Matrix.mul_assoc]
    rw [h1, hcompl_Fut, hFu_X]
    have h2 : (1 - X * Xᵀ - Q * OmC * Qᵀ - Q * S * Svd.Vᵀ * Xᵀ) * skewGen X D =
        (D - Q * OmC * Qᵀ * D) * Xᵀ + Q * S * Svd.Vᵀ * Dᵀ := by
      dsimp only [skewGen]
      have hcX : (1 - X * Xᵀ - Q * OmC * Qᵀ) * X = 0 := by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc X,
          Matrix.isOrthonormalCols_iff.mp hX, Matrix.mul_one, sub_self, zero_sub,
          Matrix.mul_assoc (Q * OmC) Qᵀ X, hQX, Matrix.mul_zero, neg_zero]
      have hcD : (1 - X * Xᵀ - Q * OmC * Qᵀ) * D = D - Q * OmC * Qᵀ * D := by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc X, hXD,
          Matrix.mul_zero, sub_zero]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc _ D, hcD,
        ← Matrix.mul_assoc _ X, hcX, Matrix.zero_mul, sub_zero,
        ← Matrix.mul_assoc (Q * S * Svd.Vᵀ * Xᵀ) D Xᵀ,
        Matrix.mul_assoc (Q * S * Svd.Vᵀ) Xᵀ D, hXD, Matrix.mul_zero, Matrix.zero_mul, zero_sub,
        ← Matrix.mul_assoc (Q * S * Svd.Vᵀ * Xᵀ) X Dᵀ,
        Matrix.mul_assoc (Q * S * Svd.Vᵀ) Xᵀ X, Matrix.isOrthonormalCols_iff.mp hX,
        Matrix.mul_one, sub_neg_eq_add]
    rw [h2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h3 : (D - Q * OmC * Qᵀ * D) * Xᵀ * (X * C_X) = (D - Q * OmC * Qᵀ * D) * C_X := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Xᵀ X, Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mul]
    have h4 : (D - Q * OmC * Qᵀ * D) * Xᵀ * (Q * S * Svd.Vᵀ) = 0 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Xᵀ Q, hXQ, Matrix.zero_mul, Matrix.mul_zero]
    have h5 : Q * S * Svd.Vᵀ * Dᵀ * (X * C_X) = 0 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dᵀ X, hDX, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
        Matrix.mul_zero]
    have h6 : Q * S * Svd.Vᵀ * Dᵀ * (Q * S * Svd.Vᵀ) =
        Q * (S * Svd.Vᵀ * (Qᵀ * D)ᵀ * S * Svd.Vᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have h7 : D - Q * OmC * Qᵀ * D = (1 - Q * Qᵀ) * D + Q * (C * (Qᵀ * D)) := by
      have hOmC_eq : OmC = 1 - C := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [OmC, C]
        · simp [OmC, C, hij]
      rw [hOmC_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.sub_mul (1 : Matrix (Fin d) (Fin d) ℝ) (Q * Qᵀ) D, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [h3, h4, h5, h6, h7, Matrix.add_mul, add_zero, zero_add, add_assoc,
      Matrix.mul_assoc Q (C * (Qᵀ * D)) C_X, ← Matrix.mul_add Q]
  rw [hprod]
  let D_perp := (1 - Q * Qᵀ) * D
  let M := Qᵀ * D
  let Z_mid := C * M * C_X + S * Svd.Vᵀ * Mᵀ * S * Svd.Vᵀ
  have hQ_Dperp : Qᵀ * D_perp = 0 := by
    dsimp only [D_perp]
    rw [← Matrix.mul_assoc Qᵀ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Qᵀ Q Qᵀ,
      show Qᵀ * Q * Qᵀ = Qᵀ by
        have h := congrArg Matrix.transpose hQ_proj
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h,
      sub_self, Matrix.zero_mul]
  have horth_terms : ⟪D_perp * C_X, Q * Z_mid⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_transpose_mul, Matrix.transpose_mul, hC_Xt]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D_perpᵀ Q,
      show D_perpᵀ * Q = 0 by
        have h := congrArg Matrix.transpose hQ_Dperp
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_zero] using h,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
  have hnorm_split : ‖D_perp * C_X + Q * Z_mid‖ ^ 2 = ‖D_perp * C_X‖ ^ 2 + ‖Q * Z_mid‖ ^ 2 := by
    rw [norm_add_sq_real, horth_terms]; ring
  have hD_split : ‖D‖ ^ 2 = ‖D_perp‖ ^ 2 + ‖M‖ ^ 2 := by
    have hD_eq : D = D_perp + Q * M := by
      dsimp only [D_perp, M]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_add_cancel]
    have horth_D : ⟪D_perp, Q * M⟫_ℝ = 0 := by
      rw [frobenius_inner_eq_trace_transpose_mul, ← Matrix.mul_assoc D_perpᵀ Q,
        show D_perpᵀ * Q = 0 by
          have h := congrArg Matrix.transpose hQ_Dperp
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_zero] using h,
        Matrix.zero_mul, Matrix.trace_zero]
    have hQM_norm : ‖Q * M‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul]
      simp only [M, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q (Qᵀ * D), ← Matrix.mul_assoc (Qᵀ * Q) Qᵀ D,
        show Qᵀ * Q * Qᵀ = Qᵀ by
          have h := congrArg Matrix.transpose hQ_proj
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h]
    conv_lhs => rw [hD_eq]
    rw [norm_add_sq_real, horth_D, hQM_norm]; ring
  have hterm1 : ‖D_perp * C_X‖ ^ 2 ≤ ‖D_perp‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul, hC_Xt]
    have hCX2 : C_X * C_X = 1 - Svd.V * (S * S) * Svd.Vᵀ := by
      have hCS : C * C + S * S = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simpa [C, S, Matrix.mul_apply, sq] using Real.cos_sq_add_sin_sq (u * Svd.s i)
        · simp [C, S, hij]
      calc
        C_X * C_X = Svd.V * (C * (Svd.Vᵀ * Svd.V) * C) * Svd.Vᵀ := by
              simp only [C_X, Matrix.mul_assoc]
        _ = Svd.V * (1 - S * S) * Svd.Vᵀ := by
              rw [hSVt, Matrix.mul_one, show C * C = 1 - S * S from eq_sub_of_add_eq hCS]
        _ = 1 - Svd.V * (S * S) * Svd.Vᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSV]
    calc
      (C_X * D_perpᵀ * (D_perp * C_X)).trace
          = ((D_perpᵀ * D_perp) * (C_X * C_X)).trace := by
            rw [Matrix.mul_assoc C_X D_perpᵀ (D_perp * C_X),
              Matrix.trace_mul_comm C_X (D_perpᵀ * (D_perp * C_X))]
            simp only [Matrix.mul_assoc]
      _ = (D_perpᵀ * D_perp).trace - ((D_perp * Svd.V * S)ᵀ * (D_perp * Svd.V * S)).trace := by
            rw [hCX2, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
            congr 1
            simp only [Matrix.transpose_mul, hSt, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Svd.V S (S * Svd.Vᵀ),
              ← Matrix.mul_assoc D_perp (Svd.V * S) (S * Svd.Vᵀ),
              ← Matrix.mul_assoc D_perpᵀ (D_perp * (Svd.V * S)) (S * Svd.Vᵀ),
              Matrix.trace_mul_comm (D_perpᵀ * (D_perp * (Svd.V * S))) (S * Svd.Vᵀ)]
            simp only [Matrix.mul_assoc]
      _ ≤ (D_perpᵀ * D_perp).trace := by
            have hnn : 0 ≤ ‖D_perp * Svd.V * S‖ ^ 2 := sq_nonneg _
            rw [frobenius_norm_sq_eq_trace] at hnn
            linarith
  have hterm2 : ‖Q * Z_mid‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    have hQZ_le : ‖Q * Z_mid‖ ^ 2 ≤ ‖Z_mid‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q Z_mid, Matrix.trace, Matrix.trace]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have hcol : ∑ l : Fin k, Z_mid l j * ∑ i : Fin k, (Qᵀ * Q) l i * Z_mid i j ≤
          ∑ l : Fin k, Z_mid l j * Z_mid l j := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Finset.sum_eq_single l (fun i _ hne ↦ by simp [hQtQ, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hpos : 0 < Svd.s l
        · simp [hQtQ, hpos]
        · simp [hQtQ, hpos, mul_self_nonneg]
      exact hcol
    let M_til := M * Svd.V
    have hM_til_norm : ‖M_til‖ ^ 2 = ‖M‖ ^ 2 :=
      frobenius_norm_sq_mul_orthogonal_right M hSV
    have hZV : Z_mid * Svd.V = C * M_til * C + S * M_tilᵀ * S := by
      dsimp only [Z_mid, M_til, C_X]
      rw [Matrix.add_mul]
      simp only [Matrix.mul_assoc, hSVt, Matrix.mul_one, Matrix.transpose_mul]
    have hZV_norm : ‖Z_mid * Svd.V‖ ^ 2 = ‖Z_mid‖ ^ 2 :=
      frobenius_norm_sq_mul_orthogonal_right Z_mid hSV
    have hcs_bound : ‖C * M_til * C + S * M_tilᵀ * S‖ ^ 2 ≤ ‖M_til‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_entries, frobenius_norm_sq_eq_sum_entries]
      let g : Fin k → Fin k → ℝ := fun i j ↦ (C * M_til * C + S * M_tilᵀ * S) i j ^ 2
      have hpair : ∀ i j : Fin k, g i j + g j i ≤ M_til i j ^ 2 + M_til j i ^ 2 := by
        intro i j
        have hval (a b : Fin k) : (C * M_til * C + S * M_tilᵀ * S) a b =
            Real.cos (u * Svd.s a) * Real.cos (u * Svd.s b) * M_til a b +
              Real.sin (u * Svd.s a) * Real.sin (u * Svd.s b) * M_til b a := by
          simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, C, S,
            Matrix.transpose_apply]
          ring
        dsimp only [g]
        rw [hval i j, hval j i]
        have hid :
            ((Real.cos (u * Svd.s i) ^ 2 + Real.sin (u * Svd.s i) ^ 2) *
              (Real.cos (u * Svd.s j) ^ 2 + Real.sin (u * Svd.s j) ^ 2)) *
              (M_til i j ^ 2 + M_til j i ^ 2) -
            ((Real.cos (u * Svd.s i) * Real.cos (u * Svd.s j) * M_til i j +
                Real.sin (u * Svd.s i) * Real.sin (u * Svd.s j) * M_til j i) ^ 2 +
              (Real.cos (u * Svd.s j) * Real.cos (u * Svd.s i) * M_til j i +
                Real.sin (u * Svd.s j) * Real.sin (u * Svd.s i) * M_til i j) ^ 2) =
            (Real.cos (u * Svd.s i) * Real.sin (u * Svd.s j) * M_til i j -
              Real.sin (u * Svd.s i) * Real.cos (u * Svd.s j) * M_til j i) ^ 2 +
            (Real.cos (u * Svd.s i) * Real.sin (u * Svd.s j) * M_til j i -
              Real.sin (u * Svd.s i) * Real.cos (u * Svd.s j) * M_til i j) ^ 2 := by ring
        have hnn : 0 ≤
            (Real.cos (u * Svd.s i) * Real.sin (u * Svd.s j) * M_til i j -
              Real.sin (u * Svd.s i) * Real.cos (u * Svd.s j) * M_til j i) ^ 2 +
            (Real.cos (u * Svd.s i) * Real.sin (u * Svd.s j) * M_til j i -
              Real.sin (u * Svd.s i) * Real.cos (u * Svd.s j) * M_til i j) ^ 2 := by positivity
        rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, one_mul, one_mul] at hid
        linarith
      have hswap_g : (∑ i : Fin k, ∑ j : Fin k, g j i) = ∑ i : Fin k, ∑ j : Fin k, g i j :=
        Finset.sum_comm
      have hswap_M : (∑ i : Fin k, ∑ j : Fin k, M_til j i ^ 2) =
          ∑ i : Fin k, ∑ j : Fin k, M_til i j ^ 2 :=
        Finset.sum_comm
      have h2sum : 2 * ∑ i : Fin k, ∑ j : Fin k, g i j ≤
          2 * ∑ i : Fin k, ∑ j : Fin k, M_til i j ^ 2 := by
        calc
          2 * ∑ i : Fin k, ∑ j : Fin k, g i j
              = (∑ i : Fin k, ∑ j : Fin k, g i j) + (∑ i : Fin k, ∑ j : Fin k, g j i) := by
                rw [hswap_g]; ring
          _ = ∑ i : Fin k, ∑ j : Fin k, (g i j + g j i) := by
                simp only [← Finset.sum_add_distrib]
          _ ≤ ∑ i : Fin k, ∑ j : Fin k, (M_til i j ^ 2 + M_til j i ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
          _ = (∑ i : Fin k, ∑ j : Fin k, M_til i j ^ 2) +
                (∑ i : Fin k, ∑ j : Fin k, M_til j i ^ 2) := by
                simp only [Finset.sum_add_distrib]
          _ = 2 * ∑ i : Fin k, ∑ j : Fin k, M_til i j ^ 2 := by rw [hswap_M]; ring
      change ∑ i : Fin k, ∑ j : Fin k, g i j ≤ ∑ i : Fin k, ∑ j : Fin k, M_til i j ^ 2
      linarith
    rw [hM_til_norm, ← hZV, hZV_norm] at hcs_bound
    exact hQZ_le.trans hcs_bound
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith

/-- **Non-expansiveness of the Grassmannian exponential map within the injectivity domain**:
for `X, Y, Z ∈ St(d, k)` with all principal angles of `(X, Y)` and `(X, Z)` strictly less than
`π / 2`, `dist_Gr(Z, Y) ≤ ‖Log_X(Y) - Log_X(Z)‖_F`. -/
theorem grassmannGeodesicDist_le_norm_grassmannLog_sub {d k : ℕ}
    {X Y Z : Matrix (Fin d) (Fin k) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hY : Y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hltY : ∀ i : Fin k, Matrix.principalAngle X Y i < Real.pi / 2)
    (hltZ : ∀ i : Fin k, Matrix.principalAngle X Z i < Real.pi / 2) :
    Matrix.grassmannGeodesicDist Z Y ≤ ‖grassmannLog X Y - grassmannLog X Z‖ := by
  let V₁ := grassmannLog X Z
  let V₂ := grassmannLog X Y
  let D := V₂ - V₁
  let B₁ := skewGen X V₁
  let B₂ := skewGen X V₂
  let K := skewGen X D
  have hV₁_orth : Xᵀ * V₁ = 0 := (grassmannLog_properties_of_lt_pi_div_two hX hZ hltZ).1
  have hV₂_orth : Xᵀ * V₂ = 0 := (grassmannLog_properties_of_lt_pi_div_two hX hY hltY).1
  have hD_orth : Xᵀ * D = 0 := by
    dsimp only [D]; rw [Matrix.mul_sub, hV₂_orth, hV₁_orth, sub_zero]
  have hB_sub : B₂ - B₁ = K := by
    dsimp only [B₂, B₁, K, D, skewGen]
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ (1 - s) • B₁ + s • B₂
  have hA_skew : ∀ s : ℝ, (A s)ᵀ = -A s := fun s ↦ by
    dsimp only [A]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      skewGen_transpose, skewGen_transpose, smul_neg, smul_neg, neg_add]
  have hA_gen : ∀ s : ℝ, A s = skewGen X ((1 - s) • V₁ + s • V₂) := fun s ↦ by
    dsimp only [A, B₁, B₂, skewGen]
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_sub, smul_sub]
    abel
  have hA_V_orth : ∀ s : ℝ, Xᵀ * ((1 - s) • V₁ + s • V₂) = 0 := fun s ↦ by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hV₁_orth, hV₂_orth, smul_zero,
      smul_zero, add_zero]
  let W : ℝ → Matrix (Fin d) (Fin k) ℝ := fun s ↦ NormedSpace.exp (A s) * X
  have hW_mem : ∀ s : ℝ, W s ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := fun s ↦ by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    dsimp only [W]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (A s))ᵀ,
      show (NormedSpace.exp (A s))ᵀ * NormedSpace.exp (A s) = 1 by
        simpa only [one_smul] using transpose_exp_smul_mul_exp_smul_of_skew (hA_skew s) 1,
      Matrix.one_mul, Matrix.isOrthonormalCols_iff.mp hX]
  have hW0_proj : Matrix.orthonormalProjMat (W 0) = Matrix.orthonormalProjMat Z := by
    obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hXU, hUtU, hframe⟩ :=
      Matrix.exists_grassmann_geodesic_frame hX hZ
    have hexp := exp_skewGen_mul_eq_of_geodesic_frame hX hQ₁t hQ₁ hRt hR hXU hUtU hframe hltZ
    have hW0 : W 0 = Z * (R * Q₁ᵀ) := by
      have hA0 : A 0 = skewGen X V₁ := by simp [A, B₁]
      dsimp only [W]; rw [hA0]; exact hexp
    simp only [Matrix.orthonormalProjMat_def, hW0, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul, ← Matrix.mul_assoc R Rᵀ, hR,
      Matrix.one_mul]
  have hW1_proj : Matrix.orthonormalProjMat (W 1) = Matrix.orthonormalProjMat Y := by
    obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hXU, hUtU, hframe⟩ :=
      Matrix.exists_grassmann_geodesic_frame hX hY
    have hexp := exp_skewGen_mul_eq_of_geodesic_frame hX hQ₁t hQ₁ hRt hR hXU hUtU hframe hltY
    have hW1 : W 1 = Y * (R * Q₁ᵀ) := by
      have hA1 : A 1 = skewGen X V₂ := by simp [A, B₂]
      dsimp only [W]; rw [hA1]; exact hexp
    simp only [Matrix.orthonormalProjMat_def, hW1, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₁ᵀ Q₁, hQ₁t, Matrix.one_mul, ← Matrix.mul_assoc R Rᵀ, hR,
      Matrix.one_mul]
  have hdist_eq : Matrix.grassmannGeodesicDist Z Y =
      Matrix.grassmannGeodesicDist (W 0) (W 1) :=
    (Matrix.grassmannGeodesicDist_eq_of_orthonormalProjMat_eq (hW_mem 0) hZ (hW_mem 1) hY
      hW0_proj hW1_proj).symm
  have hstep_compl : ∀ (s h : ℝ), 0 ≤ h →
      ‖(1 - X * Xᵀ) * ((NormedSpace.exp (A (s + h)))ᵀ * NormedSpace.exp (A s) * X)‖ ≤
        h * ‖D‖ + h ^ 2 * ‖K‖ ^ 2 := by
    intro s h hh
    let E₀ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u ↦ NormedSpace.exp (u • A s)
    let E₁ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u ↦ NormedSpace.exp (u • A (s + h))
    let φ : ℝ → Matrix (Fin d) (Fin k) ℝ := fun u ↦ (1 - X * Xᵀ) * ((E₁ u)ᵀ * E₀ u * X)
    have hA_diff : A s - A (s + h) = (-h) • K := by
      have h1 : A (s + h) - A s = h • (B₂ - B₁) := by dsimp only [A]; module
      rw [← neg_sub, h1, hB_sub, neg_smul]
    have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ((1 - X * Xᵀ) * ((E₁ u)ᵀ * ((-h) • K) * E₀ u * X))
          (Set.Icc 0 1) u := by
      intro u _
      have hE₀ : HasDerivAt E₀ (E₀ u * A s) u := hasDerivAt_exp_smul_const (A s) u
      have hE₁ : HasDerivAt E₁ (E₁ u * A (s + h)) u := hasDerivAt_exp_smul_const (A (s + h)) u
      have hE₁t : HasDerivAt (fun r ↦ (E₁ r)ᵀ) (-A (s + h) * (E₁ u)ᵀ) u := by
        let T : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
          { toFun := Matrix.transpose
            map_add' := Matrix.transpose_add
            map_smul' := Matrix.transpose_smul
            cont := continuous_pi fun i ↦ continuous_pi fun j ↦
              (continuous_apply i).comp (continuous_apply j) }
        refine ((ContinuousLinearMap.hasFDerivAt T).comp_hasDerivAt u hE₁).congr_deriv ?_
        change (E₁ u * A (s + h))ᵀ = -A (s + h) * (E₁ u)ᵀ
        rw [Matrix.transpose_mul, hA_skew (s + h), Matrix.neg_mul]
      have hcomm : A (s + h) * (E₁ u)ᵀ = (E₁ u)ᵀ * A (s + h) := by
        have hc : Commute (A (s + h)) (u • A (s + h)) := (Commute.refl _).smul_right u
        have h1 := congrArg Matrix.transpose hc.exp_right.eq.symm
        simp only [Matrix.transpose_mul, hA_skew (s + h), neg_mul, mul_neg, neg_inj] at h1
        exact h1
      have hcomm₀ : E₀ u * A s = A s * E₀ u :=
        ((Commute.refl (A s)).smul_left u).exp_left.eq
      have hprod1 := hasDerivAt_matrix_mul hE₁t hE₀
      have hprod2 := hasDerivAt_matrix_mul hprod1 (hasDerivAt_const u X)
      have hprod3 := hasDerivAt_matrix_mul (hasDerivAt_const u (1 - X * Xᵀ)) hprod2
      refine (hprod3.congr_deriv ?_).hasDerivWithinAt
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
        hcomm, hcomm₀]
      rw [← Matrix.mul_assoc ((E₁ u)ᵀ) (A s) (E₀ u), add_comm, ← sub_eq_add_neg,
        ← Matrix.sub_mul, ← Matrix.mul_sub, ← hA_diff]
    have hφ_bound : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        ‖(1 - X * Xᵀ) * ((E₁ u)ᵀ * ((-h) • K) * E₀ u * X)‖ ≤ h * ‖D‖ + h ^ 2 * ‖K‖ ^ 2 := by
      intro u hu
      have hu_abs : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2.le
      have hsmul : (1 - X * Xᵀ) * ((E₁ u)ᵀ * ((-h) • K) * E₀ u * X) =
          (-h) • ((1 - X * Xᵀ) * ((E₁ u)ᵀ * K * E₀ u * X)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hh]
      have hsplit : (1 - X * Xᵀ) * ((E₁ u)ᵀ * K * E₀ u * X) =
          (1 - X * Xᵀ) * ((E₀ u)ᵀ * K * E₀ u) * X +
            (1 - X * Xᵀ) * (((E₁ u)ᵀ - (E₀ u)ᵀ) * K * E₀ u * X) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have h1 : ‖(1 - X * Xᵀ) * ((E₀ u)ᵀ * K * E₀ u) * X‖ ≤ ‖D‖ := by
        have hAs_eq : E₀ u = NormedSpace.exp (u • skewGen X ((1 - s) • V₁ + s • V₂)) := by
          dsimp only [E₀]; rw [hA_gen s]
        rw [hAs_eq]
        exact norm_complProj_conj_skewGen_mul_le hX (hA_V_orth s) hD_orth u
      have h2 : ‖(1 - X * Xᵀ) * (((E₁ u)ᵀ - (E₀ u)ᵀ) * K * E₀ u * X)‖ ≤ h * ‖K‖ ^ 2 := by
        have hE_diff : ‖(E₁ u)ᵀ - (E₀ u)ᵀ‖ ≤ h * ‖K‖ := by
          rw [← Matrix.transpose_sub, frobenius_norm_transpose_eq]
          calc
            ‖E₁ u - E₀ u‖ ≤ |u| * ‖A (s + h) - A s‖ :=
              norm_exp_smul_sub_exp_smul_le (hA_skew (s + h)) (hA_skew s) u
            _ ≤ 1 * (h * ‖K‖) := by
              have hdiff_norm : ‖A (s + h) - A s‖ = h * ‖K‖ := by
                have h1 : A (s + h) - A s = h • K := by
                  rw [← neg_sub, hA_diff, neg_smul, neg_neg]
                rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
              rw [hdiff_norm]
              exact mul_le_mul_of_nonneg_right hu_abs (mul_nonneg hh (norm_nonneg _))
            _ = h * ‖K‖ := one_mul _
        calc
          ‖(1 - X * Xᵀ) * (((E₁ u)ᵀ - (E₀ u)ᵀ) * K * E₀ u * X)‖
              ≤ ‖((E₁ u)ᵀ - (E₀ u)ᵀ) * K * E₀ u * X‖ := norm_complProj_mul_le hX _
          _ ≤ ‖((E₁ u)ᵀ - (E₀ u)ᵀ) * K * E₀ u‖ := norm_mul_stiefel_le hX _
          _ = ‖(((E₁ u)ᵀ - (E₀ u)ᵀ) * K) * E₀ u‖ := rfl
          _ ≤ ‖(E₁ u)ᵀ - (E₀ u)ᵀ‖ * ‖K‖ := by
                have hsq : ‖(((E₁ u)ᵀ - (E₀ u)ᵀ) * K) * E₀ u‖ ^ 2 =
                    ‖((E₁ u)ᵀ - (E₀ u)ᵀ) * K‖ ^ 2 :=
                  frobenius_norm_sq_mul_orthogonal_right _
                    (exp_smul_mul_transpose_exp_smul_of_skew (hA_skew s) u)
                rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
                exact Matrix.frobenius_norm_mul _ _
          _ ≤ (h * ‖K‖) * ‖K‖ := mul_le_mul_of_nonneg_right hE_diff (norm_nonneg _)
          _ = h * ‖K‖ ^ 2 := by ring
      have htri : ‖(1 - X * Xᵀ) * ((E₁ u)ᵀ * K * E₀ u * X)‖ ≤ ‖D‖ + h * ‖K‖ ^ 2 := by
        rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
      calc
        h * ‖(1 - X * Xᵀ) * ((E₁ u)ᵀ * K * E₀ u * X)‖
            ≤ h * (‖D‖ + h * ‖K‖ ^ 2) := mul_le_mul_of_nonneg_left htri hh
        _ = h * ‖D‖ + h ^ 2 * ‖K‖ ^ 2 := by ring
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ_deriv hφ_bound
    have hφ0 : φ 0 = 0 := by
      simp [φ, E₀, E₁, Matrix.sub_mul, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hX]
    have hφ1 :
        φ 1 = (1 - X * Xᵀ) * ((NormedSpace.exp (A (s + h)))ᵀ * NormedSpace.exp (A s) * X) := by
      simp [φ, E₀, E₁]
    rw [hφ1, hφ0, sub_zero] at hmv
    exact hmv
  let C_step := ‖K‖ ^ 2 + (Real.pi ^ 3 / 48) * (‖D‖ + ‖K‖ ^ 2) ^ 3
  have hstep_dist : ∀ (s h : ℝ), 0 ≤ h → h ≤ 1 →
      Matrix.grassmannGeodesicDist (W s) (W (s + h)) ≤ h * ‖D‖ + C_step * h ^ 2 := by
    intro s h hh hh1
    let δ := h * ‖D‖ + h ^ 2 * ‖K‖ ^ 2
    have hδ_nn : 0 ≤ δ := by positivity
    have hsin_sum : ∑ i : Fin k, Real.sin (Matrix.principalAngle (W (s + h)) (W s) i) ^ 2 ≤
        δ ^ 2 := by
      have hchord := Matrix.sum_sin_sq_principalAngle_fin_eq_half_grassmannChordalDistSq
        (hW_mem (s + h)) (hW_mem s)
      have hproj := Matrix.norm_orthonormalComplProjMat_mul_stiefel_sq
        (hW_mem (s + h)) (hW_mem s)
      have hcompl_eq : Matrix.orthonormalComplProjMat (W (s + h)) * W s =
          NormedSpace.exp (A (s + h)) *
            ((1 - X * Xᵀ) * ((NormedSpace.exp (A (s + h)))ᵀ * NormedSpace.exp (A s) * X)) := by
        rw [Matrix.orthonormalComplProjMat_def]
        dsimp only [W]
        simp only [Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_assoc]
        conv_lhs =>
          arg 1
          rw [← Matrix.one_mul (NormedSpace.exp (A s) * X),
            ← show NormedSpace.exp (A (s + h)) * (NormedSpace.exp (A (s + h)))ᵀ = 1 by
              simpa only [one_smul] using
                exp_smul_mul_transpose_exp_smul_of_skew (hA_skew (s + h)) 1,
            Matrix.mul_assoc]
      have hnorm_eq : ‖Matrix.orthonormalComplProjMat (W (s + h)) * W s‖ =
          ‖(1 - X * Xᵀ) * ((NormedSpace.exp (A (s + h)))ᵀ * NormedSpace.exp (A s) * X)‖ := by
        rw [hcompl_eq]
        exact frobenius_norm_mul_orthogonal_left _
          (by simpa only [one_smul] using
            transpose_exp_smul_mul_exp_smul_of_skew (hA_skew (s + h)) 1)
      have hle : ‖Matrix.orthonormalComplProjMat (W (s + h)) * W s‖ ≤ δ := by
        rw [hnorm_eq]; exact hstep_compl s h hh
      linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    have hdist_le : Matrix.grassmannGeodesicDist (W s) (W (s + h)) ≤
        δ + (Real.pi ^ 3 / 48) * δ ^ 3 := by
      have hv_norm : ‖(WithLp.toLp 2 (fun i : Fin k ↦
          Matrix.principalAngle (W (s + h)) (W s) i) : EuclideanSpace ℝ (Fin k))‖ =
          Matrix.grassmannGeodesicDist (W s) (W (s + h)) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.grassmannGeodesicDist_nonneg _ _)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, Matrix.sq_grassmannGeodesicDist,
          Matrix.grassmannGeodesicDistSq_fin]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.principalAngle_comm]
      rw [← hv_norm]
      exact norm_le_add_cube_of_sin_sq_sum_le (fun i ↦ Matrix.principalAngle_nonneg _ _ i)
        (fun i ↦ Matrix.principalAngle_le_pi_div_two _ _ i) hδ_nn hsin_sum
    have hδ_cube : δ ^ 3 ≤ ((‖D‖ + ‖K‖ ^ 2) ^ 3) * h ^ 3 := by
      have hh2_le : h ^ 2 ≤ h := by nlinarith [sq_nonneg h]
      have hδ_le : δ ≤ (‖D‖ + ‖K‖ ^ 2) * h := by
        dsimp only [δ]; nlinarith [sq_nonneg ‖K‖]
      exact (pow_le_pow_left₀ hδ_nn hδ_le 3).trans_eq (by ring)
    have hh3_le_h2 : h ^ 3 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
    have hcube_bound : (Real.pi ^ 3 / 48) * δ ^ 3 ≤
        (Real.pi ^ 3 / 48) * (((‖D‖ + ‖K‖ ^ 2) ^ 3) * h ^ 2) :=
      mul_le_mul_of_nonneg_left
        (hδ_cube.trans (mul_le_mul_of_nonneg_left hh3_le_h2 (by positivity))) (by positivity)
    linarith [show δ + (Real.pi ^ 3 / 48) * (((‖D‖ + ‖K‖ ^ 2) ^ 3) * h ^ 2) =
      h * ‖D‖ + C_step * h ^ 2 by dsimp only [δ, C_step]; ring]
  rw [hdist_eq]
  have hN_bound : ∀ N : ℕ,
      Matrix.grassmannGeodesicDist (W 0) (W 1) ≤ ‖D‖ + C_step / (N + 1 : ℝ) := by
    intro N
    have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    let h : ℝ := 1 / (N + 1 : ℝ)
    have hh_nn : 0 ≤ h := by positivity
    have hh_le1 : h ≤ 1 := by
      dsimp only [h]; rw [div_le_one hN_pos]; linarith
    have hind : ∀ m : ℕ, m ≤ N + 1 →
        Matrix.grassmannGeodesicDist (W 0) (W ((m : ℝ) * h)) ≤
          (m : ℝ) * (h * ‖D‖ + C_step * h ^ 2) := by
      intro m hm
      induction m with
      | zero =>
        simp [Matrix.grassmannGeodesicDist_self_of_mem_stiefelMatrixSet (hW_mem 0)]
      | succ m ih =>
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hstep_dist ((m : ℝ) * h) h hh_nn hh_le1
        have htri := grassmannGeodesicDist_triangle (hW_mem 0) (hW_mem ((m : ℝ) * h))
          (hW_mem ((m : ℝ) * h + h))
        have hcast : (((m + 1 : ℕ) : ℝ) * h) = (m : ℝ) * h + h := by push_cast; ring
        rw [hcast]
        have hmul : (((m + 1 : ℕ) : ℝ) * (h * ‖D‖ + C_step * h ^ 2)) =
            (m : ℝ) * (h * ‖D‖ + C_step * h ^ 2) + (h * ‖D‖ + C_step * h ^ 2) := by
          push_cast; ring
        linarith
    have hfull := hind (N + 1) le_rfl
    have h1 : ((N + 1 : ℕ) : ℝ) * h = 1 := by
      dsimp only [h]; push_cast; field_simp [hN_pos.ne']
    rw [h1] at hfull
    have hrhs : ((N + 1 : ℕ) : ℝ) * (h * ‖D‖ + C_step * h ^ 2) =
        ‖D‖ + C_step / (N + 1 : ℝ) := by
      dsimp only [h]; push_cast; field_simp [hN_pos.ne']
    exact hfull.trans_eq hrhs
  by_contra hgt
  push Not at hgt
  let ε := (Matrix.grassmannGeodesicDist (W 0) (W 1) - ‖D‖) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (C_step / ε)
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hdiv_lt : C_step / (N + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : C_step < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith [show (0 : ℝ) ≤ C_step by positivity]
  dsimp only [ε] at hdiv_lt
  linarith [hN_bound N]

/-- **Grassmannian cosine-law inequality**: for `X, Y, Z ∈ St(d, k)` such
that both `Log_X(Y)` and `Log_X(Z)` are uniquely defined (all principal angles `< π / 2`),
`dist_Gr^2(Z, Y) ≤ ‖Log_X(Y)‖_F^2 + ‖Log_X(Z)‖_F^2 - 2 ⟪Log_X(Z), Log_X(Y)⟫_F`. -/
theorem grassmann_cosine_law {d k : ℕ}
    {X Y Z : Matrix (Fin d) (Fin k) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hY : Y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hltY : ∀ i : Fin k, Matrix.principalAngle X Y i < Real.pi / 2)
    (hltZ : ∀ i : Fin k, Matrix.principalAngle X Z i < Real.pi / 2) :
    Matrix.grassmannGeodesicDistSq Z Y ≤
      ‖grassmannLog X Y‖ ^ 2 + ‖grassmannLog X Z‖ ^ 2 -
        2 * ⟪grassmannLog X Z, grassmannLog X Y⟫_ℝ := by
  have hdist := grassmannGeodesicDist_le_norm_grassmannLog_sub hX hY hZ hltY hltZ
  have hsq : Matrix.grassmannGeodesicDistSq Z Y ≤ ‖grassmannLog X Y - grassmannLog X Z‖ ^ 2 := by
    rw [← Matrix.sq_grassmannGeodesicDist]
    exact pow_le_pow_left₀ (Matrix.grassmannGeodesicDist_nonneg Z Y) hdist 2
  rw [norm_sub_sq_real] at hsq
  linarith [real_inner_comm (grassmannLog X Y) (grassmannLog X Z)]

end GrassmannCosineLaw


end Papers.arxiv_2608_04406
