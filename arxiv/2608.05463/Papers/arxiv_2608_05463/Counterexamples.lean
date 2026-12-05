module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463 (v1),
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05463.Defs
public import Papers.arxiv_2608_05463.TensorAlgebra
public import Papers.arxiv_2608_05463.SamplingError
public import Papers.arxiv_2608_05463.PerturbationBounds

/-!
# Counterexamples for Local Source Discrepancies in `arXiv:2608.05463v1`

This module formalizes concrete, non-degenerate counterexamples demonstrating the seven local
mathematical discrepancies documented in `README.md` (`## Formalization Notes`) for
`arXiv:2608.05463v1` (the global refutations of `lem:contraction` and `thm:main` live in
`RefutationResults.lean`):

1. **Factor gradient sign (`eq:grad_X`, `Sections/04-Problem_Formulation.tex:163`)**:
   The printed expression for `∇_{X_n} f(G, X_1, X_2)` carries `- 2 X_n (B_n B_nᵀ)` instead of
   `+ 2 X_n (B_n B_nᵀ)`, turning a true descent direction into an ascent direction.
2. **Non-orthogonal `GL(r_k)` gradient-descent equivariance (`Sections/05-Analysis.tex:13-19`)**:
   Un-preconditioned gradient descent updates (`eq:iterates`) are equivariant under orthogonal
   transformations `(Q, R) ∈ O(r_1) × O(r_2)`, but fail equivariance under general non-orthogonal
   invertible transformations `(Q, R) ∈ GL(r_1) × GL(r_2)`.
3. **Omitted `σ_min ≤ 1` bound in Lemma 6 (`eq:b3`, `Sections/10-Appendix3.tex:78`)**:
   Even for `IsGroundTruthTucker F` and `IsAligned Fhat F` with `0 < ε_1 < 1` and
   `factorDist Fhat F ≤ ε_1 σ_min`, without `σ_min ≤ 1` the quantity `‖(X̌_1 - X̄_1) Σ_1⁻¹‖₂` can
   strictly exceed `3 ε_1 + 4 ε_1² σ_min + 2 ε_1³ σ_min²`.
4. **Sharp constant `√6` vs `4/3` and `2` in Lemma 2 (`lem:tentofac`,
   `Sections/06-Proof_Sketch.tex:32`, `Sections/10-Appendix3.tex:865`)**:
   For `IsGroundTruthTucker F` with `factorDist Fhat F < min 1 σ_min` and
   `factorDist Fhat F ≤ ε_1 σ_min`, `‖(X̂_1, X̂_2, X̂_1)·Ĝ - H‖_F` can strictly exceed both
   `(4/3)(1 + ε_1 σ_min)³ ζ dist(F, F̂)` and `2(1 + ε_1 σ_min)³ ζ dist(F, F̂)`.
5. **Omitted `dist < 1` bound in Lemma 8 (`lem:inf`, `Sections/10-Appendix3.tex:277`)**:
   When `σ_min > 1`, `factorDist Fhat F < σ_min` alone does not guarantee existence of optimal
   alignment matrices in `GL(r_1) × GL(r_2)`.
6. **Printed closed-form basis estimator (`eq:Qhat` / Algorithm 1 line 4,
   `Sections/04-Problem_Formulation.tex:91,123`)**:
   When `d < n` (the partial-observation regime), the printed closed-form `basisCoeffEst`
   (`fold₂(Ψ† C_(2)) ×₂ S†`) fails the normal equations of Eq. (7) (`eq:Qhat`) and violates Lemma 3
   (`lem:error`), whereas `basisCoeffLeastSquares` (`fold₂((Ψ S)† C_(2))`) solves Eq. (7)
   (`eq:Qhat`) globally and satisfies Lemma 3 (`SamplingError.lean`).
7. **Probability typo `δ` vs `1 - δ` in Lemma 5 (`lem:mat_approx`,
   `Sections/10-Appendix3.tex:18`)**:
   The printed statement claims `‖U_Sᵀ Ψᵀ Ψ H_{(2)}^⊥‖_F² ≤ ε₂ ‖H_{(2)}^⊥‖²` holds with
   probability `δ` instead of `1 - δ`; both spectral-norm and Frobenius-norm inequalities can have
   exact success probability strictly below `δ` (while still satisfying `≥ 1 - δ`).
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped Matrix.Norms.Frobenius

section Helpers

private lemma sum_fin1 (f : Fin 1 → ℝ) : (∑ i : Fin 1, f i) = f 0 :=
  Fin.sum_univ_one f

private lemma mul_fin1 (A B : Matrix (Fin 1) (Fin 1) ℝ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, sum_fin1]

private lemma mul_fin1_prod_left (A : Matrix (Fin 1) (Fin (1 * 1)) ℝ)
    (B : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ) :
    (A * B) 0 (0 : Fin (1 * 1)) =
      A 0 (0 : Fin (1 * 1)) * B (0 : Fin (1 * 1)) (0 : Fin (1 * 1)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (1 * 1))]
  · intro b _ hb
    exact absurd (Fin.eq_zero b) hb
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin (1 * 1))) h

private lemma mul_fin1_prod_right (A : Matrix (Fin 1) (Fin (1 * 1)) ℝ)
    (B : Matrix (Fin (1 * 1)) (Fin 1) ℝ) :
    (A * B) 0 0 = A 0 (0 : Fin (1 * 1)) * B (0 : Fin (1 * 1)) 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (1 * 1))]
  · intro b _ hb
    exact absurd (Fin.eq_zero b) hb
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin (1 * 1))) h

private lemma kron_fin1 (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    kronMat A B (0 : Fin (1 * 1)) (0 : Fin (1 * 1)) = A 0 0 * B 0 0 := by
  rw [kronMat_apply]
  have hp : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := Subsingleton.elim _ _
  rw [hp]

private lemma tucker_fin1 (G : Tensor3 1 1 1) (A B C : Matrix (Fin 1) (Fin 1) ℝ) :
    tuckerProd3 G A B C 0 0 0 = A 0 0 * B 0 0 * C 0 0 * G 0 0 0 := by
  rw [tuckerProd3_apply, sum_fin1, sum_fin1, sum_fin1]

private lemma mode2_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) (X : Tensor3 1 1 1) :
    mode2Prod M X 0 0 0 = M 0 0 * X 0 0 0 := by
  rw [mode2Prod_apply, sum_fin1]

private lemma unfold1_fin1 (X : Tensor3 1 1 1) : unfold1 X 0 (0 : Fin (1 * 1)) = X 0 0 0 := by
  rw [unfold1_apply]
  rfl

private lemma gradG_fin1 (Qhat : Tensor3 1 1 1) (S : Matrix (Fin 1) (Fin 1) ℝ)
    (C : Tensor3 1 1 1) (Lambda : Matrix (Fin 1) (Fin 1) ℝ) (alpha : ℝ)
    (G : Tensor3 1 1 1) (X₁ X₂ : Matrix (Fin 1) (Fin 1) ℝ) :
    gradG Qhat S C Lambda alpha G X₁ X₂ 0 0 0 =
      (-2 * alpha) * (X₁ 0 0 * X₂ 0 0 * X₁ 0 0 * (S 0 0 * Qhat 0 0 0)) +
        (-2 * (1 - alpha)) * (X₁ 0 0 * X₂ 0 0 * X₁ 0 0 * (Lambda 0 0 * C 0 0 0)) +
        2 * ((X₁ 0 0 * X₁ 0 0) * (X₂ 0 0 * X₂ 0 0) * (X₁ 0 0 * X₁ 0 0) * G 0 0 0) := by
  rw [gradG_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tucker_fin1, mode2_fin1,
    Matrix.transpose_apply, mul_fin1]

private lemma gradX1_fin1 (Qhat : Tensor3 1 1 1) (S : Matrix (Fin 1) (Fin 1) ℝ)
    (C : Tensor3 1 1 1) (Lambda : Matrix (Fin 1) (Fin 1) ℝ) (alpha : ℝ)
    (G : Tensor3 1 1 1) (X₁ X₂ : Matrix (Fin 1) (Fin 1) ℝ) :
    gradX1 Qhat S C Lambda alpha G X₁ X₂ 0 0 =
      (-2 * alpha) * ((S 0 0 * Qhat 0 0 0) * (G 0 0 0 * (X₁ 0 0 * X₂ 0 0))) +
        (-2 * (1 - alpha)) * ((Lambda 0 0 * C 0 0 0) * (G 0 0 0 * (X₁ 0 0 * X₂ 0 0))) +
        2 * (X₁ 0 0 * ((G 0 0 0 * (X₁ 0 0 * X₂ 0 0)) * (G 0 0 0 * (X₁ 0 0 * X₂ 0 0)))) := by
  rw [gradX1_def]
  dsimp only
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_fin1, mul_fin1_prod_left,
    mul_fin1_prod_right, unfold1_fin1, mode2_fin1, Matrix.transpose_apply, kron_fin1]

private lemma gl1_inv_entry (Q : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
    ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      ((Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ := by
  have h1 : (↑(Q * Q⁻¹) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  simp only [Units.val_mul, mul_fin1] at h1
  exact eq_inv_of_mul_eq_one_right h1

private lemma gl1_entry_ne_zero (Q : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
    (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := by
  intro h0
  have h1 : (↑(Q * Q⁻¹) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  simp only [Units.val_mul, mul_fin1, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma spectralNorm_one_fin1 :
    Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  refine le_antisymm (Matrix.isOrthonormalCols_one.spectralNorm_le_one) ?_
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hlin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e = e := by
    ext i; simp [Matrix.toEuclideanLin, e]
  have h := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) e
  rwa [hlin, he, mul_one] at h

private lemma spectralNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm M = |M 0 0| := by
  have hM : M = (M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  conv_lhs => rw [hM]
  rw [Matrix.spectralNorm_smul, spectralNorm_one_fin1, mul_one]

private lemma singularValue_fin1_scalar {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.diagonal (fun _ : Fin 1 ↦ c)).singularValue 0 = c := by
  rw [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa [Real.norm_eq_abs, abs_of_nonneg hc] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 1) ℝ)
      (fun _ : Fin 1 ↦ c) (Equiv.refl (Fin 1)) (fun _ _ _ ↦ le_rfl) ⟨0, Nat.zero_lt_one⟩

private lemma unfold1_fin1_tensor (F : FactorTriple 1 1 1 1) :
    unfold1 F.tensor = Matrix.diagonal (fun _ : Fin 1 ↦ F.tensor 0 0 0) := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.diagonal_apply_eq]
  exact unfold1_fin1 F.tensor

private lemma unfold2_fin1_tensor (F : FactorTriple 1 1 1 1) :
    unfold2 F.tensor = Matrix.diagonal (fun _ : Fin 1 ↦ F.tensor 0 0 0) := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.diagonal_apply_eq, unfold2_apply]
  rfl

private lemma isGroundTruthTucker_fin1_scalar {c : ℝ} (hc : 0 < c) :
    IsGroundTruthTucker (⟨1, 1, fun _ _ _ ↦ c⟩ : FactorTriple 1 1 1 1) := by
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ c⟩
  change IsGroundTruthTucker F
  have hten : F.tensor 0 0 0 = c := by
    rw [FactorTriple.tensor_def, symTuckerProd_def, tucker_fin1]
    simp [F]
  have hu1 : unfold1 F.tensor = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    rw [unfold1_fin1_tensor, hten]
  have hu2 : unfold2 F.tensor = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    rw [unfold2_fin1_tensor, hten]
  have hsv1 : (unfold1 F.tensor).singularValue 0 = c := by
    rw [hu1]; exact singularValue_fin1_scalar hc.le
  have hsv2 : (unfold2 F.tensor).singularValue 0 = c := by
    rw [hu2]; exact singularValue_fin1_scalar hc.le
  have hrk1 : (unfold1 F.tensor).rank = 1 := by
    have hpos : 0 < (unfold1 F.tensor).rank :=
      (Matrix.singularValue_pos_iff _ 0).mp (by rw [hsv1]; exact hc)
    have hle : (unfold1 F.tensor).rank ≤ 1 := by
      simpa using (unfold1 F.tensor).rank_le_height
    omega
  have hrk2 : (unfold2 F.tensor).rank = 1 := by
    have hpos : 0 < (unfold2 F.tensor).rank :=
      (Matrix.singularValue_pos_iff _ 0).mp (by rw [hsv2]; exact hc)
    have hle : (unfold2 F.tensor).rank ≤ 1 := by
      simpa using (unfold2 F.tensor).rank_le_height
    omega
  rw [isGroundTruthTucker_def]
  refine ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun _ _ _ ↦ rfl,
    hrk1, hrk2, ?_, ?_⟩
  · ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1_prod_right, unfold1_fin1, Matrix.transpose_apply,
      unfold1_fin1, Matrix.diagonal_apply_eq, Fin.val_zero, hsv1]
    simp [F]; ring
  · ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1_prod_right, unfold2_apply, Matrix.transpose_apply,
      unfold2_apply, Matrix.diagonal_apply_eq, Fin.val_zero, hsv2]
    simp [F]; ring

private lemma tensorSigmaMin_fin1_scalar {c : ℝ} (hc : 0 < c) :
    tensorSigmaMin (⟨1, 1, fun _ _ _ ↦ c⟩ : FactorTriple 1 1 1 1).tensor = c := by
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ c⟩
  change tensorSigmaMin F.tensor = c
  have hF := isGroundTruthTucker_fin1_scalar hc
  change IsGroundTruthTucker F at hF
  rw [isGroundTruthTucker_def] at hF
  have hten : F.tensor 0 0 0 = c := by
    rw [FactorTriple.tensor_def, symTuckerProd_def, tucker_fin1]; simp [F]
  have hsv1 : (unfold1 F.tensor).singularValue 0 = c := by
    rw [unfold1_fin1_tensor, hten]; exact singularValue_fin1_scalar hc.le
  have hsv2 : (unfold2 F.tensor).singularValue 0 = c := by
    rw [unfold2_fin1_tensor, hten]; exact singularValue_fin1_scalar hc.le
  rw [tensorSigmaMin_def, sigmaMinPos_def, sigmaMinPos_def, hF.2.2.2.1, hF.2.2.2.2.1]
  simp [hsv1, hsv2]

private lemma tensorSigmaMax_fin1_scalar {c : ℝ} (hc : 0 < c) :
    tensorSigmaMax (⟨1, 1, fun _ _ _ ↦ c⟩ : FactorTriple 1 1 1 1).tensor = c := by
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ c⟩
  have hten : F.tensor 0 0 0 = c := by
    rw [FactorTriple.tensor_def, symTuckerProd_def, tucker_fin1]; simp [F]
  have hs1 : Matrix.spectralNorm (unfold1 F.tensor) = c := by
    rw [unfold1_fin1_tensor, hten]
    have hm : Matrix.diagonal (fun _ : Fin 1 ↦ c) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hm, Matrix.spectralNorm_smul, spectralNorm_one_fin1, abs_of_pos hc, mul_one]
  have hs2 : Matrix.spectralNorm (unfold2 F.tensor) = c := by
    rw [unfold2_fin1_tensor, hten]
    have hm : Matrix.diagonal (fun _ : Fin 1 ↦ c) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hm, Matrix.spectralNorm_smul, spectralNorm_one_fin1, abs_of_pos hc, mul_one]
  rw [tensorSigmaMax_def, sigmaMax_def, sigmaMax_def, hs1, hs2, max_self]

private lemma tensorFrobInner_self_nonneg {I₁ I₂ I₃ : ℕ} (X : Tensor3 I₁ I₂ I₃) :
    0 ≤ tensorFrobInner X X := by
  rw [tensorFrobInner_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _

private lemma alignCostSq_fin1 (Fhat F : FactorTriple 1 1 1 1)
    (Q R : Matrix.GeneralLinearGroup (Fin 1) ℝ) :
    let q := (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    let r := (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    alignCostSq Fhat F Q R =
      (Fhat.X₁ 0 0 * q - F.X₁ 0 0) ^ 2 + (Fhat.X₂ 0 0 * r - F.X₂ 0 0) ^ 2 +
        (q⁻¹ * r⁻¹ * q⁻¹ * Fhat.G 0 0 0 - F.G 0 0 0) ^ 2 := by
  dsimp only
  rw [alignCostSq_def, groupActFactor_def]
  dsimp only
  have hn1 : ‖Fhat.X₁ * (Q : Matrix (Fin 1) (Fin 1) ℝ) - F.X₁‖ ^ 2 =
      (Fhat.X₁ 0 0 * (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - F.X₁ 0 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sum_fin1, sum_fin1]
    simp only [Matrix.sub_apply, mul_fin1]; ring
  have hn2 : ‖Fhat.X₂ * (R : Matrix (Fin 1) (Fin 1) ℝ) - F.X₂‖ ^ 2 =
      (Fhat.X₂ 0 0 * (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - F.X₂ 0 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sum_fin1, sum_fin1]
    simp only [Matrix.sub_apply, mul_fin1]; ring
  have hn3 : tensorFrobNorm (tuckerProd3 Fhat.G
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ)
      ((R⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ)
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) - F.G) ^ 2 =
      (((Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ * ((R : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ *
        ((Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ * Fhat.G 0 0 0 - F.G 0 0 0) ^ 2 := by
    rw [tensorFrobNorm_def, Real.sq_sqrt (tensorFrobInner_self_nonneg _),
      tensorFrobInner_def, sum_fin1, sum_fin1, sum_fin1]
    simp only [Pi.sub_apply, tucker_fin1, gl1_inv_entry]; ring
  rw [hn1, hn2, hn3]

end Helpers

section Note1FactorGradientSign

/-- Printed `∇_{X_1} f` with the erroneous `- 2 X_1 (B_1 B_1ᵀ)` sign from
`Sections/04-Problem_Formulation.tex:163`. -/
def printedGradX1 {m n d l r₁ r₂ : ℕ}
    (Qhat : Tensor3 m l m) (S : Matrix (Fin n) (Fin l) ℝ)
    (C : Tensor3 m d m) (Lambda : Matrix (Fin n) (Fin d) ℝ)
    (alpha : ℝ)
    (G : Tensor3 r₁ r₂ r₁)
    (X₁ : Matrix (Fin m) (Fin r₁) ℝ)
    (X₂ : Matrix (Fin n) (Fin r₂) ℝ) : Matrix (Fin m) (Fin r₁) ℝ :=
  let B₁ := unfold1 G * (kronMat X₁ X₂)ᵀ
  (-2 * alpha) • (unfold1 (mode2Prod S Qhat) * B₁ᵀ) +
    (-2 * (1 - alpha)) • (unfold1 (mode2Prod Lambda C) * B₁ᵀ) -
    (2 : ℝ) • (X₁ * (B₁ * B₁ᵀ))

/-- **Counterexample to printed `eq:grad_X` (`Sections/04-Problem_Formulation.tex:163`)**:
For `m = n = d = l = r_1 = r_2 = 1`, `Q̂ = 0`, `C = 0`, `α = 1/2`, `X_1 = [1]`, `X_2 = [1]`, and
`G_{0,0,0} = 1`, the true gradient `gradX1 = [2]` decreases `bmtaObjective` for step size
`η = 1/4` (from `1` to `1/16`), whereas the printed `- 2 X_1 (B_1 B_1ᵀ)` expression yields `[-2]`
and strictly increases `bmtaObjective` (from `1` to `81/16`). -/
theorem counterexample_gradX1_printed_sign :
    let zeroT : Tensor3 1 1 1 := fun _ _ _ ↦ 0
    let oneT : Tensor3 1 1 1 := fun _ _ _ ↦ 1
    let id1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 0 0 = 2 ∧
    printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 0 0 = -2 ∧
    gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 ≠
      printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 ∧
    bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT
        (id1 - (1 / 4 : ℝ) • gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1) id1 <
      bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 ∧
    bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 <
      bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT
        (id1 - (1 / 4 : ℝ) •
          printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1) id1 := by
  dsimp only
  let zeroT : Tensor3 1 1 1 := fun _ _ _ ↦ 0
  let oneT : Tensor3 1 1 1 := fun _ _ _ ↦ 1
  let id1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have htrue : gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 0 0 = 2 := by
    rw [gradX1_fin1]
    simp only [zeroT, oneT, id1, Matrix.one_apply_eq]
    norm_num
  have hprint : printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 0 0 = -2 := by
    unfold printedGradX1
    simp only [zeroT, oneT, id1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_fin1, mul_fin1_prod_left, mul_fin1_prod_right, unfold1_fin1, mode2_fin1,
      Matrix.transpose_apply, kron_fin1, Matrix.one_apply_eq]
    norm_num
  have hne : gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 ≠
      printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    linarith
  have hobj_eval : ∀ x : ℝ, bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT (x • id1) id1 = x ^ 4 :=
    fun x ↦ by
      rw [bmtaObjective_def, tensorFrobNorm_def, Real.sq_sqrt (tensorFrobInner_self_nonneg _),
        tensorFrobInner_def, sum_fin1, sum_fin1, sum_fin1]
      simp only [zeroT, oneT, id1, Pi.sub_apply, mode2_fin1, symTuckerProd_def, tucker_fin1,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
      ring
  have hx1 : id1 - (1 / 4 : ℝ) • gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 =
      (1 / 2 : ℝ) • id1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [id1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, htrue]
    norm_num
  have hx2 : id1 - (1 / 4 : ℝ) •
        printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 =
      (3 / 2 : ℝ) • id1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [id1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, hprint]
    norm_num
  have hobj_1 : bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 = 1 := by
    simpa only [one_smul, one_pow] using hobj_eval 1
  refine ⟨htrue, hprint, hne, ?_, ?_⟩
  · change bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT
      (id1 - (1 / 4 : ℝ) • gradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1) id1 <
      bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT id1 id1
    rw [hx1, hobj_eval, hobj_1]; norm_num
  · change bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT id1 id1 <
      bmtaObjective zeroT id1 zeroT id1 (1 / 2) oneT
        (id1 - (1 / 4 : ℝ) •
          printedGradX1 zeroT id1 zeroT id1 (1 / 2) oneT id1 id1) id1
    rw [hx2, hobj_1, hobj_eval]; norm_num

end Note1FactorGradientSign

section Note2NonOrthogonalGLEquivariance

/-- Invertible `1 × 1` scaling matrix `[2] ∈ GL(1, ℝ)` used to witness non-orthogonal `GL(r_k)`
behaviour. -/
noncomputable def scaleTwoGL1 : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
  Units.mk ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
      norm_num)
    (by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
      norm_num)

/-- **Counterexample to un-preconditioned `GL(r_k)` iterate equivariance
(`Sections/05-Analysis.tex:13-19`)**:
For `m = n = d = l = r_1 = r_2 = 1`, `Q = [2] ∈ GL(1, ℝ)` (non-orthogonal), `R = [1]`,
`Q̂ = 0`, `C = 0`, `α = 1/2`, `η = 1/4`, and `F = ([1], [1], 1)`, one un-preconditioned BMTA step
satisfies `(bmtaStep ... (groupActFactor Q R F)).X₁ 0 0 = -41 / 4` whereas
`(groupActFactor Q R (bmtaStep ... F)).X₁ 0 0 = 7 / 4`. -/
theorem counterexample_nonorthogonal_gl_equivariance :
    (bmtaStep (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (1 / 4)
      (groupActFactor scaleTwoGL1 (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
        ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
          fun _ _ _ ↦ 1⟩)).X₁ 0 0 = -41 / 4 ∧
    (groupActFactor scaleTwoGL1 (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
      (bmtaStep (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (1 / 4)
        ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
          fun _ _ _ ↦ 1⟩)).X₁ 0 0 = 7 / 4 ∧
    bmtaStep (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (1 / 4)
      (groupActFactor scaleTwoGL1 (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
        ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
          fun _ _ _ ↦ 1⟩) ≠
    groupActFactor scaleTwoGL1 (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
      (bmtaStep (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (1 / 4)
        ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
          fun _ _ _ ↦ 1⟩) := by
  have h1 :
      (bmtaStep (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (1 / 4)
        (groupActFactor scaleTwoGL1 (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
          ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
            fun _ _ _ ↦ 1⟩)).X₁ 0 0 = -41 / 4 := by
    rw [bmtaStep_def, groupActFactor_def]
    dsimp only [scaleTwoGL1, Inv.inv]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      gradX1_fin1, gradG_fin1, tucker_fin1, mul_fin1, Units.val_one, Matrix.one_apply_eq]
    norm_num
  have h2 :
      (groupActFactor scaleTwoGL1 (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
        (bmtaStep (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ _ _ ↦ (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) (1 / 4)
          ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
            fun _ _ _ ↦ 1⟩)).X₁ 0 0 = 7 / 4 := by
    rw [groupActFactor_def, bmtaStep_def]
    dsimp only [scaleTwoGL1]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      gradX1_fin1, gradG_fin1, mul_fin1, Matrix.one_apply_eq]
    norm_num
  refine ⟨h1, h2, ?_⟩
  intro heq
  have hX₁ := congrArg FactorTriple.X₁ heq
  have h00 := congrFun (congrFun hX₁ 0) 0
  linarith

end Note2NonOrthogonalGLEquivariance

section Note3SpecBoundLargeSigmaMin

/-- **Counterexample to Lemma 6 `eq:b3` (`Sections/10-Appendix3.tex:78`) when `σ_min > 1`**:
For `m = n = r_1 = r_2 = 1`, ground-truth `F = ([1], [1], 59999/100)` (`σ_min = 599.99 > 1`),
aligned `F̂ = ([4], [3], 600)`, and `ε_1 = 1/100 ∈ (0, 1)`, all hypotheses of Lemma 6 hold
(`IsGroundTruthTucker F`, `IsAligned F̂ F`, `factorDist F̂ F ≤ ε_1 σ_min`), yet
`‖(X̌_1 - X̄_1) Σ_1⁻¹‖₂ = 660001 / 59999 ≈ 11.0002` strictly exceeds
`3 ε_1 + 4 ε_1² σ_min + 2 ε_1³ σ_min² = 0.9899720002`. -/
theorem counterexample_spec_bound_b3_without_sigmaMin_le_one :
    let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 59999 / 100⟩
    let Fhat : FactorTriple 1 1 1 1 :=
      ⟨(4 : ℝ) • 1, (3 : ℝ) • 1, fun _ _ _ ↦ 600⟩
    let ε₁ : ℝ := 1 / 100
    IsGroundTruthTucker F ∧
    IsAligned Fhat F ∧
    0 < ε₁ ∧ ε₁ < 1 ∧
    1 < tensorSigmaMin F.tensor ∧
    factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor ∧
    3 * ε₁ + 4 * ε₁ ^ 2 * tensorSigmaMin F.tensor + 2 * ε₁ ^ 3 * tensorSigmaMin F.tensor ^ 2 <
      Matrix.spectralNorm ((xcheck1 Fhat - xbar1 F) * (sigmaMat1 F)⁻¹) := by
  dsimp only
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 59999 / 100⟩
  let Fhat : FactorTriple 1 1 1 1 :=
    ⟨(4 : ℝ) • 1, (3 : ℝ) • 1, fun _ _ _ ↦ 600⟩
  let ε₁ : ℝ := 1 / 100
  have hF : IsGroundTruthTucker F := isGroundTruthTucker_fin1_scalar (by norm_num)
  have hsmin : tensorSigmaMin F.tensor = 59999 / 100 := tensorSigmaMin_fin1_scalar (by norm_num)
  have hcost1 : alignCostSq Fhat F 1 1 = 130001 / 10000 := by
    rw [alignCostSq_fin1]
    simp [F, Fhat]
    norm_num
  have hcost_ge : ∀ (Q R : Matrix.GeneralLinearGroup (Fin 1) ℝ),
      130001 / 10000 ≤ alignCostSq Fhat F Q R := by
    intro Q R
    rw [alignCostSq_fin1]
    set q := (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    set r := (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    have hq_ne : q ≠ 0 := gl1_entry_ne_zero Q
    have hr_ne : r ≠ 0 := gl1_entry_ne_zero R
    simp only [F, Fhat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    by_cases hr_pos : 0 < r
    · set a := |q|
      have ha_pos : 0 < a := abs_pos.mpr hq_ne
      have ha_sq : a ^ 2 = q ^ 2 := sq_abs q
      have hq_le_a : q ≤ a := le_abs_self q
      have h4q : (4 * a - 1) ^ 2 ≤ (4 * q - 1) ^ 2 := by
        have hid : (4 * q - 1) ^ 2 - (4 * a - 1) ^ 2 = 8 * (a - q) := by linarith [ha_sq]
        linarith
      have hqt_eq : q⁻¹ * r⁻¹ * q⁻¹ = (a ^ 2 * r)⁻¹ := by
        have hq2 : q * q = a * a := by linarith [sq q, sq a, ha_sq]
        field_simp [hq_ne, hr_ne, ha_pos.ne']
        nlinarith [hq2]
      have hid : (4 * a - 1) ^ 2 + (3 * r - 1) ^ 2 +
          ((a ^ 2 * r)⁻¹ * 600 - 59999 / 100) ^ 2 - 130001 / 10000 =
          16 * (a - 1) ^ 2 + 9 * (r - 1) ^ 2 + 360000 * ((a ^ 2 * r)⁻¹ - 1) ^ 2 +
          12 * ((a * r - 1) ^ 2 / (a ^ 2 * r) + 2 * (a - 1) ^ 2 / a) := by
        field_simp [ha_pos.ne', hr_pos.ne']
        ring
      have hrhs : 0 ≤ 16 * (a - 1) ^ 2 + 9 * (r - 1) ^ 2 +
          360000 * ((a ^ 2 * r)⁻¹ - 1) ^ 2 +
          12 * ((a * r - 1) ^ 2 / (a ^ 2 * r) + 2 * (a - 1) ^ 2 / a) := by
        positivity
      rw [hqt_eq]
      linarith
    · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr_ne
      have hinv_neg : q⁻¹ * r⁻¹ * q⁻¹ < 0 := by
        have h1 : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
        have h2 : q⁻¹ * r⁻¹ * q⁻¹ = (q ^ 2 * r)⁻¹ := by field_simp [hq_ne, hr_ne]
        rw [h2, inv_lt_zero]
        exact mul_neg_of_pos_of_neg h1 hr_neg
      have hterm : (130001 / 10000 : ℝ) < (q⁻¹ * r⁻¹ * q⁻¹ * 600 - 59999 / 100) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (4 * q - 1), sq_nonneg (3 * r - 1)]
  have halign : IsAligned Fhat F := by
    rw [isAligned_def, hcost1]
    refine le_antisymm ?_ ?_
    · exact hcost1 ▸ factorDistSq_le_alignCostSq Fhat F 1 1
    · rw [factorDistSq_def]
      refine le_csInf ⟨alignCostSq Fhat F 1 1, 1, 1, rfl⟩ ?_
      rintro v ⟨Q, R, rfl⟩
      exact hcost_ge Q R
  have hdistSq : factorDistSq Fhat F = 130001 / 10000 := by
    rw [isAligned_def] at halign; rw [halign, hcost1]
  have hdist_le : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor := by
    rw [factorDist_def, hdistSq, hsmin]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [ε₁]
  have hsig1_inv : ((sigmaMat1 F)⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 100 / 59999 := by
    have hsig00 : sigmaMat1 F 0 0 = 59999 / 100 := by
      have hten : F.tensor 0 0 0 = 59999 / 100 := by
        rw [FactorTriple.tensor_def, symTuckerProd_def, tucker_fin1]; simp [F]
      rw [sigmaMat1_def, Matrix.diagonal_apply_eq, unfold1_fin1_tensor, hten]
      exact singularValue_fin1_scalar (by norm_num)
    have hinv : (sigmaMat1 F)⁻¹ = (100 / 59999 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, hsig00]
      norm_num
    rw [hinv, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  have hspec : Matrix.spectralNorm ((xcheck1 Fhat - xbar1 F) * (sigmaMat1 F)⁻¹) =
      660001 / 59999 := by
    rw [spectralNorm_fin1, mul_fin1, Matrix.sub_apply, xcheck1_def, xbar1_def,
      mul_fin1_prod_right, mul_fin1_prod_right, kron_fin1, kron_fin1, Matrix.transpose_apply,
      Matrix.transpose_apply, unfold1_fin1, unfold1_fin1, hsig1_inv]
    simp only [F, Fhat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    norm_num
  refine ⟨hF, halign, by norm_num, by norm_num, ?_, hdist_le, ?_⟩
  · change 1 < tensorSigmaMin F.tensor; rw [hsmin]; norm_num
  · change 3 * ε₁ + 4 * ε₁ ^ 2 * tensorSigmaMin F.tensor +
        2 * ε₁ ^ 3 * tensorSigmaMin F.tensor ^ 2 <
        Matrix.spectralNorm ((xcheck1 Fhat - xbar1 F) * (sigmaMat1 F)⁻¹)
    rw [hsmin, hspec]; norm_num [ε₁]

end Note3SpecBoundLargeSigmaMin

section Note4TenToFacConstant

/-- **Counterexample to Lemma 2 `4/3` constant (`lem:tentofac`, `Sections/06-Proof_Sketch.tex:32`,
`Sections/10-Appendix3.tex:865`)**:
For `m = n = r_1 = r_2 = 1`, `F = ([1], [1], 1)` (`IsGroundTruthTucker F`, `σ_min = ζ = 1`),
`F̂ = ([101/100], [1], 1)`, and `ε_1 = 1/100`, all corrected Lemma 2 hypotheses hold
(`factorDist F̂ F < min 1 σ_min` and `factorDist F̂ F ≤ ε_1 σ_min`), yet
`‖(X̂_1, X̂_2, X̂_1)·Ĝ - H‖_F = 201/10000` strictly exceeds
`(4/3)(1 + ε_1 σ_min)³ ζ · factorDist F̂ F`. -/
theorem counterexample_tentofac_constant_four_thirds :
    let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 1⟩
    let Fhat : FactorTriple 1 1 1 1 := ⟨(101 / 100 : ℝ) • 1, 1, fun _ _ _ ↦ 1⟩
    let ε₁ : ℝ := 1 / 100
    IsGroundTruthTucker F ∧
    factorDist Fhat F < min 1 (tensorSigmaMin F.tensor) ∧
    factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor ∧
    (4 / 3 : ℝ) * (1 + ε₁ * tensorSigmaMin F.tensor) ^ 3 * max (tensorSigmaMax F.tensor) 1 *
      factorDist Fhat F < tensorFrobNorm (Fhat.tensor - F.tensor) := by
  dsimp only
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 1⟩
  let Fhat : FactorTriple 1 1 1 1 := ⟨(101 / 100 : ℝ) • 1, 1, fun _ _ _ ↦ 1⟩
  let ε₁ : ℝ := 1 / 100
  have hF : IsGroundTruthTucker F := isGroundTruthTucker_fin1_scalar zero_lt_one
  have hsmin : tensorSigmaMin F.tensor = 1 := tensorSigmaMin_fin1_scalar zero_lt_one
  have hsmax : tensorSigmaMax F.tensor = 1 := tensorSigmaMax_fin1_scalar zero_lt_one
  have hdist_le : factorDist Fhat F ≤ 1 / 100 := by
    rw [factorDist_def]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (factorDistSq_nonneg Fhat F)]
    refine (factorDistSq_le_alignCostSq Fhat F 1 1).trans_eq ?_
    rw [alignCostSq_fin1]
    simp [F, Fhat]
    norm_num
  have hnorm : tensorFrobNorm (Fhat.tensor - F.tensor) = 201 / 10000 := by
    rw [tensorFrobNorm_def, tensorFrobInner_def, sum_fin1, sum_fin1, sum_fin1]
    simp only [F, Fhat, Pi.sub_apply, FactorTriple.tensor_def, symTuckerProd_def, tucker_fin1,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [← sq, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hF, ?_, ?_, ?_⟩
  · change factorDist Fhat F < min 1 (tensorSigmaMin F.tensor)
    rw [hsmin, min_self]; exact hdist_le.trans_lt (by norm_num)
  · change factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor
    rw [hsmin]; dsimp only [ε₁]; linarith
  · change (4 / 3 : ℝ) * (1 + ε₁ * tensorSigmaMin F.tensor) ^ 3 *
        max (tensorSigmaMax F.tensor) 1 * factorDist Fhat F <
        tensorFrobNorm (Fhat.tensor - F.tensor)
    rw [hsmin, hsmax, hnorm, max_self]; dsimp only [ε₁]; norm_num; linarith

/-- **Counterexample to Lemma 2 `2` constant (`lem:tentofac`)**:
Even replacing `4/3` by `2`, at `F = ([1], [1], 1)`, `F̂ = ([1002/1000], [1001/1000], 1001/1000)`,
and `ε_1 = 1/100`, we have `factorDist F̂ F ≤ √6 / 1000 < ε_1 σ_min`, while
`‖F̂.tensor - F.tensor‖_F > 2 (1 + ε_1 σ_min)³ ζ · factorDist F̂ F` (since the sharp leading
factor is `√6 > 2`). -/
theorem counterexample_tentofac_constant_two :
    let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 1⟩
    let Fhat : FactorTriple 1 1 1 1 :=
      ⟨(1002 / 1000 : ℝ) • 1, (1001 / 1000 : ℝ) • 1, fun _ _ _ ↦ 1001 / 1000⟩
    let ε₁ : ℝ := 1 / 100
    IsGroundTruthTucker F ∧
    factorDist Fhat F < min 1 (tensorSigmaMin F.tensor) ∧
    factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor ∧
    2 * (1 + ε₁ * tensorSigmaMin F.tensor) ^ 3 * max (tensorSigmaMax F.tensor) 1 *
      factorDist Fhat F < tensorFrobNorm (Fhat.tensor - F.tensor) := by
  dsimp only
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 1⟩
  let Fhat : FactorTriple 1 1 1 1 :=
    ⟨(1002 / 1000 : ℝ) • 1, (1001 / 1000 : ℝ) • 1, fun _ _ _ ↦ 1001 / 1000⟩
  let ε₁ : ℝ := 1 / 100
  have hF : IsGroundTruthTucker F := isGroundTruthTucker_fin1_scalar zero_lt_one
  have hsmin : tensorSigmaMin F.tensor = 1 := tensorSigmaMin_fin1_scalar zero_lt_one
  have hsmax : tensorSigmaMax F.tensor = 1 := tensorSigmaMax_fin1_scalar zero_lt_one
  have hdistSq_le : factorDist Fhat F ^ 2 ≤ 6 / 1000000 := by
    rw [factorDist_def, Real.sq_sqrt (factorDistSq_nonneg Fhat F)]
    refine (factorDistSq_le_alignCostSq Fhat F 1 1).trans_eq ?_
    rw [alignCostSq_fin1]
    simp [F, Fhat]
    norm_num
  have hdist_lt : factorDist Fhat F < 1 / 100 := by
    have hsq : factorDist Fhat F ^ 2 < (1 / 100 : ℝ) ^ 2 := by linarith
    exact (sq_lt_sq₀ (factorDist_nonneg Fhat F) (by norm_num)).mp hsq
  have hnorm : 6 / 1000 < tensorFrobNorm (Fhat.tensor - F.tensor) := by
    rw [tensorFrobNorm_def, tensorFrobInner_def, sum_fin1, sum_fin1, sum_fin1]
    simp only [F, Fhat, Pi.sub_apply, FactorTriple.tensor_def, symTuckerProd_def, tucker_fin1,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [← sq, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hF, ?_, ?_, ?_⟩
  · change factorDist Fhat F < min 1 (tensorSigmaMin F.tensor)
    rw [hsmin, min_self]; exact hdist_lt.trans (by norm_num)
  · change factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor
    rw [hsmin]; dsimp only [ε₁]; linarith
  · change 2 * (1 + ε₁ * tensorSigmaMin F.tensor) ^ 3 * max (tensorSigmaMax F.tensor) 1 *
        factorDist Fhat F < tensorFrobNorm (Fhat.tensor - F.tensor)
    rw [hsmin, hsmax, max_self]
    have hcoeff : 0 ≤ 2 * (1 + (1 / 100 : ℝ) * 1) ^ 3 * 1 := by positivity
    have hlhs_sq :
        (2 * (1 + (1 / 100 : ℝ) * 1) ^ 3 * 1 * factorDist Fhat F) ^ 2 <
          (6 / 1000 : ℝ) ^ 2 := by
      rw [mul_pow]
      have hpow : (2 * (1 + (1 / 100 : ℝ) * 1) ^ 3 * 1) ^ 2 * factorDist Fhat F ^ 2 ≤
          (2 * (1 + (1 / 100 : ℝ) * 1) ^ 3 * 1) ^ 2 * (6 / 1000000) :=
        mul_le_mul_of_nonneg_left hdistSq_le (sq_nonneg _)
      have hnum : (2 * (1 + (1 / 100 : ℝ) * 1) ^ 3 * 1) ^ 2 * (6 / 1000000) <
          (6 / 1000 : ℝ) ^ 2 := by
        norm_num
      linarith
    have hlhs_lt : 2 * (1 + (1 / 100 : ℝ) * 1) ^ 3 * 1 * factorDist Fhat F < 6 / 1000 :=
      (sq_lt_sq₀ (mul_nonneg hcoeff (factorDist_nonneg Fhat F)) (by norm_num)).mp hlhs_sq
    dsimp only [ε₁]
    exact hlhs_lt.trans hnorm

end Note4TenToFacConstant

section Note5InfWithoutDistLtOne

/-- **Counterexample to Lemma 8 (`lem:inf`, `Sections/10-Appendix3.tex:277`) without `dist < 1`**:
For `m = n = r_1 = r_2 = 1`, ground-truth `F = ([1], [1], 2)` (`IsGroundTruthTucker F` with
`σ_min = 2 > 1`), and `F̂ = ([0], [1], -1)`, we have `factorDistSq F̂ F = 2` so
`factorDist F̂ F = √2 < 2 = σ_min`, yet every `(Q, R) ∈ GL(1) × GL(1)` satisfies
`alignCostSq F̂ F Q R > 2`. Consequently, the infimum defining `factorDistSq F̂ F` is not
attained by any `(Q, R) ∈ GL(1) × GL(1)`. -/
theorem counterexample_inf_without_dist_lt_one :
    let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 2⟩
    let Fhat : FactorTriple 1 1 1 1 := ⟨0, 1, fun _ _ _ ↦ -1⟩
    IsGroundTruthTucker F ∧
    factorDist Fhat F < tensorSigmaMin F.tensor ∧
    factorDistSq Fhat F = 2 ∧
    (∀ (Q : Matrix.GeneralLinearGroup (Fin 1) ℝ) (R : Matrix.GeneralLinearGroup (Fin 1) ℝ),
      2 < alignCostSq Fhat F Q R) ∧
    ¬ ∃ (Q : Matrix.GeneralLinearGroup (Fin 1) ℝ) (R : Matrix.GeneralLinearGroup (Fin 1) ℝ),
      IsAligned (groupActFactor Q R Fhat) F := by
  dsimp only
  let F : FactorTriple 1 1 1 1 := ⟨1, 1, fun _ _ _ ↦ 2⟩
  let Fhat : FactorTriple 1 1 1 1 := ⟨0, 1, fun _ _ _ ↦ -1⟩
  have hF : IsGroundTruthTucker F := isGroundTruthTucker_fin1_scalar (by norm_num)
  have hsmin : tensorSigmaMin F.tensor = 2 := tensorSigmaMin_fin1_scalar (by norm_num)
  have hstrict : ∀ (Q : Matrix.GeneralLinearGroup (Fin 1) ℝ)
      (R : Matrix.GeneralLinearGroup (Fin 1) ℝ), 2 < alignCostSq Fhat F Q R := by
    intro Q R
    rw [alignCostSq_fin1]
    set q := (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    set r := (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    have hq_ne : q ≠ 0 := gl1_entry_ne_zero Q
    have hr_ne : r ≠ 0 := gl1_entry_ne_zero R
    simp only [F, Fhat, Matrix.zero_apply, zero_mul, zero_sub, neg_sq, one_pow,
      Matrix.one_apply_eq, one_mul, mul_neg, mul_one]
    by_cases hr_pos : 0 < r
    · have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
      have hinv_eq : q⁻¹ * r⁻¹ * q⁻¹ = (q ^ 2 * r)⁻¹ := by field_simp [hq_ne, hr_ne]
      have hpos : 0 < q⁻¹ * r⁻¹ * q⁻¹ := by rw [hinv_eq, inv_pos]; exact mul_pos hq2 hr_pos
      nlinarith [sq_nonneg (r - 1)]
    · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr_ne
      nlinarith [sq_nonneg (-(q⁻¹ * r⁻¹ * q⁻¹) - 2)]
  have hdistSq_ge : 2 ≤ factorDistSq Fhat F := by
    rw [factorDistSq_def]
    refine le_csInf ⟨alignCostSq Fhat F 1 1, 1, 1, rfl⟩ ?_
    rintro v ⟨Q, R, rfl⟩
    exact (hstrict Q R).le
  have hdistSq_le : factorDistSq Fhat F ≤ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let rm : Matrix (Fin 1) (Fin 1) ℝ := (-(1 / ((k : ℝ) + 1))) • 1
    let R : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
      Units.mk rm ((-( (k : ℝ) + 1)) • 1)
        (by
          ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1]
          simp [rm, Matrix.one_apply_eq]
          field_simp [hk_pos.ne']
          ring)
        (by
          ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1]
          simp [rm, Matrix.one_apply_eq]
          field_simp [hk_pos.ne']
          ring)
    let s : ℝ := Real.sqrt (((k : ℝ) + 1) / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    let Q : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
      Units.mk (s • 1) (s⁻¹ • 1)
        (by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1]; simp [hs_pos.ne'])
        (by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, mul_fin1]; simp [hs_pos.ne'])
    have hcost_val : alignCostSq Fhat F Q R =
        2 + 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [alignCostSq_fin1]
      have hq00 : (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = s := by simp [Q]
      have hr00 : (R : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -(1 / ((k : ℝ) + 1)) := by simp [R, rm]
      have hs2 : s ^ 2 = ((k : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
      have hzero : (s⁻¹ * (-(1 / ((k : ℝ) + 1)))⁻¹ * s⁻¹ * (-1 : ℝ) - 2) = 0 := by
        have hss : s * s = ((k : ℝ) + 1) / 2 := by linarith [sq s, hs2]
        field_simp [hs_pos.ne', hk_pos.ne']
        nlinarith [hss]
      simp only [F, Fhat, hq00, hr00, Matrix.zero_apply, zero_mul, zero_sub, neg_sq, one_pow,
        Matrix.one_apply_eq, one_mul, mul_neg, mul_one]
      rw [show -(s⁻¹ * (-(1 / ((k : ℝ) + 1)))⁻¹ * s⁻¹) - 2 =
        s⁻¹ * (-(1 / ((k : ℝ) + 1)))⁻¹ * s⁻¹ * (-1 : ℝ) - 2 by ring, hzero]
      field_simp [hk_pos.ne']
      ring
    have hsmall : 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) ^ 2 ≤ ε := by
      have hk1 : (3 / ε) < (k : ℝ) + 1 := by linarith
      have h3 : 3 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ hk_pos).mpr <| by
        have := (div_lt_iff₀ hε).mp hk1; linarith
      have hsq : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
        gcongr
        nlinarith
      have hsum : 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 3 / ((k : ℝ) + 1) := by ring
      linarith
    exact (factorDistSq_le_alignCostSq Fhat F Q R).trans (by linarith [hcost_val])
  have hdistSq : factorDistSq Fhat F = 2 := le_antisymm hdistSq_le hdistSq_ge
  have hdist_lt : factorDist Fhat F < tensorSigmaMin F.tensor := by
    rw [hsmin, factorDist_def, hdistSq, Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hF, hdist_lt, hdistSq, hstrict, ?_⟩
  rintro ⟨Q, R, halign⟩
  change IsAligned (groupActFactor Q R Fhat) F at halign
  rw [isAligned_def, factorDist_groupActFactor,
    show alignCostSq (groupActFactor Q R Fhat) F 1 1 = alignCostSq Fhat F Q R by
      rw [alignCostSq_def, alignCostSq_def, groupActFactor_one_one],
    hdistSq] at halign
  exact (hstrict Q R).ne halign

end Note5InfWithoutDistLtOne

section Note6BasisCoeffPartialSampling

private lemma frobenius_norm_sq_eq_sum_sq_cx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma isHermitian_real_of_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : Aᵀ = A) : A.IsHermitian := by
  rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

/-- **Counterexample to printed closed-form `basisCoeffEst`
(`Sections/04-Problem_Formulation.tex:91,123`)**:
For `m = 1, n = 2, d = 1, l = 1`, `S = U_S = [1/√2; 1/√2]`, `Ω = {0}` (`d = 1 < 2 = n`), and
`H ≡ 1`, all standing assumptions of Eq. (7) and Lemma 3 (`lem:error`) hold with
`σ_min²(Ψ U_S) = 1 ≥ 1/√2` and `κ = 1`, yet `basisCoeffEst` fails the normal equations of
Eq. (7) (`eq:Qhat`), achieves strictly worse objective than `basisCoeffLeastSquares`, and violates
Lemma 3 (`1/2 > 0`) for every `ε₂ ≥ 0`. -/
theorem counterexample_basisCoeffEst_partial_sampling :
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
    let U_S : Matrix (Fin 2) (Fin 1) ℝ := S
    let Sigma_S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V_S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Tensor3 1 2 1 := fun _ _ _ ↦ 1
    let Ω : Finset (Fin 2) := {0}
    let e : Fin 1 ≃ Ω :=
      { toFun := fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩
        invFun := fun _ ↦ 0
        left_inv := fun i ↦ (Fin.eq_zero i).symm
        right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
    let Psi := rescaledSliceSamplingMatrix Ω e
    let C := sampledLateralSlices H Psi
    let Qhat := basisCoeffEst C Psi S
    let Qls := basisCoeffLeastSquares C Psi S
    S = U_S * Sigma_S * V_Sᵀ ∧
    U_S.IsOrthonormalCols ∧
    V_S.IsOrthonormalCols ∧
    IsUnit Sigma_S ∧
    1 / Real.sqrt 2 ≤ (Matrix.singularValue (Psi * U_S) (1 - 1)) ^ 2 ∧
    (1 : ℝ) * ‖unfold2 H‖ = ‖U_S * U_Sᵀ * unfold2 H‖ ∧
    (Psi * S)ᵀ * (Psi * S * unfold2 Qhat - unfold2 C) ≠ 0 ∧
    (Psi * S)ᵀ * (Psi * S * unfold2 Qls - unfold2 C) = 0 ∧
    ‖unfold2 C - Psi * unfold2 (mode2Prod S Qls)‖ ^ 2 <
      ‖unfold2 C - Psi * unfold2 (mode2Prod S Qhat)‖ ^ 2 ∧
    Qhat ≠ Qls ∧
    ∀ ε₂ : ℝ, 0 ≤ ε₂ →
      (1 + 2 * ε₂) * ((1 : ℝ)⁻¹ ^ 2 - 1) *
        sigmaMax (S.pinv * unfold2 H) ^ 2 * ‖S‖ ^ 2 <
      tensorFrobNorm (mode2Prod S Qhat - H) ^ 2 := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
  let H : Tensor3 1 2 1 := fun _ _ _ ↦ 1
  let Ω : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ Ω :=
    { toFun := fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ (Fin.eq_zero i).symm
      right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  let Psi := rescaledSliceSamplingMatrix Ω e
  let C := sampledLateralSlices H Psi
  let Qhat := basisCoeffEst C Psi S
  let Qls := basisCoeffLeastSquares C Psi S
  have hs2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  have hS0 : S 0 0 = (Real.sqrt 2)⁻¹ := by simp [S]
  have hS1 : S 1 0 = (Real.sqrt 2)⁻¹ := by simp [S]
  have hStS : Sᵀ * S = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, hS0, hS1, hs2_inv, Matrix.one_apply_eq]
    norm_num
  have hS_orth : S.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hStS
  have hSpinv : S.pinv = Sᵀ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hStS, Matrix.mul_one]
    · rw [hStS, Matrix.one_mul]
    · exact isHermitian_real_of_transpose_eq
        (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
    · rw [hStS]; exact isHermitian_real_of_transpose_eq Matrix.transpose_one
  have hP0 : Psi 0 0 = Real.sqrt 2 := by
    simp [Psi, rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, e]
  have hP1 : Psi 0 1 = 0 := by
    simp [Psi, rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, e]
  have hPsi_mul : Psi * ((1 / 2 : ℝ) • Psiᵀ) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.transpose_apply, Matrix.transpose_apply, hP0, hP1, Matrix.one_apply_eq]
    rw [mul_left_comm, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hPsi_pinv : Psi.pinv = (1 / 2 : ℝ) • Psiᵀ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPsi_mul, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hPsi_mul, Matrix.mul_one]
    · rw [hPsi_mul]; exact isHermitian_real_of_transpose_eq Matrix.transpose_one
    · refine isHermitian_real_of_transpose_eq ?_
      rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose,
        Matrix.smul_mul, Matrix.mul_smul]
  have hPsiS : Psi * S = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Psi, rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, e, Ω, S]
  have hPsiS_sv : (Matrix.singularValue (Psi * S) (1 - 1)) ^ 2 = 1 := by
    rw [hPsiS, Nat.sub_self, Matrix.singularValue_zero_eq_spectralNorm, spectralNorm_one_fin1,
      one_pow]
  have hC_unf : unfold2 C = Matrix.of ![![Real.sqrt 2]] := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [show C = sampledLateralSlices H Psi from rfl, sampledLateralSlices_def, unfold2_fold2,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [Psi, rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, e, Ω, H, unfold2_apply]
  have hQhat_unf : unfold2 Qhat = Matrix.of ![![1 / Real.sqrt 2]] := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Qhat, basisCoeffEst_def, unfold2_mode2Prod, unfold2_fold2, hSpinv, hPsi_pinv,
      hC_unf]
    simp only [Matrix.smul_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, S, Psi,
      rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, e, Ω, Matrix.of_apply]
    simp
  have hQls_unf : unfold2 Qls = Matrix.of ![![Real.sqrt 2]] := by
    rw [show Qls = basisCoeffLeastSquares C Psi S from rfl, basisCoeffLeastSquares_def,
      unfold2_fold2, hPsiS, Matrix.pinv_one, Matrix.one_mul, hC_unf]
  have hκ : (1 : ℝ) * ‖unfold2 H‖ = ‖S * Sᵀ * unfold2 H‖ := by
    rw [one_mul]; congr 1
    ext i j
    rw [Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;>
      simp [Matrix.mul_apply, S, H, unfold2_apply, hs2_inv] <;> norm_num
  have hNhat : (Psi * S)ᵀ * (Psi * S * unfold2 Qhat - unfold2 C) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hPsiS, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, Matrix.sub_apply, hQhat_unf,
      hC_unf, Matrix.zero_apply] at h00
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h00
    have hlt : (1 : ℝ) / Real.sqrt 2 < Real.sqrt 2 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
      norm_num
    linarith
  have hNls : (Psi * S)ᵀ * (Psi * S * unfold2 Qls - unfold2 C) = 0 := by
    rw [hPsiS, Matrix.one_mul, hQls_unf, hC_unf, sub_self, Matrix.mul_zero]
  have hobj_ls : ‖unfold2 C - Psi * unfold2 (mode2Prod S Qls)‖ ^ 2 = 0 := by
    rw [unfold2_mode2Prod, hQls_unf, ← hC_unf, ← Matrix.mul_assoc, hPsiS, Matrix.one_mul,
      sub_self, norm_zero, zero_pow two_ne_zero]
  have hobj_hat : ‖unfold2 C - Psi * unfold2 (mode2Prod S Qhat)‖ ^ 2 = 1 / 2 := by
    rw [unfold2_mode2Prod, ← Matrix.mul_assoc, hPsiS, Matrix.one_mul,
      frobenius_norm_sq_eq_sum_sq_cx, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.sub_apply, hC_unf, hQhat_unf, Matrix.of_apply, Matrix.cons_val_zero]
    have hsub : Real.sqrt 2 - 1 / Real.sqrt 2 = 1 / Real.sqrt 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
      rw [Real.sq_sqrt zero_le_two]; norm_num
    rw [hsub, sq, one_div, hs2_inv]
  have hneq : Qhat ≠ Qls := by
    intro heq
    have h00 := congrArg (fun X ↦ unfold2 X 0 0) heq
    rw [hQhat_unf, hQls_unf] at h00
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h00
    have hlt : (1 : ℝ) / Real.sqrt 2 < Real.sqrt 2 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
      norm_num
    linarith
  have herr_hat : tensorFrobNorm (mode2Prod S Qhat - H) ^ 2 = 1 / 2 := by
    rw [tensorFrobNorm_eq_frobeniusNorm_unfold2]
    have hunf_sub : unfold2 (mode2Prod S Qhat - H) = unfold2 (mode2Prod S Qhat) - unfold2 H := by
      ext i col; simp only [unfold2_apply, Matrix.sub_apply]; rfl
    have hQ0 : unfold2 Qhat (0 : Fin 1) (0 : Fin (1 * 1)) = (Real.sqrt 2)⁻¹ := by
      rw [hQhat_unf]; simp
    have hH0 : unfold2 H 0 (0 : Fin (1 * 1)) = 1 := by rw [unfold2_apply]
    have hH1 : unfold2 H 1 (0 : Fin (1 * 1)) = 1 := by rw [unfold2_apply]
    rw [hunf_sub, unfold2_mode2Prod, frobenius_norm_sq_eq_sum_sq_cx, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue]
    rw [hS0, hS1, hQ0, hH0, hH1, hs2_inv]
    norm_num
  refine ⟨by simp, hS_orth, Matrix.isOrthonormalCols_one, isUnit_one, ?_, hκ, hNhat, hNls,
    ?_, hneq, ?_⟩
  · rw [hPsiS_sv]
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [hobj_ls, hobj_hat]; norm_num
  · intro ε₂ _
    rw [herr_hat, inv_one, one_pow, sub_self, mul_zero, zero_mul, zero_mul]
    norm_num

end Note6BasisCoeffPartialSampling

section Note7Lemma2ProbDelta

private lemma eval_sketch_fin6_singleton {Ω : Finset (Fin 6)}
    (e : Fin 1 ≃ Ω) (k : Fin 6) (hk : Ω = {k})
    (U_S H₂ : Matrix (Fin 6) (Fin 1) ℝ) :
    let Psi := rescaledSliceSamplingMatrix Ω e
    (U_Sᵀ * (Psiᵀ * Psi) * H₂) 0 0 = 6 * U_S k 0 * H₂ k 0 := by
  dsimp only
  have hek : (e 0).1 = k := by
    have hm : (e 0).1 ∈ ({k} : Finset (Fin 6)) := hk ▸ (e 0).2
    exact Finset.mem_singleton.mp hm
  have hPsip : ∀ j : Fin 6, rescaledSliceSamplingMatrix Ω e 0 j =
      if k = j then Real.sqrt 6 else 0 := fun j ↦ by
    rw [rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, hek]
    simp [Nat.cast_ofNat]
  have hPtP : (rescaledSliceSamplingMatrix Ω e)ᵀ * rescaledSliceSamplingMatrix Ω e =
      Matrix.of fun i j ↦ if i = k ∧ j = k then (6 : ℝ) else 0 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.transpose_apply, hPsip, Matrix.of_apply]
    by_cases hi : i = k <;> by_cases hy : j = k
    · subst hi; subst hy; simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    · have hy' : k ≠ j := fun h ↦ hy h.symm; simp [hi, hy, hy']
    · have hi' : k ≠ i := fun h ↦ hi h.symm; simp [hi, hy, hi']
    · have hi' : k ≠ i := fun h ↦ hi h.symm
      have hy' : k ≠ j := fun h ↦ hy h.symm
      simp [hi, hy, hi', hy']
  rw [hPtP, Matrix.mul_apply]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [Matrix.transpose_apply, Matrix.of_apply, and_self, ↓reduceIte]; ring
    · intro i _ hi; simp [Matrix.of_apply, hi]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  · intro x _ hx
    have h0 : (U_Sᵀ * Matrix.of fun i j ↦ if i = k ∧ j = k then (6 : ℝ) else 0) 0 x = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Matrix.of_apply, hx]
    rw [h0, zero_mul]
  · intro hk'; exact absurd (Finset.mem_univ k) hk'

private lemma prob_lt_four_fifths_fin6 (U_S H₂ Hp : Matrix (Fin 6) (Fin 1) ℝ) (B : ℝ)
    (hHp : Hp = H₂)
    (hfail_eq0 : (6 * U_S 0 0 * H₂ 0 0) ^ 2 > 8 * B)
    (hfail_eq1 : (6 * U_S 1 0 * H₂ 1 0) ^ 2 > 8 * B)
    (e : ∀ Ω : Finset (Fin 6),
      Ω ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1 → (Fin 1 ≃ Ω)) :
    (((((Finset.univ : Finset (Fin 6)).powersetCard 1).attach.filter fun Ω ↦
      let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * Hp‖ ^ 2 ≤ 8 * B).card : ℝ) /
      (Nat.choose 6 1 : ℝ)) < 4 / 5 := by
  let S := (Finset.univ : Finset (Fin 6)).powersetCard 1
  let P : { Ω : Finset (Fin 6) // Ω ∈ S } → Prop := fun Ω ↦
    let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
    ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * Hp‖ ^ 2 ≤ 8 * B
  let s₀ : Finset (Fin 6) := {0}
  let s₁ : Finset (Fin 6) := {1}
  have hs₀ : s₀ ∈ S := by simp [S, s₀]
  have hs₁ : s₁ ∈ S := by simp [S, s₁]
  have hne : (⟨s₀, hs₀⟩ : { Ω : Finset (Fin 6) // Ω ∈ S }) ≠ ⟨s₁, hs₁⟩ := by
    intro h
    have h0 : s₀ = s₁ := congrArg Subtype.val h
    have hmem : (0 : Fin 6) ∈ s₁ := by rw [← h0]; exact Finset.mem_singleton_self (0 : Fin 6)
    simp [s₁] at hmem
  have hfail0 : ¬ P ⟨s₀, hs₀⟩ := by
    dsimp only [P]
    rw [hHp]
    have he := eval_sketch_fin6_singleton (e s₀ hs₀) 0 rfl U_S H₂
    have hnorm : ‖U_Sᵀ * ((rescaledSliceSamplingMatrix s₀ (e s₀ hs₀))ᵀ *
        rescaledSliceSamplingMatrix s₀ (e s₀ hs₀)) * H₂‖ ^ 2 = (6 * U_S 0 0 * H₂ 0 0) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_cx, Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp only at he; rw [he]
    rw [hnorm]; linarith
  have hfail1 : ¬ P ⟨s₁, hs₁⟩ := by
    dsimp only [P]
    rw [hHp]
    have he := eval_sketch_fin6_singleton (e s₁ hs₁) 1 rfl U_S H₂
    have hnorm : ‖U_Sᵀ * ((rescaledSliceSamplingMatrix s₁ (e s₁ hs₁))ᵀ *
        rescaledSliceSamplingMatrix s₁ (e s₁ hs₁)) * H₂‖ ^ 2 = (6 * U_S 1 0 * H₂ 1 0) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_cx, Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp only at he; rw [he]
    rw [hnorm]; linarith
  have hsub : S.attach.filter P ⊆ (S.attach.erase ⟨s₀, hs₀⟩).erase ⟨s₁, hs₁⟩ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun h1 ↦ hfail1 (h1 ▸ hx.2), fun h0 ↦ hfail0 (h0 ▸ hx.2), hx.1⟩
  have hcard_le : (S.attach.filter P).card ≤ 4 := by
    have h1 := Finset.card_le_card hsub
    have hmem0 : ⟨s₀, hs₀⟩ ∈ S.attach := Finset.mem_attach _ _
    have hmem1 : ⟨s₁, hs₁⟩ ∈ S.attach.erase ⟨s₀, hs₀⟩ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_attach _ _⟩
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem hmem0,
      Finset.card_attach] at h1
    have hScard : S.card = 6 := by simp [S]
    omega
  have hle_real : ((S.attach.filter P).card : ℝ) ≤ 4 := by exact_mod_cast hcard_le
  rw [show (Nat.choose 6 1 : ℝ) = 6 by norm_num]
  linarith

/-- **Counterexample to printed `"with probability δ"` in Lemma 5 (`lem:mat_approx`,
`Sections/10-Appendix3.tex:18`)**:
For `n = 6, l = 1, d = 1, ε₂ = 8, δ = 4 / 5`, `U_S = [3/5, 4/5, 0, 0, 0, 0]ᵀ`, and
`H₂ = [4, -3, 0, 0, 0, 0]ᵀ`, the sample-size condition `36 / 38 ≤ 1` holds and
`H₂^⊥ = H₂` has `‖H₂‖₂² = ‖H₂‖_F² = 25`, yet for EVERY enumeration `e` at least the two samples
`{0}` and `{1}` violate `‖U_Sᵀ Ψᵀ Ψ H₂^⊥‖_F² ≤ ε₂ ‖H₂^⊥‖²` (`5184/25 > 200`), so the success
probability is at most `4/6 = 2/3 < 4/5 = δ` (for both spectral and Frobenius norms, while the
repaired `1 - δ = 1/5` bound of `subspace_orth_sketch_prob_spectral` holds). -/
theorem counterexample_lem_mat_approx_prob_delta :
    let U_S : Matrix (Fin 6) (Fin 1) ℝ :=
      Matrix.of ![![3 / 5], ![4 / 5], ![0], ![0], ![0], ![0]]
    let H₂ : Matrix (Fin 6) (Fin 1) ℝ :=
      Matrix.of ![![4], ![-3], ![0], ![0], ![0], ![0]]
    let ε₂ : ℝ := 8
    let δ : ℝ := 4 / 5
    U_S.IsOrthonormalCols ∧
    ((6 : ℝ) ^ 2 * (1 : ℝ) / ((6 : ℝ) * (1 : ℝ) + ε₂ * δ * ((6 : ℝ) - 1)) ≤ (1 : ℝ)) ∧
    orthProjComplement U_S H₂ = H₂ ∧
    Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2 = 25 ∧
    ‖orthProjComplement U_S H₂‖ ^ 2 = 25 ∧
    (∀ e : ∀ Ω : Finset (Fin 6),
        Ω ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1 → (Fin 1 ≃ Ω),
      (((((Finset.univ : Finset (Fin 6)).powersetCard 1).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
          ε₂ * Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2).card : ℝ) /
        (Nat.choose 6 1 : ℝ)) < δ) ∧
    (∀ e : ∀ Ω : Finset (Fin 6),
        Ω ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1 → (Fin 1 ≃ Ω),
      (((((Finset.univ : Finset (Fin 6)).powersetCard 1).attach.filter fun Ω ↦
        let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
        ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
          ε₂ * ‖orthProjComplement U_S H₂‖ ^ 2).card : ℝ) /
        (Nat.choose 6 1 : ℝ)) < δ) := by
  dsimp only
  let U_S : Matrix (Fin 6) (Fin 1) ℝ :=
    Matrix.of ![![3 / 5], ![4 / 5], ![0], ![0], ![0], ![0]]
  let H₂ : Matrix (Fin 6) (Fin 1) ℝ :=
    Matrix.of ![![4], ![-3], ![0], ![0], ![0], ![0]]
  have hU_orth : U_S.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_six]
    simp [U_S]; norm_num
  have hUH : U_Sᵀ * H₂ = 0 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_six]
    simp [U_S, H₂]; norm_num
  have horth : orthProjComplement U_S H₂ = H₂ := by
    rw [orthProjComplement_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUH,
      Matrix.mul_zero, sub_zero]
  have hfrob : ‖orthProjComplement U_S H₂‖ ^ 2 = 25 := by
    rw [horth, frobenius_norm_sq_eq_sum_sq_cx, Fin.sum_univ_six]
    simp [H₂]; norm_num
  have hspec : Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2 = 25 := by
    have hle : Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2 ≤ 25 := by
      have h1 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _)
        (Matrix.spectralNorm_le_frobenius_norm (orthProjComplement U_S H₂)) 2
      linarith
    have hge : 25 ≤ Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2 := by
      let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
      have hx2 : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x]
      have hx : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hx2
      have hHx : ‖(orthProjComplement U_S H₂).toEuclideanLin x‖ ^ 2 = 25 := by
        rw [horth, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, x, H₂]; norm_num
      have hsn := Matrix.norm_toEuclideanLin_le_spectralNorm (orthProjComplement U_S H₂) x
      rw [hx, mul_one] at hsn
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsn 2
      linarith
    exact le_antisymm hle hge
  have h0 : (6 * U_S 0 0 * H₂ 0 0) ^ 2 > 8 * (25 : ℝ) := by simp [U_S, H₂]; norm_num
  have h1 : (6 * U_S 1 0 * H₂ 1 0) ^ 2 > 8 * (25 : ℝ) := by simp [U_S, H₂]; norm_num
  refine ⟨hU_orth, by norm_num, horth, hspec, hfrob, ?_, ?_⟩
  · intro e
    change (((((Finset.univ : Finset (Fin 6)).powersetCard 1).attach.filter fun Ω ↦
      let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
        8 * Matrix.spectralNorm (orthProjComplement U_S H₂) ^ 2).card : ℝ) /
      (Nat.choose 6 1 : ℝ)) < 4 / 5
    simpa only [hspec] using
      prob_lt_four_fifths_fin6 U_S H₂ (orthProjComplement U_S H₂) 25 horth h0 h1 e
  · intro e
    change (((((Finset.univ : Finset (Fin 6)).powersetCard 1).attach.filter fun Ω ↦
      let Psi_Ω := rescaledSliceSamplingMatrix Ω.1 (e Ω.1 Ω.2)
      ‖U_Sᵀ * (Psi_Ωᵀ * Psi_Ω) * orthProjComplement U_S H₂‖ ^ 2 ≤
        8 * ‖orthProjComplement U_S H₂‖ ^ 2).card : ℝ) /
      (Nat.choose 6 1 : ℝ)) < 4 / 5
    simpa only [hfrob] using
      prob_lt_four_fifths_fin6 U_S H₂ (orthProjComplement U_S H₂) 25 horth h0 h1 e

end Note7Lemma2ProbDelta

end Papers.arxiv_2608_05463

end
