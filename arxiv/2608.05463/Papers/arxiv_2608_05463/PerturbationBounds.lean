module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463,
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_05463.TensorAlgebra

/-!
# Perturbation Bounds for Aligned Symmetric-Mode Tucker Factors

Formalizes shared alignment-distance properties, ground-truth singular-value bounds, and
Lemma 6 (`lem:spec_bound`, Equations `eq:b1`–`eq:b3`) from `arXiv:2608.05463`:
* Nonnegativity, `GL(r₁) × GL(r₂)`-invariance of `factorDistSq`, and positivity/invertibility of
  ground-truth mode singular-value matrices `Σ₁, Σ₂`.
* Spectral norm bounds `‖Δ_{X̂₁}‖₂ ∨ ‖Δ_{X̂₂}‖₂ ∨ ‖Δ_{Ĝ,(1)}‖₂ ≤ ε₁ σ_min` (`eq:b1`).
* Inverse singular-value core perturbation bounds `‖Σ_k⁻¹ Δ_{Ĝ,(k)}‖₂ ≤ ε₁` for `k = 1, 2`
  (`eq:b2`).
* Exact bound `‖(X̌₁ - X̄₁) Σ₁⁻¹‖₂ ≤ ε₁ + 2 ε₁ σ_min + 2 ε₁² σ_min + ε₁² σ_min² + ε₁³ σ_min²`
  for all `σ_min > 0` and simplified bound `3 ε₁ + 4 ε₁² σ_min + 2 ε₁³ σ_min²` when `σ_min ≤ 1`
  (`eq:b3`).

## Main declarations

* `Papers.arxiv_2608_05463.alignCostSq_nonneg`, `factorDistSq_nonneg`,
  `factorDistSq_le_alignCostSq`, `factorDist_nonneg`, `groupActFactor_one_one`,
  `factorDist_groupActFactor`: alignment-cost and group-invariance properties.
* `Papers.arxiv_2608_05463.tensorSigmaMin_pos`, `tensorSigmaMin_le_sigma1`,
  `tensorSigmaMin_le_sigma2`, `sigmaMat1_spectralNorm`, `sigmaMat2_spectralNorm`,
  `sigmaMat1_inv_spectralNorm`, `sigmaMat2_inv_spectralNorm`, `unfold1_G_spectralNorm`,
  `unfold2_G_spectralNorm`: spectral bounds for `IsGroundTruthTucker`.
* `Papers.arxiv_2608_05463.aligned_factor_spectral_bounds`, `aligned_sigma_inv_core_bound`,
  `aligned_sigma_inv_core_bound_mode2`, `aligned_xcheck_sub_xbar_bound_exact`,
  `aligned_xcheck_sub_xbar_bound`: spectral perturbation bounds (`Lemma 6`).

## Source correspondence

* `Sections/05-Analysis.tex`:
  - Distance metric `eq:dist_f_fhat` (`L28-L41`) -> `factorDistSq_nonneg`,
    `factorDist_groupActFactor`.
* `Sections/10-Appendix3.tex`:
  - Lemma 6 (`lem:spec_bound`, `L72-L230`) -> `aligned_factor_spectral_bounds`,
    `aligned_sigma_inv_core_bound`, `aligned_sigma_inv_core_bound_mode2`,
    `aligned_xcheck_sub_xbar_bound_exact`, `aligned_xcheck_sub_xbar_bound`.

## Formalization notes

* In Lemma 6 (`Sections/10-Appendix3.tex:78`), combining `T₁ ≤ 2 ε₁ σ_min + ε₁² σ_min²` and
  `T₂ ≤ ε₁ (1 + ε₁ σ_min)²` yields `ε₁ + 2 ε₁ σ_min + 2 ε₁² σ_min + ε₁² σ_min² + ε₁³ σ_min²`
  (`aligned_xcheck_sub_xbar_bound_exact`). The printed right-hand side
  `3 ε₁ + 4 ε₁² σ_min + 2 ε₁³ σ_min²` requires the additional hypothesis `σ_min ≤ 1`
  (`aligned_xcheck_sub_xbar_bound`; refuted for `σ_min > 1` in `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped Matrix.Norms.Frobenius

section AlignmentAndSingularValueAPI

/-- Nonnegativity of `alignCostSq`. -/
theorem alignCostSq_nonneg {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : 0 ≤ alignCostSq Fhat F Q R := by
  rw [alignCostSq_def]; positivity

/-- Nonnegativity of `factorDistSq`. -/
theorem factorDistSq_nonneg {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) :
    0 ≤ factorDistSq Fhat F := by
  rw [factorDistSq_def]; apply Real.sInf_nonneg
  rintro v ⟨Q, R, rfl⟩; exact alignCostSq_nonneg Fhat F Q R

/-- Upper bound `factorDistSq Fhat F ≤ alignCostSq Fhat F Q R` for any invertible `(Q, R)`. -/
theorem factorDistSq_le_alignCostSq {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ) :
    factorDistSq Fhat F ≤ alignCostSq Fhat F Q R := by
  rw [factorDistSq_def]; refine csInf_le ⟨0, ?_⟩ ⟨Q, R, rfl⟩
  rintro v ⟨Q', R', rfl⟩; exact alignCostSq_nonneg Fhat F Q' R'

/-- Nonnegativity of `factorDist`. -/
theorem factorDist_nonneg {m n r₁ r₂ : ℕ} (Fhat F : FactorTriple m n r₁ r₂) :
    0 ≤ factorDist Fhat F := by
  rw [factorDist_def]; exact Real.sqrt_nonneg _

/-- Identity action `groupActFactor 1 1 F = F`. -/
@[simp] theorem groupActFactor_one_one {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    groupActFactor (1 : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
      (1 : Matrix.GeneralLinearGroup (Fin r₂) ℝ) F = F := by
  cases F with | mk X₁ X₂ G => rw [groupActFactor_def]; simp

/-- Group composition law for `groupActFactor`: acting by `(Q, R)` then `(Q', R')` equals acting
by `(Q * Q', R * R')`. -/
theorem groupActFactor_mul {m n r₁ r₂ : ℕ}
    (Q Q' : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R R' : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (F : FactorTriple m n r₁ r₂) :
    groupActFactor Q' R' (groupActFactor Q R F) = groupActFactor (Q * Q') (R * R') F := by
  rw [groupActFactor_def, groupActFactor_def, groupActFactor_def]
  dsimp only
  have hG : tuckerProd3 (tuckerProd3 F.G
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((R⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ))
      ((Q'⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
      ((R'⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
      ((Q'⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ) =
      tuckerProd3 F.G
        (((Q * Q')⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ)
        (((R * R')⁻¹ : Matrix.GeneralLinearGroup (Fin r₂) ℝ) : Matrix (Fin r₂) (Fin r₂) ℝ)
        (((Q * Q')⁻¹ : Matrix.GeneralLinearGroup (Fin r₁) ℝ) : Matrix (Fin r₁) (Fin r₁) ℝ) := by
    rw [tuckerProd3_tuckerProd3, _root_.mul_inv_rev, _root_.mul_inv_rev]
    simp only [Units.val_mul]
  rw [hG, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Exact `GL(r₁) × GL(r₂)` invariance of `factorDistSq`. -/
theorem factorDist_groupActFactor {m n r₁ r₂ : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ)
    (Fhat F : FactorTriple m n r₁ r₂) :
    factorDistSq (groupActFactor Q R Fhat) F = factorDistSq Fhat F := by
  rw [factorDistSq_def, factorDistSq_def]
  congr 1; ext v; constructor
  · rintro ⟨Q', R', rfl⟩; refine ⟨Q * Q', R * R', ?_⟩
    rw [alignCostSq_def, alignCostSq_def, groupActFactor_mul]
  · rintro ⟨Q', R', rfl⟩; refine ⟨Q⁻¹ * Q', R⁻¹ * R', ?_⟩
    rw [alignCostSq_def, alignCostSq_def, groupActFactor_mul, ← mul_assoc, mul_inv_cancel, one_mul,
      ← mul_assoc, mul_inv_cancel, one_mul]

/-- Positivity of `tensorSigmaMin F.tensor` for a positive-rank ground-truth Tucker model. -/
theorem tensorSigmaMin_pos {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) :
    0 < tensorSigmaMin F.tensor := by
  rw [isGroundTruthTucker_def] at hF
  rcases hF with ⟨_, _, _, hrank1, hrank2, _, _⟩
  rw [tensorSigmaMin_def, sigmaMinPos_def, sigmaMinPos_def, hrank1, hrank2]
  simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₁, ↓reduceDIte,
    Nat.lt_of_lt_of_le Nat.zero_lt_one hr₂]
  exact lt_min
    (Matrix.singularValue_pos_of_lt_rank (by rw [hrank1]; omega))
    (Matrix.singularValue_pos_of_lt_rank (by rw [hrank2]; omega))

/-- Every mode-1 singular value in `Σ₁` is at least `tensorSigmaMin F.tensor`. -/
theorem tensorSigmaMin_le_sigma1 {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hF : IsGroundTruthTucker F) (i : Fin r₁) :
    tensorSigmaMin F.tensor ≤ (unfold1 F.tensor).singularValue i.1 := by
  rw [isGroundTruthTucker_def] at hF
  have hmin : tensorSigmaMin F.tensor ≤ (unfold1 F.tensor).singularValue (r₁ - 1) := by
    rw [tensorSigmaMin_def, sigmaMinPos_def, hF.2.2.2.1]
    simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₁, ↓reduceDIte]
    exact min_le_left _ _
  exact hmin.trans (Matrix.singularValue_antitone _ (by omega))

/-- Every mode-2 singular value in `Σ₂` is at least `tensorSigmaMin F.tensor`. -/
theorem tensorSigmaMin_le_sigma2 {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) (i : Fin r₂) :
    tensorSigmaMin F.tensor ≤ (unfold2 F.tensor).singularValue i.1 := by
  rw [isGroundTruthTucker_def] at hF
  have hmin : tensorSigmaMin F.tensor ≤ (unfold2 F.tensor).singularValue (r₂ - 1) := by
    rw [tensorSigmaMin_def]
    refine le_trans (min_le_right _ _) ?_
    rw [sigmaMinPos_def, hF.2.2.2.2.1]
    simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one hr₂, ↓reduceDIte, le_rfl]
  exact hmin.trans (Matrix.singularValue_antitone _ (by omega))

private lemma spectralNorm_diagonal_nonneg {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ i, d i ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal d) ≤ c := by
  rw [Matrix.spectralNorm_le_iff hc]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd i) (hle i) 2) (sq_nonneg _)

/-- Upper bound `‖Σ₁‖₂ ≤ tensorSigmaMax F.tensor`. -/
theorem sigmaMat1_spectralNorm {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    Matrix.spectralNorm (sigmaMat1 F) ≤ tensorSigmaMax F.tensor := by
  rw [sigmaMat1_def, tensorSigmaMax_def, sigmaMax_def, sigmaMax_def]
  have hnonneg : 0 ≤ max (Matrix.spectralNorm (unfold1 F.tensor))
      (Matrix.spectralNorm (unfold2 F.tensor)) :=
    le_trans (Matrix.spectralNorm_nonneg _) (le_max_left _ _)
  refine spectralNorm_diagonal_nonneg (fun _ ↦ Matrix.singularValue_nonneg _ _) hnonneg fun i ↦ ?_
  have h0 : (unfold1 F.tensor).singularValue i.1 ≤ (unfold1 F.tensor).singularValue 0 :=
    Matrix.singularValue_antitone _ (Nat.zero_le _)
  rw [Matrix.singularValue_zero_eq_spectralNorm] at h0
  exact h0.trans (le_max_left _ _)

/-- Upper bound `‖Σ₂‖₂ ≤ tensorSigmaMax F.tensor`. -/
theorem sigmaMat2_spectralNorm {m n r₁ r₂ : ℕ} (F : FactorTriple m n r₁ r₂) :
    Matrix.spectralNorm (sigmaMat2 F) ≤ tensorSigmaMax F.tensor := by
  rw [sigmaMat2_def, tensorSigmaMax_def, sigmaMax_def, sigmaMax_def]
  have hnonneg : 0 ≤ max (Matrix.spectralNorm (unfold1 F.tensor))
      (Matrix.spectralNorm (unfold2 F.tensor)) :=
    le_trans (Matrix.spectralNorm_nonneg _) (le_max_right _ _)
  refine spectralNorm_diagonal_nonneg (fun _ ↦ Matrix.singularValue_nonneg _ _) hnonneg fun i ↦ ?_
  have h0 : (unfold2 F.tensor).singularValue i.1 ≤ (unfold2 F.tensor).singularValue 0 :=
    Matrix.singularValue_antitone _ (Nat.zero_le _)
  rw [Matrix.singularValue_zero_eq_spectralNorm] at h0
  exact h0.trans (le_max_right _ _)

private lemma sigmaMat1_inv_eq {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) :
    (sigmaMat1 F)⁻¹ =
      Matrix.diagonal (fun i : Fin r₁ ↦ ((unfold1 F.tensor).singularValue i.1)⁻¹) := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  refine Matrix.inv_eq_left_inv ?_
  rw [sigmaMat1_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin r₁) (α := ℝ) using 2
  funext i
  exact inv_mul_cancel₀ (lt_of_lt_of_le hs (tensorSigmaMin_le_sigma1 hr₁ hF i)).ne'

private lemma sigmaMat2_inv_eq {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) :
    (sigmaMat2 F)⁻¹ =
      Matrix.diagonal (fun i : Fin r₂ ↦ ((unfold2 F.tensor).singularValue i.1)⁻¹) := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  refine Matrix.inv_eq_left_inv ?_
  rw [sigmaMat2_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin r₂) (α := ℝ) using 2
  funext i
  exact inv_mul_cancel₀ (lt_of_lt_of_le hs (tensorSigmaMin_le_sigma2 hr₂ hF i)).ne'

private lemma sigmaMat1_inv_mul_self {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) :
    (sigmaMat1 F)⁻¹ * sigmaMat1 F = 1 := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  rw [sigmaMat1_inv_eq hr₁ hr₂ hF, sigmaMat1_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin r₁) (α := ℝ) using 2
  funext i
  exact inv_mul_cancel₀ (lt_of_lt_of_le hs (tensorSigmaMin_le_sigma1 hr₁ hF i)).ne'

/-- Upper bound `‖Σ₁⁻¹‖₂ ≤ (tensorSigmaMin F.tensor)⁻¹`. -/
theorem sigmaMat1_inv_spectralNorm {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) :
    Matrix.spectralNorm (sigmaMat1 F)⁻¹ ≤ (tensorSigmaMin F.tensor)⁻¹ := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  rw [sigmaMat1_inv_eq hr₁ hr₂ hF]
  refine spectralNorm_diagonal_nonneg
    (fun i ↦ inv_nonneg.mpr (Matrix.singularValue_nonneg _ _)) (inv_nonneg.mpr hs.le) fun i ↦ ?_
  exact inv_anti₀ hs (tensorSigmaMin_le_sigma1 hr₁ hF i)

/-- Upper bound `‖Σ₂⁻¹‖₂ ≤ (tensorSigmaMin F.tensor)⁻¹`. -/
theorem sigmaMat2_inv_spectralNorm {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F) :
    Matrix.spectralNorm (sigmaMat2 F)⁻¹ ≤ (tensorSigmaMin F.tensor)⁻¹ := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  rw [sigmaMat2_inv_eq hr₁ hr₂ hF]
  refine spectralNorm_diagonal_nonneg
    (fun i ↦ inv_nonneg.mpr (Matrix.singularValue_nonneg _ _)) (inv_nonneg.mpr hs.le) fun i ↦ ?_
  exact inv_anti₀ hs (tensorSigmaMin_le_sigma2 hr₂ hF i)

/-- Upper bound `‖G_(1)‖₂ ≤ tensorSigmaMax F.tensor` for `IsGroundTruthTucker F`. -/
theorem unfold1_G_spectralNorm {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hF : IsGroundTruthTucker F) :
    Matrix.spectralNorm (unfold1 F.G) ≤ tensorSigmaMax F.tensor := by
  rw [isGroundTruthTucker_def] at hF
  have hsq : Matrix.spectralNorm (unfold1 F.G) ^ 2 = Matrix.spectralNorm (sigmaMat1 F) ^ 2 := by
    rw [← Matrix.spectralNorm_mul_transpose_self (unfold1 F.G), hF.2.2.2.2.2.1,
      ← Matrix.spectralNorm_mul_transpose_self (sigmaMat1 F), sigmaMat1_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 2; funext i; ring
  exact ((sq_le_sq₀ (Matrix.spectralNorm_nonneg _)
    (Matrix.spectralNorm_nonneg _)).mp hsq.le).trans (sigmaMat1_spectralNorm F)

/-- Upper bound `‖G_(2)‖₂ ≤ tensorSigmaMax F.tensor` for `IsGroundTruthTucker F`. -/
theorem unfold2_G_spectralNorm {m n r₁ r₂ : ℕ} {F : FactorTriple m n r₁ r₂}
    (hF : IsGroundTruthTucker F) :
    Matrix.spectralNorm (unfold2 F.G) ≤ tensorSigmaMax F.tensor := by
  rw [isGroundTruthTucker_def] at hF
  have hsq : Matrix.spectralNorm (unfold2 F.G) ^ 2 = Matrix.spectralNorm (sigmaMat2 F) ^ 2 := by
    rw [← Matrix.spectralNorm_mul_transpose_self (unfold2 F.G), hF.2.2.2.2.2.2,
      ← Matrix.spectralNorm_mul_transpose_self (sigmaMat2 F), sigmaMat2_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 2; funext i; ring
  exact ((sq_le_sq₀ (Matrix.spectralNorm_nonneg _)
    (Matrix.spectralNorm_nonneg _)).mp hsq.le).trans (sigmaMat2_spectralNorm F)

end AlignmentAndSingularValueAPI

section Lemma3

private lemma aligned_frob_le {m n r₁ r₂ : ℕ} {Fhat F : FactorTriple m n r₁ r₂}
    (halign : IsAligned Fhat F) {b : ℝ} (hdist : factorDist Fhat F ≤ b) :
    ‖Fhat.X₁ - F.X₁‖ ^ 2 + ‖Fhat.X₂ - F.X₂‖ ^ 2 + tensorFrobNorm (Fhat.G - F.G) ^ 2 ≤ b ^ 2 := by
  have hsq : factorDistSq Fhat F ≤ b ^ 2 := by
    rw [factorDist_def] at hdist
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
    rwa [Real.sq_sqrt (factorDistSq_nonneg Fhat F)] at h1
  rw [isAligned_def] at halign
  rwa [halign, alignCostSq_def, groupActFactor_one_one] at hsq

private lemma aligned_norms_le {m n r₁ r₂ : ℕ} {Fhat F : FactorTriple m n r₁ r₂}
    (halign : IsAligned Fhat F) {b : ℝ} (hb : 0 ≤ b) (hdist : factorDist Fhat F ≤ b) :
    ‖Fhat.X₁ - F.X₁‖ ≤ b ∧ ‖Fhat.X₂ - F.X₂‖ ≤ b ∧ tensorFrobNorm (Fhat.G - F.G) ≤ b := by
  have hsum := aligned_frob_le halign hdist
  have hn1 := sq_nonneg ‖Fhat.X₁ - F.X₁‖
  have hn2 := sq_nonneg ‖Fhat.X₂ - F.X₂‖
  have hn3 := sq_nonneg (tensorFrobNorm (Fhat.G - F.G))
  exact ⟨(sq_le_sq₀ (norm_nonneg _) hb).mp (by linarith),
    (sq_le_sq₀ (norm_nonneg _) hb).mp (by linarith),
    (sq_le_sq₀ (tensorFrobNorm_nonneg _) hb).mp (by linarith)⟩

/-- Spectral perturbation bounds for aligned Tucker factors
(`Lemma 6` / `lem:spec_bound`, `eq:b1`). -/
theorem aligned_factor_spectral_bounds {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (halign : IsAligned Fhat F) (hε₁ : 0 ≤ ε₁)
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor) :
    max (Matrix.spectralNorm (Fhat.X₁ - F.X₁))
      (max (Matrix.spectralNorm (Fhat.X₂ - F.X₂))
        (Matrix.spectralNorm (unfold1 (Fhat.G - F.G)))) ≤
      ε₁ * tensorSigmaMin F.tensor := by
  have hs := (tensorSigmaMin_pos hr₁ hr₂ hF).le
  have hb : 0 ≤ ε₁ * tensorSigmaMin F.tensor := mul_nonneg hε₁ hs
  obtain ⟨h1, h2, h3⟩ := aligned_norms_le halign hb hdist
  refine max_le ((Matrix.spectralNorm_le_frobenius_norm _).trans h1)
    (max_le ((Matrix.spectralNorm_le_frobenius_norm _).trans h2) ?_)
  rw [tensorFrobNorm_eq_frobeniusNorm_unfold1] at h3
  exact (Matrix.spectralNorm_le_frobenius_norm _).trans h3

/-- Mode-1 core inverse singular-value bound `‖Σ₁⁻¹ Δ_{Ĝ,(1)}‖₂ ≤ ε₁`
(`Lemma 6` / `lem:spec_bound`, `eq:b2`). -/
theorem aligned_sigma_inv_core_bound {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (halign : IsAligned Fhat F) (hε₁ : 0 ≤ ε₁)
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor) :
    Matrix.spectralNorm ((sigmaMat1 F)⁻¹ * unfold1 (Fhat.G - F.G)) ≤ ε₁ := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  have hb := aligned_factor_spectral_bounds hr₁ hr₂ hF halign hε₁ hdist
  have hG1 : Matrix.spectralNorm (unfold1 (Fhat.G - F.G)) ≤ ε₁ * tensorSigmaMin F.tensor :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
  calc Matrix.spectralNorm ((sigmaMat1 F)⁻¹ * unfold1 (Fhat.G - F.G))
      ≤ Matrix.spectralNorm (sigmaMat1 F)⁻¹ * Matrix.spectralNorm (unfold1 (Fhat.G - F.G)) :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (tensorSigmaMin F.tensor)⁻¹ * (ε₁ * tensorSigmaMin F.tensor) :=
        mul_le_mul (sigmaMat1_inv_spectralNorm hr₁ hr₂ hF) hG1
          (Matrix.spectralNorm_nonneg _) (inv_nonneg.mpr hs.le)
    _ = ε₁ := by field_simp [hs.ne']

/-- Mode-2 core inverse singular-value bound `‖Σ₂⁻¹ Δ_{Ĝ,(2)}‖₂ ≤ ε₁`
(`Lemma 6` / `lem:spec_bound`, `Sections/10-Appendix3.tex:138`). -/
theorem aligned_sigma_inv_core_bound_mode2 {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (halign : IsAligned Fhat F) (hε₁ : 0 ≤ ε₁)
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor) :
    Matrix.spectralNorm ((sigmaMat2 F)⁻¹ * unfold2 (Fhat.G - F.G)) ≤ ε₁ := by
  have hs := tensorSigmaMin_pos hr₁ hr₂ hF
  have hb : 0 ≤ ε₁ * tensorSigmaMin F.tensor := mul_nonneg hε₁ hs.le
  obtain ⟨_, _, h3⟩ := aligned_norms_le halign hb hdist
  rw [tensorFrobNorm_eq_frobeniusNorm_unfold2] at h3
  have hG2 : Matrix.spectralNorm (unfold2 (Fhat.G - F.G)) ≤ ε₁ * tensorSigmaMin F.tensor :=
    (Matrix.spectralNorm_le_frobenius_norm _).trans h3
  calc Matrix.spectralNorm ((sigmaMat2 F)⁻¹ * unfold2 (Fhat.G - F.G))
      ≤ Matrix.spectralNorm (sigmaMat2 F)⁻¹ * Matrix.spectralNorm (unfold2 (Fhat.G - F.G)) :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (tensorSigmaMin F.tensor)⁻¹ * (ε₁ * tensorSigmaMin F.tensor) :=
        mul_le_mul (sigmaMat2_inv_spectralNorm hr₁ hr₂ hF) hG2
          (Matrix.spectralNorm_nonneg _) (inv_nonneg.mpr hs.le)
    _ = ε₁ := by field_simp [hs.ne']

/-- Exact spectral bound on `(X̌₁ - X̄₁) Σ₁⁻¹` (`Lemma 6` / `lem:spec_bound`, proof of `eq:b3`). -/
theorem aligned_xcheck_sub_xbar_bound_exact {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (halign : IsAligned Fhat F) (hε₁ : 0 ≤ ε₁)
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor) :
    let s := tensorSigmaMin F.tensor
    Matrix.spectralNorm ((xcheck1 Fhat - xbar1 F) * (sigmaMat1 F)⁻¹) ≤
      ε₁ + 2 * ε₁ * s + 2 * ε₁ ^ 2 * s + ε₁ ^ 2 * s ^ 2 + ε₁ ^ 3 * s ^ 2 := by
  dsimp only
  set s := tensorSigmaMin F.tensor
  have hs : 0 < s := tensorSigmaMin_pos hr₁ hr₂ hF
  have hspec := aligned_factor_spectral_bounds hr₁ hr₂ hF halign hε₁ hdist
  have hX₁ : Matrix.spectralNorm (Fhat.X₁ - F.X₁) ≤ ε₁ * s := le_trans (le_max_left _ _) hspec
  have hX₂ : Matrix.spectralNorm (Fhat.X₂ - F.X₂) ≤ ε₁ * s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hspec)
  have hF' := (isGroundTruthTucker_def F).mp hF
  have hFX₁ : Matrix.spectralNorm F.X₁ ≤ 1 := hF'.1.spectralNorm_le_one
  have hFX₂ : Matrix.spectralNorm F.X₂ ≤ 1 := hF'.2.1.spectralNorm_le_one
  have hhatX₁ : Matrix.spectralNorm Fhat.X₁ ≤ 1 + ε₁ * s := by
    calc Matrix.spectralNorm Fhat.X₁
        = Matrix.spectralNorm (F.X₁ + (Fhat.X₁ - F.X₁)) := by congr 1; abel
      _ ≤ Matrix.spectralNorm F.X₁ + Matrix.spectralNorm (Fhat.X₁ - F.X₁) :=
          Matrix.spectralNorm_add_le _ _
      _ ≤ 1 + ε₁ * s := add_le_add hFX₁ hX₁
  have hhatX₂ : Matrix.spectralNorm Fhat.X₂ ≤ 1 + ε₁ * s := by
    calc Matrix.spectralNorm Fhat.X₂
        = Matrix.spectralNorm (F.X₂ + (Fhat.X₂ - F.X₂)) := by congr 1; abel
      _ ≤ Matrix.spectralNorm F.X₂ + Matrix.spectralNorm (Fhat.X₂ - F.X₂) :=
          Matrix.spectralNorm_add_le _ _
      _ ≤ 1 + ε₁ * s := add_le_add hFX₂ hX₂
  have hunfG : unfold1 Fhat.G = unfold1 F.G + unfold1 (Fhat.G - F.G) := by
    ext i j; simp [unfold1_apply]
  have hsplit : (xcheck1 Fhat - xbar1 F) * (sigmaMat1 F)⁻¹ =
      (kronMat Fhat.X₁ Fhat.X₂ - kronMat F.X₁ F.X₂) * ((unfold1 F.G)ᵀ * (sigmaMat1 F)⁻¹) +
        kronMat Fhat.X₁ Fhat.X₂ * ((unfold1 (Fhat.G - F.G))ᵀ * (sigmaMat1 F)⁻¹) := by
    rw [xcheck1_def, xbar1_def, hunfG, Matrix.transpose_add, Matrix.mul_add]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hGorth : Matrix.spectralNorm ((unfold1 F.G)ᵀ * (sigmaMat1 F)⁻¹) ≤ 1 := by
    have hsq1 : sigmaMat1 F * sigmaMat1 F =
        Matrix.diagonal (fun i : Fin r₁ ↦ (unfold1 F.tensor).singularValue i.1 ^ 2) := by
      rw [sigmaMat1_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    have hinvT : (sigmaMat1 F)⁻¹ᵀ = (sigmaMat1 F)⁻¹ := by
      rw [sigmaMat1_inv_eq hr₁ hr₂ hF, Matrix.diagonal_transpose]
    have hGram : ((unfold1 F.G)ᵀ * (sigmaMat1 F)⁻¹)ᵀ * ((unfold1 F.G)ᵀ * (sigmaMat1 F)⁻¹) = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinvT, Matrix.mul_assoc,
        ← Matrix.mul_assoc (unfold1 F.G), hF'.2.2.2.2.2.1, ← hsq1]
      have hmul_self : sigmaMat1 F * (sigmaMat1 F)⁻¹ = 1 := by
        rw [sigmaMat1_inv_eq hr₁ hr₂ hF, sigmaMat1_def, Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin r₁) (α := ℝ) using 2
        funext i
        exact mul_inv_cancel₀ (lt_of_lt_of_le hs (tensorSigmaMin_le_sigma1 hr₁ hF i)).ne'
      calc (sigmaMat1 F)⁻¹ * (sigmaMat1 F * sigmaMat1 F * (sigmaMat1 F)⁻¹)
          = ((sigmaMat1 F)⁻¹ * sigmaMat1 F) * (sigmaMat1 F * (sigmaMat1 F)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [sigmaMat1_inv_mul_self hr₁ hr₂ hF, hmul_self, Matrix.one_mul]
    exact (Matrix.isOrthonormalCols_iff.mpr hGram).spectralNorm_le_one
  have hkron_diff : kronMat Fhat.X₁ Fhat.X₂ - kronMat F.X₁ F.X₂ =
      kronMat (Fhat.X₁ - F.X₁) F.X₂ + kronMat F.X₁ (Fhat.X₂ - F.X₂) +
        kronMat (Fhat.X₁ - F.X₁) (Fhat.X₂ - F.X₂) := by
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, kronMat_apply]; ring
  have hkron_norm : Matrix.spectralNorm (kronMat Fhat.X₁ Fhat.X₂ - kronMat F.X₁ F.X₂) ≤
      2 * ε₁ * s + ε₁ ^ 2 * s ^ 2 := by
    rw [hkron_diff]
    have ht1 : Matrix.spectralNorm (kronMat (Fhat.X₁ - F.X₁) F.X₂) ≤ ε₁ * s := by
      rw [spectralNorm_kronMat]
      exact (mul_le_mul hX₁ hFX₂ (Matrix.spectralNorm_nonneg _) (mul_nonneg hε₁ hs.le)).trans_eq
        (mul_one _)
    have ht2 : Matrix.spectralNorm (kronMat F.X₁ (Fhat.X₂ - F.X₂)) ≤ ε₁ * s := by
      rw [spectralNorm_kronMat]
      exact (mul_le_mul hFX₁ hX₂ (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht3 : Matrix.spectralNorm (kronMat (Fhat.X₁ - F.X₁) (Fhat.X₂ - F.X₂)) ≤
        ε₁ ^ 2 * s ^ 2 := by
      rw [spectralNorm_kronMat]
      exact (mul_le_mul hX₁ hX₂ (Matrix.spectralNorm_nonneg _) (mul_nonneg hε₁ hs.le)).trans_eq
        (by ring)
    exact (Matrix.spectralNorm_add_le _ _).trans <|
      (add_le_add ((Matrix.spectralNorm_add_le _ _).trans (add_le_add ht1 ht2)) ht3).trans_eq
        (by ring)
  have hT1 : Matrix.spectralNorm
      ((kronMat Fhat.X₁ Fhat.X₂ - kronMat F.X₁ F.X₂) * ((unfold1 F.G)ᵀ * (sigmaMat1 F)⁻¹)) ≤
      2 * ε₁ * s + ε₁ ^ 2 * s ^ 2 :=
    (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_mul hkron_norm hGorth (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
        (mul_one _)
  have hcore_T : Matrix.spectralNorm ((unfold1 (Fhat.G - F.G))ᵀ * (sigmaMat1 F)⁻¹) ≤ ε₁ := by
    rw [← Matrix.spectralNorm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      show (sigmaMat1 F)⁻¹ᵀ = (sigmaMat1 F)⁻¹ by
        rw [sigmaMat1_inv_eq hr₁ hr₂ hF, Matrix.diagonal_transpose]]
    exact aligned_sigma_inv_core_bound hr₁ hr₂ hF halign hε₁ hdist
  have hT2 : Matrix.spectralNorm
      (kronMat Fhat.X₁ Fhat.X₂ * ((unfold1 (Fhat.G - F.G))ᵀ * (sigmaMat1 F)⁻¹)) ≤
      ε₁ + 2 * ε₁ ^ 2 * s + ε₁ ^ 3 * s ^ 2 := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [spectralNorm_kronMat]
    exact (mul_le_mul (mul_le_mul hhatX₁ hhatX₂ (Matrix.spectralNorm_nonneg _) (by positivity))
      hcore_T (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hsplit]
  exact (Matrix.spectralNorm_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))

/-- Simplified spectral bound on `(X̌₁ - X̄₁) Σ₁⁻¹` when `tensorSigmaMin F.tensor ≤ 1`
(`Lemma 6` / `lem:spec_bound`, `eq:b3`). -/
theorem aligned_xcheck_sub_xbar_bound {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (halign : IsAligned Fhat F) (hε₁ : 0 ≤ ε₁) (hs_le : tensorSigmaMin F.tensor ≤ 1)
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor) :
    let s := tensorSigmaMin F.tensor
    Matrix.spectralNorm ((xcheck1 Fhat - xbar1 F) * (sigmaMat1 F)⁻¹) ≤
      3 * ε₁ + 4 * ε₁ ^ 2 * s + 2 * ε₁ ^ 3 * s ^ 2 := by
  dsimp only
  set s := tensorSigmaMin F.tensor
  have hs : 0 ≤ s := (tensorSigmaMin_pos hr₁ hr₂ hF).le
  have hex := aligned_xcheck_sub_xbar_bound_exact hr₁ hr₂ hF halign hε₁ hdist
  have h1 : ε₁ * s ≤ ε₁ := mul_le_of_le_one_right hε₁ hs_le
  have h2 : ε₁ ^ 2 * s ^ 2 ≤ ε₁ ^ 2 * s := by
    calc ε₁ ^ 2 * s ^ 2 = (ε₁ ^ 2 * s) * s := by ring
      _ ≤ (ε₁ ^ 2 * s) * 1 := mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = ε₁ ^ 2 * s := mul_one _
  have h3 : 0 ≤ ε₁ ^ 2 * s := by positivity
  have h4 : 0 ≤ ε₁ ^ 3 * s ^ 2 := by positivity
  linarith

end Lemma3

end Papers.arxiv_2608_05463

end
