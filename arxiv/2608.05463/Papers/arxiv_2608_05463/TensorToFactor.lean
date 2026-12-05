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

public import «Papers».arxiv_2608_05463.OptimalAlignment

/-!
# Tensor-to-Factor Error Lifting (Lemma 2)

Formalizes the tensor-to-factor error bounds (`Lemma 2` / `lem:tentofac`,
`Sections/06-Proof_Sketch.tex:30-34`, `Sections/10-Appendix3.tex:848-881`) together with a
global polynomial comparison valid for arbitrary `(Q, R) ∈ GL(r₁) × GL(r₂)`:
* `tensor_error_le_poly_of_alignCostSq`: for any `F` satisfying `IsGroundTruthTucker F` and any
  `(Q, R) ∈ GL(r₁) × GL(r₂)` with `δ = √(alignCostSq Fhat F Q R)`,
  `‖F̂.tensor - F.tensor‖_F ≤ ζ (√6 δ + (5/2) δ² + (3/2) δ³ + (1/8) δ⁴)`.
* `factorDist_ge_of_tensor_error`: global inversion showing `M ≤ factorDist Fhat F` and
  `M² ≤ factorDistSq Fhat F` whenever `‖F̂.tensor - F.tensor‖_F > ζ (3 M + 3 M² + 2 M³ + M⁴)`.
* `tensor_error_le_factor_dist`: sharp unconditional Lemma 2 bound `√6 (1 + τ)³ ζ dist(F̂, F)`.
* `tensor_error_le_factor_dist_two_of_le`: `2 (1 + τ)³ ζ dist(F̂, F)` when `1 / 8 ≤ τ`.
* `tensor_error_le_factor_dist_four_thirds`: `(4 / 3) (1 + τ)³ ζ dist(F̂, F)` when `1 / 2 ≤ τ`.

## Main declarations

* `Papers.arxiv_2608_05463.tensor_error_le_poly_of_alignCostSq`,
  `factorDist_ge_of_tensor_error`: global un-aligned polynomial error bound and lower bound.
* `Papers.arxiv_2608_05463.tensor_error_le_factor_dist`,
  `tensor_error_le_factor_dist_two_of_le`, `tensor_error_le_factor_dist_four_thirds`:
  tensor-to-factor error bounds (`Lemma 2`).

## Source correspondence

* `Sections/06-Proof_Sketch.tex`:
  - Lemma 2 (`lem:tentofac`, `L30-L34`) -> `tensor_error_le_factor_dist`,
    `tensor_error_le_factor_dist_four_thirds`.
* `Sections/10-Appendix3.tex`:
  - Lemma 2 (`lem:tentofac`, `L848-L881`) -> `tensor_error_le_factor_dist`,
    `tensor_error_le_factor_dist_two_of_le`, `tensor_error_le_factor_dist_four_thirds`.

## Formalization notes

* In Lemma 2 (`Sections/06-Proof_Sketch.tex:30-33`, `Sections/10-Appendix3.tex:865-866`), the
  inequality `‖Δ_{X̂₁}‖_F + ‖Δ_{X̂₂}‖_F + ‖Δ_{Ĝ}‖_F ≤ dist(F, F̂)` omits the Cauchy–Schwarz factor
  and `τ² + 2 τ + 2 ≤ (4 / 3) (1 + τ)³` fails near `τ = 0`. Both `(4 / 3) (1 + τ)³` and
  `2 (1 + τ)³` fail for small `τ` (`Counterexamples.lean`). The sharp global factor for all
  `τ ≥ 0` is `√6 (1 + τ)³`, while `2 (1 + τ)³` holds for `1 / 8 ≤ τ` and `(4 / 3) (1 + τ)³` holds
  for `1 / 2 ≤ τ`.
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped Matrix.Norms.Frobenius

section GlobalErrorBound

/-- Global 4-term polynomial tensor reconstruction error bound in terms of
`δ = √(alignCostSq Fhat F Q R)`, valid for any `(Q, R) ∈ GL(r₁) × GL(r₂)` without small-distance
assumptions. -/
theorem tensor_error_le_poly_of_alignCostSq {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} (hF : IsGroundTruthTucker F)
    (Q : Matrix.GeneralLinearGroup (Fin r₁) ℝ)
    (R : Matrix.GeneralLinearGroup (Fin r₂) ℝ) :
    let δ := Real.sqrt (alignCostSq Fhat F Q R)
    let ζ := max (tensorSigmaMax F.tensor) 1
    tensorFrobNorm (Fhat.tensor - F.tensor) ≤
      ζ * (Real.sqrt 6 * δ + (5 / 2 : ℝ) * δ ^ 2 + (3 / 2 : ℝ) * δ ^ 3 + (1 / 8 : ℝ) * δ ^ 4) := by
  dsimp only
  set Ftilde := groupActFactor Q R Fhat
  set δ := Real.sqrt (alignCostSq Fhat F Q R)
  set ζ := max (tensorSigmaMax F.tensor) 1
  have hten : Ftilde.tensor = Fhat.tensor := tensor_groupActFactor Q R Fhat
  rw [← hten]
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hζ_ge1 : 1 ≤ ζ := le_max_right _ _
  have hζ_nn : 0 ≤ ζ := by linarith
  set x := ‖Ftilde.X₁ - F.X₁‖
  set y := ‖Ftilde.X₂ - F.X₂‖
  set z := tensorFrobNorm (Ftilde.G - F.G)
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hy_nn : 0 ≤ y := norm_nonneg _
  have hz_nn : 0 ≤ z := tensorFrobNorm_nonneg _
  have hsum_sq : x ^ 2 + y ^ 2 + z ^ 2 = δ ^ 2 := by
    have h1 : δ ^ 2 = alignCostSq Fhat F Q R :=
      Real.sq_sqrt (alignCostSq_nonneg Fhat F Q R)
    rw [h1, alignCostSq_def]
  have hx_le : x ≤ δ := (sq_le_sq₀ hx_nn hδ_nn).mp (by nlinarith [sq_nonneg y, sq_nonneg z])
  have hF' := (isGroundTruthTucker_def F).mp hF
  have hX₁ : Matrix.spectralNorm F.X₁ ≤ 1 := hF'.1.spectralNorm_le_one
  have hX₂ : Matrix.spectralNorm F.X₂ ≤ 1 := hF'.2.1.spectralNorm_le_one
  have htildeX₁ : Matrix.spectralNorm Ftilde.X₁ ≤ 1 + x := by
    calc Matrix.spectralNorm Ftilde.X₁
        = Matrix.spectralNorm (F.X₁ + (Ftilde.X₁ - F.X₁)) := by congr 1; abel
      _ ≤ Matrix.spectralNorm F.X₁ + Matrix.spectralNorm (Ftilde.X₁ - F.X₁) :=
          Matrix.spectralNorm_add_le _ _
      _ ≤ 1 + x := add_le_add hX₁ (Matrix.spectralNorm_le_frobenius_norm _)
  have htildeX₂ : Matrix.spectralNorm Ftilde.X₂ ≤ 1 + y := by
    calc Matrix.spectralNorm Ftilde.X₂
        = Matrix.spectralNorm (F.X₂ + (Ftilde.X₂ - F.X₂)) := by congr 1; abel
      _ ≤ Matrix.spectralNorm F.X₂ + Matrix.spectralNorm (Ftilde.X₂ - F.X₂) :=
          Matrix.spectralNorm_add_le _ _
      _ ≤ 1 + y := add_le_add hX₂ (Matrix.spectralNorm_le_frobenius_norm _)
  have hG1 : Matrix.spectralNorm (unfold1 F.G) ≤ ζ :=
    (unfold1_G_spectralNorm hF).trans (le_max_left _ _)
  have hG2 : Matrix.spectralNorm (unfold2 F.G) ≤ ζ :=
    (unfold2_G_spectralNorm hF).trans (le_max_left _ _)
  have hG3 : Matrix.spectralNorm (unfold3 F.G) ≤ ζ := by
    let e : Fin (r₁ * r₂) ≃ Fin (r₂ * r₁) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin r₁) (Fin r₂)).trans finProdFinEquiv)
    have hsub : unfold3 F.G = (unfold1 F.G).submatrix id e := by
      ext i₃ col
      simp only [unfold3_apply, unfold1_apply, Matrix.submatrix_apply, id_eq, e, Equiv.trans_apply,
        finProdFinEquiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      exact hF'.2.2.1 _ _ _
    have hsn : Matrix.spectralNorm (unfold3 F.G) ≤ Matrix.spectralNorm (unfold1 F.G) := by
      rw [hsub, Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
      intro v
      let w : EuclideanSpace ℝ (Fin (r₂ * r₁)) := WithLp.toLp 2 (fun c ↦ v.ofLp (e.symm c))
      have hw : ‖w‖ = ‖v‖ := by
        simp only [EuclideanSpace.norm_eq]; congr 1
        exact e.symm.sum_comp (fun k ↦ ‖v.ofLp k‖ ^ 2)
      have hv : ‖((unfold1 F.G).submatrix id e).toEuclideanLin v‖ =
          ‖(unfold1 F.G).toEuclideanLin w‖ := by
        simp only [EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
          dotProduct, Matrix.submatrix_apply, id_eq, w]
        rw [← e.sum_comp]; simp only [Equiv.symm_apply_apply]
      rw [hv, ← hw]
      exact Matrix.norm_toEuclideanLin_le_spectralNorm (unfold1 F.G) w
    exact hsn.trans hG1
  have hsplit : Ftilde.tensor - F.tensor =
      tuckerProd3 (Ftilde.G - F.G) Ftilde.X₁ Ftilde.X₂ Ftilde.X₁ +
      tuckerProd3 F.G (Ftilde.X₁ - F.X₁) Ftilde.X₂ Ftilde.X₁ +
      tuckerProd3 F.G F.X₁ (Ftilde.X₂ - F.X₂) Ftilde.X₁ +
      tuckerProd3 F.G F.X₁ F.X₂ (Ftilde.X₁ - F.X₁) := by
    rw [FactorTriple.tensor_def, FactorTriple.tensor_def, symTuckerProd_def, symTuckerProd_def,
      tuckerProd3_sub_core, tuckerProd3_sub_left, tuckerProd3_sub_mid, tuckerProd3_sub_right]
    abel
  have htri : ∀ A B : Tensor3 m n m,
      tensorFrobNorm (A + B) ≤ tensorFrobNorm A + tensorFrobNorm B := by
    intro A B
    rw [tensorFrobNorm_eq_frobeniusNorm_unfold1, tensorFrobNorm_eq_frobeniusNorm_unfold1,
      tensorFrobNorm_eq_frobeniusNorm_unfold1]
    have hadd : unfold1 (A + B) = unfold1 A + unfold1 B := by ext i c; simp [unfold1_apply]
    rw [hadd]
    exact norm_add_le (unfold1 A) (unfold1 B)
  have ht1 : tensorFrobNorm (tuckerProd3 (Ftilde.G - F.G) Ftilde.X₁ Ftilde.X₂ Ftilde.X₁) ≤
      ζ * ((1 + x) ^ 2 * (1 + y) * z) := by
    have hb1 : Matrix.spectralNorm Ftilde.X₁ * Matrix.spectralNorm Ftilde.X₂ *
        Matrix.spectralNorm Ftilde.X₁ ≤ (1 + x) * (1 + y) * (1 + x) :=
      mul_le_mul (mul_le_mul htildeX₁ htildeX₂ (Matrix.spectralNorm_nonneg _) (by positivity))
        htildeX₁ (Matrix.spectralNorm_nonneg _) (by positivity)
    calc tensorFrobNorm (tuckerProd3 (Ftilde.G - F.G) Ftilde.X₁ Ftilde.X₂ Ftilde.X₁)
        ≤ Matrix.spectralNorm Ftilde.X₁ * Matrix.spectralNorm Ftilde.X₂ *
            Matrix.spectralNorm Ftilde.X₁ * z := tensorFrobNorm_tuckerProd3_le _ _ _ _
      _ ≤ ((1 + x) * (1 + y) * (1 + x)) * z := mul_le_mul_of_nonneg_right hb1 hz_nn
      _ ≤ ζ * ((1 + x) ^ 2 * (1 + y) * z) := by
          have hnn : 0 ≤ (1 + x) ^ 2 * (1 + y) * z := by positivity
          calc ((1 + x) * (1 + y) * (1 + x)) * z = 1 * ((1 + x) ^ 2 * (1 + y) * z) := by ring
            _ ≤ ζ * ((1 + x) ^ 2 * (1 + y) * z) := mul_le_mul_of_nonneg_right hζ_ge1 hnn
  have hsn12 : 0 ≤ Matrix.spectralNorm Ftilde.X₁ * Matrix.spectralNorm Ftilde.X₂ :=
    mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
  have ht2 : tensorFrobNorm (tuckerProd3 F.G (Ftilde.X₁ - F.X₁) Ftilde.X₂ Ftilde.X₁) ≤
      ζ * ((1 + x) * (1 + y) * x) := by
    rw [tensorFrobNorm_eq_frobeniusNorm_unfold1, unfold1_tuckerProd3]
    calc ‖(Ftilde.X₁ - F.X₁) * unfold1 F.G * (kronMat Ftilde.X₁ Ftilde.X₂)ᵀ‖
        ≤ ‖(Ftilde.X₁ - F.X₁) * unfold1 F.G‖ *
            Matrix.spectralNorm (kronMat Ftilde.X₁ Ftilde.X₂)ᵀ :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ (x * Matrix.spectralNorm (unfold1 F.G)) *
            (Matrix.spectralNorm Ftilde.X₁ * Matrix.spectralNorm Ftilde.X₂) := by
          rw [Matrix.spectralNorm_transpose, spectralNorm_kronMat]
          exact mul_le_mul (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _) le_rfl
            hsn12 (mul_nonneg hx_nn (Matrix.spectralNorm_nonneg _))
      _ ≤ (x * ζ) * ((1 + x) * (1 + y)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG1 hx_nn)
            (mul_le_mul htildeX₁ htildeX₂ (Matrix.spectralNorm_nonneg _) (by positivity))
            hsn12 (mul_nonneg hx_nn hζ_nn)
      _ = ζ * ((1 + x) * (1 + y) * x) := by ring
  have hsn11 : 0 ≤ Matrix.spectralNorm Ftilde.X₁ * Matrix.spectralNorm F.X₁ :=
    mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
  have ht3 : tensorFrobNorm (tuckerProd3 F.G F.X₁ (Ftilde.X₂ - F.X₂) Ftilde.X₁) ≤
      ζ * ((1 + x) * y) := by
    rw [tensorFrobNorm_eq_frobeniusNorm_unfold2, unfold2_tuckerProd3]
    calc ‖(Ftilde.X₂ - F.X₂) * unfold2 F.G * (kronMat Ftilde.X₁ F.X₁)ᵀ‖
        ≤ ‖(Ftilde.X₂ - F.X₂) * unfold2 F.G‖ *
            Matrix.spectralNorm (kronMat Ftilde.X₁ F.X₁)ᵀ :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ (y * Matrix.spectralNorm (unfold2 F.G)) *
            (Matrix.spectralNorm Ftilde.X₁ * Matrix.spectralNorm F.X₁) := by
          rw [Matrix.spectralNorm_transpose, spectralNorm_kronMat]
          exact mul_le_mul (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _) le_rfl
            hsn11 (mul_nonneg hy_nn (Matrix.spectralNorm_nonneg _))
      _ ≤ (y * ζ) * ((1 + x) * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG2 hy_nn)
            (mul_le_mul htildeX₁ hX₁ (Matrix.spectralNorm_nonneg _) (by positivity))
            hsn11 (mul_nonneg hy_nn hζ_nn)
      _ = ζ * ((1 + x) * y) := by ring
  have hsn21 : 0 ≤ Matrix.spectralNorm F.X₂ * Matrix.spectralNorm F.X₁ :=
    mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
  have ht4 : tensorFrobNorm (tuckerProd3 F.G F.X₁ F.X₂ (Ftilde.X₁ - F.X₁)) ≤ ζ * x := by
    rw [tensorFrobNorm_eq_frobeniusNorm_unfold3, unfold3_tuckerProd3]
    calc ‖(Ftilde.X₁ - F.X₁) * unfold3 F.G * (kronMat F.X₂ F.X₁)ᵀ‖
        ≤ ‖(Ftilde.X₁ - F.X₁) * unfold3 F.G‖ * Matrix.spectralNorm (kronMat F.X₂ F.X₁)ᵀ :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ (x * Matrix.spectralNorm (unfold3 F.G)) *
            (Matrix.spectralNorm F.X₂ * Matrix.spectralNorm F.X₁) := by
          rw [Matrix.spectralNorm_transpose, spectralNorm_kronMat]
          exact mul_le_mul (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _) le_rfl
            hsn21 (mul_nonneg hx_nn (Matrix.spectralNorm_nonneg _))
      _ ≤ (x * ζ) * (1 * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG3 hx_nn)
            (mul_le_mul hX₂ hX₁ (Matrix.spectralNorm_nonneg _) zero_le_one)
            hsn21 (mul_nonneg hx_nn hζ_nn)
      _ = ζ * x := by ring
  have hsum_bd : tensorFrobNorm (Ftilde.tensor - F.tensor) ≤
      ζ * ((2 * x + y + z) + (x ^ 2 + 2 * x * y + 2 * x * z + y * z) +
        (x ^ 2 * y + x ^ 2 * z + 2 * x * y * z) + x ^ 2 * y * z) := by
    rw [hsplit]
    have h12 := htri (tuckerProd3 (Ftilde.G - F.G) Ftilde.X₁ Ftilde.X₂ Ftilde.X₁)
      (tuckerProd3 F.G (Ftilde.X₁ - F.X₁) Ftilde.X₂ Ftilde.X₁)
    have h123 := htri (tuckerProd3 (Ftilde.G - F.G) Ftilde.X₁ Ftilde.X₂ Ftilde.X₁ +
      tuckerProd3 F.G (Ftilde.X₁ - F.X₁) Ftilde.X₂ Ftilde.X₁)
      (tuckerProd3 F.G F.X₁ (Ftilde.X₂ - F.X₂) Ftilde.X₁)
    have h1234 := htri (tuckerProd3 (Ftilde.G - F.G) Ftilde.X₁ Ftilde.X₂ Ftilde.X₁ +
      tuckerProd3 F.G (Ftilde.X₁ - F.X₁) Ftilde.X₂ Ftilde.X₁ +
      tuckerProd3 F.G F.X₁ (Ftilde.X₂ - F.X₂) Ftilde.X₁)
      (tuckerProd3 F.G F.X₁ F.X₂ (Ftilde.X₁ - F.X₁))
    linarith
  have hlin : 2 * x + y + z ≤ Real.sqrt 6 * δ := by
    have hsq : (2 * x + y + z) ^ 2 ≤ (Real.sqrt 6 * δ) ^ 2 := by
      have h0 : 0 ≤ (x - 2 * y) ^ 2 + (x - 2 * z) ^ 2 + (y - z) ^ 2 := by positivity
      have hsq6 : (Real.sqrt 6 * δ) ^ 2 = 6 * δ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith [hsum_sq]
    exact (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hδ_nn)).mp hsq
  have hquad : x ^ 2 + 2 * x * y + 2 * x * z + y * z ≤ (5 / 2 : ℝ) * δ ^ 2 := by
    have h0 : 0 ≤ (y - z) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (x - (2 / 3 : ℝ) * (y + z)) ^ 2 := sq_nonneg _
    nlinarith [hsum_sq]
  have hcub : x ^ 2 * y + x ^ 2 * z + 2 * x * y * z ≤ (3 / 2 : ℝ) * δ ^ 3 := by
    have hyz : y + z ≤ Real.sqrt 2 * δ := by
      have hsq : (y + z) ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
        have h0 : 0 ≤ (y - z) ^ 2 + 2 * x ^ 2 := by positivity
        have hsq2 : (Real.sqrt 2 * δ) ^ 2 = 2 * δ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith [hsum_sq]
      exact (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hδ_nn)).mp hsq
    have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hx2d : x ^ 2 * (y + z) ≤ (3 / 2 : ℝ) * (x ^ 2 * δ) := by
      have h1 : x ^ 2 * (y + z) ≤ x ^ 2 * (Real.sqrt 2 * δ) :=
        mul_le_mul_of_nonneg_left hyz (sq_nonneg _)
      have h2 : x ^ 2 * (Real.sqrt 2 * δ) ≤ x ^ 2 * ((3 / 2 : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt2 hδ_nn) (sq_nonneg _)
      linarith
    have h2xyz : 2 * x * y * z ≤ x * (y ^ 2 + z ^ 2) := by
      have : 0 ≤ x * (y - z) ^ 2 := mul_nonneg hx_nn (sq_nonneg _); linarith
    have hx_yz2 : x * (y ^ 2 + z ^ 2) ≤ (3 / 2 : ℝ) * ((y ^ 2 + z ^ 2) * δ) := by
      have h1 : x * (y ^ 2 + z ^ 2) ≤ δ * (y ^ 2 + z ^ 2) :=
        mul_le_mul_of_nonneg_right hx_le (by positivity)
      have h2 : 0 ≤ (1 / 2 : ℝ) * ((y ^ 2 + z ^ 2) * δ) := by positivity
      linarith
    have hd3_eq : (x ^ 2 + y ^ 2 + z ^ 2) * δ = δ ^ 3 := by rw [hsum_sq]; ring
    linarith
  have hquart : x ^ 2 * y * z ≤ (1 / 8 : ℝ) * δ ^ 4 := by
    have hyz : 2 * y * z ≤ y ^ 2 + z ^ 2 := by
      have : 0 ≤ (y - z) ^ 2 := sq_nonneg _; linarith
    have hyz2 : x ^ 2 * (2 * y * z) ≤ x ^ 2 * (y ^ 2 + z ^ 2) :=
      mul_le_mul_of_nonneg_left hyz (sq_nonneg _)
    have hprod : 4 * (x ^ 2 * (y ^ 2 + z ^ 2)) ≤ (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 := by
      have : 0 ≤ (x ^ 2 - (y ^ 2 + z ^ 2)) ^ 2 := sq_nonneg _; linarith
    have hd4_eq : (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 = δ ^ 4 := by
      rw [show x ^ 2 + (y ^ 2 + z ^ 2) = δ ^ 2 by linarith [hsum_sq]]; ring
    linarith
  have hpoly : (2 * x + y + z) + (x ^ 2 + 2 * x * y + 2 * x * z + y * z) +
      (x ^ 2 * y + x ^ 2 * z + 2 * x * y * z) + x ^ 2 * y * z ≤
      Real.sqrt 6 * δ + (5 / 2 : ℝ) * δ ^ 2 + (3 / 2 : ℝ) * δ ^ 3 + (1 / 8 : ℝ) * δ ^ 4 := by
    linarith
  exact hsum_bd.trans (mul_le_mul_of_nonneg_left hpoly hζ_nn)

/-- Global lower bound on `factorDistSq Fhat F` and `factorDist Fhat F` obtained by inverting
the global 4-term polynomial tensor reconstruction error bound. -/
theorem factorDist_ge_of_tensor_error {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} (hF : IsGroundTruthTucker F)
    {M : ℝ} (hM : 0 ≤ M)
    (herr : max (tensorSigmaMax F.tensor) 1 *
      (3 * M + 3 * M ^ 2 + 2 * M ^ 3 + M ^ 4) < tensorFrobNorm (Fhat.tensor - F.tensor)) :
    M ^ 2 ≤ factorDistSq Fhat F ∧ M ≤ factorDist Fhat F := by
  have hsq6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hζ_nn : 0 ≤ max (tensorSigmaMax F.tensor) 1 := le_trans zero_le_one (le_max_right _ _)
  have hsq : M ^ 2 ≤ factorDistSq Fhat F := by
    rw [factorDistSq_def]
    refine le_csInf ⟨alignCostSq Fhat F 1 1, 1, 1, rfl⟩ ?_
    rintro v ⟨Q, R, rfl⟩
    by_contra hlt
    push Not at hlt
    set δ := Real.sqrt (alignCostSq Fhat F Q R)
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hδ_le : δ ≤ M := by
      have h1 : δ < Real.sqrt (M ^ 2) :=
        Real.sqrt_lt_sqrt (alignCostSq_nonneg Fhat F Q R) hlt
      rw [Real.sqrt_sq hM] at h1
      exact h1.le
    have hpoly := tensor_error_le_poly_of_alignCostSq (Fhat := Fhat) hF Q R
    dsimp only at hpoly
    have hm1 : Real.sqrt 6 * δ ≤ 3 * M :=
      mul_le_mul hsq6 hδ_le hδ_nn (by norm_num)
    have hm2 : (5 / 2 : ℝ) * δ ^ 2 ≤ 3 * M ^ 2 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ hδ_nn hδ_le 2) (sq_nonneg _) (by norm_num)
    have hm3 : (3 / 2 : ℝ) * δ ^ 3 ≤ 2 * M ^ 3 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ hδ_nn hδ_le 3) (pow_nonneg hδ_nn 3) (by norm_num)
    have hm4 : (1 / 8 : ℝ) * δ ^ 4 ≤ M ^ 4 := by
      have h4 := pow_le_pow_left₀ hδ_nn hδ_le 4
      linarith [pow_nonneg hδ_nn 4]
    have hsum : Real.sqrt 6 * δ + (5 / 2 : ℝ) * δ ^ 2 + (3 / 2 : ℝ) * δ ^ 3 +
        (1 / 8 : ℝ) * δ ^ 4 ≤ 3 * M + 3 * M ^ 2 + 2 * M ^ 3 + M ^ 4 := by linarith
    have hcontra := hpoly.trans (mul_le_mul_of_nonneg_left hsum hζ_nn)
    linarith
  refine ⟨hsq, ?_⟩
  rw [factorDist_def, ← Real.sqrt_sq hM]
  exact Real.sqrt_le_sqrt hsq

end GlobalErrorBound

section Lemma7

private lemma factor_tensor_error_expansion {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂}
    (hF : IsGroundTruthTucker F) (halign : IsAligned Fhat F)
    {τ : ℝ} (hdist : factorDist Fhat F ≤ τ) :
    let d := factorDist Fhat F
    let ζ := max (tensorSigmaMax F.tensor) 1
    tensorFrobNorm (Fhat.tensor - F.tensor) ≤
      ζ * (Real.sqrt 6 + (5 / 2 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 + (1 / 8 : ℝ) * τ ^ 3) * d := by
  dsimp only
  set d := factorDist Fhat F
  set ζ := max (tensorSigmaMax F.tensor) 1
  have hd_nn : 0 ≤ d := factorDist_nonneg Fhat F
  have hζ_nn : 0 ≤ ζ := le_trans zero_le_one (le_max_right _ _)
  have h1 := tensor_error_le_poly_of_alignCostSq hF (Fhat := Fhat) 1 1
  dsimp only at h1
  have hδ : Real.sqrt (alignCostSq Fhat F 1 1) = d := by
    rw [isAligned_def] at halign
    dsimp only [d]
    rw [factorDist_def, halign]
  rw [hδ] at h1
  have hd2 : d ^ 2 ≤ τ * d := (sq d).symm ▸ mul_le_mul_of_nonneg_right hdist hd_nn
  have hd3 : d ^ 3 ≤ τ ^ 2 * d := by
    calc d ^ 3 = d ^ 2 * d := by ring
      _ ≤ τ ^ 2 * d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_nn hdist 2) hd_nn
  have hd4 : d ^ 4 ≤ τ ^ 3 * d := by
    calc d ^ 4 = d ^ 3 * d := by ring
      _ ≤ τ ^ 3 * d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_nn hdist 3) hd_nn
  have hpoly : Real.sqrt 6 * d + (5 / 2 : ℝ) * d ^ 2 + (3 / 2 : ℝ) * d ^ 3 + (1 / 8 : ℝ) * d ^ 4 ≤
      (Real.sqrt 6 + (5 / 2 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 + (1 / 8 : ℝ) * τ ^ 3) * d := by
    linarith
  exact h1.trans (le_trans (mul_le_mul_of_nonneg_left hpoly hζ_nn) (le_of_eq (by ring)))

private lemma tensor_error_le_poly_of_lt {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (hlt : factorDist Fhat F < min 1 (tensorSigmaMin F.tensor))
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor)
    {C : ℝ} (hpoly : Real.sqrt 6 + (5 / 2 : ℝ) * (ε₁ * tensorSigmaMin F.tensor) +
        (3 / 2 : ℝ) * (ε₁ * tensorSigmaMin F.tensor) ^ 2 +
        (1 / 8 : ℝ) * (ε₁ * tensorSigmaMin F.tensor) ^ 3 ≤ C) :
    tensorFrobNorm (Fhat.tensor - F.tensor) ≤
      C * max (tensorSigmaMax F.tensor) 1 * factorDist Fhat F := by
  obtain ⟨Q, R, halign⟩ := exists_optimal_alignment hr₁ hr₂ hF hlt
  set Ftilde := groupActFactor Q R Fhat
  have hten : Ftilde.tensor = Fhat.tensor := tensor_groupActFactor Q R Fhat
  have hdist_eq : factorDist Ftilde F = factorDist Fhat F := by
    rw [factorDist_def, factorDist_def, factorDist_groupActFactor]
  set τ := ε₁ * tensorSigmaMin F.tensor
  have hexp := factor_tensor_error_expansion hF halign (hdist_eq.le.trans hdist)
  rw [hten, hdist_eq] at hexp
  have hζ_nn : 0 ≤ max (tensorSigmaMax F.tensor) 1 := le_trans zero_le_one (le_max_right _ _)
  have hd_nn : 0 ≤ factorDist Fhat F := factorDist_nonneg Fhat F
  calc tensorFrobNorm (Fhat.tensor - F.tensor)
      ≤ max (tensorSigmaMax F.tensor) 1 *
          (Real.sqrt 6 + (5 / 2 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 + (1 / 8 : ℝ) * τ ^ 3) *
          factorDist Fhat F := hexp
    _ ≤ max (tensorSigmaMax F.tensor) 1 * C * factorDist Fhat F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hζ_nn) hd_nn
    _ = C * max (tensorSigmaMax F.tensor) 1 * factorDist Fhat F := by ring

/-- **Lemma 2 (`lem:tentofac`, sharp unconditional bound)**: For all `ε₁` with
`factorDist Fhat F < min 1 (tensorSigmaMin F.tensor)` and
`factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor`,
`‖F̂.tensor - F.tensor‖_F ≤ √6 (1 + ε₁ σ_min)³ ζ dist(F̂, F)`. -/
theorem tensor_error_le_factor_dist {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (hlt : factorDist Fhat F < min 1 (tensorSigmaMin F.tensor))
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor) :
    let ζ := max (tensorSigmaMax F.tensor) 1
    let τ := ε₁ * tensorSigmaMin F.tensor
    tensorFrobNorm (Fhat.tensor - F.tensor) ≤
      Real.sqrt 6 * (1 + τ) ^ 3 * ζ * factorDist Fhat F := by
  dsimp only
  set τ := ε₁ * tensorSigmaMin F.tensor
  have hτ : 0 ≤ τ := (factorDist_nonneg Fhat F).trans hdist
  have hs6_ge : (5 / 2 : ℝ) ≤ 3 * Real.sqrt 6 := by
    have : 2 ≤ Real.sqrt 6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  refine tensor_error_le_poly_of_lt hr₁ hr₂ hF hlt hdist ?_
  have hc1 : (5 / 2 : ℝ) * τ ≤ 3 * Real.sqrt 6 * τ := mul_le_mul_of_nonneg_right hs6_ge hτ
  have hc2 : (3 / 2 : ℝ) * τ ^ 2 ≤ 3 * Real.sqrt 6 * τ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg τ)
  have hc3 : (1 / 8 : ℝ) * τ ^ 3 ≤ Real.sqrt 6 * τ ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hτ 3)
  linarith [show Real.sqrt 6 * (1 + τ) ^ 3 =
    Real.sqrt 6 + 3 * Real.sqrt 6 * τ + 3 * Real.sqrt 6 * τ ^ 2 + Real.sqrt 6 * τ ^ 3 by ring]

/-- **Lemma 2 (`lem:tentofac`, constant `2` for `1 / 8 ≤ τ`)**: When `1 / 8 ≤ ε₁ * σ_min`,
`‖F̂.tensor - F.tensor‖_F ≤ 2 (1 + ε₁ σ_min)³ ζ dist(F̂, F)`. -/
theorem tensor_error_le_factor_dist_two_of_le {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (hlt : factorDist Fhat F < min 1 (tensorSigmaMin F.tensor))
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor)
    (hτ_ge : 1 / 8 ≤ ε₁ * tensorSigmaMin F.tensor) :
    let ζ := max (tensorSigmaMax F.tensor) 1
    let τ := ε₁ * tensorSigmaMin F.tensor
    tensorFrobNorm (Fhat.tensor - F.tensor) ≤ 2 * (1 + τ) ^ 3 * ζ * factorDist Fhat F := by
  dsimp only
  set τ := ε₁ * tensorSigmaMin F.tensor
  have hs6 : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set u := τ - 1 / 8
  have hu : 0 ≤ u := sub_nonneg.mpr hτ_ge
  have hid : 2 * (1 + τ) ^ 3 -
      ((5 / 2 : ℝ) + (5 / 2 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 + (1 / 8 : ℝ) * τ ^ 3) =
      (15 / 8 : ℝ) * u ^ 3 + (333 / 64 : ℝ) * u ^ 2 + (2413 / 512 : ℝ) * u + 47 / 4096 := by
    dsimp [u]; ring
  refine tensor_error_le_poly_of_lt hr₁ hr₂ hF hlt hdist ?_
  have hnn : 0 ≤ (15 / 8 : ℝ) * u ^ 3 + (333 / 64 : ℝ) * u ^ 2 +
      (2413 / 512 : ℝ) * u + 47 / 4096 := by positivity
  linarith

/-- **Lemma 2 (`lem:tentofac`, paper constant `4 / 3` when `1 / 2 ≤ τ`)**: When
`1 / 2 ≤ ε₁ * σ_min`, `‖F̂.tensor - F.tensor‖_F ≤ (4 / 3) (1 + ε₁ σ_min)³ ζ dist(F̂, F)`. -/
theorem tensor_error_le_factor_dist_four_thirds {m n r₁ r₂ : ℕ}
    {Fhat F : FactorTriple m n r₁ r₂} {ε₁ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hF : IsGroundTruthTucker F)
    (hlt : factorDist Fhat F < min 1 (tensorSigmaMin F.tensor))
    (hdist : factorDist Fhat F ≤ ε₁ * tensorSigmaMin F.tensor)
    (hτ_ge : 1 / 2 ≤ ε₁ * tensorSigmaMin F.tensor) :
    let ζ := max (tensorSigmaMax F.tensor) 1
    let τ := ε₁ * tensorSigmaMin F.tensor
    tensorFrobNorm (Fhat.tensor - F.tensor) ≤ (4 / 3) * (1 + τ) ^ 3 * ζ * factorDist Fhat F := by
  dsimp only
  set τ := ε₁ * tensorSigmaMin F.tensor
  have hs6 : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set u := τ - 1 / 2
  have hu : 0 ≤ u := sub_nonneg.mpr hτ_ge
  have hid : (4 / 3 : ℝ) * (1 + τ) ^ 3 -
      ((5 / 2 : ℝ) + (5 / 2 : ℝ) * τ + (3 / 2 : ℝ) * τ ^ 2 + (1 / 8 : ℝ) * τ ^ 3) =
      (29 / 24 : ℝ) * u ^ 3 + (69 / 16 : ℝ) * u ^ 2 + (157 / 32 : ℝ) * u + 23 / 64 := by
    dsimp [u]; ring
  refine tensor_error_le_poly_of_lt hr₁ hr₂ hF hlt hdist ?_
  have hnn : 0 ≤ (29 / 24 : ℝ) * u ^ 3 + (69 / 16 : ℝ) * u ^ 2 +
      (157 / 32 : ℝ) * u + 23 / 64 := by positivity
  linarith

end Lemma7

end Papers.arxiv_2608_05463

end
