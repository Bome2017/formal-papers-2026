module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zeng, Houde Liu, Kurunathan
   Ratnavelu, "A Counterexample to the Tang Zhang Schatten Norm Conjecture and Sharp Positive
   Results", arXiv:2608.15558, https://arxiv.org/abs/2608.15558. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2608_15558.BestConstants
public import Papers.arxiv_2608_15558.Defs
public import Papers.arxiv_2608_15558.RankOneOuter

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Exact 2 × 2 Counterexample Disproving the Tang–Zhang Conjecture for arXiv:2608.15558

This module formalizes the explicit real `2 × 2` rank-one counterexample at `p = 3 / 2`,
computes the exact singular values of `A₁ + A₂` and eigenvalues of `|A₁| + |A₂|`, verifies the
seven rational certificates separating the attained Schatten `3 / 2`-ratio above `207 / 200` and
the conjectured constant `C^TZ_{3/2, 2}` below `207 / 200`, and deduces `¬ TangZhangConjecture`.

## Main declarations

- **Explicit counterexample vectors, matrices, and families**:
  `Papers.arxiv_2608_15558.counterexampleE`,
  `Papers.arxiv_2608_15558.counterexampleU`,
  `Papers.arxiv_2608_15558.counterexampleV`,
  `Papers.arxiv_2608_15558.counterexampleA₁`,
  `Papers.arxiv_2608_15558.counterexampleA₂`,
  `Papers.arxiv_2608_15558.counterexampleFamilyℝ`,
  `Papers.arxiv_2608_15558.counterexampleFamily`.
- **Exact Schatten `3 / 2`-norms and rational separation**:
  `Papers.arxiv_2608_15558.schattenNorm_three_halves_counterexample_sum`,
  `Papers.arxiv_2608_15558.schattenNorm_three_halves_counterexample_abs_sum`,
  `Papers.arxiv_2608_15558.counterexample_ratio_gt`,
  `Papers.arxiv_2608_15558.tangZhangConst_three_halves_two_lt`.
- **Main theorem and refutation**:
  `Papers.arxiv_2608_15558.exists_counterexample_fin_two_real`,
  `Papers.arxiv_2608_15558.exists_counterexample_fin_two`,
  `Papers.arxiv_2608_15558.tangZhangConst_three_halves_two_lt_schattenAbsRankOneConstFixed`,
  `Papers.arxiv_2608_15558.tangZhangConst_three_halves_two_lt_schattenAbsConst`,
  `Papers.arxiv_2608_15558.not_tangZhangConjecture`.

## Source correspondence

Corresponds to Section 1 and Section 2
(`\label{sec:counterexample}`,
`\label{eq:cert1}`–`\label{eq:cert7}`) of
`paper.tex` (`arXiv:2608.15558`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15558

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder

/-! ### Explicit Rank-One Counterexample Vectors and Matrices -/

section ExplicitMatrices

/-- First unit vector `(1, 0)` in `ℝ²` used in the rank-one counterexample. -/
def counterexampleE : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Second left unit vector `(39 / 40, √79 / 40)` in `ℝ²` used in the rank-one counterexample. -/
def counterexampleU : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![39 / 40, √79 / 40]

/-- Second right unit vector `(5 / 8, √39 / 8)` in `ℝ²` used in the rank-one counterexample. -/
def counterexampleV : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5 / 8, √39 / 8]

/-- Definitional expansion of `counterexampleE`. -/
theorem counterexampleE_def :
    counterexampleE = WithLp.toLp 2 ![1, 0] := by
  delta counterexampleE; rfl

/-- Definitional expansion of `counterexampleU`. -/
theorem counterexampleU_def :
    counterexampleU = WithLp.toLp 2 ![39 / 40, √79 / 40] := by
  delta counterexampleU; rfl

/-- Definitional expansion of `counterexampleV`. -/
theorem counterexampleV_def :
    counterexampleV = WithLp.toLp 2 ![5 / 8, √39 / 8] := by
  delta counterexampleV; rfl

private lemma norm_fin2_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])]

/-- The vector `counterexampleE` has Euclidean norm `1`. -/
theorem norm_counterexampleE : ‖counterexampleE‖ = 1 := by
  rw [counterexampleE_def]
  exact norm_fin2_eq_one (by norm_num)

/-- The vector `counterexampleU` has Euclidean norm `1`. -/
theorem norm_counterexampleU : ‖counterexampleU‖ = 1 := by
  rw [counterexampleU_def]
  refine norm_fin2_eq_one ?_
  have h79 : √79 ^ 2 = 79 := Real.sq_sqrt (by norm_num)
  linarith [show (39 / 40 : ℝ) ^ 2 + (√79 / 40) ^ 2 = (1521 + √79 ^ 2) / 1600 by ring]

/-- The vector `counterexampleV` has Euclidean norm `1`. -/
theorem norm_counterexampleV : ‖counterexampleV‖ = 1 := by
  rw [counterexampleV_def]
  refine norm_fin2_eq_one ?_
  have h39 : √39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  linarith [show (5 / 8 : ℝ) ^ 2 + (√39 / 8) ^ 2 = (25 + √39 ^ 2) / 64 by ring]

private lemma counterexampleE_ne_zero : counterexampleE ≠ 0 := fun h ↦ by
  have hn := norm_counterexampleE
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma counterexampleU_ne_zero : counterexampleU ≠ 0 := fun h ↦ by
  have hn := norm_counterexampleU
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma counterexampleV_ne_zero : counterexampleV ≠ 0 := fun h ↦ by
  have hn := norm_counterexampleV
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Real inner product `⟪counterexampleE, counterexampleU⟫_ℝ = 39 / 40`. -/
theorem inner_counterexampleE_counterexampleU :
    ⟪counterexampleE, counterexampleU⟫_ℝ = 39 / 40 := by
  rw [counterexampleE_def, counterexampleU_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  norm_num

/-- Real inner product `⟪counterexampleE, counterexampleV⟫_ℝ = 5 / 8`. -/
theorem inner_counterexampleE_counterexampleV :
    ⟪counterexampleE, counterexampleV⟫_ℝ = 5 / 8 := by
  rw [counterexampleE_def, counterexampleV_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  norm_num

/-- First real `2 × 2` rank-one counterexample matrix `e eᵀ`. -/
def counterexampleA₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  rankOneOuter counterexampleE counterexampleE

/-- Second real `2 × 2` rank-one counterexample matrix `u vᵀ`. -/
def counterexampleA₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  rankOneOuter counterexampleU counterexampleV

/-- Definitional expansion of `counterexampleA₁`. -/
theorem counterexampleA₁_def :
    counterexampleA₁ = rankOneOuter counterexampleE counterexampleE := by
  delta counterexampleA₁; rfl

/-- Definitional expansion of `counterexampleA₂`. -/
theorem counterexampleA₂_def :
    counterexampleA₂ = rankOneOuter counterexampleU counterexampleV := by
  delta counterexampleA₂; rfl

/-- Explicit matrix entries of `counterexampleA₁`. -/
theorem counterexampleA₁_eq :
    counterexampleA₁ = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [counterexampleA₁_def, counterexampleE_def]

/-- Explicit matrix entries of `counterexampleA₂`. -/
theorem counterexampleA₂_eq :
    counterexampleA₂ = !![39 / 64, 39 * √39 / 320; √79 / 64, √3081 / 320] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [counterexampleA₂_def, counterexampleU_def, counterexampleV_def]; norm_num
  · simp [counterexampleA₂_def, counterexampleU_def, counterexampleV_def]; ring
  · simp [counterexampleA₂_def, counterexampleU_def, counterexampleV_def]; ring
  · have hsqrt : √79 * √39 = √3081 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    simp only [Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one,
      counterexampleA₂_def, counterexampleU_def, counterexampleV_def, rankOneOuter_apply,
      star_trivial]
    calc (√79 / 40) * (√39 / 8)
        = (√79 * √39) / 320 := by ring
      _ = √3081 / 320 := by rw [hsqrt]

/-- The matrix `counterexampleA₁` has rank `1`. -/
theorem counterexampleA₁_rank : counterexampleA₁.rank = 1 := by
  rw [counterexampleA₁_def, ← one_smul ℝ (rankOneOuter counterexampleE counterexampleE)]
  exact rank_smul_rankOneOuter_eq_one one_ne_zero counterexampleE_ne_zero
    counterexampleE_ne_zero

/-- The matrix `counterexampleA₂` has rank `1`. -/
theorem counterexampleA₂_rank : counterexampleA₂.rank = 1 := by
  rw [counterexampleA₂_def, ← one_smul ℝ (rankOneOuter counterexampleU counterexampleV)]
  exact rank_smul_rankOneOuter_eq_one one_ne_zero counterexampleU_ne_zero
    counterexampleV_ne_zero

/-- Matrix modulus `|counterexampleA₁| = e eᵀ`. -/
theorem abs_counterexampleA₁ :
    CFC.abs counterexampleA₁ = rankOneOuter counterexampleE counterexampleE := by
  have h := abs_smul_rankOneOuter (𝕜 := ℝ) zero_le_one norm_counterexampleE norm_counterexampleE
  simpa [counterexampleA₁_def] using h

/-- Matrix modulus `|counterexampleA₂| = v vᵀ`. -/
theorem abs_counterexampleA₂ :
    CFC.abs counterexampleA₂ = rankOneOuter counterexampleV counterexampleV := by
  have h := abs_smul_rankOneOuter (𝕜 := ℝ) zero_le_one norm_counterexampleU norm_counterexampleV
  simpa [counterexampleA₂_def] using h

/-- The real pair `(counterexampleA₁, counterexampleA₂)` indexed by `Fin 2`. -/
def counterexampleFamilyℝ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![counterexampleA₁, counterexampleA₂]

/-- The complexified pair `(counterexampleA₁, counterexampleA₂)` indexed by `Fin 2`. -/
def counterexampleFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k ↦ (counterexampleFamilyℝ k).map Complex.ofReal

/-- Definitional expansion of `counterexampleFamilyℝ`. -/
theorem counterexampleFamilyℝ_def :
    counterexampleFamilyℝ = ![counterexampleA₁, counterexampleA₂] := by
  delta counterexampleFamilyℝ; rfl

/-- Definitional expansion of `counterexampleFamily`. -/
theorem counterexampleFamily_def :
    counterexampleFamily = fun k ↦ (counterexampleFamilyℝ k).map Complex.ofReal := by
  delta counterexampleFamily; rfl

/-- The real counterexample family is nonzero. -/
theorem counterexampleFamilyℝ_ne_zero : counterexampleFamilyℝ ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have hr := counterexampleA₁_rank
  rw [counterexampleFamilyℝ_def] at h1
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h1
  rw [h1, rank_zero] at hr
  omega

/-- The complexified counterexample family is nonzero. -/
theorem counterexampleFamily_ne_zero : counterexampleFamily ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  rw [counterexampleFamily_def, counterexampleFamilyℝ_def] at h1
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h1
  have hr : (counterexampleA₁.map Complex.ofReal).rank = 1 := by
    rw [rank_map_ofReal, counterexampleA₁_rank]
  rw [h1, rank_zero] at hr
  omega

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

/-- Every matrix in `counterexampleFamilyℝ` has rank `1`. -/
theorem counterexampleFamilyℝ_rank (k : Fin 2) : (counterexampleFamilyℝ k).rank = 1 := by
  rw [counterexampleFamilyℝ_def]
  rcases fin_two_cases k with rfl | rfl
  · exact counterexampleA₁_rank
  · exact counterexampleA₂_rank

/-- Every matrix in `counterexampleFamily` has rank `1`. -/
theorem counterexampleFamily_rank (k : Fin 2) : (counterexampleFamily k).rank = 1 := by
  rw [counterexampleFamily_def, rank_map_ofReal]
  exact counterexampleFamilyℝ_rank k

end ExplicitMatrices

/-! ### Exact Singular Values, Eigenvalues, and Schatten `3/2`-Norms -/

section SchattenNormComputation

private lemma inner_self_e : ⟪counterexampleE, counterexampleE⟫_ℝ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, norm_counterexampleE]

private lemma inner_self_u : ⟪counterexampleU, counterexampleU⟫_ℝ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, norm_counterexampleU]

private lemma inner_self_v : ⟪counterexampleV, counterexampleV⟫_ℝ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, norm_counterexampleV]

private lemma inner_u_e : ⟪counterexampleU, counterexampleE⟫_ℝ = 39 / 40 := by
  rw [real_inner_comm, inner_counterexampleE_counterexampleU]

private lemma inner_v_e : ⟪counterexampleV, counterexampleE⟫_ℝ = 5 / 8 := by
  rw [real_inner_comm, inner_counterexampleE_counterexampleV]

private lemma norm_sq_e_add_v : ‖counterexampleE + counterexampleV‖ ^ 2 = 13 / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_self_e, inner_self_v, inner_counterexampleE_counterexampleV, inner_v_e]
  norm_num

private lemma norm_sq_e_sub_v : ‖counterexampleE - counterexampleV‖ ^ 2 = 3 / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_self_e, inner_self_v, inner_counterexampleE_counterexampleV, inner_v_e]
  norm_num

private lemma inner_e_add_v_e_sub_v :
    ⟪counterexampleE + counterexampleV, counterexampleE - counterexampleV⟫_ℝ = 0 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, inner_self_e, inner_self_v,
    inner_counterexampleE_counterexampleV, inner_v_e]
  ring

private lemma norm_e_add_v_ne_zero : ‖counterexampleE + counterexampleV‖ ≠ 0 := fun h ↦ by
  have hsq := norm_sq_e_add_v
  rw [h] at hsq
  norm_num at hsq

private lemma norm_e_sub_v_ne_zero : ‖counterexampleE - counterexampleV‖ ≠ 0 := fun h ↦ by
  have hsq := norm_sq_e_sub_v
  rw [h] at hsq
  norm_num at hsq

private def counterexampleEigenVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![‖counterexampleE + counterexampleV‖⁻¹ • (counterexampleE + counterexampleV),
    ‖counterexampleE - counterexampleV‖⁻¹ • (counterexampleE - counterexampleV)]

private lemma orthonormal_counterexampleEigenVec : Orthonormal ℝ counterexampleEigenVec := by
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [counterexampleEigenVec, Matrix.cons_val_zero, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ norm_e_add_v_ne_zero
    · simp only [counterexampleEigenVec, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ norm_e_sub_v_ne_zero
  · intro i j hij
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · simp only [counterexampleEigenVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_smul_left, inner_smul_right,
        inner_e_add_v_e_sub_v, mul_zero]
    · simp only [counterexampleEigenVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_smul_left, inner_smul_right]
      rw [real_inner_comm, inner_e_add_v_e_sub_v, mul_zero, mul_zero]
    · exact absurd rfl hij

private def counterexampleEigenbasis : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  OrthonormalBasis.mk orthonormal_counterexampleEigenVec <| le_of_eq <| Eq.symm <|
    Submodule.eq_top_of_finrank_eq <|
      (finrank_span_eq_card orthonormal_counterexampleEigenVec.linearIndependent).trans (by
        simp [finrank_euclideanSpace])

private lemma sum_adjoint_comp_self_e_add_v :
    let S := counterexampleA₁ + counterexampleA₂
    (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin)
      (counterexampleE + counterexampleV) =
      (1027 / 320 : ℝ) • (counterexampleE + counterexampleV) := by
  intro S
  have hS : S.toEuclideanLin (counterexampleE + counterexampleV) =
      (13 / 8 : ℝ) • (counterexampleE + counterexampleU) := by
    simp only [S, counterexampleA₁_def, counterexampleA₂_def, map_add, LinearMap.add_apply,
      toEuclideanLin_rankOneOuter, inner_self_e, inner_counterexampleE_counterexampleV,
      inner_v_e, inner_self_v]
    module
  have hSadj : LinearMap.adjoint S.toEuclideanLin =
      (rankOneOuter counterexampleE counterexampleE).toEuclideanLin +
        (rankOneOuter counterexampleV counterexampleU).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← map_add]
    congr 1
    dsimp only [S]
    rw [counterexampleA₁_def, counterexampleA₂_def, conjTranspose_add,
      conjTranspose_rankOneOuter, conjTranspose_rankOneOuter]
  rw [LinearMap.comp_apply, hS, hSadj]
  simp only [map_smul, map_add, LinearMap.add_apply, toEuclideanLin_rankOneOuter, inner_self_e,
    inner_counterexampleE_counterexampleU, inner_u_e, inner_self_u]
  module

private lemma sum_adjoint_comp_self_e_sub_v :
    let S := counterexampleA₁ + counterexampleA₂
    (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin)
      (counterexampleE - counterexampleV) =
      (3 / 320 : ℝ) • (counterexampleE - counterexampleV) := by
  intro S
  have hS : S.toEuclideanLin (counterexampleE - counterexampleV) =
      (3 / 8 : ℝ) • (counterexampleE - counterexampleU) := by
    simp only [S, counterexampleA₁_def, counterexampleA₂_def, map_add, map_sub,
      LinearMap.add_apply, toEuclideanLin_rankOneOuter, inner_self_e,
      inner_counterexampleE_counterexampleV, inner_v_e, inner_self_v]
    module
  have hSadj : LinearMap.adjoint S.toEuclideanLin =
      (rankOneOuter counterexampleE counterexampleE).toEuclideanLin +
        (rankOneOuter counterexampleV counterexampleU).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← map_add]
    congr 1
    dsimp only [S]
    rw [counterexampleA₁_def, counterexampleA₂_def, conjTranspose_add,
      conjTranspose_rankOneOuter, conjTranspose_rankOneOuter]
  rw [LinearMap.comp_apply, hS, hSadj]
  simp only [map_smul, map_sub, LinearMap.add_apply, toEuclideanLin_rankOneOuter, inner_self_e,
    inner_counterexampleE_counterexampleU, inner_u_e, inner_self_u]
  module

private lemma abs_sum_e_add_v :
    (CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂).toEuclideanLin
      (counterexampleE + counterexampleV) =
      (13 / 8 : ℝ) • (counterexampleE + counterexampleV) := by
  rw [abs_counterexampleA₁, abs_counterexampleA₂]
  simp only [map_add, LinearMap.add_apply, toEuclideanLin_rankOneOuter, inner_self_e,
    inner_counterexampleE_counterexampleV, inner_v_e, inner_self_v]
  module

private lemma abs_sum_e_sub_v :
    (CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂).toEuclideanLin
      (counterexampleE - counterexampleV) =
      (3 / 8 : ℝ) • (counterexampleE - counterexampleV) := by
  rw [abs_counterexampleA₁, abs_counterexampleA₂]
  simp only [map_add, map_sub, LinearMap.add_apply, toEuclideanLin_rankOneOuter, inner_self_e,
    inner_counterexampleE_counterexampleV, inner_v_e, inner_self_v]
  module

private lemma singularValues_sum_sq (k : Fin 2) :
    (counterexampleA₁ + counterexampleA₂).toEuclideanLin.singularValues k ^ 2 =
      ![1027 / 320, 3 / 320] k := by
  let S := counterexampleA₁ + counterexampleA₂
  let μ : Fin 2 → ℝ := ![1027 / 320, 3 / 320]
  have hμ : Antitone μ := by
    intro i j hij
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases j with rfl | rfl
    · exact le_rfl
    · simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  refine S.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    counterexampleEigenbasis hμ (fun i ↦ ?_) k
  have hcoe : counterexampleEigenbasis i = counterexampleEigenVec i := by
    simp [counterexampleEigenbasis]
  rw [hcoe]
  rcases fin_two_cases i with rfl | rfl
  · simp only [counterexampleEigenVec, Matrix.cons_val_zero, μ]
    rw [map_smul, sum_adjoint_comp_self_e_add_v, smul_comm]
    rfl
  · simp only [counterexampleEigenVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, μ]
    rw [map_smul, sum_adjoint_comp_self_e_sub_v, smul_comm]
    rfl

private lemma singularValues_abs_sum (k : Fin 2) :
    (CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂).toEuclideanLin.singularValues k =
      ![13 / 8, 3 / 8] k := by
  let D := CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂
  let μ : Fin 2 → ℝ := ![13 / 8, 3 / 8]
  have hμ_sq : Antitone (fun i ↦ μ i ^ 2) := by
    intro i j hij
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases j with rfl | rfl
    · exact le_rfl
    · simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  have hD_herm : D.IsHermitian :=
    ((posSemidef_abs counterexampleA₁).add (posSemidef_abs counterexampleA₂)).isHermitian
  have hD_adj : LinearMap.adjoint D.toEuclideanLin = D.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hD_herm.eq]
  have heig (i : Fin 2) :
      (LinearMap.adjoint D.toEuclideanLin ∘ₗ D.toEuclideanLin) (counterexampleEigenbasis i) =
        (μ i ^ 2 : ℝ) • counterexampleEigenbasis i := by
    have hcoe : counterexampleEigenbasis i = counterexampleEigenVec i := by
      simp [counterexampleEigenbasis]
    rw [hD_adj, LinearMap.comp_apply, hcoe]
    rcases fin_two_cases i with rfl | rfl
    · simp only [counterexampleEigenVec, Matrix.cons_val_zero, D, μ, map_smul, abs_sum_e_add_v,
        smul_smul]
      congr 1
      ring
    · simp only [counterexampleEigenVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, D, μ,
        map_smul, abs_sum_e_sub_v, smul_smul]
      congr 1
      ring
  have hsq := D.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    counterexampleEigenbasis hμ_sq heig k
  have hμ_nonneg : 0 ≤ μ k := by
    rcases fin_two_cases k with rfl | rfl <;> simp [μ] <;> norm_num
  exact (sq_eq_sq₀ (D.toEuclideanLin.singularValues_nonneg k) hμ_nonneg).mp hsq

/-- Exact Schatten `3 / 2`-norm power identity for `counterexampleA₁ + counterexampleA₂`:
`‖A₁ + A₂‖_{3/2}^{3/2} = (1027 / 320)^{3/4} + (3 / 320)^{3/4}`. -/
theorem schattenNorm_three_halves_counterexample_sum :
    schattenNorm (3 / 2) (counterexampleA₁ + counterexampleA₂) ^ (3 / 2 : ℝ) =
      (1027 / 320 : ℝ) ^ (3 / 4 : ℝ) + (3 / 320 : ℝ) ^ (3 / 4 : ℝ) := by
  let S := counterexampleA₁ + counterexampleA₂
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card (Fin 2)), (S.toEuclideanLin.singularValues i) ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (S.toEuclideanLin.singularValues_nonneg i) _
  have hrpow :
      schattenNorm (3 / 2) S ^ (3 / 2 : ℝ) =
        ∑ i : Fin (Fintype.card (Fin 2)), (S.toEuclideanLin.singularValues i) ^ (3 / 2 : ℝ) := by
    rw [schattenNorm_def, ← Real.rpow_mul hsum_nonneg, one_div_mul_cancel (by norm_num),
      Real.rpow_one]
  have hterm (k : Fin 2) :
      (S.toEuclideanLin.singularValues k) ^ (3 / 2 : ℝ) =
        (![1027 / 320, 3 / 320] k : ℝ) ^ (3 / 4 : ℝ) := by
    have hsq := singularValues_sum_sq k
    have hnn : 0 ≤ S.toEuclideanLin.singularValues k := S.toEuclideanLin.singularValues_nonneg k
    have hpow : (S.toEuclideanLin.singularValues k) ^ (3 / 2 : ℝ) =
        ((S.toEuclideanLin.singularValues k) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_mul hnn]
      norm_num
    rw [hpow, Real.rpow_two, hsq]
  rw [hrpow, show Fintype.card (Fin 2) = 2 from Fintype.card_fin 2, Fin.sum_univ_two,
    hterm 0, hterm 1]
  norm_num

/-- Exact Schatten `3 / 2`-norm power identity for `|counterexampleA₁| + |counterexampleA₂|`:
`‖|A₁| + |A₂|‖_{3/2}^{3/2} = (13 / 8)^{3/2} + (3 / 8)^{3/2}`. -/
theorem schattenNorm_three_halves_counterexample_abs_sum :
    schattenNorm (3 / 2) (CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂) ^ (3 / 2 : ℝ) =
      (13 / 8 : ℝ) ^ (3 / 2 : ℝ) + (3 / 8 : ℝ) ^ (3 / 2 : ℝ) := by
  let D := CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card (Fin 2)), (D.toEuclideanLin.singularValues i) ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (D.toEuclideanLin.singularValues_nonneg i) _
  have hrpow :
      schattenNorm (3 / 2) D ^ (3 / 2 : ℝ) =
        ∑ i : Fin (Fintype.card (Fin 2)), (D.toEuclideanLin.singularValues i) ^ (3 / 2 : ℝ) := by
    rw [schattenNorm_def, ← Real.rpow_mul hsum_nonneg, one_div_mul_cancel (by norm_num),
      Real.rpow_one]
  rw [hrpow, show Fintype.card (Fin 2) = 2 from Fintype.card_fin 2, Fin.sum_univ_two,
    singularValues_abs_sum 0, singularValues_abs_sum 1]
  norm_num

end SchattenNormComputation

/-! ### Rational Certificates and Comparison at the Separator `207 / 200` -/

section RationalCertificates

private lemma cert_num_first : (11989 / 5000 : ℝ) ^ 4 < (1027 / 320 : ℝ) ^ 3 := by
  have h : (1027 / 320 : ℝ) ^ 3 - (11989 / 5000 : ℝ) ^ 4 =
      29144230879351 / 40000000000000000 := by norm_num
  linarith

private lemma cert_num_second : (301 / 10000 : ℝ) ^ 4 < (3 / 320 : ℝ) ^ 3 := by
  have h : (3 / 320 : ℝ) ^ 3 - (301 / 10000 : ℝ) ^ 4 =
      124819571 / 40000000000000000 := by norm_num
  linarith

private lemma cert_den_first : (13 / 8 : ℝ) ^ 3 < (4143 / 2000 : ℝ) ^ 2 := by
  have h : (4143 / 2000 : ℝ) ^ 2 - (13 / 8 : ℝ) ^ 3 = 773 / 8000000 := by norm_num
  linarith

private lemma cert_den_second : (3 / 8 : ℝ) ^ 3 < (2297 / 10000 : ℝ) ^ 2 := by
  have h : (2297 / 10000 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 3 = 5543 / 200000000 := by norm_num
  linarith

private lemma cert_ratio :
    (207 / 200 : ℝ) ^ 3 * (5753 / 2500 : ℝ) ^ 2 < (24279 / 10000 : ℝ) ^ 2 := by
  have h : (24279 / 10000 : ℝ) ^ 2 - (207 / 200 : ℝ) ^ 3 * (5753 / 2500 : ℝ) ^ 2 =
      1172956601313 / 50000000000000 := by norm_num
  linarith

private lemma cert_cubic_upper :
    (1103 / 500 : ℝ) ^ 3 - 2 * (1103 / 500 : ℝ) ^ 2 - 1 > 0 := by
  have h : (1103 / 500 : ℝ) ^ 3 - 2 * (1103 / 500 : ℝ) ^ 2 - 1 =
      310727 / 125000000 := by norm_num
  linarith

private lemma cert_const_upper :
    (1103 / 500 : ℝ) ^ 6 / (16 * ((1103 / 500 : ℝ) ^ 2 + 1)) < (207 / 200 : ℝ) ^ 6 := by
  have h : (207 / 200 : ℝ) ^ 6 -
      (1103 / 500 : ℝ) ^ 6 / (16 * ((1103 / 500 : ℝ) ^ 2 + 1)) =
      26731151399029597 / 18772595200000000000 := by norm_num
  linarith

private lemma rpow_three_fourths_gt_of_pow4_lt_pow3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 4 < b ^ 3) : a < b ^ (3 / 4 : ℝ) := by
  have hr : (a ^ 4) ^ (1 / 4 : ℝ) < (b ^ 3) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (pow_nonneg ha 4) h (by norm_num)
  have hL : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hR : (b ^ 3) ^ (1 / 4 : ℝ) = b ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  rwa [hL, hR] at hr

private lemma rpow_three_halves_lt_of_pow3_lt_pow2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 < b ^ 2) : a ^ (3 / 2 : ℝ) < b := by
  have hr : (a ^ 3) ^ (1 / 2 : ℝ) < (b ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (pow_nonneg ha 3) h (by norm_num)
  have hL : (a ^ 3) ^ (1 / 2 : ℝ) = a ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hR : (b ^ 2) ^ (1 / 2 : ℝ) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  rwa [hL, hR] at hr

/-- The counterexample ratio strictly exceeds `207 / 200`. -/
theorem counterexample_ratio_gt :
    (207 / 200 : ℝ) <
      schattenNorm (3 / 2) (counterexampleA₁ + counterexampleA₂) /
        schattenNorm (3 / 2) (CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂) := by
  let S := counterexampleA₁ + counterexampleA₂
  let D := CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂
  have h1 : (11989 / 5000 : ℝ) < (1027 / 320 : ℝ) ^ (3 / 4 : ℝ) :=
    rpow_three_fourths_gt_of_pow4_lt_pow3 (by norm_num) (by norm_num) cert_num_first
  have h2 : (301 / 10000 : ℝ) < (3 / 320 : ℝ) ^ (3 / 4 : ℝ) :=
    rpow_three_fourths_gt_of_pow4_lt_pow3 (by norm_num) (by norm_num) cert_num_second
  have h3 : (13 / 8 : ℝ) ^ (3 / 2 : ℝ) < 4143 / 2000 :=
    rpow_three_halves_lt_of_pow3_lt_pow2 (by norm_num) (by norm_num) cert_den_first
  have h4 : (3 / 8 : ℝ) ^ (3 / 2 : ℝ) < 2297 / 10000 :=
    rpow_three_halves_lt_of_pow3_lt_pow2 (by norm_num) (by norm_num) cert_den_second
  have hnum : (24279 / 10000 : ℝ) < schattenNorm (3 / 2) S ^ (3 / 2 : ℝ) := by
    rw [schattenNorm_three_halves_counterexample_sum]
    linarith
  have hden : schattenNorm (3 / 2) D ^ (3 / 2 : ℝ) < 5753 / 2500 := by
    rw [schattenNorm_three_halves_counterexample_abs_sum]
    linarith
  have hq3 : (207 / 200 : ℝ) ^ (3 / 2 : ℝ) * (5753 / 2500 : ℝ) < 24279 / 10000 := by
    have hr : ((207 / 200 : ℝ) ^ 3 * (5753 / 2500 : ℝ) ^ 2) ^ (1 / 2 : ℝ) <
        ((24279 / 10000 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) cert_ratio (by norm_num)
    have hL : ((207 / 200 : ℝ) ^ 3 * (5753 / 2500 : ℝ) ^ 2) ^ (1 / 2 : ℝ) =
        (207 / 200 : ℝ) ^ (3 / 2 : ℝ) * (5753 / 2500 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      norm_num
    have hR : ((24279 / 10000 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 24279 / 10000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [hL, hR] at hr
  have hD_pos : 0 < schattenNorm (3 / 2) D := by
    have hne : D ≠ 0 := by
      have h := sum_abs_ne_zero_of_ne_zero counterexampleFamilyℝ_ne_zero
      simpa [D, counterexampleFamilyℝ_def, Fin.sum_univ_two] using h
    exact lt_of_le_of_ne (schattenNorm_nonneg _ D)
      (Ne.symm ((schattenNorm_eq_zero_iff (by norm_num)).not.mpr hne))
  have hD_rpow_pos : 0 < schattenNorm (3 / 2) D ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hD_pos _
  have hpow : (207 / 200 : ℝ) ^ (3 / 2 : ℝ) <
      (schattenNorm (3 / 2) S / schattenNorm (3 / 2) D) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (schattenNorm_nonneg _ S) (schattenNorm_nonneg _ D),
      lt_div_iff₀ hD_rpow_pos]
    have hmul : (207 / 200 : ℝ) ^ (3 / 2 : ℝ) * schattenNorm (3 / 2) D ^ (3 / 2 : ℝ) <
        (207 / 200 : ℝ) ^ (3 / 2 : ℝ) * (5753 / 2500 : ℝ) :=
      mul_lt_mul_of_pos_left hden (by positivity)
    linarith
  have hfinal := Real.rpow_lt_rpow (by positivity) hpow (show (0 : ℝ) < 2 / 3 by norm_num)
  rw [← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (div_nonneg (schattenNorm_nonneg _ S) (schattenNorm_nonneg _ D))] at hfinal
  simpa [show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num] using hfinal

/-- Exact sixth-power formula `C^6 = t^6 / (16 * (t^2 + 1))` for
`t = √(tangZhangRoot (3 / 2) 2)`. -/
theorem tangZhangConst_three_halves_two_pow_six :
    let t := √(tangZhangRoot (3 / 2) 2)
    tangZhangConst (3 / 2) 2 ^ 6 = t ^ 6 / (16 * (t ^ 2 + 1)) := by
  intro t
  let x := tangZhangRoot (3 / 2) 2
  have hx1 : 1 < x := one_lt_tangZhangRoot (by norm_num) (by norm_num)
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hx_rpow : x ^ (3 / 2 : ℝ) = 2 * x + 1 := by
    have h := tangZhangRoot_rpow_eq (p := 3 / 2) (m := 2) (by norm_num) (by norm_num)
    change x ^ (3 / 2 : ℝ) = 2 * x + ((2 : ℕ) - 1 : ℝ) at h
    norm_num at h
    exact h
  have ht2 : t ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hsub2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have hden_eq : x ^ (3 / 2 : ℝ) + (2 : ℕ) - 1 = 2 * (x + 1) := by
    rw [hx_rpow, add_sub_assoc, hsub2]
    ring
  have hnum_pow : √(x * (x + (2 : ℕ) - 1)) ^ 6 = x ^ 3 * (x + 1) ^ 3 := by
    have h1 : x * (x + (2 : ℕ) - 1) = x * (x + 1) := by rw [add_sub_assoc, hsub2]
    rw [h1, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  have hden_pow : ((x ^ (3 / 2 : ℝ) + (2 : ℕ) - 1) ^ (1 / (3 / 2 : ℝ))) ^ 6 =
      16 * (x + 1) ^ 4 := by
    rw [hden_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h4 : (1 / (3 / 2 : ℝ)) * ((6 : ℕ) : ℝ) = (4 : ℕ) := by norm_num
    rw [h4, Real.rpow_natCast]
    ring
  rw [tangZhangConst_def, div_pow, show tangZhangRoot (3 / 2) 2 = x from rfl,
    hnum_pow, hden_pow, ← ht2]
  have hx1_ne : t ^ 2 + 1 ≠ 0 := by positivity
  field_simp

/-- The square root `t = √(tangZhangRoot (3/2) 2)` satisfies `4 / 3 < t` and `t < 1103 / 500`. -/
theorem tangZhangRoot_three_halves_two_bounds :
    4 / 3 < √(tangZhangRoot (3 / 2) 2) ∧ √(tangZhangRoot (3 / 2) 2) < 1103 / 500 := by
  let x := tangZhangRoot (3 / 2) 2
  let t := √x
  have hx1 : 1 < x := one_lt_tangZhangRoot (by norm_num) (by norm_num)
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hx_pos
  have ht2 : t ^ 2 = x := Real.sq_sqrt hx_pos.le
  have ht3 : t ^ 3 = x ^ (3 / 2 : ℝ) := by
    calc t ^ 3 = (t ^ 2) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le,
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = x ^ (3 / 2 : ℝ) := by rw [ht2]
  have hcubic : t ^ 3 - 2 * t ^ 2 - 1 = 0 := by
    have h := tangZhangRoot_sub_eq_zero (p := 3 / 2) (m := 2) (by norm_num) (by norm_num)
    change x ^ (3 / 2 : ℝ) - 2 * x - ((2 : ℕ) - 1 : ℝ) = 0 at h
    norm_num at h
    rw [ht3, ht2]
    exact h
  have ht_gt2 : 2 < t := by
    have hfac : t ^ 2 * (t - 2) = 1 := by linarith
    nlinarith
  have h43 : 4 / 3 < t := by linarith
  have hT : t < 1103 / 500 := by
    let T : ℝ := 1103 / 500
    have hT2 : 2 < T := by norm_num [T]
    have hdiff : (T ^ 3 - 2 * T ^ 2 - 1) - (t ^ 3 - 2 * t ^ 2 - 1) =
        (T - t) * (T * (T - 2) + t * (t - 2) + T * t) := by ring
    have hpos_lhs : 0 < (T ^ 3 - 2 * T ^ 2 - 1) - (t ^ 3 - 2 * t ^ 2 - 1) := by
      rw [hcubic, sub_zero]
      exact cert_cubic_upper
    have hpos_fac : 0 < T * (T - 2) + t * (t - 2) + T * t := by nlinarith
    rw [hdiff] at hpos_lhs
    nlinarith
  exact ⟨h43, hT⟩

/-- The conjectured Tang–Zhang constant at `p = 3 / 2`, `m = 2` is strictly below `207 / 200`. -/
theorem tangZhangConst_three_halves_two_lt :
    tangZhangConst (3 / 2) 2 < 207 / 200 := by
  let t := √(tangZhangRoot (3 / 2) 2)
  let T : ℝ := 1103 / 500
  have ht_bounds := tangZhangRoot_three_halves_two_bounds
  have ht_pos : 0 < t := lt_trans (by norm_num) ht_bounds.1
  have ht_lt : t < T := ht_bounds.2
  have hC6 : tangZhangConst (3 / 2) 2 ^ 6 < T ^ 6 / (16 * (T ^ 2 + 1)) := by
    rw [tangZhangConst_three_halves_two_pow_six]
    change t ^ 6 / (16 * (t ^ 2 + 1)) < T ^ 6 / (16 * (T ^ 2 + 1))
    have hnum_diff : T ^ 6 * (t ^ 2 + 1) - t ^ 6 * (T ^ 2 + 1) =
        (T ^ 6 - t ^ 6) + T ^ 2 * t ^ 2 * (T ^ 4 - t ^ 4) := by ring
    have hpow6 : t ^ 6 < T ^ 6 := pow_lt_pow_left₀ ht_lt ht_pos.le (by norm_num)
    have hpow4 : t ^ 4 < T ^ 4 := pow_lt_pow_left₀ ht_lt ht_pos.le (by norm_num)
    have hpos_num : 0 < T ^ 6 * (t ^ 2 + 1) - t ^ 6 * (T ^ 2 + 1) := by
      rw [hnum_diff]
      have hprod : 0 ≤ T ^ 2 * t ^ 2 * (T ^ 4 - t ^ 4) := by positivity
      linarith
    have hden1 : 0 < 16 * (t ^ 2 + 1) := by positivity
    have hden2 : 0 < 16 * (T ^ 2 + 1) := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  have hC_lt_pow6 : tangZhangConst (3 / 2) 2 ^ 6 < (207 / 200 : ℝ) ^ 6 :=
    lt_trans hC6 cert_const_upper
  by_contra hle
  have hq_le : (207 / 200 : ℝ) ≤ tangZhangConst (3 / 2) 2 := not_lt.mp hle
  have hq_pow : (207 / 200 : ℝ) ^ 6 ≤ tangZhangConst (3 / 2) 2 ^ 6 :=
    pow_le_pow_left₀ (by norm_num) hq_le 6
  linarith

end RationalCertificates

/-! ### Main Theorem and Refutation of the Tang–Zhang Conjecture -/

section MainTheorem

/-- **Exact counterexample (real matrices)**: for `m = n = 2` and `p = 3 / 2`, there exist real
rank-one `2 × 2` matrices `A₁, A₂` whose Schatten `3 / 2`-ratio exceeds `207 / 200`, while
`tangZhangConst (3 / 2) 2 < 207 / 200`. -/
theorem exists_counterexample_fin_two_real :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
      A₁.rank = 1 ∧ A₂.rank = 1 ∧
      schattenNorm (3 / 2) (A₁ + A₂) /
          schattenNorm (3 / 2) (CFC.abs A₁ + CFC.abs A₂) > 207 / 200 ∧
      (207 / 200 : ℝ) > tangZhangConst (3 / 2) 2 :=
  ⟨counterexampleA₁, counterexampleA₂, counterexampleA₁_rank, counterexampleA₂_rank,
    counterexample_ratio_gt, tangZhangConst_three_halves_two_lt⟩

/-- **Exact counterexample (complexified rank-one pair)**: for `m = n = 2` and `p = 3 / 2`, there
exists a nonzero pair `A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ` of rank-one matrices whose Schatten
`3 / 2`-ratio exceeds `207 / 200 > tangZhangConst (3 / 2) 2`. -/
theorem exists_counterexample_fin_two :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      A ≠ 0 ∧ (∀ k, (A k).rank = 1) ∧
      schattenNorm (3 / 2) (∑ k, A k) /
          schattenNorm (3 / 2) (∑ k, CFC.abs (A k)) > 207 / 200 ∧
      (207 / 200 : ℝ) > tangZhangConst (3 / 2) 2 := by
  refine ⟨counterexampleFamily, counterexampleFamily_ne_zero, counterexampleFamily_rank, ?_,
    tangZhangConst_three_halves_two_lt⟩
  have hsum :
      ∑ k : Fin 2, counterexampleFamily k =
        (counterexampleA₁ + counterexampleA₂).map Complex.ofReal := by
    rw [Fin.sum_univ_two, counterexampleFamily_def, counterexampleFamilyℝ_def]
    ext i j
    simp
  have habs_sum :
      ∑ k : Fin 2, CFC.abs (counterexampleFamily k) =
        (CFC.abs counterexampleA₁ + CFC.abs counterexampleA₂).map Complex.ofReal := by
    rw [Fin.sum_univ_two, counterexampleFamily_def, counterexampleFamilyℝ_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      abs_map_ofReal]
    ext i j
    simp
  rw [hsum, habs_sum, schattenNorm_map_ofReal (by norm_num),
    schattenNorm_map_ofReal (by norm_num)]
  exact counterexample_ratio_gt

/-- At `p = 3 / 2` and `m = n = 2`, the fixed-dimension rank-one best constant strictly exceeds
the conjectured Tang–Zhang constant. -/
theorem tangZhangConst_three_halves_two_lt_schattenAbsRankOneConstFixed :
    tangZhangConst (3 / 2) 2 < schattenAbsRankOneConstFixed (3 / 2) 2 2 := by
  obtain ⟨A, hA, hrk, hgt, hlt⟩ := exists_counterexample_fin_two
  have hle : schattenNorm (3 / 2) (∑ k, A k) / schattenNorm (3 / 2) (∑ k, CFC.abs (A k)) ≤
      schattenAbsRankOneConstFixed (3 / 2) 2 2 :=
    div_le_schattenAbsRankOneConstFixed (by norm_num) hA fun k ↦ (hrk k).le
  linarith

/-- At `p = 3 / 2` and `m = 2`, the all-dimensional best constant `schattenAbsConst (3 / 2) 2`
strictly exceeds `tangZhangConst (3 / 2) 2`. -/
theorem tangZhangConst_three_halves_two_lt_schattenAbsConst :
    tangZhangConst (3 / 2) 2 < schattenAbsConst (3 / 2) 2 :=
  lt_of_lt_of_le tangZhangConst_three_halves_two_lt_schattenAbsRankOneConstFixed
    ((schattenAbsRankOneConstFixed_le_schattenAbsConstFixed (by norm_num)).trans
      (schattenAbsConstFixed_le_schattenAbsConst (by norm_num) (by norm_num)))

/-- **Refutation of the Tang–Zhang Schatten norm conjecture**: `TangZhangConjecture` is false. -/
theorem not_tangZhangConjecture : ¬ TangZhangConjecture := by
  intro h
  rw [tangZhangConjecture_iff] at h
  exact tangZhangConst_three_halves_two_lt_schattenAbsConst.ne'
    (h (m := 2) le_rfl (p := 3 / 2) (by norm_num))

end MainTheorem

end Papers.arxiv_2608_15558
