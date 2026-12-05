module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.SidelnikovWelch
public import PaperLib.Analysis.BanachLocalTheory.WeightedSeidel
import TauCeti.Analysis.InnerProductSpace.KyFan
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Parseval Frame Estimates and the Welch Projection-Constant Bound

This module formalizes the Parseval-frame estimates of Deregowska and Lewandowska's paper
*From Sidelnikov-Welch bounds to projection constants* (`arXiv:2609.29422`):

## Main results

- `Papers.arxiv_2609_29422.sum_mul_norm_frameCol_sq_le`: the elementary Cauchy–Schwarz
  estimate `(∑ i, t_i ‖u_i‖)^2 ≤ m` for a Parseval frame `U * Uᴴ = 1` and `∑ t_i^2 ≤ 1`.
- `Papers.arxiv_2609_29422.bukh_cox_parseval_real`,
  `Papers.arxiv_2609_29422.bukh_cox_parseval_complex`: Lemma 3.1, bounding
  `∑_{i,j} t_i t_j |⟪u_i, u_j⟫|` in terms of `(∑_i t_i ‖u_i‖)^2` via Theorem 2.1 at order `t = 2`.
- `Papers.arxiv_2609_29422.parseval_gram_abs_sum_le_ktj_real`,
  `Papers.arxiv_2609_29422.parseval_gram_abs_sum_le_ktj_complex`: the immediate
  König–Tomczak-Jaegermann Parseval-level upper bounds.
- `Papers.arxiv_2609_29422.hasETF_iff_exists_parseval_equiangular`: equivalence between
  existence of a unit-norm `ETF(m, N)` and existence of an equiangular Parseval frame.
- `Papers.arxiv_2609_29422.parseval_gram_abs_sum_le_welchProjBound`,
  `Papers.arxiv_2609_29422.exists_parseval_gram_abs_sum_eq_welchProjBound_iff_hasETF`:
  the Foucart–Skrzypek Welch projection-constant upper bound `δ_{m,N}` and its equality
  characterization in terms of `HasETF 𝕜 m N`.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace Matrix

section ElementaryEstimate

private theorem sum_norm_frameCol_sq_eq_card {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1) :
    ∑ i : Fin N, ‖Matrix.frameCol U i‖ ^ 2 = (m : ℝ) := by
  have htr : (Uᴴ * U).trace = (m : 𝕜) := by
    rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]
  have htr' : (Uᴴ * U).trace = ((∑ i : Fin N, ‖Matrix.frameCol U i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.trace, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, ← Matrix.inner_frameCol_eq_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  exact (RCLike.ofReal_inj (K := 𝕜)).mp (by simpa using htr'.symm.trans htr)

/-- Elementary Parseval-frame estimate: for `U : Matrix (Fin m) (Fin N) 𝕜` with `U * Uᴴ = 1`
and `t : Fin N → ℝ` with `∑ i, t i ^ 2 ≤ 1`,
`(∑ i, t i * ‖Matrix.frameCol U i‖) ^ 2 ≤ m`. -/
theorem sum_mul_norm_frameCol_sq_le {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht : ∑ i : Fin N, t i ^ 2 ≤ 1) :
    (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 ≤ (m : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    t (fun i ↦ ‖Matrix.frameCol U i‖)
  rw [sum_norm_frameCol_sq_eq_card hU] at hcs
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  calc
    (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2
        ≤ (∑ i : Fin N, t i ^ 2) * (m : ℝ) := hcs
    _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right ht hm_nn
    _ = (m : ℝ) := one_mul _

end ElementaryEstimate

section BukhCoxLemma

private noncomputable def unitFrameCol {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m)
    (U : Matrix (Fin m) (Fin N) 𝕜) (i : Fin N) : EuclideanSpace 𝕜 (Fin m) :=
  if ‖Matrix.frameCol U i‖ = 0 then
    EuclideanSpace.basisFun (Fin m) 𝕜 ⟨0, hm⟩
  else
    ((‖Matrix.frameCol U i‖ : 𝕜))⁻¹ • Matrix.frameCol U i

private theorem norm_unitFrameCol {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m)
    (U : Matrix (Fin m) (Fin N) 𝕜) (i : Fin N) :
    ‖unitFrameCol hm U i‖ = 1 := by
  unfold unitFrameCol
  split_ifs with h0
  · exact (EuclideanSpace.basisFun (Fin m) 𝕜).orthonormal.1 ⟨0, hm⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ h0]

private theorem sum_norm_inner_frameCol_sq_eq {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1) (i : Fin N) :
    ∑ j : Fin N, ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖ ^ 2 =
      ‖Matrix.frameCol U i‖ ^ 2 := by
  have hG2 : (Uᴴ * U) * (Uᴴ * U) = Uᴴ * U := by
    calc
      (Uᴴ * U) * (Uᴴ * U) = Uᴴ * (U * Uᴴ) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (1 : Matrix (Fin m) (Fin m) 𝕜) * U := by rw [hU]
      _ = Uᴴ * U := by simp
  have hdiag : ((Uᴴ * U) * (Uᴴ * U)) i i = (Uᴴ * U) i i := congrArg (fun M ↦ M i i) hG2
  have hG_herm : (Uᴴ * U)ᴴ = Uᴴ * U := by simp
  have hlhs : ((Uᴴ * U) * (Uᴴ * U)) i i =
      ((∑ j : Fin N, ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : (Uᴴ * U) j i = star ((Uᴴ * U) i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrArg (fun M ↦ M j i) hG_herm).symm
    rw [hji, ← Matrix.inner_frameCol_eq_conjTranspose_mul, RCLike.star_def,
      RCLike.mul_conj, RCLike.ofReal_pow]
  have hrhs : (Uᴴ * U) i i = ((‖Matrix.frameCol U i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_pow]
  exact (RCLike.ofReal_inj (K := 𝕜)).mp (hlhs.symm.trans (hdiag.trans hrhs))

private theorem weighted_norm_inner_unitFrameCol {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m)
    (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ) (i j : Fin N) :
    (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
        ‖⟪unitFrameCol hm U i, unitFrameCol hm U j⟫_𝕜‖ =
      t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖ := by
  by_cases hi : ‖Matrix.frameCol U i‖ = 0
  · have hfi : Matrix.frameCol U i = 0 := norm_eq_zero.mp hi
    simp [hfi]
  · by_cases hj : ‖Matrix.frameCol U j‖ = 0
    · have hfj : Matrix.frameCol U j = 0 := norm_eq_zero.mp hj
      simp [hfj]
    · have hui : unitFrameCol hm U i = ((‖Matrix.frameCol U i‖ : 𝕜))⁻¹ • Matrix.frameCol U i := by
        simp [unitFrameCol, hi]
      have huj : unitFrameCol hm U j = ((‖Matrix.frameCol U j‖ : 𝕜))⁻¹ • Matrix.frameCol U j := by
        simp [unitFrameCol, hj]
      rw [hui, huj, inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal,
        norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      field_simp [hi, hj]

private theorem sum_weighted_norm_inner_sq_le {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht_le : ∑ i : Fin N, t i ^ 2 ≤ 1) :
    ∑ i : Fin N, ∑ j : Fin N,
        (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
          ‖⟪unitFrameCol hm U i, unitFrameCol hm U j⟫_𝕜‖ ^ 2 ≤ 1 := by
  let d : Fin N → ℝ := fun i ↦ if ‖Matrix.frameCol U i‖ = 0 then 0 else t i / ‖Matrix.frameCol U i‖
  have hrew : ∀ i j : Fin N,
      (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
          ‖⟪unitFrameCol hm U i, unitFrameCol hm U j⟫_𝕜‖ ^ 2 =
        (d i * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖) *
          (d j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖) := by
    intro i j
    by_cases hi : ‖Matrix.frameCol U i‖ = 0
    · simp [d, hi]
    · by_cases hj : ‖Matrix.frameCol U j‖ = 0
      · simp [d, hj]
      · have hui : unitFrameCol hm U i = ((‖Matrix.frameCol U i‖ : 𝕜))⁻¹ • Matrix.frameCol U i := by
          simp [unitFrameCol, hi]
        have huj : unitFrameCol hm U j = ((‖Matrix.frameCol U j‖ : 𝕜))⁻¹ • Matrix.frameCol U j := by
          simp [unitFrameCol, hj]
        simp only [d, hi, hj, ↓reduceIte, hui, huj, inner_smul_left, inner_smul_right,
          map_inv₀, RCLike.conj_ofReal, norm_mul, norm_inv, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
        field_simp [hi, hj]
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
      ‖⟪unitFrameCol hm U i, unitFrameCol hm U j⟫_𝕜‖ ^ 2
  have hS_prod : S = ∑ p : Fin N × Fin N,
      (d p.1 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) *
        (d p.2 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hrew i j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun p ↦ d p.1 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖)
    (fun p ↦ d p.2 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖)
  rw [← hS_prod] at hcs
  have hfac1 : ∑ p : Fin N × Fin N,
      (d p.1 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) ^ 2 ≤ ∑ i : Fin N, t i ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp_rw [mul_pow, ← Finset.mul_sum, sum_norm_inner_frameCol_sq_eq hU i]
    by_cases hi : ‖Matrix.frameCol U i‖ = 0
    · simp only [d, hi, ↓reduceIte, zero_pow two_ne_zero, zero_mul]
      exact sq_nonneg (t i)
    · simp only [d, hi, ↓reduceIte, div_pow]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hi)]
  have hfac2 : ∑ p : Fin N × Fin N,
      (d p.2 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) ^ 2 =
        ∑ p : Fin N × Fin N,
          (d p.1 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_inner_symm]
  have hS_sq : S ^ 2 ≤ 1 := by
    rw [hfac2] at hcs
    have hnn : 0 ≤ ∑ p : Fin N × Fin N,
        (d p.1 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle1 : ∑ p : Fin N × Fin N,
        (d p.1 * ‖⟪Matrix.frameCol U p.1, Matrix.frameCol U p.2⟫_𝕜‖) ^ 2 ≤ 1 :=
      hfac1.trans ht_le
    nlinarith
  nlinarith

private theorem bukh_cox_core {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht_nn : ∀ i, 0 ≤ t i) (ht_le : ∑ i : Fin N, t i ^ 2 ≤ 1)
    {φ c : ℝ} (hφ : 0 < φ) (hcoef_nn : 0 ≤ 1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2)
    (hsw : c * (∑ i : Fin N, ∑ j : Fin N,
          (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
            ‖⟪unitFrameCol hm U i, unitFrameCol hm U j⟫_𝕜‖ ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N,
          (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
            ‖⟪unitFrameCol hm U i, unitFrameCol hm U j⟫_𝕜‖ ^ 4) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖ ≤
      (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) / (2 * φ) +
        (φ / 2) * (1 - φ ^ 2 / (1 + φ) ^ 2) *
          (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 := by
  let w : Fin N → ℝ := fun i ↦ t i * ‖Matrix.frameCol U i‖
  let u' : Fin N → EuclideanSpace 𝕜 (Fin m) := unitFrameCol hm U
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (ht_nn i) (norm_nonneg _)
  have h1φ_pos : 0 < 1 + φ := by linarith
  have h1φ_sq_pos : 0 < (1 + φ) ^ 2 := sq_pos_of_pos h1φ_pos
  set A₁ : ℝ := ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u' i, u' j⟫_𝕜‖
  set A₂ : ℝ := ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u' i, u' j⟫_𝕜‖ ^ 2
  set A₄ : ℝ := ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u' i, u' j⟫_𝕜‖ ^ 4
  set S₀ : ℝ := ∑ i : Fin N, w i
  have hA₁_eq : A₁ = ∑ i : Fin N, ∑ j : Fin N,
      t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_𝕜‖ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      weighted_norm_inner_unitFrameCol hm U t i j
  have hpt : ∀ i j : Fin N,
      w i * w j * ((‖⟪u' i, u' j⟫_𝕜‖ ^ 2 - φ ^ 2) ^ 2 / (1 + φ) ^ 2) ≤
        w i * w j * (‖⟪u' i, u' j⟫_𝕜‖ - φ) ^ 2 := by
    intro i j
    set x : ℝ := ‖⟪u' i, u' j⟫_𝕜‖
    have hx_le : x ≤ 1 := by
      calc
        x ≤ ‖u' i‖ * ‖u' j‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [norm_unitFrameCol, norm_unitFrameCol, mul_one]
    have hxφ_pos : 0 < x + φ := by linarith [norm_nonneg ⟪u' i, u' j⟫_𝕜]
    have hsq_le : (x + φ) ^ 2 ≤ (1 + φ) ^ 2 :=
      pow_le_pow_left₀ hxφ_pos.le (by linarith) 2
    have hfrac : (x ^ 2 - φ ^ 2) ^ 2 / (1 + φ) ^ 2 ≤ (x - φ) ^ 2 := by
      rw [div_le_iff₀ h1φ_sq_pos]
      have hfac : (x ^ 2 - φ ^ 2) ^ 2 = (x - φ) ^ 2 * (x + φ) ^ 2 := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (hw_nn i) (hw_nn j))
  have hsum_ineq :
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ((‖⟪u' i, u' j⟫_𝕜‖ ^ 2 - φ ^ 2) ^ 2 / (1 + φ) ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * (‖⟪u' i, u' j⟫_𝕜‖ - φ) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
  have hlhs_exp :
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ((‖⟪u' i, u' j⟫_𝕜‖ ^ 2 - φ ^ 2) ^ 2 / (1 + φ) ^ 2) =
        (A₄ - 2 * φ ^ 2 * A₂ + φ ^ 4 * S₀ ^ 2) / (1 + φ) ^ 2 := by
    have hterm : ∀ i j : Fin N,
        w i * w j * ((‖⟪u' i, u' j⟫_𝕜‖ ^ 2 - φ ^ 2) ^ 2 / (1 + φ) ^ 2) =
          (w i * w j * ‖⟪u' i, u' j⟫_𝕜‖ ^ 4 -
            2 * φ ^ 2 * (w i * w j * ‖⟪u' i, u' j⟫_𝕜‖ ^ 2) +
            φ ^ 4 * (w i * w j)) / (1 + φ) ^ 2 := fun i j ↦ by ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [A₂, A₄, S₀]; ring
  have hrhs_exp :
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * (‖⟪u' i, u' j⟫_𝕜‖ - φ) ^ 2 =
        A₂ - 2 * φ * A₁ + φ ^ 2 * S₀ ^ 2 := by
    have hterm : ∀ i j : Fin N,
        w i * w j * (‖⟪u' i, u' j⟫_𝕜‖ - φ) ^ 2 =
          w i * w j * ‖⟪u' i, u' j⟫_𝕜‖ ^ 2 -
            2 * φ * (w i * w j * ‖⟪u' i, u' j⟫_𝕜‖) +
            φ ^ 2 * (w i * w j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    simp only [A₁, A₂, S₀]; ring
  rw [hlhs_exp, hrhs_exp] at hsum_ineq
  have hstep1 :
      ((c - 2 * φ ^ 2) * A₂ + φ ^ 4 * S₀ ^ 2) / (1 + φ) ^ 2 ≤
        (A₄ - 2 * φ ^ 2 * A₂ + φ ^ 4 * S₀ ^ 2) / (1 + φ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ h1φ_sq_pos.le
    linarith
  have hstep2 :
      2 * φ * A₁ ≤
        (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) * A₂ +
          φ ^ 2 * (1 - φ ^ 2 / (1 + φ) ^ 2) * S₀ ^ 2 := by
    have hcomb := hstep1.trans hsum_ineq
    have hne : (1 + φ) ^ 2 ≠ 0 := h1φ_sq_pos.ne'
    have hid :
        (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) * A₂ +
          φ ^ 2 * (1 - φ ^ 2 / (1 + φ) ^ 2) * S₀ ^ 2 =
        A₂ + φ ^ 2 * S₀ ^ 2 - ((c - 2 * φ ^ 2) * A₂ + φ ^ 4 * S₀ ^ 2) / (1 + φ) ^ 2 := by
      field_simp [hne]
      ring
    linarith
  have hA₂_le : A₂ ≤ 1 := sum_weighted_norm_inner_sq_le hm hU ht_le
  have hstep3 :
      2 * φ * A₁ ≤
        (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) +
          φ ^ 2 * (1 - φ ^ 2 / (1 + φ) ^ 2) * S₀ ^ 2 := by
    have hmul : (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) * A₂ ≤
        (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hA₂_le hcoef_nn
    linarith
  rw [← hA₁_eq]
  have h2φ : 0 < 2 * φ := by positivity
  have hdiv :
      (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) / (2 * φ) +
        (φ / 2) * (1 - φ ^ 2 / (1 + φ) ^ 2) * S₀ ^ 2 =
      ((1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) +
        φ ^ 2 * (1 - φ ^ 2 / (1 + φ) ^ 2) * S₀ ^ 2) / (2 * φ) := by
    field_simp [hφ.ne']
  rw [hdiv, le_div_iff₀ h2φ]
  linarith

/-- Real case of Lemma 3.1 (Bukh–Cox type estimate for Parseval frames): for `1 < m`,
a Parseval frame `U : Matrix (Fin m) (Fin N) ℝ` (`U * Uᴴ = 1`), and `t : Fin N → ℝ` with
`t i ≥ 0` and `∑ i, t i ^ 2 ≤ 1`,
`∑_{i,j} t_i t_j |⟪u_i, u_j⟫| ≤`
`((2 + (m - 1) √(m + 2)) / (2 (m + 1)^2)) * ((m + 2) + (∑ t_i ‖u_i‖)^2)`. -/
theorem bukh_cox_parseval_real {m N : ℕ} (hm : 1 < m)
    {U : Matrix (Fin m) (Fin N) ℝ} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht_nn : ∀ i, 0 ≤ t i) (ht_le : ∑ i : Fin N, t i ^ 2 ≤ 1) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * |⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℝ| ≤
      ((2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2)) *
        (((m : ℝ) + 2) + (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2) := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set r : ℝ := Real.sqrt ((m : ℝ) + 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt (by linarith)
  set φ : ℝ := r⁻¹
  have hφ_pos : 0 < φ := inv_pos.mpr hr_pos
  set c : ℝ := 3 / ((m : ℝ) + 2)
  have hφ_sq : φ ^ 2 = ((m : ℝ) + 2)⁻¹ := by
    rw [show φ = r⁻¹ from rfl, inv_pow, hr_sq]
  have h1φ_pos : 0 < 1 + φ := by linarith
  have hcoef_nn : 0 ≤ 1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2 := by
    have hdiff : 2 * φ ^ 2 - c = -φ ^ 2 := by
      rw [show c = 3 / ((m : ℝ) + 2) from rfl, hφ_sq]; ring
    rw [hdiff]
    have hident : 1 + -φ ^ 2 / (1 + φ) ^ 2 = (1 + 2 * φ) / (1 + φ) ^ 2 := by
      field_simp [h1φ_pos.ne']; ring
    rw [hident]
    positivity
  have hsw : c * (∑ i : Fin N, ∑ j : Fin N,
        (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
          ‖⟪unitFrameCol hm1 U i, unitFrameCol hm1 U j⟫_ℝ‖ ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N,
        (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
          ‖⟪unitFrameCol hm1 U i, unitFrameCol hm1 U j⟫_ℝ‖ ^ 4 := by
    have h := recursive_sidelnikov_welch_real (m := m) (N := N) (t := 2) hm1 (by omega)
      (unitFrameCol hm1 U) (norm_unitFrameCol hm1 U) (fun i ↦ t i * ‖Matrix.frameCol U i‖)
    have hcoef : ((2 * ((2 : ℕ) : ℝ) - 1) / ((m : ℝ) + 2 * ((2 : ℕ) : ℝ) - 2)) = c := by
      dsimp only [c]; push_cast; ring_nf
    rw [hcoef] at h
    simpa [Real.norm_eq_abs] using h
  have hcore := bukh_cox_core hm1 hU ht_nn ht_le hφ_pos hcoef_nn hsw
  have hnorm_abs :
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℝ‖ =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * |⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℝ| := by
    simp_rw [Real.norm_eq_abs]
  rw [hnorm_abs] at hcore
  have hrat : (1 - φ ^ 2 / (1 + φ) ^ 2) * (φ / 2) =
      (2 + ((m : ℝ) - 1) * r) / (2 * ((m : ℝ) + 1) ^ 2) := by
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
    have hr1_ne : r + 1 ≠ 0 := by linarith
    have h1φ_eq : 1 + φ = (r + 1) / r := by
      dsimp only [φ]; field_simp [hr_pos.ne']
    have hstep : (1 - φ ^ 2 / (1 + φ) ^ 2) * (φ / 2) = (r + 2) / (2 * (r + 1) ^ 2) := by
      rw [h1φ_eq]
      dsimp only [φ]
      field_simp [hr_pos.ne', hr1_ne]
      ring
    rw [hstep]
    field_simp [hr1_ne, hm1_ne]
    rw [show (m : ℝ) = r ^ 2 - 2 by linarith]
    ring
  have hconst_eq : (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) / (2 * φ) =
      ((2 + ((m : ℝ) - 1) * r) / (2 * ((m : ℝ) + 1) ^ 2)) * ((m : ℝ) + 2) := by
    have hdiff : 2 * φ ^ 2 - c = -φ ^ 2 := by
      rw [show c = 3 / ((m : ℝ) + 2) from rfl, hφ_sq]; ring
    rw [hdiff]
    have hmul : (1 + -φ ^ 2 / (1 + φ) ^ 2) / (2 * φ) =
        ((1 - φ ^ 2 / (1 + φ) ^ 2) * (φ / 2)) * ((m : ℝ) + 2) := by
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by linarith
      field_simp [hφ_pos.ne', h1φ_pos.ne', hm2_ne]
      rw [show φ ^ 2 * ((1 + φ) ^ 2 - φ ^ 2) * ((m : ℝ) + 2) =
          (φ ^ 2 * ((m : ℝ) + 2)) * ((1 + φ) ^ 2 - φ ^ 2) by ring, hφ_sq,
        inv_mul_cancel₀ hm2_ne, one_mul]
      ring
    rw [hmul, hrat]
  have hS_eq : (φ / 2) * (1 - φ ^ 2 / (1 + φ) ^ 2) =
      (2 + ((m : ℝ) - 1) * r) / (2 * ((m : ℝ) + 1) ^ 2) := by
    rw [mul_comm, hrat]
  rw [hconst_eq, hS_eq] at hcore
  linarith

/-- Complex case of Lemma 3.1 (Bukh–Cox type estimate for Parseval frames): for `1 < m`,
a Parseval frame `U : Matrix (Fin m) (Fin N) ℂ` (`U * Uᴴ = 1`), and `t : Fin N → ℝ` with
`t i ≥ 0` and `∑ i, t i ^ 2 ≤ 1`,
`∑_{i,j} t_i t_j ‖⟪u_i, u_j⟫‖ ≤`
`√(m + 1) / 2 + ((1 + (m / 2 - 1) √(m + 1)) / m^2) * (∑ t_i ‖u_i‖)^2`. -/
theorem bukh_cox_parseval_complex {m N : ℕ} (hm : 1 < m)
    {U : Matrix (Fin m) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht_nn : ∀ i, 0 ≤ t i) (ht_le : ∑ i : Fin N, t i ^ 2 ≤ 1) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℂ‖ ≤
      Real.sqrt ((m : ℝ) + 1) / 2 +
        ((1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2) *
          (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set r : ℝ := Real.sqrt ((m : ℝ) + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
  set φ : ℝ := r⁻¹
  have hφ_pos : 0 < φ := inv_pos.mpr hr_pos
  set c : ℝ := 2 / ((m : ℝ) + 1)
  have hφ_sq : φ ^ 2 = ((m : ℝ) + 1)⁻¹ := by
    rw [show φ = r⁻¹ from rfl, inv_pow, hr_sq]
  have hdiff : 2 * φ ^ 2 - c = 0 := by
    rw [show c = 2 / ((m : ℝ) + 1) from rfl, hφ_sq]; ring
  have hcoef_nn : 0 ≤ 1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2 := by
    rw [hdiff]; norm_num
  have hsw : c * (∑ i : Fin N, ∑ j : Fin N,
        (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
          ‖⟪unitFrameCol hm1 U i, unitFrameCol hm1 U j⟫_ℂ‖ ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N,
        (t i * ‖Matrix.frameCol U i‖) * (t j * ‖Matrix.frameCol U j‖) *
          ‖⟪unitFrameCol hm1 U i, unitFrameCol hm1 U j⟫_ℂ‖ ^ 4 := by
    have h := recursive_sidelnikov_welch_complex (m := m) (N := N) (t := 2) hm1 (by omega)
      (unitFrameCol hm1 U) (norm_unitFrameCol hm1 U) (fun i ↦ t i * ‖Matrix.frameCol U i‖)
    have hcoef : (((2 : ℕ) : ℝ) / ((m : ℝ) + ((2 : ℕ) : ℝ) - 1)) = c := by
      dsimp only [c]; push_cast; ring_nf
    rw [hcoef] at h
    exact h
  have hcore := bukh_cox_core hm1 hU ht_nn ht_le hφ_pos hcoef_nn hsw
  have hconst_eq : (1 + (2 * φ ^ 2 - c) / (1 + φ) ^ 2) / (2 * φ) = r / 2 := by
    rw [hdiff, zero_div, add_zero]
    dsimp only [φ]
    field_simp [hr_pos.ne']
  have hS_eq : (φ / 2) * (1 - φ ^ 2 / (1 + φ) ^ 2) =
      (1 + ((m : ℝ) / 2 - 1) * r) / (m : ℝ) ^ 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hr1_ne : r + 1 ≠ 0 := by linarith
    have h1φ_eq : 1 + φ = (r + 1) / r := by
      dsimp only [φ]; field_simp [hr_pos.ne']
    have hstep : (φ / 2) * (1 - φ ^ 2 / (1 + φ) ^ 2) = (r + 2) / (2 * (r + 1) ^ 2) := by
      rw [h1φ_eq]
      dsimp only [φ]
      field_simp [hr_pos.ne', hr1_ne]
      ring
    rw [hstep]
    field_simp [hr1_ne, hm_ne]
    rw [show (m : ℝ) = r ^ 2 - 1 by linarith]
    ring
  rw [hconst_eq, hS_eq] at hcore
  exact hcore

/-- Immediate König–Tomczak-Jaegermann Parseval-level upper bound (real case):
combining Lemma 3.1 with `(∑_i t_i ‖u_i‖)^2 ≤ m` yields
`∑_{i,j} t_i t_j ‖(Uᴴ * U)_{ij}‖ ≤ (2 / (m + 1)) * (1 + ((m - 1) / 2) * √(m + 2))`. -/
theorem parseval_gram_abs_sum_le_ktj_real {m N : ℕ} (hm : 1 < m)
    {U : Matrix (Fin m) (Fin N) ℝ} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht_nn : ∀ i, 0 ≤ t i) (ht_le : ∑ i : Fin N, t i ^ 2 ≤ 1) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ ≤
      (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) := by
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbc := bukh_cox_parseval_real hm hU ht_nn ht_le
  have hmn := sum_mul_norm_frameCol_sq_le hU ht_le
  have hcoef_nn :
      0 ≤ (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2) := by
    have h1 : (0 : ℝ) ≤ ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    positivity
  have hlhs :
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * |⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℝ| := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, Real.norm_eq_abs]
  rw [hlhs]
  calc
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * |⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℝ|
        ≤ ((2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2)) *
            (((m : ℝ) + 2) + (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2) := hbc
    _ ≤ ((2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2)) *
          (((m : ℝ) + 2) + (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoef_nn
    _ = (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) := by
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hm1_ne]
        ring

/-- Immediate König–Tomczak-Jaegermann Parseval-level upper bound (complex case):
combining Lemma 3.1 with `(∑_i t_i ‖u_i‖)^2 ≤ m` yields
`∑_{i,j} t_i t_j ‖(Uᴴ * U)_{ij}‖ ≤ (1 / m) * (1 + (m - 1) * √(m + 1))`. -/
theorem parseval_gram_abs_sum_le_ktj_complex {m N : ℕ} (hm : 1 < m)
    {U : Matrix (Fin m) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht_nn : ∀ i, 0 ≤ t i) (ht_le : ∑ i : Fin N, t i ^ 2 ≤ 1) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ ≤
      (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbc := bukh_cox_parseval_complex hm hU ht_nn ht_le
  have hmn := sum_mul_norm_frameCol_sq_le hU ht_le
  have hcoef_nn :
      0 ≤ (1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) ≤ ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    positivity
  have hlhs :
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℂ‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul]
  rw [hlhs]
  calc
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℂ‖
        ≤ Real.sqrt ((m : ℝ) + 1) / 2 +
            ((1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2) *
              (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 := hbc
    _ ≤ Real.sqrt ((m : ℝ) + 1) / 2 +
          ((1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2) * (m : ℝ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmn hcoef_nn)
    _ = (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) := by
        have hm_ne : (m : ℝ) ≠ 0 := by linarith
        field_simp [hm_ne]
        ring

end BukhCoxLemma

section EquiangularParseval

/-- Equivalence between existence of a unit-norm `ETF(m, N)` and existence of an equiangular
Parseval frame `U : Matrix (Fin m) (Fin N) 𝕜` satisfying Eq. `(ETFangel)`. -/
theorem hasETF_iff_exists_parseval_equiangular {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    HasETF 𝕜 m N ↔
      ∃ U : Matrix (Fin m) (Fin N) 𝕜,
        U * Uᴴ = 1 ∧
        (∀ i : Fin N, ‖Matrix.frameCol U i‖ ^ 2 = (m : ℝ) / (N : ℝ)) ∧
        ∀ i j : Fin N, i ≠ j →
          ‖(Uᴴ * U) i j‖ =
            ((m : ℝ) / (N : ℝ)) *
              Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hmN)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [hasETF_iff]
  constructor
  · rintro ⟨Φ, A, a, hETF⟩
    have hA_eq : A = (N : ℝ) / (m : ℝ) := by
      have htr := hETF.card_mul_bound_eq_card_mul_sq_norm
      simp only [Fintype.card_fin, mul_one] at htr
      exact (eq_div_iff hm_pos.ne').mpr (by linarith)
    set s : ℝ := Real.sqrt ((m : ℝ) / (N : ℝ))
    have hs_sq : s ^ 2 = (m : ℝ) / (N : ℝ) := Real.sq_sqrt (div_nonneg hm_pos.le hN_pos.le)
    refine ⟨(s : 𝕜) • Φ, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hETF.1.2, smul_smul, ← sq,
        ← RCLike.ofReal_pow, hs_sq, ← RCLike.ofReal_mul, hA_eq]
      rw [div_mul_div_cancel₀ hN_pos.ne', div_self hm_pos.ne', RCLike.ofReal_one, one_smul]
    · intro i
      have hcol : Matrix.frameCol ((s : 𝕜) • Φ) i = (s : 𝕜) • Matrix.frameCol Φ i := by
        ext k; simp
      rw [hcol, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, hs_sq,
        hETF.2.norm_frameCol_sq i, mul_one]
    · intro i j hij
      have hN1 : 1 < Fintype.card (Fin N) := by
        rw [Fintype.card_fin]
        by_contra hle
        have hN_eq : N = 1 := by omega
        subst hN_eq
        exact hij (Subsingleton.elim i j)
      have hcoh := hETF.coherence_sq_eq hN1
      simp only [Fintype.card_fin, one_pow, one_mul] at hcoh
      have ha_eq : a = Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))) := by
        rw [← hcoh, Real.sqrt_sq hETF.2.coherence_nonneg]
      have hcol : ∀ k : Fin N,
          Matrix.frameCol ((s : 𝕜) • Φ) k = (s : 𝕜) • Matrix.frameCol Φ k := fun k ↦ by
        ext r; simp
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, hcol i, hcol j,
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul, norm_mul,
        RCLike.norm_ofReal, hETF.2.norm_inner_frameCol_of_ne hij, ← mul_assoc, ← sq, sq_abs,
        hs_sq, ha_eq]
  · rintro ⟨U, hU, hdiag, hoff⟩
    set s : ℝ := Real.sqrt ((N : ℝ) / (m : ℝ))
    have hs_sq : s ^ 2 = (N : ℝ) / (m : ℝ) := Real.sq_sqrt (div_nonneg hN_pos.le hm_pos.le)
    refine ⟨(s : 𝕜) • U, (N : ℝ) / (m : ℝ),
      Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))), ?_⟩
    rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
    refine ⟨⟨div_pos hN_pos hm_pos, ?_⟩, zero_lt_one, Real.sqrt_nonneg _, ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU, ← sq, ← RCLike.ofReal_pow, hs_sq]
    · intro i
      have hcol : Matrix.frameCol ((s : 𝕜) • U) i = (s : 𝕜) • Matrix.frameCol U i := by
        ext k; simp
      rw [hcol, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, hs_sq, hdiag i]
      field_simp [hm_pos.ne', hN_pos.ne']
    · intro i j hij
      have hcol : ∀ k : Fin N,
          Matrix.frameCol ((s : 𝕜) • U) k = (s : 𝕜) • Matrix.frameCol U k := fun k ↦ by
        ext r; simp
      rw [hcol i, hcol j, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul,
        norm_mul, RCLike.norm_ofReal, Matrix.inner_frameCol_eq_conjTranspose_mul, hoff i j hij,
        ← mul_assoc, ← sq, sq_abs, hs_sq]
      field_simp [hm_pos.ne', hN_pos.ne']

end EquiangularParseval

section WelchProjBound

private noncomputable def phaseSign {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (i j : Fin N) : 𝕜 :=
  if (Uᴴ * U) j i = 0 then 1 else star ((Uᴴ * U) j i) / ((‖(Uᴴ * U) j i‖ : ℝ) : 𝕜)

private noncomputable def phaseWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦ (((t i * t j : ℝ) : 𝕜)) * phaseSign U i j

private theorem isSymmetric_toEuclideanLin_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {B : Matrix (Fin N) (Fin N) 𝕜} (hB : B.IsHermitian) :
    (Matrix.toEuclideanLin B).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : (starRingEnd 𝕜) (B j i) = B i j := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrArg (fun M ↦ M i j) hB
  rw [hji]
  ring

private theorem phaseSign_diag {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (i : Fin N) :
    phaseSign U i i = 1 := by
  unfold phaseSign
  split_ifs with h0
  · rfl
  · have hii : (Uᴴ * U) i i = ((‖Matrix.frameCol U i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_pow]
    have hnorm : ‖(Uᴴ * U) i i‖ = ‖Matrix.frameCol U i‖ ^ 2 := by
      rw [hii, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
    have hstar : star ((Uᴴ * U) i i) = ((‖Matrix.frameCol U i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [hii, RCLike.star_def, RCLike.conj_ofReal]
    rw [hstar, hnorm, div_self]
    intro hzero
    apply h0
    rw [hii, hzero]

private theorem norm_phaseSign {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (i j : Fin N) :
    ‖phaseSign U i j‖ = 1 := by
  unfold phaseSign
  split_ifs with h0
  · simp
  · rw [norm_div, norm_star, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]

private theorem phaseSign_mul_gram {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (i j : Fin N) :
    phaseSign U i j * (Uᴴ * U) j i = ((‖(Uᴴ * U) i j‖ : ℝ) : 𝕜) := by
  have hG_herm : (Uᴴ * U)ᴴ = Uᴴ * U := by simp
  have hji_star : (Uᴴ * U) j i = star ((Uᴴ * U) i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrArg (fun M ↦ M j i) hG_herm).symm
  have hnorm_symm : ‖(Uᴴ * U) j i‖ = ‖(Uᴴ * U) i j‖ := by
    rw [hji_star, norm_star]
  unfold phaseSign
  split_ifs with h0
  · rw [h0, mul_zero, ← hnorm_symm, h0, norm_zero, RCLike.ofReal_zero]
  · rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq,
      mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)), hnorm_symm]

private theorem isHermitian_phaseWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ) :
    (phaseWeightedMatrix U t).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, phaseWeightedMatrix, Matrix.of_apply, star_mul',
    RCLike.star_def, RCLike.conj_ofReal]
  have hG_herm : (Uᴴ * U)ᴴ = Uᴴ * U := by simp
  have hij_star : (Uᴴ * U) i j = star ((Uᴴ * U) j i) := by
    simpa [Matrix.conjTranspose_apply] using (congrArg (fun M ↦ M i j) hG_herm).symm
  have hphase : (starRingEnd 𝕜) (phaseSign U j i) = phaseSign U i j := by
    unfold phaseSign
    have h0_iff : (Uᴴ * U) i j = 0 ↔ (Uᴴ * U) j i = 0 := by
      rw [hij_star, star_eq_zero]
    by_cases h0 : (Uᴴ * U) j i = 0
    · have h0' : (Uᴴ * U) i j = 0 := h0_iff.mpr h0
      simp [h0, h0']
    · have h0' : (Uᴴ * U) i j ≠ 0 := fun h ↦ h0 (h0_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0), map_div₀, RCLike.conj_ofReal,
        ← RCLike.star_def, hij_star, star_star, norm_star]
  rw [hphase, mul_comm (t j) (t i), mul_comm]

private theorem orthonormal_frameCol_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1) :
    Orthonormal 𝕜 (Matrix.frameCol Uᴴ) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hU,
    Matrix.one_apply]

private theorem toEuclideanLin_phaseWeightedMatrix_isSymmetric {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ) :
    (Matrix.toEuclideanLin (phaseWeightedMatrix U t)).IsSymmetric :=
  isSymmetric_toEuclideanLin_of_isHermitian (isHermitian_phaseWeightedMatrix U t)

private theorem sum_re_inner_phaseWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ) :
    ∑ a : Fin m,
        RCLike.re ⟪Matrix.toEuclideanLin (phaseWeightedMatrix U t) (Matrix.frameCol Uᴴ a),
          Matrix.frameCol Uᴴ a⟫_𝕜 =
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ := by
  set B : Matrix (Fin N) (Fin N) 𝕜 := phaseWeightedMatrix U t
  have hsym : (Matrix.toEuclideanLin B).IsSymmetric :=
    toEuclideanLin_phaseWeightedMatrix_isSymmetric U t
  have hterm : ∀ a : Fin m,
      ⟪Matrix.toEuclideanLin B (Matrix.frameCol Uᴴ a), Matrix.frameCol Uᴴ a⟫_𝕜 =
        (U * B * Uᴴ) a a := by
    intro a
    rw [hsym]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.frameCol_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
      ← RCLike.star_def, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsumK : ∑ a : Fin m,
      ⟪Matrix.toEuclideanLin B (Matrix.frameCol Uᴴ a), Matrix.frameCol Uᴴ a⟫_𝕜 =
        ((∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ : ℝ) : 𝕜) := by
    simp_rw [hterm]
    have htr : ∑ a : Fin m, (U * B * Uᴴ) a a = (B * (Uᴴ * U)).trace := by
      change (U * B * Uᴴ).trace = (B * (Uᴴ * U)).trace
      rw [Matrix.mul_assoc U B Uᴴ, Matrix.trace_mul_comm U (B * Uᴴ), Matrix.mul_assoc]
    rw [htr, Matrix.trace, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [B, phaseWeightedMatrix, Matrix.of_apply, mul_assoc, phaseSign_mul_gram,
      RCLike.ofReal_mul]
  rw [← map_sum, hsumK, RCLike.ofReal_re]

private theorem toEuclideanLin_basisFun_apply {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) 𝕜) (k i : Fin N) :
    Matrix.toEuclideanLin B (EuclideanSpace.basisFun (Fin N) 𝕜 k) i = B i k := by
  simp only [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin N,
      B i j * EuclideanSpace.single k (1 : 𝕜) j = if j = k then B i k else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hjk]
  simp_rw [hterm]
  simp

private theorem sum_eigenvalues_phaseWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) {t : Fin N → ℝ} (ht : Matrix.IsFeasibleWeight t) :
    let hT := toEuclideanLin_phaseWeightedMatrix_isSymmetric U t
    let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
    ∑ j : Fin N, hT.eigenvalues hn j = 1 := by
  intro hT hn
  set B : Matrix (Fin N) (Fin N) 𝕜 := phaseWeightedMatrix U t
  set T := Matrix.toEuclideanLin B
  set e := hT.eigenvectorBasis hn
  set std := EuclideanSpace.basisFun (Fin N) 𝕜
  have h1 : ∑ j : Fin N, ((hT.eigenvalues hn j : ℝ) : 𝕜) = ∑ j : Fin N, ⟪e j, T (e j)⟫_𝕜 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hT.apply_eigenvectorBasis hn j, inner_smul_right, inner_self_eq_norm_sq_to_K,
      e.orthonormal.1 j, RCLike.ofReal_one, one_pow, mul_one]
  have h2 : ∑ j : Fin N, ⟪e j, T (e j)⟫_𝕜 = ∑ k : Fin N, ⟪std k, T (std k)⟫_𝕜 := by
    have hparseval : ∀ j : Fin N,
        ⟪e j, T (e j)⟫_𝕜 = ∑ k : Fin N, ⟪e j, std k⟫_𝕜 * ⟪std k, T (e j)⟫_𝕜 := fun j ↦ by
      simpa [mul_comm] using (std.sum_inner_mul_inner (e j) (T (e j))).symm
    have hparseval' : ∀ k : Fin N,
        ⟪std k, T (std k)⟫_𝕜 = ∑ j : Fin N, ⟪T (std k), e j⟫_𝕜 * ⟪e j, std k⟫_𝕜 := fun k ↦ by
      rw [← hT (std k) (std k)]
      simpa [mul_comm] using (e.sum_inner_mul_inner (T (std k)) (std k)).symm
    simp_rw [hparseval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hparseval' k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hT (std k) (e j), mul_comm]
  have h3 : ∑ k : Fin N, ⟪std k, T (std k)⟫_𝕜 = (1 : 𝕜) := by
    have hdiag : ∀ k : Fin N, ⟪std k, T (std k)⟫_𝕜 = ((t k ^ 2 : ℝ) : 𝕜) := by
      intro k
      rw [PiLp.inner_apply]
      have hterm : ∀ i : Fin N,
          ⟪std k i, T (std k) i⟫_𝕜 = if i = k then B k k else 0 := by
        intro i
        rw [toEuclideanLin_basisFun_apply]
        by_cases hik : i = k
        · subst hik; simp [std, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
        · simp [std, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hik]
      simp_rw [hterm]
      simp [B, phaseWeightedMatrix, phaseSign_diag, sq, RCLike.ofReal_mul]
    simp_rw [hdiag, ← RCLike.ofReal_sum, ht.sum_sq, RCLike.ofReal_one]
  have htot := h1.trans (h2.trans h3)
  rw [← RCLike.ofReal_sum, ← RCLike.ofReal_one] at htot
  exact (RCLike.ofReal_inj (K := 𝕜)).mp htot

private theorem sum_eigenvalues_sq_phaseWeightedMatrix {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (U : Matrix (Fin m) (Fin N) 𝕜) {t : Fin N → ℝ} (ht : Matrix.IsFeasibleWeight t) :
    let hT := toEuclideanLin_phaseWeightedMatrix_isSymmetric U t
    let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
    ∑ j : Fin N, hT.eigenvalues hn j ^ 2 = 1 := by
  intro hT hn
  set B : Matrix (Fin N) (Fin N) 𝕜 := phaseWeightedMatrix U t
  set T := Matrix.toEuclideanLin B
  set e := hT.eigenvectorBasis hn
  set std := EuclideanSpace.basisFun (Fin N) 𝕜
  have h1 : ∑ j : Fin N, hT.eigenvalues hn j ^ 2 = ∑ j : Fin N, ‖T (e j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hT.apply_eigenvectorBasis hn j, norm_smul, RCLike.norm_ofReal, e.orthonormal.1 j,
      mul_one, sq_abs]
  have h2 : ∑ j : Fin N, ‖T (e j)‖ ^ 2 = ∑ k : Fin N, ‖T (std k)‖ ^ 2 := by
    have hL : ∀ j : Fin N, ‖T (e j)‖ ^ 2 = ∑ k : Fin N, ‖⟪std k, T (e j)⟫_𝕜‖ ^ 2 := fun j ↦
      (std.sum_sq_norm_inner_right (T (e j))).symm
    have hR : ∀ k : Fin N, ‖T (std k)‖ ^ 2 = ∑ j : Fin N, ‖⟪e j, T (std k)⟫_𝕜‖ ^ 2 := fun k ↦
      (e.sum_sq_norm_inner_right (T (std k))).symm
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hT (std k) (e j), norm_inner_symm]
  have h3 : ∑ k : Fin N, ‖T (std k)‖ ^ 2 = 1 := by
    have hcol : ∀ k : Fin N, ‖T (std k)‖ ^ 2 = ∑ i : Fin N, t i ^ 2 * t k ^ 2 := by
      intro k
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toEuclideanLin_basisFun_apply]
      simp only [B, phaseWeightedMatrix, Matrix.of_apply, norm_mul, RCLike.norm_ofReal,
        norm_phaseSign, mul_one, mul_pow, sq_abs]
    simp_rw [hcol, ← Finset.sum_mul, ht.sum_sq, one_mul, ht.sum_sq]
  exact h1.trans (h2.trans h3)

private theorem card_filter_lt_fin {m N : ℕ} (hmN : m ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m)).card = m := by
  have hbij : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hmN, Fin.castLE_injective hmN⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem disjoint_filter_lt_not_lt (m N : ℕ) :
    Disjoint (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m))
      (Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < m)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1

private theorem union_filter_lt_not_lt (m N : ℕ) :
    Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m) ∪
      Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < m) = Finset.univ := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact em _

private theorem card_filter_not_lt_fin {m N : ℕ} (hmN : m ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < m)).card = N - m := by
  have htot := Finset.card_union_of_disjoint (disjoint_filter_lt_not_lt m N)
  rw [union_filter_lt_not_lt, Finset.card_univ, Fintype.card_fin, card_filter_lt_fin hmN] at htot
  omega

private theorem welchProjBound_eq_div {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    welchProjBound m N =
      ((m : ℝ) + Real.sqrt ((m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)))) / (N : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hmN)
  rw [welchProjBound_apply]
  have hrad : (m : ℝ) * Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ)) =
      Real.sqrt ((m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ))) := by
    calc
      (m : ℝ) * Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ))
          = Real.sqrt ((m : ℝ) ^ 2) *
              Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ)) := by
            rw [Real.sqrt_sq hm_pos.le]
      _ = Real.sqrt ((m : ℝ) ^ 2 * (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ))) := by
            congr 1; field_simp [hm_pos.ne']
  field_simp [hN_pos.ne']
  linarith

private theorem welchProjBound_top_sum_le {m N : ℕ} (hm : 1 ≤ m) (hmn : m < N)
    {lam : Fin N → ℝ} (hsum : ∑ j : Fin N, lam j = 1) (hsq : ∑ j : Fin N, lam j ^ 2 = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m), lam j ≤ welchProjBound m N := by
  set S_top : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m)
  set S_bot : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < m)
  set L : ℝ := ∑ j ∈ S_top, lam j
  have hR : ∑ j ∈ S_bot, lam j = 1 - L := by
    have htot : (∑ j ∈ S_top, lam j) + ∑ j ∈ S_bot, lam j = 1 := by
      rw [← Finset.sum_union (disjoint_filter_lt_not_lt m N), union_filter_lt_not_lt, hsum]
    linarith
  have hsq_split : (∑ j ∈ S_top, lam j ^ 2) + ∑ j ∈ S_bot, lam j ^ 2 = 1 := by
    rw [← Finset.sum_union (disjoint_filter_lt_not_lt m N), union_filter_lt_not_lt, hsq]
  have hcs_top : L ^ 2 ≤ (m : ℝ) * ∑ j ∈ S_top, lam j ^ 2 := by
    have hcard : S_top.card = m := card_filter_lt_fin hmn.le
    simpa [L, hcard] using
      Finset.sum_mul_sq_le_sq_mul_sq S_top (fun _ ↦ (1 : ℝ)) lam
  have hcs_bot : (1 - L) ^ 2 ≤ ((N : ℝ) - (m : ℝ)) * ∑ j ∈ S_bot, lam j ^ 2 := by
    have hcard : S_bot.card = N - m := card_filter_not_lt_fin hmn.le
    simpa [hR, hcard, Nat.cast_sub hmn.le] using
      Finset.sum_mul_sq_le_sq_mul_sq S_bot (fun _ ↦ (1 : ℝ)) lam
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmn
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hquad : L ^ 2 / (m : ℝ) + (1 - L) ^ 2 / ((N : ℝ) - (m : ℝ)) ≤ 1 := by
    have h1 : L ^ 2 / (m : ℝ) ≤ ∑ j ∈ S_top, lam j ^ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    have h2 : (1 - L) ^ 2 / ((N : ℝ) - (m : ℝ)) ≤ ∑ j ∈ S_bot, lam j ^ 2 :=
      (div_le_iff₀ hNm_pos).mpr (by linarith)
    linarith
  have hquad_mul :
      ((N : ℝ) - (m : ℝ)) * L ^ 2 + (m : ℝ) * (1 - L) ^ 2 ≤ (m : ℝ) * ((N : ℝ) - (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hquad (mul_nonneg hm_pos.le hNm_pos.le)
    have hsimp : (m : ℝ) * ((N : ℝ) - (m : ℝ)) *
        (L ^ 2 / (m : ℝ) + (1 - L) ^ 2 / ((N : ℝ) - (m : ℝ))) =
        ((N : ℝ) - (m : ℝ)) * L ^ 2 + (m : ℝ) * (1 - L) ^ 2 := by
      field_simp [hm_pos.ne', hNm_pos.ne']
    linarith
  have hsq_bound : ((N : ℝ) * L - (m : ℝ)) ^ 2 ≤ (m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) := by
    nlinarith
  have hlin : (N : ℝ) * L - (m : ℝ) ≤
      Real.sqrt ((m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ))) :=
    Real.le_sqrt_of_sq_le hsq_bound
  rw [welchProjBound_eq_div hm hmn.le, le_div_iff₀ hN_pos]
  linarith

/-- Foucart–Skrzypek Welch projection-constant upper bound at the Parseval-frame level:
for `1 ≤ m ≤ N`, any Parseval frame `U : Matrix (Fin m) (Fin N) 𝕜` (`U * Uᴴ = 1`), and any
feasible weight vector `t : Fin N → ℝ` (`Matrix.IsFeasibleWeight t`),
`∑_{i,j} t_i t_j ‖(Uᴴ * U)_{ij}‖ ≤ welchProjBound m N`. -/
theorem parseval_gram_abs_sum_le_welchProjBound {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht : Matrix.IsFeasibleWeight t) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ ≤ welchProjBound m N := by
  by_cases hmeq : m = N
  · subst hmeq
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [hU', welchProjBound_apply]
    simp only [sub_self, mul_zero, zero_div, Real.sqrt_zero, add_zero, div_self hm_pos.ne',
      mul_one]
    have hsum : ∑ i : Fin m, ∑ j : Fin m, t i * t j * ‖(1 : Matrix (Fin m) (Fin m) 𝕜) i j‖ =
        ∑ i : Fin m, t i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∀ j : Fin m,
          t i * t j * ‖(1 : Matrix (Fin m) (Fin m) 𝕜) i j‖ = if i = j then t i ^ 2 else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [sq]
        · simp [Matrix.one_apply_ne hij, hij]
      simp [hterm]
    rw [hsum, ht.sum_sq]
  · have hmn : m < N := lt_of_le_of_ne hmN hmeq
    let hT := toEuclideanLin_phaseWeightedMatrix_isSymmetric U t
    let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
    have hkf := hT.sum_re_inner_apply_self_le_sum_eigenvalues hn
      (orthonormal_frameCol_conjTranspose hU)
    simp only [Fintype.card_fin] at hkf
    rw [sum_re_inner_phaseWeightedMatrix] at hkf
    exact hkf.trans (welchProjBound_top_sum_le hm hmn
      (sum_eigenvalues_phaseWeightedMatrix U ht) (sum_eigenvalues_sq_phaseWeightedMatrix U ht))

private theorem orthonormal_norm_sum_smul_sq {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    {v : Fin m → EuclideanSpace 𝕜 (Fin N)} (hv : Orthonormal 𝕜 v) (f : Fin m → 𝕜) :
    ‖∑ a : Fin m, f a • v a‖ ^ 2 = ∑ a : Fin m, ‖f a‖ ^ 2 := by
  have hK : ((‖∑ a : Fin m, f a • v a‖ ^ 2 : ℝ) : 𝕜) =
      ((∑ a : Fin m, ‖f a‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, sum_inner, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ b : Fin m,
        ⟪f a • v a, f b • v b⟫_𝕜 = if b = a then ((‖f a‖ ^ 2 : ℝ) : 𝕜) else 0 := by
      intro b
      rw [inner_smul_left, inner_smul_right]
      by_cases hba : b = a
      · subst hba
        rw [inner_self_eq_norm_sq_to_K, hv.1 b, RCLike.ofReal_one, one_pow, mul_one,
          RCLike.conj_mul, RCLike.ofReal_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · rw [hv.2 (Ne.symm hba), mul_zero, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hba)]
    simp_rw [hterm]
    simp
  exact (RCLike.ofReal_inj (K := 𝕜)).mp hK

private theorem eigenvalues_two_valued_of_welch_eq {m N : ℕ} (hm1 : 1 < m) (hmn : m < N)
    {lam : Fin N → ℝ} (hsum : ∑ j : Fin N, lam j = 1) (hsq : ∑ j : Fin N, lam j ^ 2 = 1)
    (hL_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m), lam j =
      welchProjBound m N) :
    let α : ℝ := welchProjBound m N / (m : ℝ)
    let β : ℝ := (1 - welchProjBound m N) / ((N : ℝ) - (m : ℝ))
    0 < α ∧ β < 0 ∧
      (∀ j : Fin N, (j : ℕ) < m → lam j = α) ∧
      (∀ j : Fin N, ¬ (j : ℕ) < m → lam j = β) := by
  intro α β
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmn
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  set S_top : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m)
  set S_bot : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < m)
  set L : ℝ := welchProjBound m N
  have hwelch := welchProjBound_eq_div hm hmn.le
  have hNL_sq : ((N : ℝ) * L - (m : ℝ)) ^ 2 = (m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) := by
    rw [show L = welchProjBound m N from rfl, hwelch, mul_div_cancel₀ _ hN_pos.ne',
      add_sub_cancel_left]
    exact Real.sq_sqrt (by positivity)
  have hL_gt1 : 1 < L := by
    rw [show L = welchProjBound m N from rfl, hwelch, one_lt_div hN_pos]
    have h1 : (N : ℝ) - (m : ℝ) < (m : ℝ) * ((N : ℝ) - 1) := by nlinarith
    have hsq_lt : ((N : ℝ) - (m : ℝ)) ^ 2 < (m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) := by
      nlinarith
    have hsqrt_gt : (N : ℝ) - (m : ℝ) <
        Real.sqrt ((m : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ))) :=
      (Real.sqrt_sq hNm_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt)
    linarith
  have hα_pos : 0 < α := div_pos (by linarith) hm_pos
  have hβ_neg : β < 0 := div_neg_of_neg_of_pos (by linarith) hNm_pos
  have hquad_eq : L ^ 2 / (m : ℝ) + (1 - L) ^ 2 / ((N : ℝ) - (m : ℝ)) = 1 := by
    field_simp [hm_pos.ne', hNm_pos.ne']; nlinarith [hNL_sq]
  have hR_eq : ∑ j ∈ S_bot, lam j = 1 - L := by
    have htot : (∑ j ∈ S_top, lam j) + ∑ j ∈ S_bot, lam j = 1 := by
      rw [← Finset.sum_union (disjoint_filter_lt_not_lt m N), union_filter_lt_not_lt, hsum]
    linarith
  have hsq_split : (∑ j ∈ S_top, lam j ^ 2) + ∑ j ∈ S_bot, lam j ^ 2 = 1 := by
    rw [← Finset.sum_union (disjoint_filter_lt_not_lt m N), union_filter_lt_not_lt, hsq]
  have hvar_zero :
      (∑ j ∈ S_top, (lam j - α) ^ 2) + ∑ j ∈ S_bot, (lam j - β) ^ 2 = 0 := by
    have htop_exp : ∑ j ∈ S_top, (lam j - α) ^ 2 = (∑ j ∈ S_top, lam j ^ 2) - L ^ 2 / (m : ℝ) := by
      have hterm : ∀ j ∈ S_top, (lam j - α) ^ 2 = lam j ^ 2 - 2 * α * lam j + α ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, card_filter_lt_fin hmn.le, nsmul_eq_mul, hL_eq]
      dsimp only [α, L]; field_simp [hm_pos.ne']; ring
    have hbot_exp : ∑ j ∈ S_bot, (lam j - β) ^ 2 =
        (∑ j ∈ S_bot, lam j ^ 2) - (1 - L) ^ 2 / ((N : ℝ) - (m : ℝ)) := by
      have hterm : ∀ j ∈ S_bot, (lam j - β) ^ 2 = lam j ^ 2 - 2 * β * lam j + β ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, card_filter_not_lt_fin hmn.le, nsmul_eq_mul,
        Nat.cast_sub hmn.le, hR_eq]
      dsimp only [β, L]; field_simp [hNm_pos.ne']; ring
    linarith
  have htop0 : ∑ j ∈ S_top, (lam j - α) ^ 2 = 0 := by
    linarith [Finset.sum_nonneg (s := S_top) fun j _ ↦ sq_nonneg (lam j - α),
      Finset.sum_nonneg (s := S_bot) fun j _ ↦ sq_nonneg (lam j - β)]
  have hbot0 : ∑ j ∈ S_bot, (lam j - β) ^ 2 = 0 := by linarith
  refine ⟨hα_pos, hβ_neg, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp htop0 j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hbot0 j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))

private theorem phaseWeightedMatrix_eq_affine_gram
    {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm1 : 1 < m) (hmn : m < N)
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht : Matrix.IsFeasibleWeight t)
    (heq : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ = welchProjBound m N) :
    let α : ℝ := welchProjBound m N / (m : ℝ)
    let β : ℝ := (1 - welchProjBound m N) / ((N : ℝ) - (m : ℝ))
    0 < α ∧ β < 0 ∧
      phaseWeightedMatrix U t =
        (((α - β : ℝ) : 𝕜)) • (Uᴴ * U) + ((β : ℝ) : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
  intro α β
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let hT := toEuclideanLin_phaseWeightedMatrix_isSymmetric U t
  let hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
  set lam : Fin N → ℝ := hT.eigenvalues hn
  set e := hT.eigenvectorBasis hn
  set v : Fin m → EuclideanSpace 𝕜 (Fin N) := Matrix.frameCol Uᴴ
  have hv : Orthonormal 𝕜 v := orthonormal_frameCol_conjTranspose hU
  have hsum_ev : ∑ j : Fin N, lam j = 1 := sum_eigenvalues_phaseWeightedMatrix U ht
  have hsum_ev_sq : ∑ j : Fin N, lam j ^ 2 = 1 := sum_eigenvalues_sq_phaseWeightedMatrix U ht
  set S_top : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m)
  set S_bot : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < m)
  have hkf := hT.sum_re_inner_apply_self_le_sum_eigenvalues hn hv
  simp only [Fintype.card_fin] at hkf
  rw [sum_re_inner_phaseWeightedMatrix, heq] at hkf
  have hL_eq : ∑ j ∈ S_top, lam j = welchProjBound m N :=
    le_antisymm (welchProjBound_top_sum_le hm hmn hsum_ev hsum_ev_sq) hkf
  obtain ⟨hα_pos, hβ_neg, hlam_top', hlam_bot'⟩ :=
    eigenvalues_two_valued_of_welch_eq hm1 hmn hsum_ev hsum_ev_sq hL_eq
  have hαβ_pos : 0 < α - β := by linarith
  refine ⟨hα_pos, hβ_neg, ?_⟩
  let c : Fin N → ℝ := fun j ↦ ∑ a : Fin m, ‖⟪e j, v a⟫_𝕜‖ ^ 2
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_le1 : ∀ j, c j ≤ 1 := fun j ↦ by
    simpa [c, norm_inner_symm] using hv.sum_inner_products_le (s := Finset.univ) (e j)
  have hc_sum : ∑ j : Fin N, c j = (m : ℝ) := by
    simp only [c]
    rw [Finset.sum_comm]
    simp only [e.sum_sq_norm_inner_right, hv.1, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hL_c : ∑ j : Fin N, lam j * c j = welchProjBound m N := by
    have hsum : ∑ a : Fin m,
        RCLike.re ⟪Matrix.toEuclideanLin (phaseWeightedMatrix U t) (v a), v a⟫_𝕜 =
          ∑ j : Fin N, lam j * c j := by
      simp_rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn,
        OrthonormalBasis.repr_apply_apply, c, Finset.mul_sum]
      exact Finset.sum_comm
    rw [← hsum, sum_re_inner_phaseWeightedMatrix, heq]
  have hc_split : (∑ j ∈ S_top, c j) + ∑ j ∈ S_bot, c j = (m : ℝ) := by
    rw [← Finset.sum_union (disjoint_filter_lt_not_lt m N), union_filter_lt_not_lt, hc_sum]
  have hbot_c_zero : ∑ j ∈ S_bot, c j = 0 := by
    have hsplit : (∑ j ∈ S_top, lam j * c j) + ∑ j ∈ S_bot, lam j * c j = welchProjBound m N := by
      rw [← Finset.sum_union (disjoint_filter_lt_not_lt m N), union_filter_lt_not_lt, hL_c]
    have h1 : ∑ j ∈ S_top, lam j * c j = α * ∑ j ∈ S_top, c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hlam_top' j (Finset.mem_filter.mp hj).2]
    have h2 : ∑ j ∈ S_bot, lam j * c j = β * ∑ j ∈ S_bot, c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hlam_bot' j (Finset.mem_filter.mp hj).2]
    have hαm : α * (m : ℝ) = welchProjBound m N := div_mul_cancel₀ _ hm_pos.ne'
    have hdiff : (α - β) * ∑ j ∈ S_bot, c j = 0 := by nlinarith
    exact (mul_eq_zero.mp hdiff).resolve_left hαβ_pos.ne'
  have hc_bot : ∀ j ∈ S_bot, c j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hc_nn j)).mp hbot_c_zero
  have hc_top : ∀ j ∈ S_top, c j = 1 := by
    have hsum_top : ∑ j ∈ S_top, (1 - c j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_lt_fin hmn.le, nsmul_eq_mul,
        mul_one]
      linarith
    intro j hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sub_nonneg.mpr (hc_le1 k))).mp
      hsum_top j hj
    linarith
  set G : Matrix (Fin N) (Fin N) 𝕜 := Uᴴ * U
  set P := Matrix.toEuclideanLin G
  have hP_apply : ∀ x : EuclideanSpace 𝕜 (Fin N), P x = ∑ a : Fin m, ⟪v a, x⟫_𝕜 • v a := by
    intro x
    ext i
    simp only [P, G, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.frameCol_apply, PiLp.inner_apply, RCLike.inner_apply,
      ← RCLike.star_def, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hP_bot : ∀ j ∈ S_bot, P (e j) = 0 := by
    intro j hj
    rw [hP_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have h0 : ‖⟪e j, v a⟫_𝕜‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (hc_bot j hj) a
        (Finset.mem_univ a)
    have hinner0 : ⟪v a, e j⟫_𝕜 = 0 := by
      rw [← norm_eq_zero, norm_inner_symm]
      exact sq_eq_zero_iff.mp h0
    rw [hinner0, zero_smul]
  have hP_top : ∀ j ∈ S_top, P (e j) = e j := by
    intro j hj
    have hP_sym : P.IsSymmetric :=
      isSymmetric_toEuclideanLin_of_isHermitian (by simp [G, Matrix.IsHermitian])
    have hP_idem : P (P (e j)) = P (e j) := by
      have hG2 : G * G = G := by
        calc
          G * G = Uᴴ * (U * Uᴴ) * U := by simp [G, Matrix.mul_assoc]
          _ = Uᴴ * (1 : Matrix (Fin m) (Fin m) 𝕜) * U := by rw [hU]
          _ = G := by simp [G]
      ext i
      change Matrix.mulVec G (Matrix.mulVec G (e j)) i = Matrix.mulVec G (e j) i
      rw [Matrix.mulVec_mulVec, hG2]
    have hnorm_P : ‖P (e j)‖ ^ 2 = 1 := by
      rw [hP_apply, orthonormal_norm_sum_smul_sq hv]
      have hsym_c : ∑ a : Fin m, ‖⟪v a, e j⟫_𝕜‖ ^ 2 = c j :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_inner_symm]
      rw [hsym_c, hc_top j hj]
    have hdiff_norm : ‖e j - P (e j)‖ ^ 2 = 0 := by
      have hinner_eq : ⟪P (e j), e j⟫_𝕜 = ((‖P (e j)‖ ^ 2 : ℝ) : 𝕜) := by
        calc
          ⟪P (e j), e j⟫_𝕜 = ⟪P (P (e j)), e j⟫_𝕜 := by rw [hP_idem]
          _ = ⟪P (e j), P (e j)⟫_𝕜 := hP_sym _ _
          _ = ((‖P (e j)‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      have hre : RCLike.re ⟪e j, P (e j)⟫_𝕜 = 1 := by
        rw [← inner_conj_symm, hinner_eq, RCLike.conj_ofReal, RCLike.ofReal_re, hnorm_P]
      rw [norm_sub_sq (𝕜 := 𝕜), e.orthonormal.1 j, hnorm_P, hre]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm))).symm
  have hT_eq : Matrix.toEuclideanLin (phaseWeightedMatrix U t) =
      (((α - β : ℝ) : 𝕜)) • P + ((β : ℝ) : 𝕜) • LinearMap.id := by
    apply e.toBasis.ext
    intro j
    rw [OrthonormalBasis.coe_toBasis, hT.apply_eigenvectorBasis hn j,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
    change ((lam j : ℝ) : 𝕜) • e j = (((α - β : ℝ) : 𝕜)) • P (e j) + ((β : ℝ) : 𝕜) • e j
    by_cases hj : j ∈ S_top
    · rw [hlam_top' j (Finset.mem_filter.mp hj).2, hP_top j hj, ← add_smul, ← RCLike.ofReal_add,
        sub_add_cancel]
    · have hjb : j ∈ S_bot := by
        have hmem : j ∈ S_top ∪ S_bot := by rw [union_filter_lt_not_lt]; exact Finset.mem_univ j
        exact (Finset.mem_union.mp hmem).resolve_left hj
      rw [hlam_bot' j (Finset.mem_filter.mp hjb).2, hP_bot j hjb, smul_zero, zero_add]
  apply Matrix.toEuclideanLin.injective
  have hid : Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) 𝕜) = LinearMap.id :=
    LinearMap.ext fun x ↦ by ext i; simp
  rw [map_add, map_smul, map_smul, hid]
  exact hT_eq

private theorem hasETF_of_phaseWeightedMatrix_eq_affine_gram
    {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1)
    {t : Fin N → ℝ} (ht : Matrix.IsFeasibleWeight t)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_neg : β < 0)
    (hB_eq : phaseWeightedMatrix U t =
      (((α - β : ℝ) : 𝕜)) • (Uᴴ * U) + ((β : ℝ) : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜)) :
    HasETF 𝕜 m N := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hmN)
  have hαβ_pos : 0 < α - β := by linarith
  set B : Matrix (Fin N) (Fin N) 𝕜 := phaseWeightedMatrix U t
  set G : Matrix (Fin N) (Fin N) 𝕜 := Uᴴ * U
  have hG2 : G * G = G := by
    calc
      G * G = Uᴴ * (U * Uᴴ) * U := by simp [G, Matrix.mul_assoc]
      _ = Uᴴ * (1 : Matrix (Fin m) (Fin m) 𝕜) * U := by rw [hU]
      _ = G := by simp [G]
  have hBB_eq : B * B =
      (((α + β : ℝ) : 𝕜)) • B - (((α * β : ℝ) : 𝕜)) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
    have hlhs : B * B =
        ((((α - β) * (α - β) + 2 * (α - β) * β : ℝ) : 𝕜)) • G +
          (((β * β : ℝ) : 𝕜)) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
      rw [hB_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, hG2, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RCLike.ofReal_add,
        RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
      ring
    rw [hlhs, hB_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      RCLike.ofReal_add, RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    ring
  have hti_rel : ∀ i : Fin N, (α + β - 1) * t i ^ 2 = α * β := by
    intro i
    have hBB_ii : (B * B) i i = ((t i ^ 2 : ℝ) : 𝕜) := by
      rw [Matrix.mul_apply]
      have hB_herm := isHermitian_phaseWeightedMatrix U t
      have hterm : ∀ j : Fin N, B i j * B j i = ((t i ^ 2 * t j ^ 2 : ℝ) : 𝕜) := by
        intro j
        have hji : B j i = star (B i j) := by
          simpa [Matrix.conjTranspose_apply] using (congrArg (fun M ↦ M j i) hB_herm).symm
        rw [hji, RCLike.star_def, RCLike.mul_conj]
        have hnorm : ‖B i j‖ = |t i * t j| := by
          simp only [B, phaseWeightedMatrix, Matrix.of_apply, norm_mul, RCLike.norm_ofReal,
            norm_phaseSign, mul_one]
        rw [hnorm, ← RCLike.ofReal_pow, sq_abs, mul_pow]
      simp_rw [hterm, ← RCLike.ofReal_sum, ← Finset.mul_sum, ht.sum_sq, mul_one]
    have hBB_ii' : (B * B) i i = ((((α + β) * t i ^ 2 - α * β : ℝ) : 𝕜)) := by
      rw [hBB_eq]
      have hB_ii : B i i = ((t i ^ 2 : ℝ) : 𝕜) := by
        simp [B, phaseWeightedMatrix, phaseSign_diag, sq]
      simp [hB_ii, RCLike.ofReal_sub, RCLike.ofReal_mul]
    have heqR : t i ^ 2 = (α + β) * t i ^ 2 - α * β :=
      (RCLike.ofReal_inj (K := 𝕜)).mp (hBB_ii.symm.trans hBB_ii')
    linarith
  have hsum_rel : α + β - 1 = (N : ℝ) * (α * β) := by
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hti_rel i
    rw [← Finset.mul_sum, ht.sum_sq, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have hαβ_ne : α * β ≠ 0 := mul_ne_zero hα_pos.ne' hβ_neg.ne
  have hti_sq : ∀ i : Fin N, t i ^ 2 = (N : ℝ)⁻¹ := by
    intro i
    have h := hti_rel i
    rw [hsum_rel] at h
    have hmul : (N : ℝ) * t i ^ 2 = 1 := mul_left_cancel₀ hαβ_ne (by linarith)
    exact eq_inv_of_mul_eq_one_right hmul
  have hti_val : ∀ i : Fin N, t i = (Real.sqrt (N : ℝ))⁻¹ := by
    intro i
    have hsq : t i ^ 2 = ((Real.sqrt (N : ℝ))⁻¹) ^ 2 := by
      rw [hti_sq i, inv_pow, Real.sq_sqrt hN_pos.le]
    nlinarith [ht.nonneg i, inv_nonneg.mpr (Real.sqrt_nonneg (N : ℝ))]
  have hdiag_const : ∀ i : Fin N, ‖Matrix.frameCol U i‖ ^ 2 = ((N : ℝ)⁻¹ - β) / (α - β) := by
    intro i
    have hB_ii := congrArg (fun M ↦ M i i) hB_eq
    have hB_lhs : B i i = (((N : ℝ)⁻¹ : ℝ) : 𝕜) := by
      simp only [B, phaseWeightedMatrix, Matrix.of_apply, phaseSign_diag, mul_one, ← sq, hti_sq i]
    have hG_ii : G i i = ((‖Matrix.frameCol U i‖ ^ 2 : ℝ) : 𝕜) := by
      dsimp only [G]
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_pow]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hB_lhs, hG_ii, ← RCLike.ofReal_mul, ← RCLike.ofReal_add] at hB_ii
    have hR := (RCLike.ofReal_inj (K := 𝕜)).mp hB_ii
    exact (eq_div_iff hαβ_pos.ne').mpr (by linarith)
  have hdiag_val : ((N : ℝ)⁻¹ - β) / (α - β) = (m : ℝ) / (N : ℝ) := by
    have hsum := sum_norm_frameCol_sq_eq_card hU
    simp_rw [hdiag_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact (eq_div_iff hN_pos.ne').mpr (by linarith)
  have hdiag : ∀ i : Fin N, ‖Matrix.frameCol U i‖ ^ 2 = (m : ℝ) / (N : ℝ) := fun i ↦
    (hdiag_const i).trans hdiag_val
  have hoff : ∀ i j : Fin N, i ≠ j → ‖G i j‖ = (N : ℝ)⁻¹ / (α - β) := by
    intro i j hij
    have hB_ij := congrArg (fun M ↦ M i j) hB_eq
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, add_zero] at hB_ij
    have hnormB : ‖B i j‖ = (N : ℝ)⁻¹ := by
      simp only [B, phaseWeightedMatrix, Matrix.of_apply, norm_mul, RCLike.norm_ofReal,
        norm_phaseSign, mul_one, hti_val i, hti_val j, ← sq, inv_pow,
        Real.sq_sqrt hN_pos.le, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hnormR : ‖B i j‖ = (α - β) * ‖G i j‖ := by
      rw [hB_ij, norm_mul, RCLike.norm_ofReal, abs_of_pos hαβ_pos]
    rw [hnormB] at hnormR
    exact (eq_div_iff hαβ_pos.ne').mpr (by linarith)
  set s : ℝ := Real.sqrt ((N : ℝ) / (m : ℝ))
  have hs_sq : s ^ 2 = (N : ℝ) / (m : ℝ) := Real.sq_sqrt (div_nonneg hN_pos.le hm_pos.le)
  rw [hasETF_iff]
  refine ⟨(s : 𝕜) • U, (N : ℝ) / (m : ℝ), ((N : ℝ) / (m : ℝ)) * ((N : ℝ)⁻¹ / (α - β)), ?_⟩
  rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  refine ⟨⟨div_pos hN_pos hm_pos, ?_⟩, zero_lt_one, by positivity, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU, ← sq, ← RCLike.ofReal_pow, hs_sq]
  · intro i
    have hcol : Matrix.frameCol ((s : 𝕜) • U) i = (s : 𝕜) • Matrix.frameCol U i := by
      ext k; simp
    rw [hcol, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, hs_sq, hdiag i]
    field_simp [hm_pos.ne', hN_pos.ne']
  · intro i j hij
    have hcol : ∀ k : Fin N,
        Matrix.frameCol ((s : 𝕜) • U) k = (s : 𝕜) • Matrix.frameCol U k := fun k ↦ by
      ext r; simp
    rw [hcol i, hcol j, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul,
      norm_mul, RCLike.norm_ofReal, Matrix.inner_frameCol_eq_conjTranspose_mul, hoff i j hij,
      ← mul_assoc, ← sq, sq_abs, hs_sq]

/-- Equality characterization in the Foucart–Skrzypek Welch projection-constant bound (Theorem 1.2
at the Parseval-frame level): for `1 ≤ m ≤ N`, the upper bound `welchProjBound m N` is attained
by some Parseval frame `U : Matrix (Fin m) (Fin N) 𝕜` and feasible weight vector `t : Fin N → ℝ`
if and only if `HasETF 𝕜 m N`. -/
theorem exists_parseval_gram_abs_sum_eq_welchProjBound_iff_hasETF {𝕜 : Type*} [RCLike 𝕜]
    {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
      U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ = welchProjBound m N) ↔
    HasETF 𝕜 m N := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hmN)
  constructor
  · rintro ⟨U, t, hU, ht, heq⟩
    by_cases hmeq : m = N
    · subst hmeq
      rw [hasETF_iff]
      refine ⟨(1 : Matrix (Fin m) (Fin m) 𝕜), 1, 0, ?_⟩
      rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
      refine ⟨⟨zero_lt_one, by simp⟩, zero_lt_one, le_rfl, ?_, ?_⟩
      · intro i
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin m, ‖Matrix.frameCol (1 : Matrix (Fin m) (Fin m) 𝕜) i k‖ ^ 2 =
            if k = i then 1 else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp
          · simp [Matrix.one_apply_ne hki, hki]
        simp_rw [hterm]
        simp
      · intro i j hij
        rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
        simp [Matrix.one_apply_ne hij]
    · by_cases hm1 : m = 1
      · subst hm1
        rw [hasETF_iff]
        refine ⟨(Matrix.allOnesMatrix (Fin 1) (Fin N) : Matrix (Fin 1) (Fin N) 𝕜), (N : ℝ), 1, ?_⟩
        rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
        refine ⟨⟨hN_pos, ?_⟩, zero_lt_one, zero_le_one, ?_, ?_⟩
        · ext a b
          fin_cases a; fin_cases b
          simp [Matrix.mul_apply, Matrix.allOnesMatrix_apply]
        · intro i
          rw [EuclideanSpace.norm_sq_eq]
          simp [Matrix.allOnesMatrix_apply]
        · intro i j _
          rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
          simp [Matrix.mul_apply, Matrix.allOnesMatrix_apply]
      · obtain ⟨hα_pos, hβ_neg, hB_eq⟩ :=
          phaseWeightedMatrix_eq_affine_gram (by omega) (lt_of_le_of_ne hmN hmeq) hU ht heq
        exact hasETF_of_phaseWeightedMatrix_eq_affine_gram hm hmN hU ht hα_pos hβ_neg hB_eq
  · intro hETF
    obtain ⟨U, hU, hdiag, hoff⟩ := (hasETF_iff_exists_parseval_equiangular hm hmN).mp hETF
    let t : Fin N → ℝ := fun _ ↦ (Real.sqrt (N : ℝ))⁻¹
    have ht : Matrix.IsFeasibleWeight t := by
      rw [Matrix.isFeasibleWeight_iff]
      refine ⟨fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
      simp only [t, dotProduct, ← sq, inv_pow, Real.sq_sqrt hN_pos.le, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
    refine ⟨U, t, hU, ht, ?_⟩
    have hdiag_norm : ∀ i : Fin N, ‖(Uᴴ * U) i i‖ = (m : ℝ) / (N : ℝ) := by
      intro i
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hdiag i]
    have hsplit : ∀ i : Fin N,
        ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ =
          (N : ℝ)⁻¹ * ((m : ℝ) / (N : ℝ)) +
            ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * (((m : ℝ) / (N : ℝ)) *
              Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))))) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : t i * t i * ‖(Uᴴ * U) i i‖ = (N : ℝ)⁻¹ * ((m : ℝ) / (N : ℝ)) := by
        simp only [t, ← sq, inv_pow, Real.sq_sqrt hN_pos.le, hdiag_norm i]
      have h2 : ∑ j ∈ Finset.univ.erase i, t i * t j * ‖(Uᴴ * U) i j‖ =
          ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * (((m : ℝ) / (N : ℝ)) *
            Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))))) := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            t i * t j * ‖(Uᴴ * U) i j‖ =
              (N : ℝ)⁻¹ * (((m : ℝ) / (N : ℝ)) *
                Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1)))) := by
          intro j hj
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp only [t, ← sq, inv_pow, Real.sq_sqrt hN_pos.le, hoff i j hij]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (hm.trans hmN), Nat.cast_one]
      rw [h1, h2]
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [welchProjBound_apply]
    by_cases hN1 : N = 1
    · subst hN1
      have hm1 : m = 1 := by omega
      subst hm1
      norm_num
    · have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
        linarith
      have hrad : ((N : ℝ) - 1) *
            Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))) =
          Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ)) := by
        calc
          ((N : ℝ) - 1) * Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1)))
              = Real.sqrt (((N : ℝ) - 1) ^ 2) *
                  Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))) := by
                rw [Real.sqrt_sq hN1_pos.le]
          _ = Real.sqrt (((N : ℝ) - 1) ^ 2 *
                (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1)))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ)) := by
                congr 1; field_simp [hN1_pos.ne', hm_pos.ne']
      calc
        (N : ℝ) * ((N : ℝ)⁻¹ * ((m : ℝ) / (N : ℝ)) +
            ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * (((m : ℝ) / (N : ℝ)) *
              Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))))))
            = ((m : ℝ) / (N : ℝ)) * (1 + ((N : ℝ) - 1) *
                Real.sqrt (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1)))) := by
              field_simp [hN_pos.ne']
        _ = ((m : ℝ) / (N : ℝ)) *
              (1 + Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - (m : ℝ)) / (m : ℝ))) := by
              rw [hrad]

end WelchProjBound

end Papers.arxiv_2609_29422
