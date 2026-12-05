module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmen Scalone, Nicola Guglielmi,
   "Convergence of a Low-Rank Strang Splitting for Stiff Matrix Differential Equations",
   arXiv:2602.07437v1, https://arxiv.org/abs/2602.07437v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07437.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2602.07437v1`

This module establishes:
1. Joint non-vacuity of `StandingHypotheses 2 1` and `Assumption1` on genuine non-degenerate
   matrix differential equations (`exists_standing_witness`, `witnessS`, `witnessA1`,
   `witnessLocS`, `witnessLocA1`), proved under standard Lean axioms.
2. Refutation of `Theorem \ref{main_th}` (`not_main_th`), `Proposition \ref{globerr}`
   (`not_globerr`), and `Lemma \ref{locerr}` (`not_locerr`) from `ultima_versione.tex`, proved
   under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2602_07437.witnessS`, `Papers.arxiv_2602_07437.witnessA1`,
  `Papers.arxiv_2602_07437.exists_standing_witness`: joint non-vacuity witness with `A = -1`,
  `G(t, Z) = 2 e₀e₀ᴴ + e₁e₁ᴴ`, `X(t) ≠ Y(t)`.
- `Papers.arxiv_2602_07437.witnessLocS`, `Papers.arxiv_2602_07437.witnessLocA1`:
  joint non-vacuity witness for the local-error counterexample with `A = 0`,
  `G(t, Z) = Z₀₁ e₁e₁ᴴ`.
- `Papers.arxiv_2602_07437.not_main_th`: refutation of literal `Theorem \ref{main_th}`.
- `Papers.arxiv_2602_07437.not_globerr`: refutation of literal `Proposition \ref{globerr}`.
- `Papers.arxiv_2602_07437.not_locerr`: refutation of literal `Lemma \ref{locerr}`.

## Source correspondence

- `ultima_versione.tex`:
  - `Theorem \ref{main_th}`: `not_main_th`.
  - `Proposition \ref{globerr}`: `not_globerr`.
  - `Lemma \ref{locerr}`: `not_locerr`.
-/

public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix InnerProductSpace

/-! ### 1. Matrix Rank, Projectors, Exponentials, Orthogonal Bases, and ODE Helpers -/

section Helpers

/-- Rank-`1` matrix unit `e₀e₀ᴴ = [[1, 0], [0, 0]]` in `ℂ^{2 × 2}`. -/
def e00 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), 0], ![0, 0]]

/-- Rank-`1` matrix unit `e₁e₁ᴴ = [[0, 0], [0, 1]]` in `ℂ^{2 × 2}`. -/
def e11 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(0 : ℂ), 0], ![0, 1]]

/-- Entrywise formula for `e00`. -/
@[simp]
theorem e00_apply (i j : Fin 2) :
    e00 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise formula for `e11`. -/
@[simp]
theorem e11_apply (i j : Fin 2) :
    e11 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma e00_mul_e00 : e00 * e00 = e00 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma e00_mul_e11 : e00 * e11 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma e11_mul_e00 : e11 * e00 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma e00_isHermitian : e00.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma matrixFrobNorm_e11 : Matrix.matrixFrobNorm e11 = 1 := by
  rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp

private lemma matrixFrobNorm_two_e00_add_e11 :
    Matrix.matrixFrobNorm ((2 : ℂ) • e00 + e11) = Real.sqrt 5 := by
  rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00_apply, e11_apply, Fin.isValue]
  norm_num

private lemma norm_apply_le_matrixFrobNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (i : m) (j : n) :
    ‖M i j‖ ≤ Matrix.matrixFrobNorm M := by
  rw [Matrix.matrixFrobNorm_def]
  refine (Real.sqrt_sq (norm_nonneg (M i j))).symm.trans_le (Real.sqrt_le_sqrt ?_)
  have hj : ‖M i j‖ ^ 2 ≤ ∑ j' : n, ‖M i j'‖ ^ 2 :=
    Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖M i j'‖) (Finset.mem_univ j)
  exact hj.trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg ‖M i' j'‖)
      (Finset.mem_univ i))

private lemma det_eq_zero_of_rank_le_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.rank ≤ 1) :
    M.det = 0 := by
  by_contra hdet
  have hrk : M.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
  omega

private lemma rank_fin_two_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hne : M ≠ 0) (hdet : M.det = 0) : M.rank = 1 := by
  have hpos : 0 < M.rank :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mp
      (Matrix.minPosSingularValue_pos_iff.mpr hne)
  have hne2 : M.rank ≠ 2 := by
    intro h2
    have hsurj : Function.Surjective M.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using h2)
    have hinj : Function.Injective M.mulVec := by
      change Function.Injective M.mulVecLin
      exact LinearMap.injective_iff_surjective.mpr hsurj
    have hunit : IsUnit M := M.mulVec_injective_iff_isUnit.mp hinj
    exact ((M.isUnit_iff_isUnit_det).mp hunit).ne_zero hdet
  have hle2 : M.rank ≤ 2 := (M.rank_le_card_width).trans_eq (Fintype.card_fin 2)
  omega

private lemma e00_rank : e00.rank = 1 :=
  rank_fin_two_eq_one (fun h ↦ by simpa using congrArg (fun M ↦ M 0 0) h)
    (by rw [Matrix.det_fin_two]; simp)

private lemma colProj_e00 : Matrix.colProj e00 = e00 := by
  have hsym : e00.toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr e00_isHermitian⟩
    change e00.toEuclideanLin ∘ₗ e00.toEuclideanLin = e00.toEuclideanLin
    rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) e00 e00, e00_mul_e00]
  rcases LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym with ⟨_, heq⟩
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_colProj, ← heq]

private lemma rowProj_e00 : Matrix.rowProj e00 = e00 := by
  rw [Matrix.rowProj_def, e00_isHermitian.eq, colProj_e00]

private lemma row_one_zero_of_proj_eq_e00 {k : ℕ} {U : Matrix (Fin 2) (Fin k) ℂ}
    (hU : U * Uᴴ = e00) (j : Fin k) : U 1 j = 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hU
  have he11 : e00 1 1 = 0 := by simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, he11] at h
  have hre := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hterm (k' : Fin k) : (U 1 k' * star (U 1 k')).re = ‖U 1 k'‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hterm] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ sq_nonneg ‖U 1 k'‖).mp hre j
      (Finset.mem_univ j)))

private lemma colProj_eq_e00 {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix (Fin 2) p ℂ} (hrow : ∀ j, M 1 j = 0) (hne : ∃ j, M 0 j ≠ 0) :
    Matrix.colProj M = e00 := by
  have hrange : LinearMap.range M.toEuclideanLin = LinearMap.range e00.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨M.toEuclideanLin x, ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, hrow]
    · rcases hne with ⟨j₀, hj₀⟩
      rintro _ ⟨y, rfl⟩
      refine ⟨WithLp.toLp 2 (fun j ↦ if j = j₀ then y.ofLp 0 / M 0 j₀ else 0), ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hj₀]
      · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrow]
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_colProj]
  have hstar := congrArg
    (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) ↦
      ContinuousLinearMap.toLinearMap S.starProjection)
    hrange
  rw [hstar, ← Matrix.toEuclideanLin_colProj, colProj_e00]

private lemma phiA_neg_one (t : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    phiA (-1 : Matrix (Fin 2) (Fin 2) ℂ) t Z = ((Real.exp (-2 * t) : ℝ) : ℂ) • Z := by
  open scoped Matrix.Norms.L2Operator in
  rw [phiA_def]
  have hdiag : (t : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun _ ↦ -(t : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp : NormedSpace.exp ((t : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp (-(t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, hexp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← Complex.exp_add]
  congr 1
  have hre : -(t : ℂ) + -(t : ℂ) = ((-2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [hre, Complex.ofReal_exp]

private lemma phiA_zero (t : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    phiA (0 : Matrix (Fin 2) (Fin 2) ℂ) t Z = Z := by
  open scoped Matrix.Norms.L2Operator in
  simp [phiA_def]

private noncomputable def orthBasisCol {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (Fin m) p ℂ) :
    Σ k : ℕ, { Q : Matrix (Fin m) (Fin k) ℂ // IsColOrthBasis M Q ∧ k ≤ m } := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.range M.toEuclideanLin
  let k : ℕ := Module.finrank ℂ S
  have hk : k ≤ m := by
    simpa [k, finrank_euclideanSpace_fin] using Submodule.finrank_le S
  let b : OrthonormalBasis (Fin k) ℂ S := stdOrthonormalBasis ℂ S
  let Q : Matrix (Fin m) (Fin k) ℂ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℂ (Fin m)).ofLp i
  refine ⟨k, ⟨Q, ⟨?_, ?_⟩, hk⟩⟩
  · ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner :
        ∑ i : Fin m, Qᴴ j₁ i * Q i j₂ =
          ⟪(b j₁ : EuclideanSpace ℂ (Fin m)), (b j₂ : EuclideanSpace ℂ (Fin m))⟫_ℂ := by
      simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, starRingEnd_apply]
    rw [hinner]
    change ⟪b j₁, b j₂⟫_ℂ = if j₁ = j₂ then 1 else 0
    exact (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_colProj]
    refine LinearMap.ext fun x ↦ ?_
    have hstar : S.starProjection x =
        ∑ j : Fin k, ⟪(b j : EuclideanSpace ℂ (Fin m)), x⟫_ℂ •
          (b j : EuclideanSpace ℂ (Fin m)) := by
      have hsum := congrArg
        (fun f : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) ↦ f x)
        b.starProjection_eq_sum_rankOne
      simpa [sum_apply, InnerProductSpace.rankOne_apply] using hsum
    change (Matrix.toEuclideanLin (Q * Qᴴ)) x = (S.starProjection x : EuclideanSpace ℂ (Fin m))
    rw [hstar]
    ext i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      Q, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [starRingEnd_apply]
    ring

private lemma rank1_factorization {Y0 : Matrix (Fin 2) (Fin 2) ℂ}
    (hY0 : Y0 ∈ lowRankManifold 2 1) :
    ∃ (U0 V0 : Matrix (Fin 2) (Fin 1) ℂ) (S0 : Matrix (Fin 1) (Fin 1) ℂ),
      U0ᴴ * U0 = 1 ∧ V0ᴴ * V0 = 1 ∧ Y0 = U0 * S0 * V0ᴴ := by
  have hrk : Y0.rank = 1 := hY0
  obtain ⟨k, Q, ⟨hQQ, hQproj⟩, _⟩ := orthBasisCol Y0
  have hk_eq : k = 1 := by
    have h1 : 1 ≤ k := by
      rw [← hrk, ← Matrix.rank_colProj Y0, ← hQproj]
      exact (Matrix.rank_mul_le_left Q Qᴴ).trans (by simpa using Q.rank_le_card_width)
    have h2 : k ≤ 1 := by
      have hQabs : Matrix.colProj Y0 * Q = Q := by
        rw [← hQproj, Matrix.mul_assoc, hQQ, Matrix.mul_one]
      calc k = (Qᴴ * Q).rank := by rw [hQQ]; simp
        _ ≤ (Matrix.colProj Y0 * Q).rank :=
            (Matrix.rank_mul_le_right Qᴴ Q).trans_eq (by rw [hQabs])
        _ ≤ 1 := (Matrix.rank_mul_le_left _ Q).trans_eq ((Matrix.rank_colProj Y0).trans hrk)
    omega
  let e : Fin k ≃ Fin 1 := finCongr hk_eq
  let U0 : Matrix (Fin 2) (Fin 1) ℂ := Q.submatrix id e.symm
  have hU0_orth : U0ᴴ * U0 = 1 := by
    ext j₁ j₂
    simp only [U0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    have hq := congrArg (fun M ↦ M (e.symm j₁) (e.symm j₂)) hQQ
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hq
  have hU0_proj : U0 * U0ᴴ = Matrix.colProj Y0 := by
    rw [← hQproj]
    ext i₁ i₂
    simp only [U0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm fun j ↦ Q i₁ j * star (Q i₂ j)
  let w : Matrix (Fin 2) (Fin 1) ℂ := Y0ᴴ * U0
  have hUw : U0 * wᴴ = Y0 := by
    simp only [w, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hU0_proj, Matrix.colProj_mul_self_matrix]
  have hw_ne : w ≠ 0 := by
    intro hw
    have hY00 : Y0 = 0 := by rw [← hUw, hw, Matrix.conjTranspose_zero, Matrix.mul_zero]
    simp [hY00] at hrk
  let α : ℝ := Matrix.matrixFrobNorm w
  have hα : 0 < α := by
    rw [lt_iff_le_and_ne]
    refine ⟨Matrix.matrixFrobNorm_nonneg w, fun h ↦ hw_ne ?_⟩
    exact Matrix.matrixFrobNorm_eq_zero_iff.mp h.symm
  let V0 : Matrix (Fin 2) (Fin 1) ℂ := ((α⁻¹ : ℝ) : ℂ) • w
  let S0 : Matrix (Fin 1) (Fin 1) ℂ := ((α : ℝ) : ℂ) • 1
  refine ⟨U0, V0, S0, hU0_orth, ?_, ?_⟩
  · ext j₁ j₂
    fin_cases j₁; fin_cases j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_two]
    have hnorm : Matrix.matrixFrobNorm V0 = 1 := by
      rw [Matrix.matrixFrobNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact inv_mul_cancel₀ hα.ne'
    have hsq : ((Matrix.matrixFrobNorm V0 ^ 2 : ℝ) : ℂ) = 1 := by
      rw [hnorm, one_pow, Complex.ofReal_one]
    rw [Matrix.matrixFrobNorm_sq, Fin.sum_univ_two] at hsq
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Complex.ofReal_add] at hsq
    have hterm (i : Fin 2) : star (V0 i 0) * V0 i 0 = ((‖V0 i 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    change star (V0 0 0) * V0 0 0 + star (V0 1 0) * V0 1 0 = 1
    rw [hterm 0, hterm 1]
    exact hsq
  · rw [← hUw]
    simp only [S0, V0, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hα.ne', Complex.ofReal_one, one_smul]

private lemma eq_of_hasDerivWithinAt_eq_complex {f g f' : ℝ → ℂ} {a b : ℝ} (ha : a ≤ b)
    (h0 : f a = g a)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (f' t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : f t = g t := by
  have hsub : ∀ s ∈ Icc a b, HasDerivWithinAt (fun u ↦ f u - g u) 0 (Icc a b) s := fun s hs ↦ by
    have h1 := (hf s hs).sub (hg s hs)
    rwa [sub_self] at h1
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hsub
    (fun _ _ ↦ by simp) (⟨le_rfl, ha⟩ : a ∈ Icc a b) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  rw [h0, sub_self, sub_eq_zero] at hle
  exact hle

private lemma eq_of_hasDerivWithinAt_eq_matrix {a b : ℕ}
    {f g f' : ℝ → Matrix (Fin a) (Fin b) ℂ} {t₀ t₁ : ℝ} (ha : t₀ ≤ t₁) (h0 : f t₀ = g t₀)
    (hf : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt f (f' t) (Icc t₀ t₁) t)
    (hg : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt g (f' t) (Icc t₀ t₁) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) : f t = g t := by
  ext i j
  refine eq_of_hasDerivWithinAt_eq_complex (f := fun u ↦ f u i j) (g := fun u ↦ g u i j)
    (f' := fun u ↦ f' u i j) ha (congrArg (fun M : Matrix (Fin a) (Fin b) ℂ ↦ M i j) h0)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht
  · have hfs : HasDerivWithinAt (fun u (i : Fin a) (j : Fin b) ↦ f u i j)
        (fun i j ↦ f' s i j) (Icc t₀ t₁) s := hf s hs
    exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hfs i) j
  · have hgs : HasDerivWithinAt (fun u (i : Fin a) (j : Fin b) ↦ g u i j)
        (fun i j ↦ f' s i j) (Icc t₀ t₁) s := hg s hs
    exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hgs i) j

private lemma hasDerivWithinAt_const_ode {a b : ℕ} (t₀ : ℝ)
    (x₀ c : Matrix (Fin a) (Fin b) ℂ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ x₀ + (t - t₀) • c) s ∧
      ∀ t ∈ s, HasDerivWithinAt (fun t : ℝ ↦ x₀ + (t - t₀) • c) c s t := by
  refine ⟨continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    Continuous.continuousOn (by continuity), fun t _ ↦ ?_⟩
  change HasDerivWithinAt (fun u (i : Fin a) (j : Fin b) ↦ (x₀ + (u - t₀) • c) i j)
    (fun i j ↦ c i j) s t
  rw [hasDerivWithinAt_pi]
  intro i
  rw [hasDerivWithinAt_pi]
  intro j
  simpa [one_smul] using
    (((hasDerivWithinAt_id t s).sub_const t₀).smul_const (c i j)).const_add (x₀ i j)

private lemma hasDerivWithinAt_mul_const_mul {m p q n : ℕ}
    (A : Matrix (Fin m) (Fin p) ℂ) (S : ℝ → Matrix (Fin p) (Fin q) ℂ)
    {S't : Matrix (Fin p) (Fin q) ℂ}
    (B : Matrix (Fin q) (Fin n) ℂ) {s : Set ℝ} {t : ℝ}
    (hS : HasDerivWithinAt S S't s t) :
    HasDerivWithinAt (fun u ↦ A * S u * B) (A * S't * B) s t := by
  change HasDerivWithinAt (fun u (i : Fin m) (j : Fin n) ↦ (A * S u * B) i j)
    (fun i j ↦ (A * S't * B) i j) s t
  rw [hasDerivWithinAt_pi]
  intro i
  rw [hasDerivWithinAt_pi]
  intro j
  simp only [Matrix.mul_apply]
  refine HasDerivWithinAt.fun_sum fun y _ ↦ ?_
  refine (HasDerivWithinAt.fun_sum fun x _ ↦ ?_).mul_const (B y j)
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hS x) y).const_mul (A i x)

private lemma hasDerivWithinAt_linear_ode {a b : ℕ}
    (T : Matrix (Fin a) (Fin b) ℂ →ₗ[ℝ] Matrix (Fin a) (Fin b) ℂ)
    (t₀ : ℝ) (x₀ : Matrix (Fin a) (Fin b) ℂ) (s : Set ℝ) :
    ∃ x : ℝ → Matrix (Fin a) (Fin b) ℂ, x t₀ = x₀ ∧ ContinuousOn x s ∧
      ∀ t ∈ s, HasDerivWithinAt x (T (x t)) s t := by
  let e : Matrix (Fin a) (Fin b) ℂ ≃ₗ[ℝ] EuclideanSpace ℂ (Fin a × Fin b) :=
    { toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin a × Fin b ↦ M p.1 p.2)
      invFun := fun v ↦ Matrix.of (fun i j ↦ v.ofLp (i, j))
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ by ext ⟨i, j⟩; rfl
      map_smul' := fun _ _ ↦ by ext ⟨i, j⟩; rfl }
  let TE : EuclideanSpace ℂ (Fin a × Fin b) →L[ℝ] EuclideanSpace ℂ (Fin a × Fin b) :=
    (e.toLinearMap.comp (T.comp e.symm.toLinearMap)).toContinuousLinearMap
  let y : ℝ → EuclideanSpace ℂ (Fin a × Fin b) :=
    fun t ↦ NormedSpace.exp ((t - t₀) • TE) (e x₀)
  have hy (t : ℝ) : HasDerivAt y (TE (y t)) t := by
    have hexp :=
      (hasDerivAt_exp_smul_const' TE (t - t₀)).scomp t ((hasDerivAt_id' t).sub_const t₀)
    have happ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin a × Fin b)) (e x₀)).hasFDerivAt
        |>.comp_hasDerivAt t hexp
    simpa [y, Function.comp_def, mul_apply_eq_comp] using happ
  have hx (t : ℝ) (i : Fin a) (j : Fin b) :
      HasDerivAt (fun u ↦ e.symm (y u) i j) (T (e.symm (y t)) i j) t := by
    let proj : EuclideanSpace ℂ (Fin a × Fin b) →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ v.ofLp (i, j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have h1 := proj.hasFDerivAt.comp_hasDerivAt t (hy t)
    have heq : proj (TE (y t)) = T (e.symm (y t)) i j := by
      have hTE : TE (y t) = e (T (e.symm (y t))) := by
        simp [TE, LinearMap.coe_toContinuousLinearMap']
      rw [hTE]; rfl
    rw [← heq]
    exact h1
  refine ⟨fun t ↦ e.symm (y t), by simp [y],
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (continuous_iff_continuousAt.mpr fun t ↦ (hx t i j).continuousAt).continuousOn,
    fun t _ ↦ ?_⟩
  change HasDerivWithinAt (fun u (i : Fin a) (j : Fin b) ↦ (e.symm (y u)) i j)
    (fun i j ↦ T (e.symm (y t)) i j) s t
  rw [hasDerivWithinAt_pi]
  intro i
  rw [hasDerivWithinAt_pi]
  intro j
  exact (hx t i j).hasDerivWithinAt

private lemma exists_midpointBugOp_const (G₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ phiTildeG, IsMidpointBugOperator 1 (fun _ _ ↦ G₀) phiTildeG := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ G₀
  have hstep : ∀ (t₀ τ : ℝ) {Y0 : Matrix (Fin 2) (Fin 2) ℂ}, Y0 ∈ lowRankManifold 2 1 →
      ∃ Y1, IsMidpointBugStep 1 F t₀ τ Y0 Y1 := by
    intro t₀ τ Y0 hY0
    obtain ⟨U0, V0, S0, hU0, hV0, hY0_eq⟩ := rank1_factorization hY0
    let K : ℝ → Matrix (Fin 2) (Fin 1) ℂ := fun t ↦ U0 * S0 + (t - t₀) • (G₀ * V0)
    let L : ℝ → Matrix (Fin 2) (Fin 1) ℂ := fun t ↦ V0 * S0ᴴ + (t - t₀) • (G₀ᴴ * U0)
    obtain ⟨rHatU, Uhat, hUhat, _⟩ := orthBasisCol (Matrix.fromCols U0 (K (t₀ + τ / 2)))
    obtain ⟨rHatV, Vhat, hVhat, _⟩ := orthBasisCol (Matrix.fromCols V0 (L (t₀ + τ / 2)))
    let Shat : ℝ → Matrix (Fin rHatU) (Fin rHatV) ℂ :=
      fun t ↦ (Uhatᴴ * U0) * S0 * (Vhatᴴ * V0)ᴴ + (t - t₀) • (Uhatᴴ * G₀ * Vhat)
    let YhatHalf := Uhat * Shat (t₀ + τ / 2) * Vhatᴴ
    obtain ⟨rBarU, Ubar, hUbar, hrBarU⟩ :=
      orthBasisCol (Matrix.fromCols Uhat (τ • (F (t₀ + τ / 2) YhatHalf * Vhat)))
    obtain ⟨rBarV, Vbar, hVbar, hrBarV⟩ :=
      orthBasisCol (Matrix.fromCols Vhat (τ • ((F (t₀ + τ / 2) YhatHalf)ᴴ * Uhat)))
    let Sbar : ℝ → Matrix (Fin rBarU) (Fin rBarV) ℂ :=
      fun t ↦ (Ubarᴴ * U0) * S0 * (Vbarᴴ * V0)ᴴ + (t - t₀) • (Ubarᴴ * G₀ * Vbar)
    let Y1 := Matrix.bestRankApprox 1 (Ubar * Sbar (t₀ + τ) * Vbarᴴ)
    have hK := hasDerivWithinAt_const_ode t₀ (U0 * S0) (G₀ * V0) (Icc t₀ (t₀ + τ / 2))
    have hL := hasDerivWithinAt_const_ode t₀ (V0 * S0ᴴ) (G₀ᴴ * U0) (Icc t₀ (t₀ + τ / 2))
    have hShat := hasDerivWithinAt_const_ode t₀ ((Uhatᴴ * U0) * S0 * (Vhatᴴ * V0)ᴴ)
      (Uhatᴴ * G₀ * Vhat) (Icc t₀ (t₀ + τ / 2))
    have hSbar := hasDerivWithinAt_const_ode t₀ ((Ubarᴴ * U0) * S0 * (Vbarᴴ * V0)ᴴ)
      (Ubarᴴ * G₀ * Vbar) (Icc t₀ (t₀ + τ))
    refine ⟨Y1, U0, V0, S0, rHatU, rHatV, rBarU, rBarV, Uhat, Vhat, Shat (t₀ + τ / 2),
      Ubar, Vbar, Sbar, hU0, hV0, hY0_eq, ?_, by omega, by omega, hUbar, hVbar,
      by simp [Sbar], hSbar.1, hSbar.2, isRankTrunc_bestRankApprox 1 _⟩
    refine ⟨K, L, Shat, ⟨by simp [K], hK.1, hK.2⟩, ⟨by simp [L], hL.1, hL.2⟩,
      hUhat, hVhat, by simp [Shat], rfl, hShat.1, hShat.2⟩
  classical
  refine ⟨fun t₀ τ Y0 ↦ if h : Y0 ∈ lowRankManifold 2 1 then (hstep t₀ τ h).choose else 0, ?_⟩
  intro t₀ τ _ Y0 hY0
  dsimp only
  split_ifs
  exact (hstep t₀ τ hY0).choose_spec

private lemma exists_midpointBugOp_linear
    (L_op : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ phiTildeG, IsMidpointBugOperator 1 (fun _ Z ↦ L_op Z) phiTildeG := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun _ Z ↦ L_op Z
  have hstep : ∀ (t₀ τ : ℝ) {Y0 : Matrix (Fin 2) (Fin 2) ℂ}, Y0 ∈ lowRankManifold 2 1 →
      ∃ Y1, IsMidpointBugStep 1 F t₀ τ Y0 Y1 := by
    intro t₀ τ Y0 hY0
    obtain ⟨U0, V0, S0, hU0, hV0, hY0_eq⟩ := rank1_factorization hY0
    let TK : Matrix (Fin 2) (Fin 1) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 1) ℂ :=
      { toFun := fun M ↦ L_op (M * V0ᴴ) * V0
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mul] }
    let TL : Matrix (Fin 2) (Fin 1) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 1) ℂ :=
      { toFun := fun M ↦ (L_op (U0 * Mᴴ))ᴴ * U0
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by
          have hr : (r • M)ᴴ = r • Mᴴ := by
            ext i j; simp [Complex.real_smul]
          have h2 : (r • L_op (U0 * Mᴴ))ᴴ = r • (L_op (U0 * Mᴴ))ᴴ := by
            ext i j; simp [Complex.real_smul]
          simp [hr, Matrix.mul_smul, h2, Matrix.smul_mul] }
    obtain ⟨K, hK0, hKcont, hKderiv⟩ :=
      hasDerivWithinAt_linear_ode TK t₀ (U0 * S0) (Icc t₀ (t₀ + τ / 2))
    obtain ⟨L, hL0, hLcont, hLderiv⟩ :=
      hasDerivWithinAt_linear_ode TL t₀ (V0 * S0ᴴ) (Icc t₀ (t₀ + τ / 2))
    obtain ⟨rHatU, Uhat, hUhat, _⟩ := orthBasisCol (Matrix.fromCols U0 (K (t₀ + τ / 2)))
    obtain ⟨rHatV, Vhat, hVhat, _⟩ := orthBasisCol (Matrix.fromCols V0 (L (t₀ + τ / 2)))
    let TShat : Matrix (Fin rHatU) (Fin rHatV) ℂ →ₗ[ℝ] Matrix (Fin rHatU) (Fin rHatV) ℂ :=
      { toFun := fun M ↦ Uhatᴴ * L_op (Uhat * M * Vhatᴴ) * Vhat
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    obtain ⟨Shat, hShat0, hShatcont, hShatderiv⟩ := hasDerivWithinAt_linear_ode TShat t₀
      ((Uhatᴴ * U0) * S0 * (Vhatᴴ * V0)ᴴ) (Icc t₀ (t₀ + τ / 2))
    let YhatHalf := Uhat * Shat (t₀ + τ / 2) * Vhatᴴ
    obtain ⟨rBarU, Ubar, hUbar, hrBarU⟩ :=
      orthBasisCol (Matrix.fromCols Uhat (τ • (F (t₀ + τ / 2) YhatHalf * Vhat)))
    obtain ⟨rBarV, Vbar, hVbar, hrBarV⟩ :=
      orthBasisCol (Matrix.fromCols Vhat (τ • ((F (t₀ + τ / 2) YhatHalf)ᴴ * Uhat)))
    let TSbar : Matrix (Fin rBarU) (Fin rBarV) ℂ →ₗ[ℝ] Matrix (Fin rBarU) (Fin rBarV) ℂ :=
      { toFun := fun M ↦ Ubarᴴ * L_op (Ubar * M * Vbarᴴ) * Vbar
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    obtain ⟨Sbar, hSbar0, hSbarcont, hSbarderiv⟩ := hasDerivWithinAt_linear_ode TSbar t₀
      ((Ubarᴴ * U0) * S0 * (Vbarᴴ * V0)ᴴ) (Icc t₀ (t₀ + τ))
    let Y1 := Matrix.bestRankApprox 1 (Ubar * Sbar (t₀ + τ) * Vbarᴴ)
    refine ⟨Y1, U0, V0, S0, rHatU, rHatV, rBarU, rBarV, Uhat, Vhat, Shat (t₀ + τ / 2),
      Ubar, Vbar, Sbar, hU0, hV0, hY0_eq, ?_, by omega, by omega, hUbar, hVbar,
      hSbar0, hSbarcont, hSbarderiv, isRankTrunc_bestRankApprox 1 _⟩
    refine ⟨K, L, Shat, ⟨hK0, hKcont, hKderiv⟩, ⟨hL0, hLcont, hLderiv⟩,
      hUhat, hVhat, hShat0, rfl, hShatcont, hShatderiv⟩
  classical
  refine ⟨fun t₀ τ Y0 ↦ if h : Y0 ∈ lowRankManifold 2 1 then (hstep t₀ τ h).choose else 0, ?_⟩
  intro t₀ τ _ Y0 hY0
  dsimp only
  split_ifs
  exact (hstep t₀ τ hY0).choose_spec

end Helpers

/-! ### 2. Non-Vacuity Witness 1 and Refutations of `main_th` and `globerr` -/

section GlobalCounterexamples

/-- Concrete non-degenerate standing setup (`m = 2, r = 1, A = -1, G = 2 e₀e₀ᴴ + e₁e₁ᴴ, X ≠ Y`).
-/
noncomputable def witnessS : StandingHypotheses 2 1 where
  A := -1
  G := fun _ _ ↦ (2 : ℂ) • e00 + e11
  t₀ := 0
  T := 1
  ht₀T := zero_lt_one
  X0 := e00
  Y0 := e00
  hY0_rank := e00_rank
  delta := 0
  hdelta_nonneg := le_rfl
  hdelta := by simp
  X := fun t ↦ e00 + (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • e11
  hX_sol := by
    refine ⟨by simp, ?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦
          e00 + (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • e11) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp
            (((continuous_const.sub (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)))).div_const 2)).smul continuous_const)
      exact hcont.continuousOn
    · intro t _
      have hderiv_re : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2)
          (Real.exp (-2 * t)) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) t := by
          simpa [neg_mul] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (Real.exp (-2 * t) * (-2)) t :=
          (Real.hasDerivAt_exp (-2 * t)).comp t hlin
        have h2 : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2)
            ((0 - Real.exp (-2 * t) * (-2)) / 2) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub h1).div_const 2
        convert h2 using 1
        ring
      have hderiv_c : HasDerivAt (fun u : ℝ ↦ (((1 - Real.exp (-2 * u)) / 2 : ℝ) : ℂ))
          ((Real.exp (-2 * t) : ℝ) : ℂ) t := hderiv_re.ofReal_comp
      have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hrhs : sylvesterOp (-1 : Matrix (Fin 2) (Fin 2) ℂ)
            (e00 + (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • e11) +
            ((2 : ℂ) • e00 + e11) =
          ((Real.exp (-2 * t) : ℝ) : ℂ) • e11 := by
        rw [sylvesterOp_def, hconj]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg] <;> ring
      rw [hrhs]
      change HasDerivWithinAt (fun u (i : Fin 2) (j : Fin 2) ↦
          (e00 + (((1 - Real.exp (-2 * u)) / 2 : ℝ) : ℂ) • e11) i j)
        (fun i j ↦ (((Real.exp (-2 * t) : ℝ) : ℂ) • e11) i j) (Icc 0 1) t
      rw [hasDerivWithinAt_pi]
      intro i
      rw [hasDerivWithinAt_pi]
      intro j
      fin_cases i <;> fin_cases j
      · simpa using (hasDerivWithinAt_const t (Icc 0 1) (1 : ℂ))
      · simpa using (hasDerivWithinAt_const t (Icc 0 1) (0 : ℂ))
      · simpa using (hasDerivWithinAt_const t (Icc 0 1) (0 : ℂ))
      · simpa using hderiv_c.hasDerivWithinAt
  Y := fun _ ↦ e00
  hY_sol := by
    refine ⟨rfl, fun _ _ ↦ e00_rank, continuousOn_const, fun t _ ↦ ?_⟩
    have htan : Matrix.lowRankTangentProj e00 ((2 : ℂ) • e00 + e11) = (2 : ℂ) • e00 := by
      rw [Matrix.lowRankTangentProj_def, colProj_e00, rowProj_e00]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        e00_mul_e00, e00_mul_e11, e11_mul_e00, add_zero]
      abel
    have hint_eq (s : ℝ) :
        phiA (-1 : Matrix (Fin 2) (Fin 2) ℂ) (t - s)
          (Matrix.lowRankTangentProj e00 ((2 : ℂ) • e00 + e11)) =
        ((2 * Real.exp (-2 * (t - s)) : ℝ) : ℂ) • e00 := by
      rw [htan, phiA_neg_one, smul_smul]
      congr 1
      push_cast; ring
    simp_rw [hint_eq]
    open scoped Matrix.Norms.Frobenius in
    have hcont_re : Continuous (fun s : ℝ ↦ 2 * Real.exp (-2 * (t - s))) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hcont : Continuous (fun s : ℝ ↦ ((2 * Real.exp (-2 * (t - s)) : ℝ) : ℂ) • e00) :=
      (Complex.continuous_ofReal.comp hcont_re).smul continuous_const
    refine ⟨hcont.intervalIntegrable _ _, ?_⟩
    have hsmul :
        (∫ s in (0 : ℝ)..t, ((2 * Real.exp (-2 * (t - s)) : ℝ) : ℂ) • e00) =
          (((∫ s in (0 : ℝ)..t, 2 * Real.exp (-2 * (t - s))) : ℝ) : ℂ) • e00 := by
      rw [intervalIntegral.integral_smul_const
        (fun s ↦ ((2 * Real.exp (-2 * (t - s)) : ℝ) : ℂ)) e00,
        intervalIntegral.integral_ofReal]
    have hderiv (s : ℝ) :
        HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * (t - u))) (2 * Real.exp (-2 * (t - s))) s := by
      have h0 : HasDerivAt (fun u : ℝ ↦ -2 * (t - u)) 2 s := by
        have := ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-2 : ℝ)
        simpa using this
      rw [mul_comm]
      exact (Real.hasDerivAt_exp (-2 * (t - s))).comp s h0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ ↦ hderiv x) (hcont_re.intervalIntegrable _ _)
    rw [hsmul, hftc, phiA_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Explicit `Assumption1 witnessS` bundle under `ω = 0, Cs = 1, γ = 1, L = 0, B = 3, ε = 1`. -/
noncomputable def witnessA1 : Assumption1 witnessS where
  ω := 0
  Cs := 1
  hCs_pos := zero_lt_one
  stabilityBound := by
    intro t ht Z
    change Matrix.matrixFrobNorm (phiA (-1) t Z) ≤ Real.exp (0 * t) * Matrix.matrixFrobNorm Z
    rw [phiA_neg_one, Matrix.matrixFrobNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero, one_mul]
    exact mul_le_of_le_one_left (Matrix.matrixFrobNorm_nonneg Z)
      (Real.exp_le_one_iff.mpr (by linarith))
  parabolicSmoothing := by
    intro t ht Z
    change Matrix.matrixFrobNorm (phiA (-1) t (sylvesterOp (-1) Z)) ≤
      (1 / t) * Real.exp (0 * t) * Matrix.matrixFrobNorm Z
    have hsylv : sylvesterOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) Z = (-2 : ℂ) • Z := by
      have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [sylvesterOp_def, hconj]
      ext i j; simp; ring
    rw [hsylv, phiA_neg_one, smul_smul, Matrix.matrixFrobNorm_smul, norm_mul,
      show ‖(-2 : ℂ)‖ = 2 by simp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.matrixFrobNorm_nonneg Z)
    rw [le_div_iff₀ ht]
    have hexp : 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    calc
      Real.exp (-2 * t) * 2 * t = (2 * t) * Real.exp (-2 * t) := by ring
      _ ≤ Real.exp (2 * t) * Real.exp (-2 * t) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  γ := 1
  hγ_pos := zero_lt_one
  L := 0
  hL_nonneg := le_rfl
  B := 3
  hB_nonneg := by norm_num
  gSmooth := by
    open scoped Matrix.Norms.Frobenius in
    exact contDiffOn_const
  gLipschitz := by
    intro t _ X₁ X₂ _ _
    simp [witnessS]
  gBound := by
    intro t _ X₁ _
    change Matrix.matrixFrobNorm ((2 : ℂ) • e00 + e11) ≤ 3
    rw [matrixFrobNorm_two_e00_add_e11]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  ε := 1
  hε_pos := zero_lt_one
  M := fun _ _ ↦ (2 : ℂ) • e00
  R := fun _ _ ↦ e11
  gDecomp := fun _ _ ↦ rfl
  mTangent := by
    intro t _
    exact (Matrix.lowRankTangentSubspace e00).smul_mem 2
      (Matrix.self_mem_lowRankTangentSubspace e00)
  rBound := by
    intro t _
    rw [matrixFrobNorm_e11]
  Ccomp := 5
  hCcomp_pos := by norm_num
  compatibility := by
    intro t _
    have hsylv : sylvesterOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • e00 + e11) =
        (-2 : ℂ) • ((2 : ℂ) • e00 + e11) := by
      have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [sylvesterOp_def, hconj]
      ext i j; simp; ring
    change Matrix.matrixFrobNorm (sylvesterOp (-1) ((2 : ℂ) • e00 + e11)) ≤ 5
    rw [hsylv, Matrix.matrixFrobNorm_smul, show ‖(-2 : ℂ)‖ = 2 by simp,
      matrixFrobNorm_two_e00_add_e11]
    have hsq : Real.sqrt 5 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith

/-- Joint non-vacuity of `StandingHypotheses 2 1` and `Assumption1` on a genuine non-degenerate
ODE (`A ≠ 0` and `X ≠ Y`). -/
theorem exists_standing_witness :
    ∃ (S : StandingHypotheses 2 1), Nonempty (Assumption1 S) ∧ S.A ≠ 0 ∧ S.X ≠ S.Y := by
  refine ⟨witnessS, ⟨witnessA1⟩, ?_, ?_⟩
  · intro h; simp [witnessS] at h
  · intro h
    have h1 := congrArg (fun X : ℝ → Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 1 1) h
    simp only [witnessS, e00_apply, Fin.isValue, one_ne_zero, and_self, ↓reduceIte,
      mul_one] at h1
    have hne : ((1 - Real.exp (-2 * 1)) / 2 : ℝ) ≠ 0 := by
      have hexp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact hne (Complex.ofReal_injective (by simpa using h1))

/-- Field values of `witnessS` and `witnessA1`. -/
theorem witnessS_params :
    witnessS.A = -1 ∧ witnessS.t₀ = 0 ∧ witnessS.T = 1 ∧ witnessS.Y0 = e00 ∧
    (∀ t, witnessS.X t = e00 + (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • e11) ∧
    (∀ t, witnessS.Y t = e00) ∧ witnessA1.ε = 1 :=
  ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- Additional field values of `witnessS` (`G` and `delta`). -/
theorem witnessS_extra_params :
    (∀ t Z, witnessS.G t Z = (2 : ℂ) • e00 + e11) ∧ witnessS.delta = 0 := ⟨fun _ _ ↦ rfl, rfl⟩

/-- Existence of an exact nonlinear flow `Φ_τ^G` for `witnessS.G`. -/
theorem exists_nonlinearFlow_witnessS :
    ∃ phiG, IsNonlinearFlow witnessS.G phiG := by
  refine ⟨fun _ τ Z ↦ Z + (τ : ℝ) • ((2 : ℂ) • e00 + e11), ?_⟩
  intro t_start τ _ Z
  have hode := hasDerivWithinAt_const_ode t_start Z ((2 : ℂ) • e00 + e11)
    (Icc t_start (t_start + τ))
  refine ⟨fun t ↦ Z + (t - t_start) • ((2 : ℂ) • e00 + e11), by simp, by simp, hode.1, hode.2⟩

/-- Explicit formula `Φ_τ^G(Z) = Z + τ (2 e₀e₀ᴴ + e₁e₁ᴴ)` for any nonlinear flow of `witnessS.G`.
-/
theorem nonlinearFlow_witnessS_eq {phiG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ →
    Matrix (Fin 2) (Fin 2) ℂ} (hphi : IsNonlinearFlow witnessS.G phiG)
    {t_start τ : ℝ} (hτ : 0 ≤ τ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    phiG t_start τ Z = Z + (τ : ℝ) • ((2 : ℂ) • e00 + e11) := by
  obtain ⟨X₂, h0, hend, _, hderiv⟩ := hphi t_start τ hτ Z
  have hconst := hasDerivWithinAt_const_ode t_start Z ((2 : ℂ) • e00 + e11)
    (Icc t_start (t_start + τ))
  have heq := eq_of_hasDerivWithinAt_eq_matrix (t₀ := t_start) (t₁ := t_start + τ) (by linarith)
    (h0.trans (by simp)) hderiv hconst.2 ⟨by linarith, le_rfl⟩
  rw [← hend, heq]
  simp

/-- Existence of a rank-`1` midpoint BUG integrator `Φ̃_τ^G` for `witnessS.G`. -/
theorem exists_midpointBugOp_witnessS :
    ∃ phiTildeG, IsMidpointBugOperator 1 witnessS.G phiTildeG :=
  exists_midpointBugOp_const ((2 : ℂ) • e00 + e11)

private lemma midpointBugStep_witnessS_e00 {t₀ τ : ℝ} (hτ : 0 < τ) {c : ℝ} (hc : 0 < c)
    {Y1 : Matrix (Fin 2) (Fin 2) ℂ}
    (hstep : IsMidpointBugStep 1 witnessS.G t₀ τ ((c : ℂ) • e00) Y1) :
    Y1 = ((c + 2 * τ : ℝ) : ℂ) • e00 := by
  obtain ⟨U0, V0, S0, rHatU, rHatV, rBarU, rBarV, Uhat, Vhat, ShatHalf, Ubar, Vbar, Sbar,
    -, -, hY0, hcore, _, _, hUbar, hVbar, hSbar0, _, hSbar_deriv, htrunc⟩ := hstep
  obtain ⟨K, L, Shat, ⟨hK0, _, hK_deriv⟩, ⟨hL0, _, hL_deriv⟩, hUhat, hVhat, -⟩ := hcore
  have hY00 : U0 0 0 * S0 0 0 * star (V0 0 0) = (c : ℂ) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hY0
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using h.symm
  have hU00 : U0 0 0 ≠ 0 := by
    intro h0; simp [h0] at hY00; exact hc.ne' (Complex.ofReal_injective hY00.symm)
  have hS00 : S0 0 0 ≠ 0 := by
    intro h0; simp [h0] at hY00; exact hc.ne' (Complex.ofReal_injective hY00.symm)
  have hV00 : V0 0 0 ≠ 0 := by
    intro h0; simp [h0] at hY00; exact hc.ne' (Complex.ofReal_injective hY00.symm)
  have hU10 : U0 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hY0
    simp only [Matrix.smul_apply, e00_apply, Fin.isValue, one_ne_zero, false_and, ↓reduceIte,
      smul_zero, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply] at h
    rcases mul_eq_zero.mp h.symm with h1 | hV
    · rcases mul_eq_zero.mp h1 with hU | hS
      · exact hU
      · exact False.elim (hS00 hS)
    · exact False.elim (hV00 (star_eq_zero.mp hV))
  have hV10 : V0 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hY0
    have he01 : e00 0 1 = 0 := by simp
    simp only [Matrix.smul_apply, he01, smul_zero, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply] at h
    rcases mul_eq_zero.mp h.symm with h1 | hV
    · rcases mul_eq_zero.mp h1 with hU | hS
      · exact False.elim (hU00 hU)
      · exact False.elim (hS00 hS)
    · exact star_eq_zero.mp hV
  have hK10 : K (t₀ + τ / 2) 1 0 = 0 := by
    have hd : ∀ t ∈ Icc t₀ (t₀ + τ / 2),
        HasDerivWithinAt (fun u ↦ K u 1 0) 0 (Icc t₀ (t₀ + τ / 2)) t := by
      intro t ht
      have hcomp := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hK_deriv t ht) 1) 0
      have hz : (witnessS.G t (K t * V0ᴴ) * V0) 1 0 = 0 := by
        simp [witnessS, Matrix.mul_apply, hV10]
      rwa [hz] at hcomp
    have hK0_10 : K t₀ 1 0 = 0 := by simp [hK0, Matrix.mul_apply, hU10]
    exact eq_of_hasDerivWithinAt_eq_complex (a := t₀) (b := t₀ + τ / 2) (by linarith) hK0_10
      hd (fun t _ ↦ hasDerivWithinAt_const t _ _) ⟨by linarith, le_rfl⟩
  have hL10 : L (t₀ + τ / 2) 1 0 = 0 := by
    have hd : ∀ t ∈ Icc t₀ (t₀ + τ / 2),
        HasDerivWithinAt (fun u ↦ L u 1 0) 0 (Icc t₀ (t₀ + τ / 2)) t := by
      intro t ht
      have hcomp := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hL_deriv t ht) 1) 0
      have hz : ((witnessS.G t (U0 * (L t)ᴴ))ᴴ * U0) 1 0 = 0 := by
        simp [witnessS, Matrix.mul_apply, hU10]
      rwa [hz] at hcomp
    have hL0_10 : L t₀ 1 0 = 0 := by simp [hL0, Matrix.mul_apply, hV10]
    exact eq_of_hasDerivWithinAt_eq_complex (a := t₀) (b := t₀ + τ / 2) (by linarith) hL0_10
      hd (fun t _ ↦ hasDerivWithinAt_const t _ _) ⟨by linarith, le_rfl⟩
  have hUhat_proj : Uhat * Uhatᴴ = e00 := by
    rw [hUhat.2]
    refine colProj_eq_e00 ?_ ⟨Sum.inl 0, by simpa using hU00⟩
    rintro (j | j)
    · fin_cases j; exact hU10
    · fin_cases j; exact hK10
  have hVhat_proj : Vhat * Vhatᴴ = e00 := by
    rw [hVhat.2]
    refine colProj_eq_e00 ?_ ⟨Sum.inl 0, by simpa using hV00⟩
    rintro (j | j)
    · fin_cases j; exact hV10
    · fin_cases j; exact hL10
  have hUhat1 : ∀ j : Fin rHatU, Uhat 1 j = 0 := row_one_zero_of_proj_eq_e00 hUhat_proj
  have hVhat1 : ∀ j : Fin rHatV, Vhat 1 j = 0 := row_one_zero_of_proj_eq_e00 hVhat_proj
  have hUhat0 : ∃ j, Uhat 0 j ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hUhat_proj
    simp [Matrix.mul_apply, hno] at h
  have hVhat0 : ∃ j, Vhat 0 j ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hVhat_proj
    simp [Matrix.mul_apply, hno] at h
  have hUbar_proj : Ubar * Ubarᴴ = e00 := by
    rw [hUbar.2]
    refine colProj_eq_e00 ?_ ?_
    · rintro (j | j)
      · exact hUhat1 j
      · simp [witnessS, Matrix.mul_apply, hVhat1]
    · obtain ⟨j, hj⟩ := hUhat0
      exact ⟨Sum.inl j, by simpa using hj⟩
  have hVbar_proj : Vbar * Vbarᴴ = e00 := by
    rw [hVbar.2]
    refine colProj_eq_e00 ?_ ?_
    · rintro (j | j)
      · exact hVhat1 j
      · simp [witnessS, Matrix.mul_apply, hUhat1]
    · obtain ⟨j, hj⟩ := hVhat0
      exact ⟨Sum.inl j, by simpa using hj⟩
  let Zbar : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Ubar * Sbar t * Vbarᴴ
  have hZbar0 : Zbar t₀ = (c : ℂ) • e00 := by
    calc
      Zbar t₀ = Ubar * ((Ubarᴴ * U0) * S0 * (Vbarᴴ * V0)ᴴ) * Vbarᴴ := by
          simp only [Zbar, hSbar0]
      _ = (Ubar * Ubarᴴ) * (U0 * S0 * V0ᴴ) * (Vbar * Vbarᴴ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = e00 * ((c : ℂ) • e00) * e00 := by rw [hUbar_proj, hVbar_proj, ← hY0]
      _ = (c : ℂ) • e00 := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, e00_mul_e00]
  have hZbar_deriv : ∀ t ∈ Icc t₀ (t₀ + τ),
      HasDerivWithinAt Zbar ((2 : ℂ) • e00) (Icc t₀ (t₀ + τ)) t := by
    intro t ht
    have hcomp := hasDerivWithinAt_mul_const_mul Ubar Sbar Vbarᴴ (hSbar_deriv t ht)
    have hrhs : Ubar * (Ubarᴴ * witnessS.G t (Ubar * Sbar t * Vbarᴴ) * Vbar) * Vbarᴴ =
        (2 : ℂ) • e00 := by
      calc
        Ubar * (Ubarᴴ * ((2 : ℂ) • e00 + e11) * Vbar) * Vbarᴴ
            = (Ubar * Ubarᴴ) * ((2 : ℂ) • e00 + e11) * (Vbar * Vbarᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = e00 * ((2 : ℂ) • e00 + e11) * e00 := by rw [hUbar_proj, hVbar_proj]
        _ = (2 : ℂ) • e00 := by
              simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
                e00_mul_e00, e00_mul_e11, add_zero]
    rwa [hrhs] at hcomp
  have hconst := hasDerivWithinAt_const_ode t₀ ((c : ℂ) • e00) ((2 : ℂ) • e00) (Icc t₀ (t₀ + τ))
  have hZbar_end : Zbar (t₀ + τ) = ((c + 2 * τ : ℝ) : ℂ) • e00 := by
    have heq := eq_of_hasDerivWithinAt_eq_matrix (t₀ := t₀) (t₁ := t₀ + τ)
      (le_add_of_nonneg_right hτ.le) (by simpa using hZbar0) hZbar_deriv hconst.2
      ⟨by linarith, le_rfl⟩
    rw [heq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]; ring
  have hZ_rk : (Zbar (t₀ + τ)).rank ≤ 1 := by
    rw [hZbar_end]
    have hfact : (((c + 2 * τ : ℝ) : ℂ) • e00) =
        ((((c + 2 * τ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * e00) := by
      simp
    rw [hfact]
    exact (Matrix.rank_mul_le_right _ e00).trans_eq e00_rank
  have hle := htrunc.2 (Zbar (t₀ + τ)) hZ_rk
  change Matrix.matrixFrobNorm (Zbar (t₀ + τ) - Y1) ≤
    Matrix.matrixFrobNorm (Zbar (t₀ + τ) - Zbar (t₀ + τ)) at hle
  have hnorm0 : Matrix.matrixFrobNorm (Zbar (t₀ + τ) - Y1) = 0 :=
    le_antisymm (by simpa [sub_self] using hle) (Matrix.matrixFrobNorm_nonneg _)
  have hY1_eq : Y1 = Zbar (t₀ + τ) :=
    (sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp hnorm0)).symm
  exact hY1_eq.trans hZbar_end

/-- Along `witnessS`, `k` steps of the rank-`1` low-rank Strang splitting remain a positive
multiple `c • e00` with zero `(1, 1)` entry. -/
theorem lowRankStrangIterate_witnessS_eq
    {phiTildeG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hbug : IsMidpointBugOperator 1 witnessS.G phiTildeG)
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      lowRankStrangIterate witnessS.A phiTildeG 0 τ k witnessS.Y0 = (c : ℂ) • e00 := by
  have hA : witnessS.A = -1 := rfl
  have hY0 : witnessS.Y0 = e00 := rfl
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, by simp [hY0]⟩
  | succ k ih =>
    obtain ⟨c, hc, hk⟩ := ih
    rw [lowRankStrangIterate_succ, hk, lowRankStrangStepAt_def, hA]
    simp only [phiA_neg_one, smul_smul, ← Complex.ofReal_mul]
    have hc' : 0 < Real.exp (-2 * (τ / 2)) * c := mul_pos (Real.exp_pos _) hc
    have hmid : ((Real.exp (-2 * (τ / 2)) * c : ℝ) : ℂ) • e00 ∈ lowRankManifold 2 1 := by
      change ((((Real.exp (-2 * (τ / 2)) * c : ℝ) : ℂ) • e00)).rank = 1
      refine rank_fin_two_eq_one ?_ ?_
      · intro h0
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
        simp only [Matrix.smul_apply, e00_apply, Fin.isValue, and_self, ↓reduceIte,
          smul_eq_mul, mul_one, Matrix.zero_apply] at h
        exact hc'.ne' (Complex.ofReal_injective (by simpa using h))
      · rw [Matrix.det_fin_two]; simp
    have h1 := midpointBugStep_witnessS_e00 hτ hc'
      (hbug (0 + (k : ℝ) * τ) τ hτ.le _ hmid)
    rw [h1, smul_smul, ← Complex.ofReal_mul]
    exact ⟨Real.exp (-2 * (τ / 2)) * (Real.exp (-2 * (τ / 2)) * c + 2 * τ),
      mul_pos (Real.exp_pos _) (by positivity), rfl⟩

/-- Refutation of literal `Theorem \ref{main_th}` (`ultima_versione.tex:460-466`). -/
theorem not_main_th :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ τ₀ > 0, ∃ c₀ c₁ c₂ : ℝ,
        ∀ (τ : ℝ) (n : ℕ), 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          Matrix.matrixFrobNorm
            (S.X (S.t₀ + (n : ℝ) * τ) -
              lowRankStrangIterate S.A phiTildeG S.t₀ τ n S.Y0) ≤
            c₀ * τ ^ 2 * (1 + |Real.log τ|) + c₁ * S.delta + c₂ * τ * A1.ε) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessS
  obtain ⟨τ₀, hτ₀, c₀, c₁, c₂, hbound⟩ :=
    hall 2 1 witnessS witnessA1 phiG phiTildeG hphiG hbug
  have hg : 0 < (1 - Real.exp (-2)) / 2 := by
    have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (1 / τ₀) ((2 * |c₀| + |c₂|) / ((1 - Real.exp (-2)) / 2)))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hlt : (N : ℝ) ≤ max (1 / τ₀) ((2 * |c₀| + |c₂|) / ((1 - Real.exp (-2)) / 2)) := by
      rw [hN0]; simp only [Nat.cast_zero, le_max_iff]
      exact Or.inl (div_nonneg zero_le_one hτ₀.le)
    linarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  let τ : ℝ := 1 / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos zero_lt_one hN_real
  have hτ_le : τ ≤ τ₀ := by
    have h1 : 1 / τ₀ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    rw [div_lt_iff₀ hτ₀] at h1
    exact (div_le_iff₀ hN_real).mpr (by linarith)
  have ht0 : witnessS.t₀ = 0 := rfl
  have hT : witnessS.T = 1 := rfl
  have hNT : witnessS.t₀ + (N : ℝ) * τ ≤ witnessS.T := by
    rw [ht0, hT, zero_add, mul_one_div_cancel hN_real.ne']
  have hb := hbound τ N hτ_pos hτ_le hNT
  obtain ⟨c, _, hc_eq⟩ := lowRankStrangIterate_witnessS_eq hbug hτ_pos N
  have hlhs : (1 - Real.exp (-2)) / 2 ≤
      Matrix.matrixFrobNorm
        (witnessS.X (witnessS.t₀ + (N : ℝ) * τ) -
          lowRankStrangIterate witnessS.A phiTildeG witnessS.t₀ τ N witnessS.Y0) := by
    have hnorm := norm_apply_le_matrixFrobNorm
      (witnessS.X (witnessS.t₀ + (N : ℝ) * τ) -
        lowRankStrangIterate witnessS.A phiTildeG witnessS.t₀ τ N witnessS.Y0) 1 1
    have h11 : (witnessS.X (witnessS.t₀ + (N : ℝ) * τ) -
        lowRankStrangIterate witnessS.A phiTildeG witnessS.t₀ τ N witnessS.Y0) 1 1 =
        (((1 - Real.exp (-2)) / 2 : ℝ) : ℂ) := by
      have hnt : witnessS.t₀ + (N : ℝ) * τ = 1 := by
        rw [ht0, zero_add, mul_one_div_cancel hN_real.ne']
      rw [hnt, ht0, hc_eq]
      simp [witnessS]
    rw [h11, Complex.norm_real, Real.norm_of_nonneg hg.le] at hnorm
    exact hnorm
  have hlog : 1 + |Real.log τ| ≤ 2 * (N : ℝ) := by
    have hlog_eq : Real.log τ = -Real.log (N : ℝ) := by
      simp [τ]
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_real
    rw [hlog_eq, abs_neg, abs_of_nonneg hlog_nonneg]
    linarith
  have hrhs : c₀ * τ ^ 2 * (1 + |Real.log τ|) + c₁ * witnessS.delta + c₂ * τ * witnessA1.ε ≤
      (2 * |c₀| + |c₂|) / (N : ℝ) := by
    have hd : witnessS.delta = 0 := rfl
    have he : witnessA1.ε = 1 := rfl
    rw [hd, he, mul_zero, add_zero, mul_one]
    have h1 : c₀ * τ ^ 2 * (1 + |Real.log τ|) ≤ |c₀| * τ ^ 2 * (2 * (N : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul (le_abs_self c₀)
        (mul_le_mul_of_nonneg_left hlog (sq_nonneg τ)) (by positivity) (abs_nonneg c₀)
    have h2 : |c₀| * τ ^ 2 * (2 * (N : ℝ)) = 2 * |c₀| / (N : ℝ) := by
      dsimp [τ]; field_simp [hN_real.ne']
    have h3 : c₂ * τ ≤ |c₂| / (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self c₂) hτ_pos.le).trans_eq (by dsimp [τ]; ring)
    linarith [add_div (2 * |c₀|) |c₂| (N : ℝ)]
  have hlt : (2 * |c₀| + |c₂|) / (N : ℝ) < (1 - Real.exp (-2)) / 2 := by
    have h2 : (2 * |c₀| + |c₂|) / ((1 - Real.exp (-2)) / 2) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hg).mp h2 |>.trans_eq (mul_comm _ _))
  linarith

/-- Along `witnessS`, the `(1, 1)` entry of `k` steps of the full-rank Strang splitting is a
real number bounded below by `k τ exp(-2 k τ)`. -/
theorem strangIterate_witnessS_entry11
    {phiG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hphi : IsNonlinearFlow witnessS.G phiG)
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∃ a : ℝ, (k : ℝ) * τ * Real.exp (-2 * ((k : ℝ) * τ)) ≤ a ∧
      (strangIterate witnessS.A phiG 0 τ k witnessS.Y0) 1 1 = (a : ℂ) := by
  have hA : witnessS.A = -1 := rfl
  have hY0 : witnessS.Y0 = e00 := rfl
  induction k with
  | zero =>
    refine ⟨0, by simp, by simp [hY0]⟩
  | succ k ih =>
    obtain ⟨a, ha_le, ha_eq⟩ := ih
    rw [strangIterate_succ, strangStepAt_def, hA]
    rw [phiA_neg_one, nonlinearFlow_witnessS_eq hphi hτ.le, phiA_neg_one]
    let a' : ℝ := Real.exp (-2 * (τ / 2)) * (Real.exp (-2 * (τ / 2)) * a + τ)
    refine ⟨a', ?_, ?_⟩
    · have hexp_ge2 :
          Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) ≤ Real.exp (-2 * (τ / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith
      have hterm1 : (k : ℝ) * τ * Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) =
          (k : ℝ) * τ * Real.exp (-2 * ((k : ℝ) * τ)) *
            (Real.exp (-2 * (τ / 2)) * Real.exp (-2 * (τ / 2))) := by
        rw [mul_assoc ((k : ℝ) * τ), ← Real.exp_add, ← Real.exp_add]
        exact congrArg (fun x ↦ (k : ℝ) * τ * Real.exp x) (by push_cast; ring)
      have h1 : (k : ℝ) * τ * Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) ≤
          a * (Real.exp (-2 * (τ / 2)) * Real.exp (-2 * (τ / 2))) := by
        rw [hterm1]
        exact mul_le_mul_of_nonneg_right ha_le (by positivity)
      have h2 : τ * Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) ≤ τ * Real.exp (-2 * (τ / 2)) :=
        mul_le_mul_of_nonneg_left hexp_ge2 hτ.le
      have hsplit : ((k + 1 : ℕ) : ℝ) * τ * Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) =
          (k : ℝ) * τ * Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) +
            τ * Real.exp (-2 * (((k + 1 : ℕ) : ℝ) * τ)) := by push_cast; ring
      dsimp [a']
      linarith
    · rw [hA] at ha_eq
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ha_eq, e00_apply, e11_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_add, and_self]
      dsimp [a']
      push_cast
      ring

/-- Refutation of literal `Proposition \ref{globerr}` (`ultima_versione.tex:879-885`). -/
theorem not_globerr :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ C₁ C₂ : ℝ,
        ∀ (τ : ℝ) (n : ℕ), 0 < τ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          Matrix.matrixFrobNorm (errLr S phiG phiTildeG τ n) ≤
            C₁ * A1.ε * τ + C₂ * τ ^ 2) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessS
  obtain ⟨C₁, C₂, hbound⟩ := hall 2 1 witnessS witnessA1 phiG phiTildeG hphiG hbug
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|C₁| + |C₂|) / Real.exp (-2))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hnonneg : (0 : ℝ) ≤ (|C₁| + |C₂|) / Real.exp (-2) := by positivity
    rw [hN0, Nat.cast_zero] at hN
    linarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  let τ : ℝ := 1 / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos zero_lt_one hN_real
  have ht0 : witnessS.t₀ = 0 := rfl
  have hT : witnessS.T = 1 := rfl
  have hNT : witnessS.t₀ + (N : ℝ) * τ ≤ witnessS.T := by
    rw [ht0, hT, zero_add, mul_one_div_cancel hN_real.ne']
  have hb := hbound τ N hτ_pos hNT
  obtain ⟨a, ha_le, ha_eq⟩ := strangIterate_witnessS_entry11 hphiG hτ_pos N
  obtain ⟨c, _, hc_eq⟩ := lowRankStrangIterate_witnessS_eq hbug hτ_pos N
  have hnt : (N : ℝ) * τ = 1 := mul_one_div_cancel hN_real.ne'
  have ha_ge : Real.exp (-2) ≤ a := by
    simpa [hnt] using ha_le
  have hlhs : Real.exp (-2) ≤ Matrix.matrixFrobNorm (errLr witnessS phiG phiTildeG τ N) := by
    have hnorm := norm_apply_le_matrixFrobNorm (errLr witnessS phiG phiTildeG τ N) 1 1
    have h11 : (errLr witnessS phiG phiTildeG τ N) 1 1 = (a : ℂ) := by
      rw [errLr_def, Matrix.sub_apply, ht0, ha_eq, hc_eq]
      simp
    rw [h11, Complex.norm_real, Real.norm_of_nonneg (le_trans hexp_pos.le ha_ge)] at hnorm
    exact le_trans ha_ge hnorm
  have hrhs : C₁ * witnessA1.ε * τ + C₂ * τ ^ 2 ≤ (|C₁| + |C₂|) / (N : ℝ) := by
    have he : witnessA1.ε = 1 := rfl
    rw [he, mul_one]
    have hτ_le1 : τ ^ 2 ≤ τ := by
      have h1 : τ ≤ 1 := div_le_one_of_le₀ hN_ge1 hN_real.le
      nlinarith [hτ_pos]
    have h1 : C₁ * τ ≤ |C₁| * τ := mul_le_mul_of_nonneg_right (le_abs_self C₁) hτ_pos.le
    have h2 : C₂ * τ ^ 2 ≤ |C₂| * τ :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg τ)).trans
        (mul_le_mul_of_nonneg_left hτ_le1 (abs_nonneg C₂))
    have h3 : |C₁| * τ + |C₂| * τ = (|C₁| + |C₂|) / (N : ℝ) := by dsimp [τ]; ring
    linarith
  have hlt : (|C₁| + |C₂|) / (N : ℝ) < Real.exp (-2) :=
    (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hexp_pos).mp hN |>.trans_eq (mul_comm _ _))
  linarith

end GlobalCounterexamples

/-! ### 3. Non-Vacuity Witness 2 and Refutation of `locerr` -/

section LocalCounterexample

/-- `ℝ`-linear map `Z ↦ Z₀₁ e₁e₁ᴴ` defining the nonlinearity of `witnessLocS`. -/
noncomputable def witnessLocLin :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Z := Z 0 1 • e11
  map_add' Z₁ Z₂ := by simp [add_smul]
  map_smul' r Z := by simp [Matrix.smul_apply, Complex.real_smul, mul_smul]

/-- Evaluation formula for `witnessLocLin`. -/
@[simp]
theorem witnessLocLin_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessLocLin Z = Z 0 1 • e11 := by rfl

/-- Second genuine standing setup (`m = 2, r = 1, A = 0, G(t, Z) = Z₀₁ e₁e₁ᴴ, X = Y = e₀e₀ᴴ`).
-/
noncomputable def witnessLocS : StandingHypotheses 2 1 where
  A := 0
  G := fun _ Z ↦ witnessLocLin Z
  t₀ := 0
  T := 1
  ht₀T := zero_lt_one
  X0 := e00
  Y0 := e00
  hY0_rank := e00_rank
  delta := 0
  hdelta_nonneg := le_rfl
  hdelta := by simp
  X := fun _ ↦ e00
  hX_sol := by
    refine ⟨rfl, continuousOn_const, fun t ht ↦ ?_⟩
    have hrhs : sylvesterOp (0 : Matrix (Fin 2) (Fin 2) ℂ) e00 + witnessLocLin e00 = 0 := by
      simp [sylvesterOp_def, witnessLocLin]
    rw [hrhs]
    simpa using (hasDerivWithinAt_const_ode 0 e00 0 (Icc 0 1)).2 t ht
  Y := fun _ ↦ e00
  hY_sol := by
    refine ⟨rfl, fun _ _ ↦ e00_rank, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero (s : ℝ) :
        phiA (0 : Matrix (Fin 2) (Fin 2) ℂ) (t - s)
          (Matrix.lowRankTangentProj e00 (witnessLocLin e00)) = 0 := by
      simp [witnessLocLin]
    simp_rw [hzero]
    open scoped Matrix.Norms.Frobenius in
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_zero, add_zero, phiA_zero]

/-- Explicit family `Assumption1 witnessLocS` parameterized by arbitrary `ε > 0`. -/
noncomputable def witnessLocA1 (ε : ℝ) (hε : 0 < ε) : Assumption1 witnessLocS where
  ω := 0
  Cs := 1
  hCs_pos := zero_lt_one
  stabilityBound := by
    intro t _ Z
    change Matrix.matrixFrobNorm (phiA 0 t Z) ≤ Real.exp (0 * t) * Matrix.matrixFrobNorm Z
    rw [phiA_zero, zero_mul, Real.exp_zero, one_mul]
  parabolicSmoothing := by
    intro t ht Z
    change Matrix.matrixFrobNorm (phiA 0 t (sylvesterOp 0 Z)) ≤
      (1 / t) * Real.exp (0 * t) * Matrix.matrixFrobNorm Z
    rw [sylvesterOp_def, Matrix.zero_mul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
      phiA_zero_mat, Matrix.matrixFrobNorm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one ht.le) (Real.exp_pos _).le)
      (Matrix.matrixFrobNorm_nonneg Z)
  γ := 1
  hγ_pos := zero_lt_one
  L := 1
  hL_nonneg := zero_le_one
  B := 1
  hB_nonneg := zero_le_one
  gSmooth := by
    open scoped Matrix.Norms.Frobenius in
    have hfun : Function.uncurry witnessLocS.G =
        fun p : ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦ witnessLocLin.toContinuousLinearMap p.2 := rfl
    rw [hfun]
    exact (witnessLocLin.toContinuousLinearMap.contDiff.comp contDiff_snd).contDiffOn
  gLipschitz := by
    intro t _ X₁ X₂ _ _
    have hG : ∀ Z, witnessLocS.G t Z = witnessLocLin Z := fun _ ↦ rfl
    rw [hG, hG, one_mul, ← map_sub]
    change Matrix.matrixFrobNorm ((X₁ - X₂) 0 1 • e11) ≤ Matrix.matrixFrobNorm (X₁ - X₂)
    rw [Matrix.matrixFrobNorm_smul, matrixFrobNorm_e11, mul_one]
    exact norm_apply_le_matrixFrobNorm (X₁ - X₂) 0 1
  gBound := by
    intro t ht X₁ hX₁
    have hG : witnessLocS.G t X₁ = X₁ 0 1 • e11 := rfl
    have hX : witnessLocS.X t = e00 := rfl
    have h01 : X₁ 0 1 = (X₁ - witnessLocS.X t) 0 1 := by
      simp [hX]
    rw [hG, Matrix.matrixFrobNorm_smul, matrixFrobNorm_e11, mul_one, h01]
    exact (norm_apply_le_matrixFrobNorm (X₁ - witnessLocS.X t) 0 1).trans hX₁
  ε := ε
  hε_pos := hε
  M := fun _ _ ↦ 0
  R := fun _ _ ↦ 0
  gDecomp := by
    intro t _
    have hY : witnessLocS.Y t = e00 := rfl
    have hG : witnessLocS.G t e00 = 0 := by simp [witnessLocS, witnessLocLin]
    rw [hY, hG, add_zero]
  mTangent := fun _ _ ↦ (Matrix.lowRankTangentSubspace e00).zero_mem
  rBound := fun _ _ ↦ by simpa using hε.le
  Ccomp := 1
  hCcomp_pos := zero_lt_one
  compatibility := by
    intro t _
    change Matrix.matrixFrobNorm (sylvesterOp 0 (witnessLocLin e00)) ≤ 1
    rw [sylvesterOp_def, Matrix.zero_mul, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero,
      Matrix.matrixFrobNorm_zero]
    exact zero_le_one

/-- Field values of `witnessLocS` and `witnessLocA1 ε hε`. -/
theorem witnessLoc_params (ε : ℝ) (hε : 0 < ε) :
    witnessLocS.A = 0 ∧ witnessLocS.t₀ = 0 ∧ witnessLocS.T = 1 ∧
    (∀ t, witnessLocS.Y t = e00) ∧
    (witnessLocA1 ε hε).ω = 0 ∧ (witnessLocA1 ε hε).Cs = 1 ∧ (witnessLocA1 ε hε).γ = 1 ∧
    (witnessLocA1 ε hε).L = 1 ∧ (witnessLocA1 ε hε).B = 1 ∧ (witnessLocA1 ε hε).Ccomp = 1 ∧
    (witnessLocA1 ε hε).M = (fun _ _ ↦ 0) ∧ (witnessLocA1 ε hε).R = (fun _ _ ↦ 0) ∧
    (witnessLocA1 ε hε).ε = ε :=
  ⟨rfl, rfl, rfl, fun _ ↦ rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Existence of an exact nonlinear flow `Φ_τ^G` for `witnessLocS.G`. -/
theorem exists_nonlinearFlow_witnessLocS :
    ∃ phiG, IsNonlinearFlow witnessLocS.G phiG := by
  refine ⟨fun _ τ Z ↦ Z + (τ : ℝ) • witnessLocLin Z, ?_⟩
  intro t_start τ _ Z
  have hconst := hasDerivWithinAt_const_ode t_start Z (witnessLocLin Z)
    (Icc t_start (t_start + τ))
  refine ⟨fun t ↦ Z + (t - t_start) • witnessLocLin Z, by simp, by simp, hconst.1, ?_⟩
  intro t ht
  have hfix : witnessLocS.G t (Z + (t - t_start) • witnessLocLin Z) = witnessLocLin Z := by
    change witnessLocLin (Z + (t - t_start) • witnessLocLin Z) = witnessLocLin Z
    simp [witnessLocLin]
  rw [hfix]
  exact hconst.2 t ht

/-- Explicit formula `Φ_τ^G(Z) = Z + τ Z₀₁ e₁e₁ᴴ` for any nonlinear flow of `witnessLocS.G`. -/
theorem nonlinearFlow_witnessLocS_eq
    {phiG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hphi : IsNonlinearFlow witnessLocS.G phiG)
    {t_start τ : ℝ} (hτ : 0 ≤ τ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    phiG t_start τ Z = Z + (τ : ℝ) • witnessLocLin Z := by
  obtain ⟨X₂, h0, hend, _, hderiv⟩ := hphi t_start τ hτ Z
  have hX01 : ∀ t ∈ Icc t_start (t_start + τ), X₂ t 0 1 = Z 0 1 := by
    have hd : ∀ t ∈ Icc t_start (t_start + τ),
        HasDerivWithinAt (fun u ↦ X₂ u 0 1) 0 (Icc t_start (t_start + τ)) t := by
      intro t ht
      have hcomp := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hderiv t ht) 0) 1
      have hz : witnessLocS.G t (X₂ t) 0 1 = 0 := by
        change (witnessLocLin (X₂ t)) 0 1 = 0
        simp [witnessLocLin]
      rwa [hz] at hcomp
    intro t ht
    exact eq_of_hasDerivWithinAt_eq_complex (a := t_start) (b := t_start + τ) (by linarith)
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0) hd
      (fun s _ ↦ hasDerivWithinAt_const s _ _) ht
  have hderiv' : ∀ t ∈ Icc t_start (t_start + τ),
      HasDerivWithinAt X₂ (witnessLocLin Z) (Icc t_start (t_start + τ)) t := by
    intro t ht
    have hG : witnessLocS.G t (X₂ t) = witnessLocLin Z := by
      change witnessLocLin (X₂ t) = witnessLocLin Z
      simp [witnessLocLin, hX01 t ht]
    have hd := hderiv t ht
    rw [hG] at hd
    exact hd
  have hconst := hasDerivWithinAt_const_ode t_start Z (witnessLocLin Z)
    (Icc t_start (t_start + τ))
  have heq := eq_of_hasDerivWithinAt_eq_matrix (t₀ := t_start) (t₁ := t_start + τ) (by linarith)
    (h0.trans (by simp)) hderiv' hconst.2 ⟨by linarith, le_rfl⟩
  rw [← hend, heq]
  simp

/-- Existence of a rank-`1` midpoint BUG integrator `Φ̃_τ^G` for `witnessLocS.G`. -/
theorem exists_midpointBugOp_witnessLocS :
    ∃ phiTildeG, IsMidpointBugOperator 1 witnessLocS.G phiTildeG :=
  exists_midpointBugOp_linear witnessLocLin

/-- Quantitative Frobenius-norm lower bound `τ / 10 ≤ ‖W - Y₁‖_F` for approximating
`W = [[1, 1/2], [0, τ/2]]` (`0 < τ ≤ 1`) by any matrix `Y₁` of rank at most `1`. -/
theorem fin_two_rank_le_one_gap {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {Y1 : Matrix (Fin 2) (Fin 2) ℂ} (hY1 : Y1.rank ≤ 1) :
    τ / 10 ≤ Matrix.matrixFrobNorm (Matrix.of ![![(1 : ℂ), 1 / 2], ![0, (τ : ℂ) / 2]] - Y1) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1 / 2], ![0, (τ : ℂ) / 2]]
  change τ / 10 ≤ Matrix.matrixFrobNorm (W - Y1)
  by_contra hlt
  push Not at hlt
  have h00 := (norm_apply_le_matrixFrobNorm (W - Y1) 0 0).trans_lt hlt
  have h01 := (norm_apply_le_matrixFrobNorm (W - Y1) 0 1).trans_lt hlt
  have h10 := (norm_apply_le_matrixFrobNorm (W - Y1) 1 0).trans_lt hlt
  have h11 := (norm_apply_le_matrixFrobNorm (W - Y1) 1 1).trans_lt hlt
  simp only [Matrix.sub_apply, W, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h10 h11
  have ha : 9 / 10 < ‖Y1 0 0‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖(1 : ℂ) - Y1 0 0‖ ≤ ‖Y1 0 0‖ := by
      have h1 : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - Y1 0 0‖ + ‖Y1 0 0‖ := by
        simpa using norm_add_le ((1 : ℂ) - Y1 0 0) (Y1 0 0)
      linarith
    simp only [norm_one] at htri
    linarith
  have hb : ‖Y1 0 1‖ < 3 / 5 := by
    have htri : ‖Y1 0 1‖ ≤ ‖(1 / 2 : ℂ) - Y1 0 1‖ + ‖(1 / 2 : ℂ)‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le (Y1 0 1 - 1 / 2) (1 / 2 : ℂ)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hc : ‖Y1 1 0‖ < τ / 10 := by
    simpa using h10
  have hd : 2 * τ / 5 < ‖Y1 1 1‖ := by
    have htri : ‖(τ : ℂ) / 2‖ - ‖(τ : ℂ) / 2 - Y1 1 1‖ ≤ ‖Y1 1 1‖ := by
      have h1 : ‖(τ : ℂ) / 2‖ ≤ ‖(τ : ℂ) / 2 - Y1 1 1‖ + ‖Y1 1 1‖ := by
        simpa using norm_add_le ((τ : ℂ) / 2 - Y1 1 1) (Y1 1 1)
      linarith
    have hnorm : ‖(τ : ℂ) / 2‖ = τ / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ0.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hdet0 : Y1.det = 0 := det_eq_zero_of_rank_le_one hY1
  rw [Matrix.det_fin_two] at hdet0
  have heq : ‖Y1 0 0‖ * ‖Y1 1 1‖ = ‖Y1 0 1‖ * ‖Y1 1 0‖ := by
    rw [← norm_mul, ← norm_mul, sub_eq_zero.mp hdet0]
  have hleft : 9 * τ / 25 < ‖Y1 0 0‖ * ‖Y1 1 1‖ := by
    have hmul : (9 / 10) * (2 * τ / 5) < ‖Y1 0 0‖ * ‖Y1 1 1‖ :=
      mul_lt_mul'' ha hd (by norm_num) (by positivity)
    linarith
  have hright : ‖Y1 0 1‖ * ‖Y1 1 0‖ < 3 * τ / 50 := by
    have hmul : ‖Y1 0 1‖ * ‖Y1 1 0‖ < (3 / 5) * (τ / 10) :=
      mul_lt_mul'' hb hc (norm_nonneg _) (norm_nonneg _)
    linarith
  linarith

/-- Refutation of literal `Lemma \ref{locerr}` (`ultima_versione.tex:855-861`). -/
theorem not_locerr :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r)
      (ω Cs γ L B Ccomp : ℝ)
      (M R : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ C : ℝ, ∀ (A1 : Assumption1 S),
        A1.ω = ω → A1.Cs = Cs → A1.γ = γ → A1.L = L → A1.B = B → A1.Ccomp = Ccomp →
        A1.M = M → A1.R = R →
        ∀ (τ : ℝ) (n : ℕ), 1 ≤ n → 0 < τ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          ∀ Yprev ∈ lowRankManifold m r,
            Matrix.matrixFrobNorm (Yprev - S.Y (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ →
            Matrix.matrixFrobNorm
              (strangStepAt S.A phiG (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev -
                lowRankStrangStepAt S.A phiTildeG
                  (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev) ≤
              C * τ * (τ ^ 2 + A1.ε)) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessLocS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessLocS
  obtain ⟨C, hbound⟩ := hall 2 1 witnessLocS 0 1 1 1 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    phiG phiTildeG hphiG hbug
  let ε : ℝ := 1 / (20 * (|C| + 1))
  have hε : 0 < ε := by positivity
  let A1 := witnessLocA1 ε hε
  let τ : ℝ := min (1 / 2) (Real.sqrt ε)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (Real.sqrt_pos.mpr hε)
  have hτ_le1 : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hτ_sq : τ ^ 2 ≤ ε :=
    (pow_le_pow_left₀ hτ_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hε.le)
  let Yprev : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1 / 2], ![0, 0]]
  have hYprev_rk : Yprev ∈ lowRankManifold 2 1 := by
    change Yprev.rank = 1
    refine rank_fin_two_eq_one ?_ ?_
    · intro h0
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
      simp [Yprev] at h
    · rw [Matrix.det_fin_two]; simp [Yprev]
  have hYprev_near : Matrix.matrixFrobNorm
      (Yprev - witnessLocS.Y (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ := by
    have hY : witnessLocS.Y (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) = e00 := rfl
    have hgam : A1.γ = 1 := rfl
    rw [hY, hgam]
    have hnorm : Matrix.matrixFrobNorm (Yprev - e00) = 1 / 2 := by
      rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Yprev]
    rw [hnorm]
    norm_num
  have hA : witnessLocS.A = 0 := rfl
  have ht0 : witnessLocS.t₀ = 0 := rfl
  have hT : witnessLocS.T = 1 := rfl
  have htime : witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ = 0 := by
    rw [ht0]; simp
  have hb := hbound A1 rfl rfl rfl rfl rfl rfl rfl rfl τ 1 le_rfl hτ_pos
    (by rw [ht0, hT]; norm_num; exact hτ_le1) Yprev hYprev_rk hYprev_near
  have hstr : strangStepAt witnessLocS.A phiG
      (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) τ Yprev =
      Matrix.of ![![(1 : ℂ), 1 / 2], ![0, (τ : ℂ) / 2]] := by
    rw [strangStepAt_def, hA, htime, phiA_zero, nonlinearFlow_witnessLocS_eq hphiG hτ_pos.le,
      phiA_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Yprev, witnessLocLin]
    ring
  have hlrs : (lowRankStrangStepAt witnessLocS.A phiTildeG
      (witnessLocS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) τ Yprev).rank ≤ 1 := by
    rw [lowRankStrangStepAt_def, hA, htime, phiA_zero, phiA_zero]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, htrunc⟩ :=
      hbug 0 τ hτ_pos.le Yprev hYprev_rk
    exact htrunc.1
  have hgap := fin_two_rank_le_one_gap hτ_pos hτ_le1 hlrs
  rw [← hstr] at hgap
  have hupper : C * τ * (τ ^ 2 + A1.ε) ≤ |C| * τ * (2 * ε) := by
    have hεA : A1.ε = ε := rfl
    rw [hεA]
    have h1 : C * τ * (τ ^ 2 + ε) ≤ |C| * τ * (τ ^ 2 + ε) := by
      have hp : 0 ≤ τ * (τ ^ 2 + ε) := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hp
    have h2 : |C| * τ * (τ ^ 2 + ε) ≤ |C| * τ * (ε + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hτ_sq le_rfl) (by positivity)
    linarith
  have hstrict : |C| * τ * (2 * ε) < τ / 10 := by
    have hlt : 2 * |C| * ε < 1 / 10 := by
      dsimp [ε]
      have hpos : 0 < |C| + 1 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg C]
    calc |C| * τ * (2 * ε) = (2 * |C| * ε) * τ := by ring
      _ < (1 / 10) * τ := mul_lt_mul_of_pos_right hlt hτ_pos
      _ = τ / 10 := by ring
  exact (hgap.trans hb |>.trans hupper |>.trans_lt hstrict).false

end LocalCounterexample

end Papers.arxiv_2602_07437
