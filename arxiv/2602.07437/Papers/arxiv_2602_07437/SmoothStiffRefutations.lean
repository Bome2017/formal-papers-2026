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
public import Papers.arxiv_2602_07437.Counterexamples

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2602_07437.StrangFullRank
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Non-Degenerate Stiff and Smooth (`C^∞`) Refutations for `arXiv:2602.07437v1`

This module complements `Counterexamples` and `SmallStepRefutations` by constructing
`witnessLocStiffS` (`A = -1 ≠ 0`, `X ≠ Y`, `M ≠ 0`) and `witnessLocStiffA1`, proving:
1. Joint non-vacuity `exists_full_standing_witness_loc_stiff` with `S.A ≠ 0`, `S.X ≠ S.Y`,
   `A1.M ≠ 0`, and `A1.ε = ε`.
2. `Lemma \ref{locerr}` (`ultima_versione.tex:855-861`) remains false even under
   `S.A ≠ 0 ∧ S.X ≠ S.Y ∧ M ≠ 0`, `C^∞` data (`G`, `X`, `Y`), and arbitrarily small `0 < τ ≤ τ₀`
   (`not_locerr_small_step_stiff`, `not_locerr_small_step_smooth`).
3. `Theorem \ref{main_th}` (`ultima_versione.tex:460-466`) and `Proposition \ref{globerr}`
   (`ultima_versione.tex:879-885`) remain false even under `ContDiff ℝ ⊤` / `ContDiffOn ℝ ⊤`
   smoothness of `G`, `X`, and `Y` (`not_main_th_smooth`, `not_globerr_small_step_smooth`).
-/

public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix InnerProductSpace Papers.arxiv_2602_07437.FrobAnalysis

/-! ### Non-Degenerate Stiff Counterexample to `locerr` and Smooth (`C^∞`) Refutations -/

section StiffLocalAndSmoothRefutations

private lemma matrixFrobNorm_e00_loc : Matrix.matrixFrobNorm e00 = 1 := by
  rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private lemma matrixFrobNorm_e11_loc : Matrix.matrixFrobNorm e11 = 1 := by
  rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private lemma norm_entry_le_frob {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (i : m) (j : n) : ‖M i j‖ ≤ Matrix.matrixFrobNorm M := by
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact Matrix.norm_apply_le_frobenius_norm M i j

private lemma rank_fin_two_eq_one_loc {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hne : M ≠ 0) (hdet : M.det = 0) : M.rank = 1 := by
  have hpos : 0 < M.rank :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mp (Matrix.minPosSingularValue_pos_iff.mpr hne)
  have hne2 : M.rank ≠ 2 := fun h2 ↦ by
    have hsurj : Function.Surjective M.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using h2)
    have hinj : Function.Injective M.mulVec := by
      change Function.Injective M.mulVecLin
      exact LinearMap.injective_iff_surjective.mpr hsurj
    exact ((M.isUnit_iff_isUnit_det).mp (M.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet
  have hle2 : M.rank ≤ 2 := (M.rank_le_card_width).trans_eq (Fintype.card_fin 2)
  omega

private lemma e00_rank_loc : e00.rank = 1 :=
  rank_fin_two_eq_one_loc (fun h ↦ by simpa using congrArg (fun M ↦ M 0 0) h)
    (by rw [Matrix.det_fin_two]; simp)

private lemma colProj_e00_loc : Matrix.colProj e00 = e00 := by
  have he : e00.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hee : e00 * e00 = e00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hsym : e00.toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr he⟩
    change e00.toEuclideanLin ∘ₗ e00.toEuclideanLin = e00.toEuclideanLin
    rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) e00 e00, hee]
  rcases LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym with ⟨_, heq⟩
  apply Matrix.toEuclideanLin.injective; rw [Matrix.toEuclideanLin_colProj, ← heq]

private lemma rowProj_e00_loc : Matrix.rowProj e00 = e00 := by
  have he : e00.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.rowProj_def, he.eq, colProj_e00_loc]

private lemma phiA_neg_one_loc (t : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    phiA (-1 : Matrix (Fin 2) (Fin 2) ℂ) t Z = ((Real.exp (-2 * t) : ℝ) : ℂ) • Z := by
  open scoped Matrix.Norms.L2Operator in
  rw [phiA_def]
  have hdiag : (t : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun _ ↦ -(t : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp : NormedSpace.exp ((t : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp (-(t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hdiag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, hexp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← Complex.exp_add]
  congr 1
  have hre : -(t : ℂ) + -(t : ℂ) = ((-2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [hre, Complex.ofReal_exp]

private lemma eq_of_hasDerivWithinAt_eq_complex_loc {f g f' : ℝ → ℂ} {a b : ℝ} (ha : a ≤ b)
    (h0 : f a = g a) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (f' t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : f t = g t := by
  have hsub : ∀ s ∈ Icc a b, HasDerivWithinAt (fun u ↦ f u - g u) 0 (Icc a b) s := fun s hs ↦ by
    convert (hf s hs).sub (hg s hs) using 1
    rw [sub_self]
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hsub
    (fun _ _ ↦ by simp) (⟨le_rfl, ha⟩ : a ∈ Icc a b) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  rw [h0, sub_self, sub_eq_zero] at hle; exact hle

private noncomputable def orthBasisCol_loc {m : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (Fin m) p ℂ) :
    Σ k : ℕ, { Q : Matrix (Fin m) (Fin k) ℂ // IsColOrthBasis M Q ∧ k ≤ m } := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.range M.toEuclideanLin
  let k : ℕ := Module.finrank ℂ S
  have hk : k ≤ m := by simpa [k, finrank_euclideanSpace_fin] using Submodule.finrank_le S
  let b : OrthonormalBasis (Fin k) ℂ S := stdOrthonormalBasis ℂ S
  let Q : Matrix (Fin m) (Fin k) ℂ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℂ (Fin m)).ofLp i
  refine ⟨k, ⟨Q, ⟨?_, ?_⟩, hk⟩⟩
  · ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin m, Qᴴ j₁ i * Q i j₂ =
        ⟪(b j₁ : EuclideanSpace ℂ (Fin m)), (b j₂ : EuclideanSpace ℂ (Fin m))⟫_ℂ := by
      simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, starRingEnd_apply]
    rw [hinner]; change ⟪b j₁, b j₂⟫_ℂ = if j₁ = j₂ then 1 else 0
    exact (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
  · apply Matrix.toEuclideanLin.injective; rw [Matrix.toEuclideanLin_colProj]
    refine LinearMap.ext fun x ↦ ?_
    have hstar : S.starProjection x =
        ∑ j : Fin k, ⟪(b j : EuclideanSpace ℂ (Fin m)), x⟫_ℂ •
          (b j : EuclideanSpace ℂ (Fin m)) := by
      have hsum := congrArg
        (fun f : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) ↦ f x)
        b.starProjection_eq_sum_rankOne
      simpa [sum_apply, InnerProductSpace.rankOne_apply] using hsum
    change (Matrix.toEuclideanLin (Q * Qᴴ)) x = (S.starProjection x : EuclideanSpace ℂ (Fin m))
    rw [hstar]; ext i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      Q, Matrix.of_apply]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [starRingEnd_apply]; ring

private lemma rank1_factorization_loc {Y0 : Matrix (Fin 2) (Fin 2) ℂ}
    (hY0 : Y0 ∈ lowRankManifold 2 1) :
    ∃ (U0 V0 : Matrix (Fin 2) (Fin 1) ℂ) (S0 : Matrix (Fin 1) (Fin 1) ℂ),
      U0ᴴ * U0 = 1 ∧ V0ᴴ * V0 = 1 ∧ Y0 = U0 * S0 * V0ᴴ := by
  have hrk : Y0.rank = 1 := hY0
  obtain ⟨k, Q, ⟨hQQ, hQproj⟩, _⟩ := orthBasisCol_loc Y0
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
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congrArg (fun M ↦ M (e.symm j₁) (e.symm j₂)) hQQ
  have hU0_proj : U0 * U0ᴴ = Matrix.colProj Y0 := by
    rw [← hQproj]; ext i₁ i₂
    simp only [U0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm fun j ↦ Q i₁ j * star (Q i₂ j)
  let w : Matrix (Fin 2) (Fin 1) ℂ := Y0ᴴ * U0
  have hUw : U0 * wᴴ = Y0 := by
    simp only [w, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hU0_proj, Matrix.colProj_mul_self_matrix]
  have hw_ne : w ≠ 0 := fun hw ↦ by
    have h0 : Y0 = 0 := by rw [← hUw, hw, Matrix.conjTranspose_zero, Matrix.mul_zero]
    simp [h0] at hrk
  let α : ℝ := Matrix.matrixFrobNorm w
  have hα : 0 < α := lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg w)
    fun h ↦ hw_ne (Matrix.matrixFrobNorm_eq_zero_iff.mp h.symm)
  let V0 : Matrix (Fin 2) (Fin 1) ℂ := ((α⁻¹ : ℝ) : ℂ) • w
  let S0 : Matrix (Fin 1) (Fin 1) ℂ := ((α : ℝ) : ℂ) • 1
  refine ⟨U0, V0, S0, hU0_orth, ?_, ?_⟩
  · ext j₁ j₂; fin_cases j₁; fin_cases j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_two]
    have hnorm : Matrix.matrixFrobNorm V0 = 1 := by
      rw [Matrix.matrixFrobNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact inv_mul_cancel₀ hα.ne'
    have hsq : ((Matrix.matrixFrobNorm V0 ^ 2 : ℝ) : ℂ) = 1 := by
      rw [hnorm, one_pow, Complex.ofReal_one]
    rw [Matrix.matrixFrobNorm_sq, Fin.sum_univ_two] at hsq
    simp only [Fin.sum_univ_one, Complex.ofReal_add] at hsq
    have hterm (i : Fin 2) : star (V0 i 0) * V0 i 0 = ((‖V0 i 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    change star (V0 0 0) * V0 0 0 + star (V0 1 0) * V0 1 0 = 1
    rw [hterm 0, hterm 1]; exact hsq
  · rw [← hUw]
    simp only [S0, V0, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hα.ne', Complex.ofReal_one, one_smul]

private lemma hasDerivWithinAt_affine_ode {a b : ℕ}
    (T : Matrix (Fin a) (Fin b) ℂ →ₗ[ℝ] Matrix (Fin a) (Fin b) ℂ)
    (c₀ : Matrix (Fin a) (Fin b) ℂ) (t₀ : ℝ)
    (x₀ : Matrix (Fin a) (Fin b) ℂ) (s : Set ℝ) :
    ∃ x : ℝ → Matrix (Fin a) (Fin b) ℂ, x t₀ = x₀ ∧ ContinuousOn x s ∧
      ∀ t ∈ s, HasDerivWithinAt x (T (x t) + c₀) s t := by
  let e : Matrix (Fin a) (Fin b) ℂ ≃ₗ[ℝ] EuclideanSpace ℂ (Fin a × Fin b) :=
    { toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin a × Fin b ↦ M p.1 p.2)
      invFun := fun v ↦ Matrix.of (fun i j ↦ v.ofLp (i, j))
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ by ext ⟨i, j⟩; rfl
      map_smul' := fun _ _ ↦ by ext ⟨i, j⟩; rfl }
  let TE : (EuclideanSpace ℂ (Fin a × Fin b) × ℝ) →L[ℝ]
      (EuclideanSpace ℂ (Fin a × Fin b) × ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ (e (T (e.symm p.1) + p.2 • c₀), 0)
        map_add' := fun p q ↦ by ext <;> simp [add_smul]; abel
        map_smul' := fun r p ↦ by ext <;> simp [smul_add, mul_smul] }
  let y : ℝ → EuclideanSpace ℂ (Fin a × Fin b) × ℝ :=
    fun t ↦ NormedSpace.exp ((t - t₀) • TE) (e x₀, 1)
  have hy (t : ℝ) : HasDerivAt y (TE (y t)) t := by
    have hexp :=
      (hasDerivAt_exp_smul_const' TE (t - t₀)).scomp t ((hasDerivAt_id' t).sub_const t₀)
    have happ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin a × Fin b) × ℝ) (e x₀, 1)).hasFDerivAt
        |>.comp_hasDerivAt t hexp
    simpa [y, Function.comp_def, mul_apply_eq_comp] using happ
  have hy2 (t : ℝ) : (y t).2 = 1 := by
    have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s).2) 0 u := fun u ↦
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ (Fin a × Fin b)) ℝ).hasFDerivAt.comp_hasDerivAt
        u (hy u)
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
      (fun u ↦ (hd u).deriv) t t₀
    simpa [y] using hconst
  have hx (t : ℝ) (i : Fin a) (j : Fin b) :
      HasDerivAt (fun u ↦ e.symm (y u).1 i j) (T (e.symm (y t).1) i j + c₀ i j) t := by
    let proj : (EuclideanSpace ℂ (Fin a × Fin b) × ℝ) →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ p.1.ofLp (i, j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have h1 := proj.hasFDerivAt.comp_hasDerivAt t (hy t)
    have heq : proj (TE (y t)) = T (e.symm (y t).1) i j + c₀ i j := by
      have hTE : TE (y t) = (e (T (e.symm (y t).1) + c₀), 0) := by
        simp [TE, LinearMap.coe_toContinuousLinearMap', hy2 t]
      rw [hTE]; rfl
    rw [← heq]
    exact h1
  refine ⟨fun t ↦ e.symm (y t).1, by simp [y],
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (continuous_iff_continuousAt.mpr fun t ↦ (hx t i j).continuousAt).continuousOn,
    fun t _ ↦ ?_⟩
  change HasDerivWithinAt (fun u (i : Fin a) (j : Fin b) ↦ (e.symm (y u).1) i j)
    (fun i j ↦ (T (e.symm (y t).1) + c₀) i j) s t
  rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
  exact (hx t i j).hasDerivWithinAt

/-- Non-degenerate stiff standing setup for the local-error counterexample:
`m = 2, r = 1, A = -1 ≠ 0, G(t, Z) = 2 e₀e₀ᴴ + Z₀₁ e₁e₁ᴴ, X(t) = e₀e₀ᴴ + e^{-2t} e₁e₁ᴴ ≠ Y(t)`.
-/
noncomputable def witnessLocStiffS : StandingHypotheses 2 1 where
  A := -1
  G := fun _ Z ↦ (2 : ℂ) • e00 + Z 0 1 • e11
  t₀ := 0
  T := 1
  ht₀T := zero_lt_one
  X0 := e00 + e11
  Y0 := e00
  hY0_rank := e00_rank_loc
  delta := 1
  hdelta_nonneg := zero_le_one
  hdelta := by
    have h : e00 + e11 - e00 = e11 := by abel
    rw [h, matrixFrobNorm_e11_loc]
  X := fun t ↦ e00 + (((Real.exp (-2 * t) : ℝ) : ℂ) • e11)
  hX_sol := by
    refine ⟨by simp, ?_, ?_⟩
    · refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ Continuous.continuousOn ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add
        ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul continuous_const)
    · intro t _
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) t := by
        simpa [neg_mul] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have hderiv_re : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
        rw [mul_comm (-2 : ℝ)]
        exact (Real.hasDerivAt_exp (-2 * t)).comp t hlin
      have hderiv_c : HasDerivAt (fun u : ℝ ↦ ((Real.exp (-2 * u) : ℝ) : ℂ))
          ((-2 * Real.exp (-2 * t) : ℝ) : ℂ) t := hderiv_re.ofReal_comp
      have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hrhs : sylvesterOp (-1 : Matrix (Fin 2) (Fin 2) ℂ)
            (e00 + (((Real.exp (-2 * t) : ℝ) : ℂ) • e11)) +
            ((2 : ℂ) • e00 + (e00 + (((Real.exp (-2 * t) : ℝ) : ℂ) • e11)) 0 1 • e11) =
          ((-2 * Real.exp (-2 * t) : ℝ) : ℂ) • e11 := by
        rw [sylvesterOp_def, hconj]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [hrhs]
      change HasDerivWithinAt (fun u (i : Fin 2) (j : Fin 2) ↦
          (e00 + (((Real.exp (-2 * u) : ℝ) : ℂ) • e11)) i j)
        (fun i j ↦ (((-2 * Real.exp (-2 * t) : ℝ) : ℂ) • e11) i j) (Icc 0 1) t
      rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
      fin_cases i <;> fin_cases j
      · simpa using hasDerivWithinAt_const t (Icc 0 1) (1 : ℂ)
      · simpa using hasDerivWithinAt_const t (Icc 0 1) (0 : ℂ)
      · simpa using hasDerivWithinAt_const t (Icc 0 1) (0 : ℂ)
      · simpa using hderiv_c.hasDerivWithinAt
  Y := fun _ ↦ e00
  hY_sol := by
    refine ⟨rfl, fun _ _ ↦ e00_rank_loc, continuousOn_const, fun t _ ↦ ?_⟩
    have hee : e00 * e00 = e00 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have htan : Matrix.lowRankTangentProj e00 ((2 : ℂ) • e00 + e00 0 1 • e11) = (2 : ℂ) • e00 := by
      rw [Matrix.lowRankTangentProj_def, colProj_e00_loc, rowProj_e00_loc]; simp [hee]
    have hint_eq (s : ℝ) :
        phiA (-1 : Matrix (Fin 2) (Fin 2) ℂ) (t - s)
          (Matrix.lowRankTangentProj e00 ((2 : ℂ) • e00 + e00 0 1 • e11)) =
        ((2 * Real.exp (-2 * (t - s)) : ℝ) : ℂ) • e00 := by
      rw [htan, phiA_neg_one_loc, smul_smul]; congr 1; push_cast; ring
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
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul (-2 : ℝ)
      rw [mul_comm]; exact (Real.hasDerivAt_exp (-2 * (t - s))).comp s h0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ ↦ hderiv x) (hcont_re.intervalIntegrable _ _)
    rw [hsmul, hftc, phiA_neg_one_loc]
    ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma witnessLocStiffS_params :
    witnessLocStiffS.A = -1 ∧ witnessLocStiffS.t₀ = 0 ∧ witnessLocStiffS.T = 1 ∧
    (∀ t Z, witnessLocStiffS.G t Z = (2 : ℂ) • e00 + Z 0 1 • e11) ∧
    (∀ t, witnessLocStiffS.X t = e00 + (((Real.exp (-2 * t) : ℝ) : ℂ) • e11)) ∧
    (∀ t, witnessLocStiffS.Y t = e00) :=
  ⟨rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit family `Assumption1 witnessLocStiffS` with `M ≠ 0` parameterized by `ε > 0`. -/
noncomputable def witnessLocStiffA1 (ε : ℝ) (hε : 0 < ε) : Assumption1 witnessLocStiffS where
  ω := 0
  Cs := 1
  hCs_pos := zero_lt_one
  stabilityBound := fun t ht Z ↦ by
    change Matrix.matrixFrobNorm (phiA (-1) t Z) ≤ Real.exp (0 * t) * Matrix.matrixFrobNorm Z
    rw [phiA_neg_one_loc, Matrix.matrixFrobNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero, one_mul]
    exact mul_le_of_le_one_left (Matrix.matrixFrobNorm_nonneg Z)
      (Real.exp_le_one_iff.mpr (by linarith))
  parabolicSmoothing := fun t ht Z ↦ by
    change Matrix.matrixFrobNorm (phiA (-1) t (sylvesterOp (-1) Z)) ≤
      (1 / t) * Real.exp (0 * t) * Matrix.matrixFrobNorm Z
    have hsylv : sylvesterOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) Z = (-2 : ℂ) • Z := by
      have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [sylvesterOp_def, hconj]; ext i j; simp; ring
    rw [hsylv, phiA_neg_one_loc, smul_smul, Matrix.matrixFrobNorm_smul, norm_mul,
      show ‖(-2 : ℂ)‖ = 2 by simp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (Matrix.matrixFrobNorm_nonneg Z)
    rw [le_div_iff₀ ht]
    have hexp : 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    calc Real.exp (-2 * t) * 2 * t = (2 * t) * Real.exp (-2 * t) := by ring
      _ ≤ Real.exp (2 * t) * Real.exp (-2 * t) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  γ := 1
  hγ_pos := zero_lt_one
  L := 1
  hL_nonneg := zero_le_one
  B := 3
  hB_nonneg := by norm_num
  gSmooth := by
    open scoped Matrix.Norms.Frobenius in
    have hfun : Function.uncurry witnessLocStiffS.G =
        fun p : ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦
          (2 : ℂ) • e00 + witnessLocLin.toContinuousLinearMap p.2 := by
      ext p i j; dsimp [Function.uncurry]; simp [witnessLocStiffS, witnessLocLin_apply]
    rw [hfun]
    exact (contDiff_const.add
      (witnessLocLin.toContinuousLinearMap.contDiff.comp contDiff_snd)).contDiffOn
  gLipschitz := fun t _ X₁ X₂ _ _ ↦ by
    have hsub : witnessLocStiffS.G t X₁ - witnessLocStiffS.G t X₂ = (X₁ - X₂) 0 1 • e11 := by
      change ((2 : ℂ) • e00 + X₁ 0 1 • e11) - ((2 : ℂ) • e00 + X₂ 0 1 • e11) =
        (X₁ - X₂) 0 1 • e11
      simp [sub_smul]
    rw [hsub, Matrix.matrixFrobNorm_smul, matrixFrobNorm_e11_loc, mul_one, one_mul]
    exact norm_entry_le_frob (X₁ - X₂) 0 1
  gBound := fun t _ X₁ hX₁ ↦ by
    have hx01 : (witnessLocStiffS.X t) 0 1 = 0 := by
      rw [witnessLocStiffS_params.2.2.2.2.1]; simp
    have h01 : ‖X₁ 0 1‖ ≤ 1 := by
      have heq : X₁ 0 1 = (X₁ - witnessLocStiffS.X t) 0 1 := by simp [hx01]
      rw [heq]; exact (norm_entry_le_frob (X₁ - witnessLocStiffS.X t) 0 1).trans hX₁
    have hG : witnessLocStiffS.G t X₁ = (2 : ℂ) • e00 + X₁ 0 1 • e11 := rfl
    rw [hG]
    refine (Matrix.matrixFrobNorm_add_le _ _).trans ?_
    rw [Matrix.matrixFrobNorm_smul, matrixFrobNorm_e00_loc, Matrix.matrixFrobNorm_smul,
      matrixFrobNorm_e11_loc, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one, mul_one]
    linarith
  ε := ε
  hε_pos := hε
  M := fun _ _ ↦ (2 : ℂ) • e00
  R := fun _ _ ↦ 0
  gDecomp := fun t _ ↦ by
    have hY : witnessLocStiffS.Y t = e00 := rfl
    have hG : witnessLocStiffS.G t e00 = (2 : ℂ) • e00 := by
      rw [witnessLocStiffS_params.2.2.2.1]; simp
    rw [hY, hG, add_zero]
  mTangent := fun _ _ ↦
    (Matrix.lowRankTangentSubspace e00).smul_mem 2 (Matrix.self_mem_lowRankTangentSubspace e00)
  rBound := fun _ _ ↦ by simpa using hε.le
  Ccomp := 4
  hCcomp_pos := by norm_num
  compatibility := fun t _ ↦ by
    have hx01 : (witnessLocStiffS.X t) 0 1 = 0 := by
      rw [witnessLocStiffS_params.2.2.2.2.1]; simp
    have hG : witnessLocStiffS.G t (witnessLocStiffS.X t) = (2 : ℂ) • e00 := by
      rw [witnessLocStiffS_params.2.2.2.1, hx01, zero_smul, add_zero]
    have hsylv : sylvesterOp (-1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • e00) = (-4 : ℂ) • e00 := by
      have hconj : ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [sylvesterOp_def, hconj]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    change Matrix.matrixFrobNorm (sylvesterOp (-1) (witnessLocStiffS.G t (witnessLocStiffS.X t))) ≤
      4
    rw [hG, hsylv, Matrix.matrixFrobNorm_smul, matrixFrobNorm_e00_loc,
      show ‖(-4 : ℂ)‖ = 4 by norm_num, mul_one]

private lemma witnessLocStiffA1_params (ε : ℝ) (hε : 0 < ε) :
    (witnessLocStiffA1 ε hε).ω = 0 ∧ (witnessLocStiffA1 ε hε).Cs = 1 ∧
    (witnessLocStiffA1 ε hε).γ = 1 ∧ (witnessLocStiffA1 ε hε).L = 1 ∧
    (witnessLocStiffA1 ε hε).B = 3 ∧ (witnessLocStiffA1 ε hε).Ccomp = 4 ∧
    (witnessLocStiffA1 ε hε).M = (fun _ _ ↦ (2 : ℂ) • e00) ∧
    (witnessLocStiffA1 ε hε).R = (fun _ _ ↦ 0) ∧ (witnessLocStiffA1 ε hε).ε = ε :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Existence of an exact nonlinear flow `Φ_τ^G` for `witnessLocStiffS.G`. -/
theorem exists_nonlinearFlow_witnessLocStiffS :
    ∃ phiG, IsNonlinearFlow witnessLocStiffS.G phiG := by
  refine ⟨fun _ τ Z ↦ Z + (τ : ℝ) • ((2 : ℂ) • e00 + Z 0 1 • e11), ?_⟩
  intro t_start τ _ Z
  let c₀ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • e00 + Z 0 1 • e11
  let X₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Z + (t - t_start) • c₀
  refine ⟨X₂, by simp [X₂], by simp [X₂, c₀], ?_, ?_⟩
  · refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ Continuous.continuousOn ?_
    simp only [X₂, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    exact continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)
  · intro t _
    have hG : witnessLocStiffS.G t (X₂ t) = c₀ := by
      rw [witnessLocStiffS_params.2.2.2.1]; simp [X₂, c₀]
    rw [hG]
    change HasDerivWithinAt (fun u (i : Fin 2) (j : Fin 2) ↦ (Z + (u - t_start) • c₀) i j)
      (fun i j ↦ c₀ i j) (Icc t_start (t_start + τ)) t
    rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
    simpa [one_smul] using
      (((hasDerivWithinAt_id t (Icc t_start (t_start + τ))).sub_const t_start).smul_const
        (c₀ i j)).const_add (Z i j)

/-- Explicit formula `Φ_τ^G(Z) = Z + τ (2 e₀e₀ᴴ + Z₀₁ e₁e₁ᴴ)` for any nonlinear flow of
`witnessLocStiffS.G`. -/
theorem nonlinearFlow_witnessLocStiffS_eq
    {phiG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hphi : IsNonlinearFlow witnessLocStiffS.G phiG)
    {t_start τ : ℝ} (hτ : 0 ≤ τ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    phiG t_start τ Z = Z + (τ : ℝ) • ((2 : ℂ) • e00 + Z 0 1 • e11) := by
  obtain ⟨X₂, h0, hend, _, hderiv⟩ := hphi t_start τ hτ Z
  have hX01 : ∀ t ∈ Icc t_start (t_start + τ), X₂ t 0 1 = Z 0 1 := by
    have hd : ∀ t ∈ Icc t_start (t_start + τ),
        HasDerivWithinAt (fun u ↦ X₂ u 0 1) 0 (Icc t_start (t_start + τ)) t := fun t ht ↦ by
      have hcomp := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hderiv t ht) 0) 1
      have hz : witnessLocStiffS.G t (X₂ t) 0 1 = 0 := by
        rw [witnessLocStiffS_params.2.2.2.1]; simp
      rwa [hz] at hcomp
    intro t ht
    exact eq_of_hasDerivWithinAt_eq_complex_loc (le_add_of_nonneg_right hτ)
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0) hd
      (fun s _ ↦ hasDerivWithinAt_const s _ _) ht
  let c₀ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • e00 + Z 0 1 • e11
  have hderiv' : ∀ t ∈ Icc t_start (t_start + τ),
      HasDerivWithinAt X₂ c₀ (Icc t_start (t_start + τ)) t := fun t ht ↦ by
    have hG : witnessLocStiffS.G t (X₂ t) = c₀ := by
      rw [witnessLocStiffS_params.2.2.2.1, hX01 t ht]
    have hd := hderiv t ht; rwa [hG] at hd
  let Y₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Z + (t - t_start) • c₀
  have hY_deriv : ∀ t ∈ Icc t_start (t_start + τ),
      HasDerivWithinAt Y₂ c₀ (Icc t_start (t_start + τ)) t := fun t _ ↦ by
    change HasDerivWithinAt (fun u (i : Fin 2) (j : Fin 2) ↦ (Z + (u - t_start) • c₀) i j)
      (fun i j ↦ c₀ i j) (Icc t_start (t_start + τ)) t
    rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
    simpa [one_smul] using
      (((hasDerivWithinAt_id t (Icc t_start (t_start + τ))).sub_const t_start).smul_const
        (c₀ i j)).const_add (Z i j)
  have heq : X₂ (t_start + τ) = Y₂ (t_start + τ) := by
    ext i j
    exact eq_of_hasDerivWithinAt_eq_complex_loc (le_add_of_nonneg_right hτ)
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (h0.trans (by simp [Y₂])))
      (fun s hs ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hderiv' s hs) i) j)
      (fun s hs ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hY_deriv s hs) i) j)
      ⟨by linarith, le_rfl⟩
  rw [← hend, heq]; simp [Y₂, c₀]

/-- Existence of a rank-`1` midpoint BUG integrator `Φ̃_τ^G` for `witnessLocStiffS.G`. -/
theorem exists_midpointBugOp_witnessLocStiffS :
    ∃ phiTildeG, IsMidpointBugOperator 1 witnessLocStiffS.G phiTildeG := by
  let c0 : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • e00
  have hG_eq (t : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      witnessLocStiffS.G t Z = witnessLocLin Z + c0 := by
    rw [witnessLocStiffS_params.2.2.2.1, witnessLocLin_apply]; simp [c0, add_comm]
  have hstep : ∀ (t₀ τ : ℝ) {Y0 : Matrix (Fin 2) (Fin 2) ℂ}, Y0 ∈ lowRankManifold 2 1 →
      ∃ Y1, IsMidpointBugStep 1 witnessLocStiffS.G t₀ τ Y0 Y1 := by
    intro t₀ τ Y0 hY0
    obtain ⟨U0, V0, S0, hU0, hV0, hY0_eq⟩ := rank1_factorization_loc hY0
    let TK : Matrix (Fin 2) (Fin 1) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 1) ℂ :=
      { toFun := fun M ↦ witnessLocLin (M * V0ᴴ) * V0
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by simp [Matrix.smul_mul] }
    let TL : Matrix (Fin 2) (Fin 1) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 1) ℂ :=
      { toFun := fun M ↦ (witnessLocLin (U0 * Mᴴ))ᴴ * U0
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by
          have hr : (r • M)ᴴ = r • Mᴴ := by ext i j; simp [Complex.real_smul]
          have h2 : (r • witnessLocLin (U0 * Mᴴ))ᴴ = r • (witnessLocLin (U0 * Mᴴ))ᴴ := by
            ext i j
            simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
              witnessLocLin_apply, e11_apply]
            split_ifs <;> simp
          change (witnessLocLin (U0 * (r • M)ᴴ))ᴴ * U0 = r • ((witnessLocLin (U0 * Mᴴ))ᴴ * U0)
          rw [hr, Matrix.mul_smul, map_smul, h2, Matrix.smul_mul] }
    obtain ⟨K, hK0, hKcont, hKderiv⟩ :=
      hasDerivWithinAt_affine_ode TK (c0 * V0) t₀ (U0 * S0) (Icc t₀ (t₀ + τ / 2))
    obtain ⟨L, hL0, hLcont, hLderiv⟩ :=
      hasDerivWithinAt_affine_ode TL (c0ᴴ * U0) t₀ (V0 * S0ᴴ) (Icc t₀ (t₀ + τ / 2))
    obtain ⟨rHatU, Uhat, hUhat, _⟩ := orthBasisCol_loc (Matrix.fromCols U0 (K (t₀ + τ / 2)))
    obtain ⟨rHatV, Vhat, hVhat, _⟩ := orthBasisCol_loc (Matrix.fromCols V0 (L (t₀ + τ / 2)))
    let TShat : Matrix (Fin rHatU) (Fin rHatV) ℂ →ₗ[ℝ] Matrix (Fin rHatU) (Fin rHatV) ℂ :=
      { toFun := fun M ↦ Uhatᴴ * witnessLocLin (Uhat * M * Vhatᴴ) * Vhat
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    obtain ⟨Shat, hShat0, hShatcont, hShatderiv⟩ := hasDerivWithinAt_affine_ode TShat
      (Uhatᴴ * c0 * Vhat) t₀ ((Uhatᴴ * U0) * S0 * (Vhatᴴ * V0)ᴴ) (Icc t₀ (t₀ + τ / 2))
    let YhatHalf := Uhat * Shat (t₀ + τ / 2) * Vhatᴴ
    obtain ⟨rBarU, Ubar, hUbar, hrBarU⟩ := orthBasisCol_loc
      (Matrix.fromCols Uhat (τ • (witnessLocStiffS.G (t₀ + τ / 2) YhatHalf * Vhat)))
    obtain ⟨rBarV, Vbar, hVbar, hrBarV⟩ := orthBasisCol_loc
      (Matrix.fromCols Vhat (τ • ((witnessLocStiffS.G (t₀ + τ / 2) YhatHalf)ᴴ * Uhat)))
    let TSbar : Matrix (Fin rBarU) (Fin rBarV) ℂ →ₗ[ℝ] Matrix (Fin rBarU) (Fin rBarV) ℂ :=
      { toFun := fun M ↦ Ubarᴴ * witnessLocLin (Ubar * M * Vbarᴴ) * Vbar
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    obtain ⟨Sbar, hSbar0, hSbarcont, hSbarderiv⟩ := hasDerivWithinAt_affine_ode TSbar
      (Ubarᴴ * c0 * Vbar) t₀ ((Ubarᴴ * U0) * S0 * (Vbarᴴ * V0)ᴴ) (Icc t₀ (t₀ + τ))
    let Y1 := Matrix.bestRankApprox 1 (Ubar * Sbar (t₀ + τ) * Vbarᴴ)
    refine ⟨Y1, U0, V0, S0, rHatU, rHatV, rBarU, rBarV, Uhat, Vhat, Shat (t₀ + τ / 2),
      Ubar, Vbar, Sbar, hU0, hV0, hY0_eq, ?_, by omega, by omega, hUbar, hVbar,
      hSbar0, hSbarcont, fun t ht ↦ ?_, isRankTrunc_bestRankApprox 1 _⟩
    · refine ⟨K, L, Shat, ⟨hK0, hKcont, fun t ht ↦ ?_⟩, ⟨hL0, hLcont, fun t ht ↦ ?_⟩,
        hUhat, hVhat, hShat0, rfl, hShatcont, fun t ht ↦ ?_⟩
      · simpa [TK, hG_eq, Matrix.add_mul] using hKderiv t ht
      · simpa [TL, hG_eq, Matrix.conjTranspose_add, Matrix.add_mul] using hLderiv t ht
      · simpa [TShat, hG_eq, Matrix.mul_add, Matrix.add_mul] using hShatderiv t ht
    · simpa [TSbar, hG_eq, Matrix.mul_add, Matrix.add_mul] using hSbarderiv t ht
  classical
  refine ⟨fun t₀ τ Y0 ↦ if h : Y0 ∈ lowRankManifold 2 1 then (hstep t₀ τ h).choose else 0, ?_⟩
  intro t₀ τ _ Y0 hY0; dsimp only; split_ifs; exact (hstep t₀ τ hY0).choose_spec

/-- Joint non-vacuity witness for the stiff non-degenerate local-error counterexample
(`S.A ≠ 0`, `S.X ≠ S.Y`, `A1.M ≠ 0`, `A1.ε = ε`). -/
theorem exists_full_standing_witness_loc_stiff {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : StandingHypotheses 2 1) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsNonlinearFlow S.G phiG ∧ IsMidpointBugOperator 1 S.G phiTildeG ∧
      S.A ≠ 0 ∧ S.X ≠ S.Y ∧ A1.M ≠ 0 ∧ A1.ε = ε := by
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessLocStiffS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessLocStiffS
  obtain ⟨hA, _, _, _, hX, hY⟩ := witnessLocStiffS_params
  obtain ⟨_, _, _, _, _, _, hM, _, hεA⟩ := witnessLocStiffA1_params ε hε
  refine ⟨witnessLocStiffS, witnessLocStiffA1 ε hε, phiG, phiTildeG, hphiG, hbug, ?_, ?_, ?_, hεA⟩
  · intro h; rw [hA] at h
    have h0 : -(1 : ℂ) = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    exact one_ne_zero (neg_eq_zero.mp h0)
  · intro h
    have h1 := congrArg (fun X : ℝ → Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 1 1) h
    rw [hX 1, hY 1] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00_apply, e11_apply,
      one_ne_zero, and_self, ↓reduceIte, mul_one, zero_add] at h1
    exact (Real.exp_pos (-2 * 1)).ne' (Complex.ofReal_injective (by simp at h1))
  · intro h; rw [hM] at h
    simpa using congrArg (fun M : ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ ↦
      M 0 0 0 0) h

private lemma contDiff_witnessLocStiffS :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ ⊤ (Function.uncurry witnessLocStiffS.G) ∧
      ContDiffOn ℝ ⊤ witnessLocStiffS.X (Icc witnessLocStiffS.t₀ witnessLocStiffS.T) ∧
      ContDiffOn ℝ ⊤ witnessLocStiffS.Y (Icc witnessLocStiffS.t₀ witnessLocStiffS.T) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, _, _, hG, hX, hY⟩ := witnessLocStiffS_params
  refine ⟨?_, ?_, ?_⟩
  · have hfun : Function.uncurry witnessLocStiffS.G =
        fun p : ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦
          (2 : ℂ) • e00 + witnessLocLin.toContinuousLinearMap p.2 := by
      ext p i j
      dsimp [Function.uncurry]
      rw [hG p.1 p.2]
      simp [witnessLocLin_apply]
    rw [hfun]
    exact contDiff_const.add
      (witnessLocLin.toContinuousLinearMap.contDiff.comp contDiff_snd)
  · rw [show witnessLocStiffS.X = fun t ↦ e00 + (((Real.exp (-2 * t) : ℝ) : ℂ) • e11) from
      funext hX]
    have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ ((Real.exp (-2 * t) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    exact (contDiff_const.add (hexp.smul contDiff_const)).contDiffOn
  · rw [show witnessLocStiffS.Y = fun _ ↦ e00 from funext hY]; exact contDiffOn_const

private lemma fin_two_stiff_rank_le_one_gap {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 8)
    {Y1 : Matrix (Fin 2) (Fin 2) ℂ} (hY1 : Y1.rank ≤ 1) :
    τ / 20 ≤ Matrix.matrixFrobNorm
      (Matrix.of ![![((Real.exp (-2 * τ) + 2 * τ * Real.exp (-τ) : ℝ) : ℂ),
          ((Real.exp (-2 * τ) / 2 : ℝ) : ℂ)],
        ![0, ((Real.exp (-2 * τ) * (τ / 2) : ℝ) : ℂ)]] - Y1) := by
  let e : ℝ := Real.exp (-2 * τ)
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ), ((e / 2 : ℝ) : ℂ)],
      ![0, ((e * (τ / 2) : ℝ) : ℂ)]]
  change τ / 20 ≤ Matrix.matrixFrobNorm (W - Y1)
  have he_lo : 3 / 4 ≤ e := by linarith [Real.add_one_le_exp (-2 * τ)]
  have he_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  by_contra hlt; push Not at hlt
  have h00 := (norm_entry_le_frob (W - Y1) 0 0).trans_lt hlt
  have h01 := (norm_entry_le_frob (W - Y1) 0 1).trans_lt hlt
  have h10 := (norm_entry_le_frob (W - Y1) 1 0).trans_lt hlt
  have h11 := (norm_entry_le_frob (W - Y1) 1 1).trans_lt hlt
  simp only [Matrix.sub_apply, W, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  have ha : 1 / 2 < ‖Y1 0 0‖ := by
    have hpos_e : 0 ≤ e + 2 * τ * Real.exp (-τ) := by positivity
    have hw00 : 3 / 4 ≤ ‖((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos_e]
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * τ) (Real.exp_pos (-τ)).le]
    have htri : ‖((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ)‖ -
        ‖((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ) - Y1 0 0‖ ≤ ‖Y1 0 0‖ := by
      have h1 : ‖((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ)‖ ≤
          ‖((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ) - Y1 0 0‖ + ‖Y1 0 0‖ := by
        simpa using norm_add_le (((e + 2 * τ * Real.exp (-τ) : ℝ) : ℂ) - Y1 0 0) (Y1 0 0)
      linarith
    linarith
  have hb : ‖Y1 0 1‖ < 3 / 5 := by
    have hw01 : ‖((e / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [Real.exp_pos (-2 * τ)])]
      linarith
    have htri : ‖Y1 0 1‖ ≤ ‖((e / 2 : ℝ) : ℂ) - Y1 0 1‖ + ‖((e / 2 : ℝ) : ℂ)‖ := by
      have h1 : ‖Y1 0 1‖ ≤ ‖Y1 0 1 - ((e / 2 : ℝ) : ℂ)‖ + ‖((e / 2 : ℝ) : ℂ)‖ := by
        simpa using norm_add_le (Y1 0 1 - ((e / 2 : ℝ) : ℂ)) ((e / 2 : ℝ) : ℂ)
      rwa [norm_sub_rev] at h1
    linarith
  have hc : ‖Y1 1 0‖ < τ / 20 := by simpa using h10
  have hd : 3 * τ / 10 < ‖Y1 1 1‖ := by
    have hw11 : 3 * τ / 8 ≤ ‖((e * (τ / 2) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have htri : ‖((e * (τ / 2) : ℝ) : ℂ)‖ -
        ‖((e * (τ / 2) : ℝ) : ℂ) - Y1 1 1‖ ≤ ‖Y1 1 1‖ := by
      have h1 : ‖((e * (τ / 2) : ℝ) : ℂ)‖ ≤
          ‖((e * (τ / 2) : ℝ) : ℂ) - Y1 1 1‖ + ‖Y1 1 1‖ := by
        simpa using norm_add_le (((e * (τ / 2) : ℝ) : ℂ) - Y1 1 1) (Y1 1 1)
      linarith
    linarith
  have hdet0 : Y1.det = 0 := by
    by_contra hdet; have hrk : Y1.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
    omega
  rw [Matrix.det_fin_two] at hdet0
  have heq : ‖Y1 0 0‖ * ‖Y1 1 1‖ = ‖Y1 0 1‖ * ‖Y1 1 0‖ := by
    rw [← norm_mul, ← norm_mul, sub_eq_zero.mp hdet0]
  have hleft : 3 * τ / 20 < ‖Y1 0 0‖ * ‖Y1 1 1‖ := by
    have hmul := mul_lt_mul'' ha hd (by norm_num) (by positivity); linarith
  have hright : ‖Y1 0 1‖ * ‖Y1 1 0‖ < 3 * τ / 100 := by
    have hmul := mul_lt_mul'' hb hc (norm_nonneg _) (norm_nonneg _); linarith
  linarith

/-- Non-degenerate stiff `C^∞` refutation of `Lemma \ref{locerr}` (`ultima_versione.tex:855-861`),
showing the bound remains false even when restricted to `S.A ≠ 0`, `S.X ≠ S.Y`, `M ≠ 0`,
`C^∞` data (`G`, `X`, `Y`), and arbitrarily small `0 < τ ≤ τ₀`. -/
theorem not_locerr_small_step_stiff :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r)
      (ω Cs γ L B Ccomp : ℝ)
      (M R : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      S.A ≠ 0 → S.X ≠ S.Y → M ≠ 0 →
      (open scoped Matrix.Norms.Frobenius in
        ContDiff ℝ ⊤ (Function.uncurry S.G) ∧
          ContDiffOn ℝ ⊤ S.X (Icc S.t₀ S.T) ∧
          ContDiffOn ℝ ⊤ S.Y (Icc S.t₀ S.T)) →
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ C : ℝ, ∀ (A1 : Assumption1 S),
        A1.ω = ω → A1.Cs = Cs → A1.γ = γ → A1.L = L → A1.B = B → A1.Ccomp = Ccomp →
        A1.M = M → A1.R = R →
        ∃ τ₀ > 0, ∀ (τ : ℝ) (n : ℕ), 1 ≤ n → 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          ∀ Yprev ∈ lowRankManifold m r,
            Matrix.matrixFrobNorm (Yprev - S.Y (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ →
            Matrix.matrixFrobNorm
              (strangStepAt S.A phiG (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev -
                lowRankStrangStepAt S.A phiTildeG
                  (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev) ≤
              C * τ * (τ ^ 2 + A1.ε)) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessLocStiffS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessLocStiffS
  obtain ⟨hA, ht0, hT, _, hX, hY⟩ := witnessLocStiffS_params
  have hA_ne : witnessLocStiffS.A ≠ 0 := fun h ↦ by
    rw [hA] at h
    have h0 : -(1 : ℂ) = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    exact one_ne_zero (neg_eq_zero.mp h0)
  have hXY_ne : witnessLocStiffS.X ≠ witnessLocStiffS.Y := fun h ↦ by
    have h1 := congrArg (fun X : ℝ → Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 1 1) h
    rw [hX 1, hY 1] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e00_apply, e11_apply,
      one_ne_zero, and_self, ↓reduceIte, mul_one, zero_add] at h1
    exact (Real.exp_pos (-2 * 1)).ne' (Complex.ofReal_injective (by simp at h1))
  have hM_ne : (fun _ : ℝ ↦ fun _ : Matrix (Fin 2) (Fin 2) ℂ ↦ (2 : ℂ) • e00) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun M : ℝ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ ↦
      M 0 0 0 0) h
  obtain ⟨C, hbound⟩ := hall 2 1 witnessLocStiffS 0 1 1 1 3 4 (fun _ _ ↦ (2 : ℂ) • e00)
    (fun _ _ ↦ 0) phiG phiTildeG hA_ne hXY_ne hM_ne contDiff_witnessLocStiffS hphiG hbug
  let ε : ℝ := 1 / (40 * (|C| + 1))
  have hε : 0 < ε := by positivity
  let A1 := witnessLocStiffA1 ε hε
  obtain ⟨hω, hCs, hgam, hL, hB, hCc, hM, hR, hεA⟩ := witnessLocStiffA1_params ε hε
  obtain ⟨τ₀, hτ₀, hτ_bound⟩ := hbound A1 hω hCs hgam hL hB hCc hM hR
  let τ : ℝ := min (1 / 8) (min (Real.sqrt ε) τ₀)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr hε) hτ₀)
  have hτ_le18 : τ ≤ 1 / 8 := min_le_left _ _
  have hτ_le1 : τ ≤ 1 := hτ_le18.trans (by norm_num)
  have hτ_le_τ₀ : τ ≤ τ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hτ_sq : τ ^ 2 ≤ ε :=
    (pow_le_pow_left₀ hτ_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt hε.le)
  let Yprev : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1 / 2], ![0, 0]]
  have hYprev_rk : Yprev ∈ lowRankManifold 2 1 := by
    change Yprev.rank = 1
    refine rank_fin_two_eq_one_loc ?_ ?_
    · intro h0; simpa [Yprev] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    · rw [Matrix.det_fin_two]; simp [Yprev]
  have hYprev_near : Matrix.matrixFrobNorm
      (Yprev - witnessLocStiffS.Y (witnessLocStiffS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ := by
    rw [hY, hgam]
    have hnorm : Matrix.matrixFrobNorm (Yprev - e00) = 1 / 2 := by
      rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Yprev]
    rw [hnorm]; norm_num
  have htime : witnessLocStiffS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ = 0 := by rw [ht0]; simp
  have hb := hτ_bound τ 1 le_rfl hτ_pos hτ_le_τ₀
    (by rw [ht0, hT]; norm_num; exact hτ_le1) Yprev hYprev_rk hYprev_near
  have hstr : strangStepAt witnessLocStiffS.A phiG
      (witnessLocStiffS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) τ Yprev =
      Matrix.of ![![((Real.exp (-2 * τ) + 2 * τ * Real.exp (-τ) : ℝ) : ℂ),
          ((Real.exp (-2 * τ) / 2 : ℝ) : ℂ)],
        ![0, ((Real.exp (-2 * τ) * (τ / 2) : ℝ) : ℂ)]] := by
    rw [strangStepAt_def, hA, htime, phiA_neg_one_loc,
      nonlinearFlow_witnessLocStiffS_eq hphiG hτ_pos.le, phiA_neg_one_loc]
    have hhalf : -2 * (τ / 2) = -τ := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Yprev, hhalf, e00_apply, e11_apply, neg_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div,
        Complex.ofReal_add, Fin.isValue, Matrix.smul_apply, smul_eq_mul, smul_add, Fin.zero_eta,
        Fin.mk_one, Matrix.add_apply, and_self, and_true, and_false, ↓reduceIte, mul_one,
        Complex.real_smul, zero_ne_one, one_ne_zero, mul_zero, smul_zero, add_zero, zero_add,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · calc Complex.exp (-↑τ) * (Complex.exp (-↑τ) + ↑τ * 2)
          = Complex.exp (-↑τ) * Complex.exp (-↑τ) + 2 * ↑τ * Complex.exp (-↑τ) := by ring
        _ = Complex.exp (-(2 * ↑τ)) + 2 * ↑τ * Complex.exp (-↑τ) := by
            rw [← Complex.exp_add]; congr 2; ring
    · calc Complex.exp (-↑τ) * (Complex.exp (-↑τ) * (1 / 2))
          = (Complex.exp (-↑τ) * Complex.exp (-↑τ)) / 2 := by ring
        _ = Complex.exp (-(2 * ↑τ)) / 2 := by
            rw [← Complex.exp_add]; congr 2; ring
    · calc Complex.exp (-↑τ) * (↑τ * (Complex.exp (-↑τ) * (1 / 2)))
          = (Complex.exp (-↑τ) * Complex.exp (-↑τ)) * (↑τ / 2) := by ring
        _ = Complex.exp (-(2 * ↑τ)) * (↑τ / 2) := by
            rw [← Complex.exp_add]; congr 2; ring
  have hlrs : (lowRankStrangStepAt witnessLocStiffS.A phiTildeG
      (witnessLocStiffS.t₀ + ((1 - 1 : ℕ) : ℝ) * τ) τ Yprev).rank ≤ 1 := by
    rw [lowRankStrangStepAt_def, hA, htime, rank_phiA]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, htrunc⟩ :=
      hbug 0 τ hτ_pos.le (phiA (-1) (τ / 2) Yprev) (phiA_mem_lowRankManifold (-1) (τ / 2) hYprev_rk)
    exact htrunc.1
  have hgap := fin_two_stiff_rank_le_one_gap hτ_pos hτ_le18 hlrs
  rw [← hstr] at hgap
  have hupper : C * τ * (τ ^ 2 + A1.ε) ≤ |C| * τ * (2 * ε) := by
    rw [hεA]
    have h1 : C * τ * (τ ^ 2 + ε) ≤ |C| * τ * (τ ^ 2 + ε) := by
      have hp : 0 ≤ τ * (τ ^ 2 + ε) := by positivity
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hp
    have h2 : |C| * τ * (τ ^ 2 + ε) ≤ |C| * τ * (ε + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hτ_sq le_rfl) (by positivity)
    linarith
  have hstrict : |C| * τ * (2 * ε) < τ / 20 := by
    have hlt : 2 * |C| * ε < 1 / 20 := by
      dsimp [ε]
      have hpos : 0 < |C| + 1 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg C]
    calc |C| * τ * (2 * ε) = (2 * |C| * ε) * τ := by ring
      _ < (1 / 20) * τ := mul_lt_mul_of_pos_right hlt hτ_pos
      _ = τ / 20 := by ring
  exact (hgap.trans hb |>.trans hupper |>.trans_lt hstrict).false

private lemma witnessS_full_params :
    witnessS.A = -1 ∧ witnessS.t₀ = 0 ∧ witnessS.T = 1 ∧
    witnessS.Y0 = e00 ∧ witnessS.delta = 0 ∧
    (∀ t Z, witnessS.G t Z = (2 : ℂ) • e00 + e11) ∧
    (∀ t, witnessS.X t = e00 + (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • e11) ∧
    (∀ t, witnessS.Y t = e00) ∧ witnessA1.ε = 1 := by
  obtain ⟨hA, ht0, hT, hY0, hX, hY, hε⟩ := witnessS_params
  obtain ⟨hG, hdelta⟩ := witnessS_extra_params
  exact ⟨hA, ht0, hT, hY0, hdelta, hG, hX, hY, hε⟩

private lemma contDiff_witnessS :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ ⊤ (Function.uncurry witnessS.G) ∧
      ContDiffOn ℝ ⊤ witnessS.X (Icc witnessS.t₀ witnessS.T) ∧
      ContDiffOn ℝ ⊤ witnessS.Y (Icc witnessS.t₀ witnessS.T) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, _, _, _, _, hG, hX, hY, _⟩ := witnessS_full_params
  refine ⟨?_, ?_, ?_⟩
  · rw [show Function.uncurry witnessS.G = fun _ : ℝ × Matrix (Fin 2) (Fin 2) ℂ ↦
        (2 : ℂ) • e00 + e11 from funext fun p ↦ hG p.1 p.2]
    exact contDiff_const
  · rw [show witnessS.X = fun t ↦ e00 + (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • e11 from
      funext hX]
    have hre : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / 2) :=
      (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div_const 2
    have hc : ContDiff ℝ ⊤ (fun t : ℝ ↦ (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hre
    exact (contDiff_const.add (hc.smul contDiff_const)).contDiffOn
  · rw [show witnessS.Y = fun _ ↦ e00 from funext hY]; exact contDiffOn_const

/-- Smooth (`C^∞`) refutation of literal `Theorem \ref{main_th}` (`ultima_versione.tex:460-466`).
-/
theorem not_main_th_smooth :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      (open scoped Matrix.Norms.Frobenius in
        ContDiff ℝ ⊤ (Function.uncurry S.G) ∧
          ContDiffOn ℝ ⊤ S.X (Icc S.t₀ S.T) ∧
          ContDiffOn ℝ ⊤ S.Y (Icc S.t₀ S.T)) →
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
    hall 2 1 witnessS witnessA1 phiG phiTildeG contDiff_witnessS hphiG hbug
  have hg : 0 < (1 - Real.exp (-2)) / 2 := by
    have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (1 / τ₀) ((2 * |c₀| + |c₂|) / ((1 - Real.exp (-2)) / 2)))
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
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
    rw [div_lt_iff₀ hτ₀] at h1; exact (div_le_iff₀ hN_real).mpr (by linarith)
  obtain ⟨_, ht0, hT, _, hd, _, hX, _, he⟩ := witnessS_full_params
  have hNT : witnessS.t₀ + (N : ℝ) * τ ≤ witnessS.T := by
    rw [ht0, hT, zero_add, mul_one_div_cancel hN_real.ne']
  have hb := hbound τ N hτ_pos hτ_le hNT
  obtain ⟨c, _, hc_eq⟩ := lowRankStrangIterate_witnessS_eq hbug hτ_pos N
  have hlhs : (1 - Real.exp (-2)) / 2 ≤
      Matrix.matrixFrobNorm
        (witnessS.X (witnessS.t₀ + (N : ℝ) * τ) -
          lowRankStrangIterate witnessS.A phiTildeG witnessS.t₀ τ N witnessS.Y0) := by
    have hnorm := norm_entry_le_frob
      (witnessS.X (witnessS.t₀ + (N : ℝ) * τ) -
        lowRankStrangIterate witnessS.A phiTildeG witnessS.t₀ τ N witnessS.Y0) 1 1
    have h11 : (witnessS.X (witnessS.t₀ + (N : ℝ) * τ) -
        lowRankStrangIterate witnessS.A phiTildeG witnessS.t₀ τ N witnessS.Y0) 1 1 =
        (((1 - Real.exp (-2)) / 2 : ℝ) : ℂ) := by
      have hnt : witnessS.t₀ + (N : ℝ) * τ = 1 := by
        rw [ht0, zero_add, mul_one_div_cancel hN_real.ne']
      rw [hnt, ht0, hc_eq, hX 1]
      simp [e00_apply, e11_apply]
    rw [h11, Complex.norm_real, Real.norm_of_nonneg hg.le] at hnorm
    exact hnorm
  have hlog : 1 + |Real.log τ| ≤ 2 * (N : ℝ) := by
    have hlog_eq : Real.log τ = -Real.log (N : ℝ) := by simp [τ]
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_real
    rw [hlog_eq, abs_neg, abs_of_nonneg hlog_nonneg]; linarith
  have hrhs : c₀ * τ ^ 2 * (1 + |Real.log τ|) + c₁ * witnessS.delta + c₂ * τ * witnessA1.ε ≤
      (2 * |c₀| + |c₂|) / (N : ℝ) := by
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

/-- Smooth (`C^∞`) small-step refutation of `Proposition \ref{globerr}`
(`ultima_versione.tex:879-885`). -/
theorem not_globerr_small_step_smooth :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r) (A1 : Assumption1 S)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      (open scoped Matrix.Norms.Frobenius in
        ContDiff ℝ ⊤ (Function.uncurry S.G) ∧
          ContDiffOn ℝ ⊤ S.X (Icc S.t₀ S.T) ∧
          ContDiffOn ℝ ⊤ S.Y (Icc S.t₀ S.T)) →
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ τ₀ > 0, ∃ C₁ C₂ : ℝ,
        ∀ (τ : ℝ) (n : ℕ), 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          Matrix.matrixFrobNorm (errLr S phiG phiTildeG τ n) ≤
            C₁ * A1.ε * τ + C₂ * τ ^ 2) := by
  intro hall
  obtain ⟨phiG, hphiG⟩ := exists_nonlinearFlow_witnessS
  obtain ⟨phiTildeG, hbug⟩ := exists_midpointBugOp_witnessS
  obtain ⟨τ₀, hτ₀, C₁, C₂, hbound⟩ :=
    hall 2 1 witnessS witnessA1 phiG phiTildeG contDiff_witnessS hphiG hbug
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / τ₀) ((|C₁| + |C₂|) / Real.exp (-2)))
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    have hle : (N : ℝ) ≤ max (1 / τ₀) ((|C₁| + |C₂|) / Real.exp (-2)) := by
      rw [hN0]; simp only [Nat.cast_zero, le_max_iff]
      exact Or.inl (div_nonneg zero_le_one hτ₀.le)
    linarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  let τ : ℝ := 1 / (N : ℝ)
  have hτ_pos : 0 < τ := div_pos zero_lt_one hN_real
  have hτ_le : τ ≤ τ₀ := by
    have h1 : 1 / τ₀ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    rw [div_lt_iff₀ hτ₀] at h1; exact (div_le_iff₀ hN_real).mpr (by linarith)
  obtain ⟨_, ht0, hT, _, _, _, _, _, he⟩ := witnessS_full_params
  have hNT : witnessS.t₀ + (N : ℝ) * τ ≤ witnessS.T := by
    rw [ht0, hT, zero_add, mul_one_div_cancel hN_real.ne']
  have hb := hbound τ N hτ_pos hτ_le hNT
  obtain ⟨a, ha_le, ha_eq⟩ := strangIterate_witnessS_entry11 hphiG hτ_pos N
  obtain ⟨c, _, hc_eq⟩ := lowRankStrangIterate_witnessS_eq hbug hτ_pos N
  have hnt : (N : ℝ) * τ = 1 := mul_one_div_cancel hN_real.ne'
  have ha_ge : Real.exp (-2) ≤ a := by simpa [hnt] using ha_le
  have hlhs : Real.exp (-2) ≤ Matrix.matrixFrobNorm (errLr witnessS phiG phiTildeG τ N) := by
    have hnorm := norm_entry_le_frob (errLr witnessS phiG phiTildeG τ N) 1 1
    have h11 : (errLr witnessS phiG phiTildeG τ N) 1 1 = (a : ℂ) := by
      rw [errLr_def, Matrix.sub_apply, ht0, ha_eq, hc_eq]; simp [e00_apply]
    rw [h11, Complex.norm_real, Real.norm_of_nonneg (le_trans hexp_pos.le ha_ge)] at hnorm
    exact le_trans ha_ge hnorm
  have hrhs : C₁ * witnessA1.ε * τ + C₂ * τ ^ 2 ≤ (|C₁| + |C₂|) / (N : ℝ) := by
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
  have hlt : (|C₁| + |C₂|) / (N : ℝ) < Real.exp (-2) := by
    have h2 : (|C₁| + |C₂|) / Real.exp (-2) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hexp_pos).mp h2 |>.trans_eq (mul_comm _ _))
  linarith

/-- Smooth (`C^∞`) small-step refutation of `Lemma \ref{locerr}`
(`ultima_versione.tex:855-861`). -/
theorem not_locerr_small_step_smooth :
    ¬ (∀ (m r : ℕ) (S : StandingHypotheses m r)
      (ω Cs γ L B Ccomp : ℝ)
      (M R : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (phiG phiTildeG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ),
      (open scoped Matrix.Norms.Frobenius in
        ContDiff ℝ ⊤ (Function.uncurry S.G) ∧
          ContDiffOn ℝ ⊤ S.X (Icc S.t₀ S.T) ∧
          ContDiffOn ℝ ⊤ S.Y (Icc S.t₀ S.T)) →
      IsNonlinearFlow S.G phiG →
      IsMidpointBugOperator r S.G phiTildeG →
      ∃ C : ℝ, ∀ (A1 : Assumption1 S),
        A1.ω = ω → A1.Cs = Cs → A1.γ = γ → A1.L = L → A1.B = B → A1.Ccomp = Ccomp →
        A1.M = M → A1.R = R →
        ∃ τ₀ > 0, ∀ (τ : ℝ) (n : ℕ), 1 ≤ n → 0 < τ → τ ≤ τ₀ → S.t₀ + (n : ℝ) * τ ≤ S.T →
          ∀ Yprev ∈ lowRankManifold m r,
            Matrix.matrixFrobNorm (Yprev - S.Y (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ)) ≤ A1.γ →
            Matrix.matrixFrobNorm
              (strangStepAt S.A phiG (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev -
                lowRankStrangStepAt S.A phiTildeG
                  (S.t₀ + ((n - 1 : ℕ) : ℝ) * τ) τ Yprev) ≤
              C * τ * (τ ^ 2 + A1.ε)) := by
  intro hall
  refine not_locerr_small_step_stiff
    fun m r S ω Cs γ L B Ccomp M R phiG phiTildeG _ _ _ hsmooth hphi hbug ↦
      hall m r S ω Cs γ L B Ccomp M R phiG phiTildeG hsmooth hphi hbug

end StiffLocalAndSmoothRefutations

end Papers.arxiv_2602_07437
