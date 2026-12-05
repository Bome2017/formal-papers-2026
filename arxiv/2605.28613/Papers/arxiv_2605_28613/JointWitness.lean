module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.JointWitnessRegimes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Joint Non-Vacuity Witness for Perturbed Deep Matrix Factorization (`arXiv:2605.28613`)

Exhibits a single `n = 3, L = 2` non-commuting symmetric witness `(What, E)` inhabiting all main
theorem families of Wang and Chou (2026) simultaneously under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), across `N = 1, 2, 3`, both unsimplified and simplified regimes:
- `prop_EffectiveRankDiscretePSD_two` and `prop_EffectiveRankDiscretePSD` (`N = 2, 3`);
- `thm_spectral_time_explicit` and `thm_spectral_time_gap_pos` (on both `What` and `Wtilde`);
- `thm_gd_dp_ib_two`, `thm_gd_dp_ib` (`N = 2, 3`), `thm_gd_dp_ib_two_simplified`, and
  `thm_gd_dp_ib_simplified` (`N = 2, 3`);
- `thm_noise_ib_time_sharp` and `thm_noise_ib_time` (both strict `|T̃_1 - T_1|` and `|T̃_0 - T_0|`);
- `thm_noise_approx_two` and `thm_noise_approx` (`N = 2, 3`);
- `lemma_convergence` (`N = 1, 2, 3`), `thm_iter_complexity` (`N = 2, 3`), and
  `thm_dp_pos_eigen_recov` (`N = 2, 3`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### 1. Non-Commuting Symmetric Witness (`n = 3, L = 2`) -/

private def jWhat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![300, 225, 3 / 2]

private def jQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![89999 / 90001, -600 / 90001, 0],
    ![600 / 90001, 89999 / 90001, 0], ![0, 0, 1]]

private def jWtilde : Matrix (Fin 3) (Fin 3) ℝ := jQ * Matrix.diagonal ![300, 225, 2] * jQᵀ
private def jE : Matrix (Fin 3) (Fin 3) ℝ := jWtilde - jWhat

private lemma jQ_transpose_mul_self : jQᵀ * jQ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [jQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma jQ_mul_transpose_self : jQ * jQᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [jQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma jWhat_add_E : jWhat + jE = jWtilde := add_sub_cancel jWhat jWtilde
private lemma hjWhat_mat : jWhat.IsHermitian := Matrix.isHermitian_diagonal _
private lemma hjWtilde_mat : jWtilde.IsHermitian := conj_diagonal_isHermitian jQ _
private lemma hjWtilde : (jWhat + jE).IsHermitian := jWhat_add_E ▸ hjWtilde_mat
private lemma hjE : jE.IsHermitian := by simpa [jE] using hjWtilde_mat.sub hjWhat_mat

private lemma jE_01_eq : jE 0 1 = 4049955000 / 8100180001 := by
  simp only [jE, jWtilde, jWhat, jQ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_three]
  norm_num

private lemma jE_ne_zero : jE ≠ 0 := fun h ↦ by
  have h01 := congrFun (congrFun h 0) 1; rw [jE_01_eq] at h01; norm_num at h01

private lemma jWhat_mul_E_ne : jWhat * jE ≠ jE * jWhat := fun h ↦ by
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, jWhat, Matrix.diagonal_apply,
    Fin.isValue] at h01
  rw [jE_01_eq] at h01; norm_num at h01

private lemma sortedEig_jWhat : sortedEig hjWhat_mat = ![300, 225, 3 / 2] := by
  ext i; refine sortedEig_diagonal_of_antitone (fun j k hjk ↦ ?_) hjWhat_mat i
  fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | norm_num

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x = x := by
  ext r; simp [Matrix.toEuclideanLin]

private lemma sortedEig_jWtilde : sortedEig hjWtilde = ![300, 225, 2] := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hjWtilde
  let f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.isOrthonormalCols_iff.mpr jQ_transpose_mul_self).toLinearIsometry
  have hsurj : Function.Surjective f := fun y ↦ ⟨jQᵀ.toEuclideanLin y, by
    change jQ.toEuclideanLin (jQᵀ.toEuclideanLin y) = y
    rw [toEuclideanLin_mul_apply, jQ_mul_transpose_self, toEuclideanLin_one_apply]⟩
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).map (LinearIsometryEquiv.ofSurjective f hsurj)
  have hanti : Antitone (![300, 225, 2] : Fin 3 → ℝ) := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | norm_num
  refine hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hanti fun j ↦ ?_
  have hbj : b j = jQ.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl
  have hdiag : (Matrix.diagonal (![300, 225, 2] : Fin 3 → ℝ)).toEuclideanLin
      (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      (![300, 225, 2] : Fin 3 → ℝ) j • EuclideanSpace.basisFun (Fin 3) ℝ j := by
    ext r; by_cases hrj : r = j <;>
      simp [hrj, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  change (jWhat + jE).toEuclideanLin (b j) = (![300, 225, 2] : Fin 3 → ℝ) j • b j
  rw [jWhat_add_E, jWtilde, hbj, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply jQᵀ jQ, jQ_transpose_mul_self, toEuclideanLin_one_apply, hdiag,
    map_smul]

private lemma spectralGap_jWhat : spectralGap (sortedEig hjWhat_mat) = 75 := by
  rw [sortedEig_jWhat, spectralGap_def]
  have hne : ({r : ℝ | ∃ i j : Fin 3, i ≠ j ∧
      r = |![300, 225, 3 / 2] i - ![300, 225, 3 / 2] j|}).Nonempty :=
    ⟨75, 0, 1, by decide, by norm_num⟩
  refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩
    ⟨0, 1, by decide, by norm_num⟩) (le_csInf hne ?_)
  rintro r ⟨i, j, hij, rfl⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

private lemma spectralNorm_jE_lt : Matrix.spectralNorm jE < 9 / 10 := by
  have hfrob_sq : Matrix.matrixFrobNorm jE ^ 2 = 24300180001 / 32400720004 := by
    rw [Matrix.matrixFrobNorm_sq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, jE, jWtilde, jWhat, jQ,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    norm_num
  have hfrob_lt : Matrix.matrixFrobNorm jE < 9 / 10 :=
    (sq_lt_sq₀ (Matrix.matrixFrobNorm_nonneg jE) (by norm_num)).mp (by rw [hfrob_sq]; norm_num)
  exact lt_of_le_of_lt ((Matrix.spectralNorm_le_frobenius_norm jE).trans_eq
    (Matrix.matrixFrobNorm_eq_frobenius_norm jE).symm) hfrob_lt

private lemma spectralNorm_jWtilde : Matrix.spectralNorm (jWhat + jE) = 300 := by
  rw [jWhat_add_E, jWtilde]
  exact spectralNorm_conj_diagonal (d := ![300, 225, 2]) (by decide : 0 < 3)
    jQ_transpose_mul_self (fun i ↦ by fin_cases i <;> norm_num) (fun j k hjk ↦ by
      fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | norm_num)

/-! ### 2. Convergence, Iteration Complexity, and Eigenvalue Recovery (`N = 1, 2, 3`) -/

private lemma log_64_lt : Real.log 64 < 42 / 10 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]

private lemma recov_tNId_two_le {Wtilde : Matrix (Fin 3) (Fin 3) ℝ} (hWtilde : Wtilde.IsHermitian)
    (hs_T : sortedEig hWtilde = ![300, 225, 2]) (k'₂ : ℝ) (hk2 : 250000 ≤ k'₂) :
    ∀ i : Fin 3, tNId 2 (sortedEig hWtilde i) (1 / 2) (1 / 16) (1 / 20000) ≤ k'₂ := fun i ↦ by
  have hlog160 : Real.log 160 ≤ 6 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (160 : ℝ) < 2 ^ 8)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 < 14 / 10 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  rw [hs_T]; rcases i with ⟨idx, _⟩; interval_cases idx
  · change tNId 2 300 (1 / 2) (1 / 16) (1 / 20000) ≤ k'₂
    exact (tNId_two_le_of 10 64 6 600 15901 400 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (300 : ℝ) / 3 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      (le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog160) (by norm_num) (by norm_num)
      (by nlinarith [Real.sqrt_nonneg 300, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 300)] :
        Real.sqrt 300 / (1 / 2) ≤ 64)
      (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 300 = 1 / 100 by norm_num]; linarith [log_64_lt])
      (by norm_num)).trans (le_trans (by norm_num) hk2)
  · change tNId 2 225 (1 / 2) (1 / 16) (1 / 20000) ≤ k'₂
    exact (tNId_two_le_of 9 64 6 800 19068 500 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog160) (by norm_num) (by norm_num)
      (by nlinarith [Real.sqrt_nonneg 225, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 225)] :
        Real.sqrt 225 / (1 / 2) ≤ 64)
      (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 225 = 3 / 400 by norm_num]; linarith [log_64_lt])
      (by norm_num)).trans (le_trans (by norm_num) hk2)
  · change tNId 2 2 (1 / 2) (1 / 16) (1 / 20000) ≤ k'₂
    have hlog_2 : Real.log ((5 / 6 : ℝ) / (1 / 16)) ≤ 28 / 10 := by
      have h1 := Real.log_lt_log (by norm_num) (by norm_num : ((5 / 6 : ℝ) / (1 / 16)) < 2 ^ 4)
      rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
    exact (tNId_two_le_of (5 / 6) 4 (28 / 10) 42000 185001 11000 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hlog_2 (by norm_num) (by norm_num)
      (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
        Real.sqrt 2 / (1 / 2) ≤ 4)
      (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 2 = 1 / 15000 by norm_num]; linarith)
      (by norm_num)).trans (le_trans (by norm_num) hk2)

private lemma recov_tNId_three_le {Wtilde : Matrix (Fin 3) (Fin 3) ℝ} (hWtilde : Wtilde.IsHermitian)
    (hs_T : sortedEig hWtilde = ![300, 225, 2]) (k'₃ : ℝ) (hk3 : 400000 ≤ k'₃) :
    ∀ i : Fin 3, tNId 3 (sortedEig hWtilde i) (1 / 2) (1 / 4) (1 / 20000) ≤ k'₃ := fun i ↦ by
  have hlog14 : Real.log 14 - 1 ≤ 2 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (14 : ℝ) < 2 ^ 4)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 - 1 ≤ 1 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  rw [hs_T]; rcases i with ⟨idx, _⟩; interval_cases idx
  · change tNId 3 300 (1 / 2) (1 / 4) (1 / 20000) ≤ k'₃
    exact (tNId_three_le_of 5 6 7 14 423 8446 19 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (rpow_third_le (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      cbrt_300_lo cbrt_300_hi.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 300 * 6 = 27 / 250 by norm_num]; linarith)
      (by norm_num)).trans (le_trans (by norm_num) hk3)
  · change tNId 3 225 (1 / 2) (1 / 4) (1 / 20000) ≤ k'₃
    exact (tNId_three_le_of 5 6 7 14 563 11261 25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (rpow_third_le (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      cbrt_225_lo cbrt_225_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 225 * 6 = 81 / 1000 by norm_num]; linarith)
      (by norm_num)).trans (le_trans (by norm_num) hk3)
  · change tNId 3 2 (1 / 2) (1 / 4) (1 / 20000) ≤ k'₃
    exact (tNId_three_le_of 1 1 2 4 50000 200001 8334 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (rpow_third_le (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num))
      (rpow_third_le (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 2 * 1 = 3 / 25000 by norm_num]; linarith)
      (by norm_num)).trans (le_trans (by norm_num) hk3)

private lemma joint_conv_recov {What E : Matrix (Fin 3) (Fin 3) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hs_H : sortedEig hWhat = ![300, 225, 3 / 2]) (hs_T : sortedEig hWtilde = ![300, 225, 2])
    (hgap : spectralGap (sortedEig hWhat) = 75) (hE_lt : Matrix.spectralNorm E < 9 / 10)
    (hWn : Matrix.spectralNorm (What + E) = 300) :
    let α_rec := (1 : ℝ) / 16; let α_rec3 := (1 : ℝ) / 4; let η := (1 : ℝ) / 20000
    let εtilde := (1 : ℝ) / 2; let k'₂ := (250000 : ℕ); let k'₃ := (400000 : ℕ)
    let En := Matrix.spectralNorm E; let δs := spectralGap (sortedEig hWhat)
    (∀ i : Fin 3, ∀ k : ℕ,
      |scalarRec 1 α_rec η (sortedEig hWtilde i) k - sortedEig hWhat i| ≤
        (1 - η) ^ k * |α_rec - sortedEig hWtilde i| + En) ∧
    (∀ {N : ℕ}, N = 2 ∨ N = 3 → ∀ i : Fin 3,
      (Tendsto (scalarRec N α_rec η (sortedEig hWtilde i)) atTop
          (nhds ((max (sortedEig hWtilde i) 0) ^ ((1 : ℝ) / (N : ℝ)))) ∧
        |(max (sortedEig hWtilde i) 0) ^ ((1 : ℝ) / (N : ℝ)) -
            (max (sortedEig hWhat i) 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
          (1 / (N : ℝ)) * (min (max (sortedEig hWtilde i) 0)
              (max (sortedEig hWhat i) 0)) ^ ((1 : ℝ) / (N : ℝ) - 1) * En) ∧
      (∀ k : ℕ, scalarRec N α_rec η (sortedEig hWtilde i) k ∈
        Set.Icc α_rec ((sortedEig hWhat i + En) ^ ((1 : ℝ) / (N : ℝ))))) ∧
    (∀ {N : ℕ}, N = 2 ∨ N = 3 →
      let lamtilde := sortedEig hWtilde ⟨0, by decide⟩; let lam := sortedEig hWhat ⟨0, by decide⟩
      let β := |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
      let Ttilde := minHitTime (scalarRec N α_rec η lamtilde)
        ((max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))) εtilde
      let T := minHitTime (scalarRec N α_rec η lamtilde)
        ((max lam 0) ^ ((1 : ℝ) / (N : ℝ))) (εtilde + β)
      T ≤ Ttilde ∧ (Ttilde : ℝ) ≤ (⌈tNIdExact N lamtilde εtilde α_rec η⌉₊ : ℝ) ∧
      (Ttilde : ℝ) ≤ (⌈tNId N lamtilde εtilde α_rec η⌉₊ : ℝ) ∧
      (1 / η) * tNPlus N lamtilde ((cConst N * lamtilde) ^ ((1 : ℝ) / (N : ℝ))) α_rec +
        (Real.log (lamtilde ^ ((1 : ℝ) / (N : ℝ)) / (εtilde + 2 * β)) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * lamtilde ^ (2 - 2 / (N : ℝ)))| ≤ (T : ℝ)) ∧
    (Tendsto (dmfProdTraj 2 3 α_rec η (What + E)) atTop (nhds (posPart hWtilde)) ∧
      ∀ i : Fin 3, tNId 2 (sortedEig hWtilde i) εtilde α_rec η ≤ (k'₂ : ℝ) ∧
        |((eigMatrix hWhat)ᵀ * dmfProdTraj 2 3 α_rec η (What + E) k'₂ *
            eigMatrix hWhat) i i - max (sortedEig hWhat i) 0| ≤
          (4 * Real.sqrt 2 * (max α_rec ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 2))) ^ 2 /
              δs + 1) * En + εtilde * 2 * (sortedEig hWtilde i) ^ (1 - 1 / (2 : ℝ))) ∧
    (Tendsto (dmfProdTraj 3 3 α_rec3 η (What + E)) atTop (nhds (posPart hWtilde)) ∧
      ∀ i : Fin 3, tNId 3 (sortedEig hWtilde i) εtilde α_rec3 η ≤ (k'₃ : ℝ) ∧
        |((eigMatrix hWhat)ᵀ * dmfProdTraj 3 3 α_rec3 η (What + E) k'₃ *
            eigMatrix hWhat) i i - max (sortedEig hWhat i) 0| ≤
          (4 * Real.sqrt 2 * (max α_rec3 ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 3))) ^ 3 /
              δs + 1) * En + εtilde * 3 * (sortedEig hWtilde i) ^ (1 - 1 / (3 : ℝ))) := by
  intro α_rec α_rec3 η εtilde k'₂ k'₃ En δs
  have hT0 : sortedEig hWtilde ⟨0, by decide⟩ = 300 := by rw [hs_T]; norm_num
  have hH0 : sortedEig hWhat ⟨0, by decide⟩ = 300 := by rw [hs_H]; norm_num
  have hreg : ∀ {N : ℕ}, N = 2 ∨ N = 3 → ∀ i : Fin 3,
      regimeStepCond N α_rec η (sortedEig hWtilde i) := fun {N} hN i ↦ by
    have hμ_ge2 : 2 ≤ sortedEig hWtilde i := by rw [hs_T]; fin_cases i <;> norm_num
    have hμ_le300 : sortedEig hWtilde i ≤ 300 := by rw [hs_T]; fin_cases i <;> norm_num
    have hμ₀ : 0 < sortedEig hWtilde i := by linarith
    have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> omega
    have hmax : max α_rec ((sortedEig hWtilde i) ^ ((1 : ℝ) / (N : ℝ))) =
        (sortedEig hWtilde i) ^ ((1 : ℝ) / (N : ℝ)) :=
      max_eq_right (le_trans (by norm_num [α_rec])
        (Real.one_le_rpow (by linarith) (by positivity)))
    refine ⟨by norm_num, ?_⟩
    rw [ite_eq_left hμ₀, hmax, rpow_one_div_pow_two_sub hμ₀.le hN2]
    rcases hN with rfl | rfl
    · rw [show (2 : ℝ) - 2 / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      exact (lt_div_iff₀ (by positivity)).mpr (by norm_num; linarith)
    · have hpow_le := Real.rpow_le_rpow hμ₀.le hμ_le300
        (by norm_num : (0 : ℝ) ≤ 2 - 2 / ((3 : ℕ) : ℝ))
      have h300_eq : (300 : ℝ) ^ (2 - 2 / ((3 : ℕ) : ℝ)) = 300 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show (2 : ℝ) - 2 / ((3 : ℕ) : ℝ) = 1 + (1 : ℝ) / 3 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one]
      refine (lt_div_iff₀ (by positivity)).mpr ?_; norm_num at h300_eq ⊢; nlinarith [cbrt_300_hi]
  have hconv1 : ∀ i : Fin 3, ∀ k : ℕ,
      |scalarRec 1 α_rec η (sortedEig hWtilde i) k - sortedEig hWhat i| ≤
        (1 - η) ^ k * |α_rec - sortedEig hWtilde i| + En := fun i k ↦
    (lemma_convergence hWhat hE hWtilde i (by norm_num : 0 < α_rec)).1 (by norm_num) (by norm_num) k
  have hconvN : ∀ {N : ℕ}, N = 2 ∨ N = 3 → ∀ i : Fin 3,
      (Tendsto (scalarRec N α_rec η (sortedEig hWtilde i)) atTop
          (nhds ((max (sortedEig hWtilde i) 0) ^ ((1 : ℝ) / (N : ℝ)))) ∧
        |(max (sortedEig hWtilde i) 0) ^ ((1 : ℝ) / (N : ℝ)) -
            (max (sortedEig hWhat i) 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
          (1 / (N : ℝ)) * (min (max (sortedEig hWtilde i) 0)
              (max (sortedEig hWhat i) 0)) ^ ((1 : ℝ) / (N : ℝ) - 1) * En) ∧
      (∀ k : ℕ, scalarRec N α_rec η (sortedEig hWtilde i) k ∈
        Set.Icc α_rec ((sortedEig hWhat i + En) ^ ((1 : ℝ) / (N : ℝ)))) := fun {N} hN i ↦ by
    have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> omega
    have hlc := (lemma_convergence hWhat hE hWtilde i (by norm_num : 0 < α_rec)).2 hN2 (hreg hN i)
    have hmin_pos : 0 < min (max (sortedEig hWtilde i) 0) (max (sortedEig hWhat i) 0) := by
      rw [hs_T, hs_H]; fin_cases i <;> norm_num
    have htend := tendsto_scalarRec_of_regimeStepCond hN2 (by norm_num : 0 < α_rec) (hreg hN i)
    have hinv_cond : α_rec ^ N + En ≤ sortedEig hWtilde i := by
      have hαp : α_rec ^ N ≤ (1 / 16 : ℝ) ^ 2 := by
        rcases hN with rfl | rfl <;> norm_num [α_rec]
      have h2 : 2 ≤ sortedEig hWtilde i := by rw [hs_T]; fin_cases i <;> norm_num
      linarith
    exact ⟨⟨htend, hlc.1 hmin_pos _ htend⟩, hlc.2.1 hinv_cond⟩
  have hiter : ∀ {N : ℕ}, N = 2 ∨ N = 3 →
      let lamtilde := sortedEig hWtilde ⟨0, by decide⟩; let lam := sortedEig hWhat ⟨0, by decide⟩
      let β := |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
      let Ttilde := minHitTime (scalarRec N α_rec η lamtilde)
        ((max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))) εtilde
      let T := minHitTime (scalarRec N α_rec η lamtilde)
        ((max lam 0) ^ ((1 : ℝ) / (N : ℝ))) (εtilde + β)
      T ≤ Ttilde ∧ (Ttilde : ℝ) ≤ (⌈tNIdExact N lamtilde εtilde α_rec η⌉₊ : ℝ) ∧
      (Ttilde : ℝ) ≤ (⌈tNId N lamtilde εtilde α_rec η⌉₊ : ℝ) ∧
      (1 / η) * tNPlus N lamtilde ((cConst N * lamtilde) ^ ((1 : ℝ) / (N : ℝ))) α_rec +
        (Real.log (lamtilde ^ ((1 : ℝ) / (N : ℝ)) / (εtilde + 2 * β)) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * lamtilde ^ (2 - 2 / (N : ℝ)))| ≤ (T : ℝ) := fun {N} hN ↦ by
    dsimp only
    have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> omega
    have hN3 : N ≤ 3 := by rcases hN with rfl | rfl <;> omega
    have hβ0 : |((max (sortedEig hWtilde ⟨0, by decide⟩) 0) ^ ((1 : ℝ) / (N : ℝ))) -
        (max (sortedEig hWhat ⟨0, by decide⟩) 0) ^ ((1 : ℝ) / (N : ℝ))| = 0 := by
      rw [hT0, hH0, sub_self, abs_zero]
    have hchou : chouStepCond N α_rec η (sortedEig hWtilde ⟨0, by decide⟩) := by
      refine ⟨by norm_num, ?_⟩
      rw [hT0, ite_eq_left (by norm_num : (0 : ℝ) ≤ 300), abs_of_nonneg (by norm_num),
        max_eq_right (le_trans (by norm_num [α_rec])
          (Real.one_le_rpow (by norm_num) (by positivity)))]
      rcases hN with rfl | rfl
      · push_cast; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
        norm_num [η]
      · have h3 := rpow_one_div_pow_nat (N := 3) (by norm_num : (0 : ℝ) ≤ 300) (by decide)
        push_cast at h3
        have hp4 : ((300 : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))) ^ (2 * 3 - 2) =
            300 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by
          push_cast; calc ((300 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 * 3 - 2)
              = ((300 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by ring
            _ = 300 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by rw [h3]
        rw [hp4]; refine (lt_div_iff₀ (by positivity)).mpr ?_
        norm_num [η]; nlinarith [cbrt_300_hi]
    have hic := thm_iter_complexity hN2 (lam := sortedEig hWhat ⟨0, by decide⟩)
      (by norm_num : 0 < α_rec) hchou (by norm_num : 0 < εtilde)
    have hgt : α_rec ^ N < sortedEig hWtilde ⟨0, by decide⟩ := by
      rw [hT0]; rcases hN with rfl | rfl <;> norm_num [α_rec]
    have h6_rpow : 6 ≤ (sortedEig hWtilde ⟨0, by decide⟩) ^ ((1 : ℝ) / (N : ℝ)) := by
      rw [hT0]; rcases hN with rfl | rfl
      · exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
          (by rw [rpow_one_div_pow_nat (by norm_num) (by decide : 1 ≤ 2)]; norm_num)
      · exact ge_rpow_third (by norm_num) (by norm_num)
    have hif_cond : α_rec ^ N < cConst N * sortedEig hWtilde ⟨0, by decide⟩ ∧
        εtilde + 2 * 0 ≤ (sortedEig hWtilde ⟨0, by decide⟩) ^ ((1 : ℝ) / (N : ℝ)) -
          (cConst N * sortedEig hWtilde ⟨0, by decide⟩) ^ ((1 : ℝ) / (N : ℝ)) := by
      rw [hT0, cConst_def]; rcases hN with rfl | rfl
      · refine ⟨by norm_num [α_rec], ?_⟩
        have h17 : (17 : ℝ) ≤ (300 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) :=
          le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
            (by rw [rpow_one_div_pow_nat (by norm_num) (by decide : 1 ≤ 2)]; norm_num)
        have h100' : ((((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ) - 1) * (300 : ℝ)) ^
            ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 10 := by
          rw [show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ) - 1) * 300 = 10 ^ 2 by norm_num]
          push_cast; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
        push_cast at h17 h100' ⊢; rw [h100']; linarith
      · refine ⟨by norm_num [α_rec], ?_⟩
        have hxc : ((((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ) - 1) * (300 : ℝ)) ^
            ((1 : ℝ) / ((3 : ℕ) : ℝ)) ≤ 5 := by
          push_cast; exact rpow_third_le (by norm_num) (by norm_num) (by norm_num)
        rw [hT0] at h6_rpow; push_cast at hxc h6_rpow ⊢; linarith
    have hlb := hic.2.2.2.2 hgt
    rw [hβ0, ite_eq_left hif_cond] at hlb
    exact ⟨hic.1, hic.2.1, hic.2.2.1 (Or.inl hN3), by simpa only [hβ0] using hlb⟩
  have hrec2 := thm_dp_pos_eigen_recov (N := 2) le_rfl (by norm_num : 0 < α_rec)
    (by norm_num : 0 < εtilde) hWhat hE hWtilde (by norm_num : 0 < η)
    (step_N2_bound (by norm_num) hWn)
  have hrec3 := thm_dp_pos_eigen_recov (N := 3) (by decide) (by norm_num : 0 < α_rec3)
    (by norm_num : 0 < εtilde) hWhat hE hWtilde (by norm_num : 0 < η)
    (step_N3_bound (by norm_num) hWn)
  have hgap_pos : 0 < δs := by rw [show δs = 75 from hgap]; norm_num
  have hEn_le : En ≤ δs / 2 := by rw [show δs = 75 from hgap]; linarith
  have hr2 : ∀ i : Fin 3, tNId 2 (sortedEig hWtilde i) εtilde α_rec η ≤ (k'₂ : ℝ) ∧
      |((eigMatrix hWhat)ᵀ * dmfProdTraj 2 3 α_rec η (What + E) k'₂ *
          eigMatrix hWhat) i i - max (sortedEig hWhat i) 0| ≤
        (4 * Real.sqrt 2 * (max α_rec ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 2))) ^ 2 /
            δs + 1) * En + εtilde * 2 * (sortedEig hWtilde i) ^ (1 - 1 / (2 : ℝ)) := fun i ↦ by
    have ht := recov_tNId_two_le hWtilde hs_T k'₂ (by norm_num [k'₂]) i
    have hb := hrec2.2 i hgap_pos hEn_le
      (fun _ ↦ by rw [hs_T]; fin_cases i <;> norm_num [α_rec]) k'₂ ht
    rw [ite_eq_left (by rw [hs_T]; fin_cases i <;> norm_num)] at hb
    exact ⟨ht, hb⟩
  have hr3 : ∀ i : Fin 3, tNId 3 (sortedEig hWtilde i) εtilde α_rec3 η ≤ (k'₃ : ℝ) ∧
      |((eigMatrix hWhat)ᵀ * dmfProdTraj 3 3 α_rec3 η (What + E) k'₃ *
          eigMatrix hWhat) i i - max (sortedEig hWhat i) 0| ≤
        (4 * Real.sqrt 2 * (max α_rec3 ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 3))) ^ 3 /
            δs + 1) * En + εtilde * 3 * (sortedEig hWtilde i) ^ (1 - 1 / (3 : ℝ)) := fun i ↦ by
    have ht := recov_tNId_three_le hWtilde hs_T k'₃ (by norm_num [k'₃]) i
    have hb := hrec3.2 i hgap_pos hEn_le
      (fun _ ↦ by rw [hs_T]; fin_cases i <;> norm_num [α_rec3]) k'₃ ht
    rw [ite_eq_left (by rw [hs_T]; fin_cases i <;> norm_num)] at hb
    exact ⟨ht, hb⟩
  exact ⟨hconv1, hconvN, hiter, ⟨hrec2.1, hr2⟩, ⟨hrec3.1, hr3⟩⟩

/-! ### 3. Unified Joint Non-Vacuity Theorem -/

/-- Single joint non-vacuity witness `(What, E)` (`n = 3, L = 2`, `What * E ≠ E * What`, `E ≠ 0`)
simultaneously satisfying every main theorem family across `N = 1, 2, 3`, unsimplified and
simplified regimes, plateau endpoint stability, rank-`L` Frobenius approximation, convergence,
iteration complexity, and positive eigenvalue recovery under standard Lean axioms. -/
theorem thm_joint_nonvacuity_witness :
    let What : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![300, 225, 3 / 2]
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![89999 / 90001, -600 / 90001, 0],
        ![600 / 90001, 89999 / 90001, 0], ![0, 0, 1]]
    let Wtilde : Matrix (Fin 3) (Fin 3) ℝ := Q * Matrix.diagonal ![300, 225, 2] * Qᵀ
    let E : Matrix (Fin 3) (Fin 3) ℝ := Wtilde - What
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian :=
      add_sub_cancel What Wtilde ▸ conj_diagonal_isHermitian Q ![300, 225, 2]
    let ε := (1 : ℝ) / 8; let ε' := (1 : ℝ) / 4; let α := (1 : ℝ) / 5
    let η := (1 : ℝ) / 20000; let k₂ := (10000 : ℕ); let α₃ := (1 : ℝ) / 3
    let k₃ := (10000 : ℕ); let ε_s := (1 : ℝ) / 512; let k_s := (7000 : ℕ)
    let ε'_s2 := (175 : ℝ) / 2048; let α_s2 := Real.sqrt (91875 / 2097152)
    let ε'_s3 := (105 : ℝ) / 1024; let α_s3 := (55125 / 1048576 : ℝ) ^ ((1 : ℝ) / 3)
    let α_rec := (1 : ℝ) / 16; let α_rec3 := (1 : ℝ) / 4; let εtilde := (1 : ℝ) / 2
    let k'₂ := (250000 : ℕ); let k'₃ := (400000 : ℕ)
    let δs := spectralGap (sortedEig hWhat); let En := Matrix.spectralNorm E
    let lamsH : Fin 2 → ℝ := fun j ↦ sortedEig hWhat (Fin.castLE (by omega) j)
    let lamsT : Fin 2 → ℝ := fun j ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0
    let lam0 := sortedEig hWhat ⟨0, by decide⟩; let lam2 := sortedEig hWhat ⟨2, by decide⟩
    let mu0 := max (sortedEig hWtilde ⟨0, by decide⟩) 0
    let mu2 := max (sortedEig hWtilde ⟨2, by decide⟩) 0
    let rWhat := nuclearEffectiveRank (rankLTrunc hWhat 2)
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2)
    let L'What := (Finset.univ.filter (fun i : Fin 3 ↦ α ^ 2 < ε' * sortedEig hWhat i)).card
    let L'Wt := (Finset.univ.filter
      (fun i : Fin 3 ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    let Wk := dmfProdTraj 2 3 α η (What + E) k₂
    let T0h := t0Threshold (by decide : 0 < 2) lamsH ε α η; let T1h := t1Threshold lam2 ε' α η
    let T0t := t0Threshold (by decide : 0 < 2) lamsT ε α η; let T1t := t1Threshold mu2 ε' α η
    let L'What3 := (Finset.univ.filter (fun i : Fin 3 ↦ α₃ ^ 3 < ε' * sortedEig hWhat i)).card
    let L'Wt3 := (Finset.univ.filter
      (fun i : Fin 3 ↦ α₃ ^ 3 < ε' * max (sortedEig hWtilde i) 0)).card
    let Wk3 := dmfProdTraj 3 3 α₃ η (What + E) k₃
    (E ≠ 0 ∧ What * E ≠ E * What ∧ En < 9 / 10 ∧ En ≤ δs / 2) ∧
    (T0h ≤ (k₂ : ℝ) ∧ (k₂ : ℝ) ≤ T1h ∧ T0t ≤ (k₂ : ℝ) ∧ (k₂ : ℝ) ≤ T1t ∧
      t0ThresholdN 2 (by decide : 0 < 2) lamsH ε α η ≤ (k₂ : ℝ) ∧
      (k₂ : ℝ) ≤ t1ThresholdN 2 lam2 ε' α η ∧
      t0ThresholdN 2 (by decide : 0 < 2) lamsT ε α η ≤ (k₂ : ℝ) ∧
      (k₂ : ℝ) ≤ t1ThresholdN 2 mu2 ε' α η) ∧
    (|rWhat - nuclearEffectiveRank (dmfProdTraj 2 3 α η What k₂)| ≤
      ε * rWhat + (2 * ((L'What : ℝ) - 2) / cConst 2) * (lam2 / lam0) * ε' +
        (3 - (L'What : ℝ)) * (2 * α ^ 2 / (ε' * lam0))) ∧
    ((T0h = 1 / (2 * η * 225) * (Real.log (225 / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (225 / 3) * (1 / α)⌉ : ℝ) + kEps ε / |Real.log (1 - 2 * η * 225 / 3)| ∧
      T1h = 1 / (2 * η * lam2) * (Real.log (lam2 / α ^ 2 - 1) - Real.log (1 / ε' - 1)) ∧
      T0h < T1h) ∧
     (T0t = 1 / (2 * η * 225) * (Real.log (225 / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (225 / 3) * (1 / α)⌉ : ℝ) + kEps ε / |Real.log (1 - 2 * η * 225 / 3)| ∧
      T1t = 1 / (2 * η * mu2) * (Real.log (mu2 / α ^ 2 - 1) - Real.log (1 / ε' - 1)) ∧
      T0t < T1t)) ∧
    (|rWhat - nuclearEffectiveRank Wk| ≤
      2 * 2 * (En / lam0) + ε * rWtildeL +
        (2 * ((L'Wt : ℝ) - 2) / cConst 2) * (mu2 / mu0) * ε' +
        (3 - (L'Wt : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) ∧
     Matrix.matrixFrobNorm (Matrix.bestRankApprox 2 Wk - Matrix.bestRankApprox 2 What) <
       (4 * Real.sqrt (2 * (2 : ℝ)) / δs * lam0 + Real.sqrt 2) * En +
         ε * Real.sqrt 2 * (lam0 + En) / 4) ∧
    (|T0t - T0h| <
      (En / (2 * η * (225 - En))) * (1 / (225 - En - α ^ 2) + |hFun α 225 - Real.log 2| / 225) +
      (En / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (225 - En) + Real.sqrt 225)) +
      9 * kEps ε * En / (2 * η * 225 * (225 - En) * |3 - 2 * η * (225 + En)|) + 1 ∧
     |T1t - T1h| <
      (En / (2 * η * (lam2 - En))) *
        (1 / (lam2 - En - α ^ 2) + |hFun α lam2 - Real.log (1 / ε' - 1)| / lam2) ∧
     |T0t - T0h| <
      (En / (2 * η * (lam2 - En))) *
        (1 / (lam2 - En - α ^ 2) + |hFun α lam2 - Real.log 2| / lam2) +
      (En / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lam2 - En) + Real.sqrt lam2)) +
      9 * kEps ε * En / (2 * η * lam2 * (lam2 - En) * |3 - 2 * η * (lam2 + En)|) + 1) ∧
    (t0ThresholdN 3 (by decide : 0 < 2) lamsH ε α₃ η ≤ (k₃ : ℝ) ∧
      (k₃ : ℝ) ≤ t1ThresholdN 3 lam2 ε' α₃ η ∧
      t0ThresholdN 3 (by decide : 0 < 2) lamsT ε α₃ η ≤ (k₃ : ℝ) ∧
      (k₃ : ℝ) ≤ t1ThresholdN 3 mu2 ε' α₃ η ∧
      |rWhat - nuclearEffectiveRank (dmfProdTraj 3 3 α₃ η What k₃)| ≤
        ε * rWhat + (2 * ((L'What3 : ℝ) - 2) / cConst 3) * (lam2 / lam0) * ε' +
          (3 - (L'What3 : ℝ)) * (2 * α₃ ^ 3 / (ε' * lam0)) ∧
      |rWhat - nuclearEffectiveRank Wk3| ≤
        2 * 2 * (En / lam0) + ε * rWtildeL +
          (2 * ((L'Wt3 : ℝ) - 2) / cConst 3) * (mu2 / mu0) * ε' +
          (3 - (L'Wt3 : ℝ)) * (2 * α₃ ^ 3 / (ε' * mu0)) ∧
      Matrix.matrixFrobNorm (Matrix.bestRankApprox 2 Wk3 - Matrix.bestRankApprox 2 What) <
        (4 * Real.sqrt (2 * (2 : ℝ)) / δs * lam0 + Real.sqrt 2) * En +
          ε * Real.sqrt 2 * (lam0 + En) / 4) ∧
    ((t0Threshold (by decide : 0 < 2) lamsT ε_s α_s2 η ≤ (k_s : ℝ) ∧
      (k_s : ℝ) ≤ t1Threshold mu2 ε'_s2 α_s2 η ∧
      t0ThresholdN 2 (by decide : 0 < 2) lamsT ε_s α_s2 η ≤ (k_s : ℝ) ∧
      (k_s : ℝ) ≤ t1ThresholdN 2 mu2 ε'_s2 α_s2 η ∧
      |rWhat - nuclearEffectiveRank (dmfProdTraj 2 3 α_s2 η (What + E) k_s)| ≤
        2 * 2 * (En / lam0) + 3 * ε_s * rWtildeL) ∧
     (t0ThresholdN 3 (by decide : 0 < 2) lamsT ε_s α_s3 η ≤ (k_s : ℝ) ∧
      (k_s : ℝ) ≤ t1ThresholdN 3 mu2 ε'_s3 α_s3 η ∧
      |rWhat - nuclearEffectiveRank (dmfProdTraj 3 3 α_s3 η (What + E) k_s)| ≤
        2 * 2 * (En / lam0) + 3 * ε_s * rWtildeL)) ∧
    ((∀ i : Fin 3, ∀ k : ℕ,
      |scalarRec 1 α_rec η (sortedEig hWtilde i) k - sortedEig hWhat i| ≤
        (1 - η) ^ k * |α_rec - sortedEig hWtilde i| + En) ∧
     (∀ {N : ℕ}, N = 2 ∨ N = 3 → ∀ i : Fin 3,
      (Tendsto (scalarRec N α_rec η (sortedEig hWtilde i)) atTop
          (nhds ((max (sortedEig hWtilde i) 0) ^ ((1 : ℝ) / (N : ℝ)))) ∧
        |(max (sortedEig hWtilde i) 0) ^ ((1 : ℝ) / (N : ℝ)) -
            (max (sortedEig hWhat i) 0) ^ ((1 : ℝ) / (N : ℝ))| ≤
          (1 / (N : ℝ)) * (min (max (sortedEig hWtilde i) 0)
              (max (sortedEig hWhat i) 0)) ^ ((1 : ℝ) / (N : ℝ) - 1) * En) ∧
      (∀ k : ℕ, scalarRec N α_rec η (sortedEig hWtilde i) k ∈
        Set.Icc α_rec ((sortedEig hWhat i + En) ^ ((1 : ℝ) / (N : ℝ))))) ∧
     (∀ {N : ℕ}, N = 2 ∨ N = 3 →
      let lamtilde := sortedEig hWtilde ⟨0, by decide⟩; let lam := sortedEig hWhat ⟨0, by decide⟩
      let β := |(max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ)) - (max lam 0) ^ ((1 : ℝ) / (N : ℝ))|
      let Ttilde := minHitTime (scalarRec N α_rec η lamtilde)
        ((max lamtilde 0) ^ ((1 : ℝ) / (N : ℝ))) εtilde
      let T := minHitTime (scalarRec N α_rec η lamtilde)
        ((max lam 0) ^ ((1 : ℝ) / (N : ℝ))) (εtilde + β)
      T ≤ Ttilde ∧ (Ttilde : ℝ) ≤ (⌈tNIdExact N lamtilde εtilde α_rec η⌉₊ : ℝ) ∧
      (Ttilde : ℝ) ≤ (⌈tNId N lamtilde εtilde α_rec η⌉₊ : ℝ) ∧
      (1 / η) * tNPlus N lamtilde ((cConst N * lamtilde) ^ ((1 : ℝ) / (N : ℝ))) α_rec +
        (Real.log (lamtilde ^ ((1 : ℝ) / (N : ℝ)) / (εtilde + 2 * β)) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * lamtilde ^ (2 - 2 / (N : ℝ)))| ≤ (T : ℝ)) ∧
     (Tendsto (dmfProdTraj 2 3 α_rec η (What + E)) atTop (nhds (posPart hWtilde)) ∧
      ∀ i : Fin 3, tNId 2 (sortedEig hWtilde i) εtilde α_rec η ≤ (k'₂ : ℝ) ∧
        |((eigMatrix hWhat)ᵀ * dmfProdTraj 2 3 α_rec η (What + E) k'₂ *
            eigMatrix hWhat) i i - max (sortedEig hWhat i) 0| ≤
          (4 * Real.sqrt 2 * (max α_rec ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 2))) ^ 2 /
              δs + 1) * En + εtilde * 2 * (sortedEig hWtilde i) ^ (1 - 1 / (2 : ℝ))) ∧
     (Tendsto (dmfProdTraj 3 3 α_rec3 η (What + E)) atTop (nhds (posPart hWtilde)) ∧
      ∀ i : Fin 3, tNId 3 (sortedEig hWtilde i) εtilde α_rec3 η ≤ (k'₃ : ℝ) ∧
        |((eigMatrix hWhat)ᵀ * dmfProdTraj 3 3 α_rec3 η (What + E) k'₃ *
            eigMatrix hWhat) i i - max (sortedEig hWhat i) 0| ≤
          (4 * Real.sqrt 2 * (max α_rec3 ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 3))) ^ 3 /
              δs + 1) * En + εtilde * 3 * (sortedEig hWtilde i) ^ (1 - 1 / (3 : ℝ)))) := by
  intro What Q Wtilde E hWhat hWtilde ε ε' α η k₂ α₃ k₃ ε_s k_s ε'_s2 α_s2 ε'_s3 α_s3
    α_rec α_rec3 εtilde k'₂ k'₃ δs En lamsH lamsT lam0 lam2 mu0 mu2 rWhat rWtildeL
    L'What L'Wt Wk T0h T1h T0t T1t L'What3 L'Wt3 Wk3
  have hE_loc : E.IsHermitian := hjE
  have hs_H : sortedEig hWhat = ![300, 225, 3 / 2] := sortedEig_jWhat
  have hs_T : sortedEig hWtilde = ![300, 225, 2] := sortedEig_jWtilde
  have hgap_loc : δs = 75 := spectralGap_jWhat
  have hE_ne : E ≠ 0 := jE_ne_zero
  have hcomm : What * E ≠ E * What := jWhat_mul_E_ne
  have hE_lt : En < 9 / 10 := spectralNorm_jE_lt
  have hWn : Matrix.spectralNorm (What + E) = 300 := spectralNorm_jWtilde
  have hEn_le : En ≤ δs / 2 := by rw [hgap_loc]; linarith
  obtain ⟨h2_ints, h2_prop, h2_time, h2_nap, h2_pert⟩ :=
    joint_N2_unsimp hWhat hE_loc hWtilde hs_H hs_T hgap_loc hE_ne hE_lt hWn
  obtain ⟨h3_ints, h3_prop, h3_nap⟩ := joint_N3_unsimp hWhat hE_loc hWtilde hs_H hs_T hgap_loc hWn
  exact ⟨⟨hE_ne, hcomm, hE_lt, hEn_le⟩, h2_ints, h2_prop, h2_time, h2_nap, h2_pert,
    ⟨h3_ints.1, h3_ints.2.1, h3_ints.2.2.1, h3_ints.2.2.2, h3_prop, h3_nap.1, h3_nap.2⟩,
    joint_simplified hWhat hE_loc hWtilde hs_H hs_T hWn,
    joint_conv_recov hWhat hE_loc hWtilde hs_H hs_T hgap_loc hE_lt hWn⟩

end Papers.arxiv_2605_28613
