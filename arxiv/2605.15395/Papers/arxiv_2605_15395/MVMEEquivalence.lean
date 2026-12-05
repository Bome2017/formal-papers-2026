module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15395.CoprimeRationalReduction
public import Papers.arxiv_2605_15395.KulkarniAugmentation
public import Papers.arxiv_2605_15395.MultivariateClasses

import Mathlib.Topology.Algebra.MvPolynomial
import Papers.arxiv_2605_15395.LeadingFactorization

/-!
# Equivalence of $\mathrm{MVME}_n$ with Normalized $\mathrm{MME}^*_n$ (Theorem 3.6)

This module proves Theorem 3.6 (`\label{thm-mvme}`, lines 395–461) of Oscar Peralta,
*Equivalence and Separation for Multivariate Matrix-Exponential and Phase-Type Distribution
Classes* (`arXiv:2605.15395`), under standard Lean axioms:

1. **Normalized $\mathrm{MME}^*_n$ realization (`IsMVME.exists_normalizedMMEStar`)**:
   Starting from the proper rational joint Laplace representation `IsRationalJointLaplace μ`
   (`IsMVME.isRationalJointLaplace`), subtracting the origin atom mass `p₀ = μ.real {0}`,
   constructing a closing-column-normalized state-space realization via
   `exists_realization_of_eval_zero_ne_zero` and `exists_realization_closing_one`, and applying
   the block-diagonalization and Hurwitz augmentation identities of `KulkarniAugmentation` yields
   a normalized Kulkarni matrix-exponential representation (`t = -(T *ᵥ 1)`, `0 ≤ α ⬝ᵥ 1 ≤ 1`,
   and `K` entrywise nonnegative).
2. **Class equality (`mvmeClass_eq_normalizedMMEStarClass`, `mvmeClass_eq_mmeStarClass`)**:
   Combining `IsMVME.exists_normalizedMMEStar` with `normalizedMMEStarClass_subset_mmeStarClass`
   and `mmeStarClass_subset_mvmeClass` proves `MVME_n = MME*_n` for every `n : ℕ`.

## Main declarations

* `Papers.«arxiv-2605.15395».IsMVME.exists_normalizedMMEStar`,
  `Papers.«arxiv-2605.15395».mvmeClass_eq_normalizedMMEStarClass`,
  `Papers.«arxiv-2605.15395».mvmeClass_eq_mmeStarClass`.

## Source correspondence

* `MVME_MVPH_Final.tex`, Section 3 (`\label{sec-mvme}`),
  Theorem 3.6 (`\label{thm-mvme}`, lines 395–461):
  `IsMVME.exists_normalizedMMEStar`, `mvmeClass_eq_normalizedMMEStarClass`,
  `mvmeClass_eq_mmeStarClass`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2605_15395

/-- **Theorem 3.6 (`\label{thm-mvme}`, constructive normalized $\mathrm{MME}^*_n$ realization)**:
every distribution `μ ∈ MVME_n` admits a normalized Kulkarni matrix-exponential representation
`IsNormalizedMMEStar μ` (`t = -(T *ᵥ 1)`, `0 ≤ α ⬝ᵥ 1 ≤ 1`, and `K` entrywise nonnegative). -/
theorem IsMVME.exists_normalizedMMEStar {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMVME μ) :
    IsNormalizedMMEStar μ := by
  by_cases hn0 : n = 0
  · subst hn0
    let _ := hμ.1.isProbabilityMeasure
    refine ⟨hμ.1, 1, le_rfl, 0, -1, 0, ?_, by simp, by simp,
      Matrix.isEntrywiseNonneg_zero, fun s _ _ ↦ ?_⟩
    · rw [Matrix.isHurwitzStable_iff]
      intro z hz
      have hchar : ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly = Polynomial.X + 1 := by
        rw [Matrix.charpoly, Matrix.det_fin_one]
        simp [Matrix.charmatrix, sub_eq_add_neg]
      rw [hchar, map_add, Polynomial.aeval_X, map_one, add_eq_zero_iff_eq_neg] at hz
      rw [hz]
      norm_num
    · rw [Subsingleton.elim s 0, jointLaplace_zero]
      simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have : NeZero n := ⟨hn0⟩
  obtain ⟨hsupp, P, Q, hQ0, _hdeg, hL⟩ := hμ.isRationalJointLaplace
  let _ := hsupp.isProbabilityMeasure
  let p₀ : ℝ := μ.real {0}
  let P_tilde : MvPolynomial (Fin n) ℝ := P - MvPolynomial.C p₀ * Q
  by_cases hP_tilde0 : P_tilde = 0
  · have hp₀_eq1 : p₀ = 1 := by
      have hsub0 := congrArg (MvPolynomial.eval 0) hP_tilde0
      simp only [P_tilde, map_sub, map_mul, MvPolynomial.eval_C, map_zero, sub_eq_zero] at hsub0
      have hL0 := hL 0 (zero_mem_nonnegOrthant n) hQ0
      rw [jointLaplace_zero, hsub0, mul_div_cancel_right₀ p₀ hQ0] at hL0
      exact hL0.symm
    refine ⟨hsupp, 1, le_rfl, 0, -1, 0, ?_, by simp, by simp,
      Matrix.isEntrywiseNonneg_zero, fun s hs _ ↦ ?_⟩
    · rw [Matrix.isHurwitzStable_iff]
      intro z hz
      have hchar : ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly = Polynomial.X + 1 := by
        rw [Matrix.charpoly, Matrix.det_fin_one]
        simp [Matrix.charmatrix, sub_eq_add_neg]
      rw [hchar, map_add, Polynomial.aeval_X, map_one, add_eq_zero_iff_eq_neg] at hz
      rw [hz]
      norm_num
    · have hPs : MvPolynomial.eval s P = p₀ * MvPolynomial.eval s Q := by
        have hs0 := congrArg (MvPolynomial.eval s) hP_tilde0
        simp only [P_tilde, map_sub, map_mul, MvPolynomial.eval_C, map_zero, sub_eq_zero] at hs0
        exact hs0
      by_cases hQs : MvPolynomial.eval s Q = 0
      · have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hQ0 (by rw [h0, map_zero])
        let U_pos : Set (Fin n → ℝ) := {x | ∀ j, 0 < x j}
        have hU_open : IsOpen U_pos := by
          have hEq : U_pos = ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' Set.Ioi 0 := by
            ext x; simp [U_pos]
          rw [hEq]
          exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
        have hseq_exists : ∀ k : ℕ, ∃ y : Fin n → ℝ,
            y ∈ nonnegOrthant n ∧ MvPolynomial.eval y Q ≠ 0 ∧
              y ∈ Metric.ball (s + ((1 / ((k : ℝ) + 1)) • (1 : Fin n → ℝ)))
                (1 / ((k : ℝ) + 1)) := by
          intro k
          let ε : ℝ := 1 / ((k : ℝ) + 1)
          have hε_pos : 0 < ε := by positivity
          let c_k : Fin n → ℝ := s + ε • (1 : Fin n → ℝ)
          have hck_pos : c_k ∈ U_pos := fun j ↦ by
            have := hs j
            simp only [c_k, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
            linarith
          obtain ⟨y, hyW, hyQ⟩ := exists_eval_ne_zero_of_isOpen_nonempty hQ_ne0
            (hU_open.inter Metric.isOpen_ball) ⟨c_k, hck_pos, Metric.mem_ball_self hε_pos⟩
          exact ⟨y, fun j ↦ (hyW.1 j).le, hyQ, hyW.2⟩
        choose y hy_orth hyQ hy_ball using hseq_exists
        have hy_tend : Tendsto y atTop (𝓝 s) := by
          rw [Metric.tendsto_nhds]
          intro δ hδ
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
          refine (eventually_ge_atTop N).mono fun k hk ↦ ?_
          let ε : ℝ := 1 / ((k : ℝ) + 1)
          have hε_lt : ε < δ / 2 := by
            dsimp only [ε]
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            have hN_mul : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
            nlinarith
          have hd1 : dist (y k) (s + ε • (1 : Fin n → ℝ)) < ε := by
            simpa [ε, Metric.mem_ball] using hy_ball k
          have hd2 : dist (s + ε • (1 : Fin n → ℝ)) s ≤ ε := by
            have hε_pos : 0 < ε := by positivity
            rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
            have h1_norm : ‖(1 : Fin n → ℝ)‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro j; simp
            nlinarith
          calc dist (y k) s ≤ dist (y k) (s + ε • (1 : Fin n → ℝ)) +
                dist (s + ε • (1 : Fin n → ℝ)) s := dist_triangle _ _ _
            _ < ε + ε := add_lt_add_of_lt_of_le hd1 hd2
            _ < δ := by linarith
        have hy_val : ∀ k : ℕ, jointLaplace μ (y k) = 1 := by
          intro k
          have hk0 := congrArg (MvPolynomial.eval (y k)) hP_tilde0
          simp only [P_tilde, map_sub, map_mul, MvPolynomial.eval_C, map_zero, sub_eq_zero] at hk0
          rw [hL (y k) (hy_orth k) (hyQ k), hk0, mul_div_cancel_right₀ p₀ (hyQ k), hp₀_eq1]
        have htend_within : Tendsto y atTop (𝓝[nonnegOrthant n] s) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
            (Eventually.of_forall hy_orth)
        have hL_eq1 : jointLaplace μ s = 1 :=
          tendsto_nhds_unique (((hsupp.continuousOn_jointLaplace s hs).tendsto.comp
            htend_within).congr fun k ↦ hy_val k) tendsto_const_nhds
        rw [hL_eq1]
        simp
      · rw [hL s hs hQs, hPs, mul_div_cancel_right₀ p₀ hQs, hp₀_eq1]
        simp
  · obtain ⟨N, hN, η, A, b, hreal⟩ := exists_realization_of_eval_zero_ne_zero P_tilde Q hQ0
    let U_pos : Set (Fin n → ℝ) := {s | ∀ j, 0 < s j}
    have hU_open : IsOpen U_pos := by
      have hEq : U_pos = ⋂ j : Fin n, (fun s : Fin n → ℝ ↦ s j) ⁻¹' Set.Ioi 0 := by
        ext s; simp [U_pos]
      rw [hEq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hQ0 (by rw [h0, map_zero])
    obtain ⟨s₁, hs₁_pos, hs₁_ne⟩ := exists_eval_ne_zero_of_isOpen_nonempty
      (mul_ne_zero hP_tilde0 hQ_ne0) hU_open ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    rw [map_mul] at hs₁_ne
    have hb_ne0 : b ≠ 0 := by
      refine ne_zero_of_exists_realizationEval_ne_zero (η := η)
        ⟨s₁, (hreal s₁).2.1.mpr (right_ne_zero_of_mul hs₁_ne), ?_⟩
      rw [(hreal s₁).2.2 (right_ne_zero_of_mul hs₁_ne)]
      exact div_ne_zero (left_ne_zero_of_mul hs₁_ne) (right_ne_zero_of_mul hs₁_ne)
    obtain ⟨η', A', hreal1⟩ := exists_realization_closing_one η A hb_ne0
    let q : ℕ := n * N
    let m : ℕ := 2 * q
    let U : Matrix (Fin q) (Fin q) ℝ := repeatRowBlockU A'
    let α₀ : Fin q → ℝ := padRowAlpha0 n η'
    let α : Fin m → ℝ := augmentAlpha α₀
    let T : Matrix (Fin m) (Fin m) ℝ := augmentT U
    let K : Matrix (Fin m) (Fin n) ℝ := kroneckerRewardK n N
    have hm : 1 ≤ m := by
      have hq : 1 ≤ q := Nat.mul_pos hn hN
      omega
    have hT_hurw : T.IsHurwitzStable := isHurwitzStable_augmentT U
    have hK_nn : K.IsEntrywiseNonneg := isEntrywiseNonneg_kroneckerRewardK n N
    have hformula : ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
        IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
          jointLaplace μ s =
            p₀ + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) := by
      intro s hs hU_full
      dsimp only [T, K] at hU_full ⊢
      rw [diagonal_kroneckerRewardK_mulVec, isUnit_neg_augmentT_add_augmentDelta_iff] at hU_full
      have hUA' : IsUnit (realizationPencil A' s) :=
        (isUnit_one_sub_repeatRowBlockU_mul_diagBlockS_iff A' s).mp hU_full
      have hUA : IsUnit (realizationPencil A s) := (hreal1 s).2.1.mp hUA'
      have hQs : MvPolynomial.eval s Q ≠ 0 := (hreal s).2.1.mp hUA
      rw [diagonal_kroneckerRewardK_mulVec,
        augmentAlpha_dotProduct_inv_neg_augmentT_add_augmentDelta α₀ U (diagBlockS N s) hU_full,
        padRowAlpha0_dotProduct_inv_one_sub_repeatRowBlockU_mul_diagBlockS n η' A' hUA',
        hreal1 s |>.2.2 hUA, (hreal s).2.2 hQs, hL s hs hQs]
      simp only [P_tilde, map_sub, map_mul, MvPolynomial.eval_C, sub_div]
      rw [mul_div_cancel_right₀ p₀ hQs]
      ring
    have h0_unit : IsUnit (-T + Matrix.diagonal (K *ᵥ (0 : Fin n → ℝ))) := by
      simpa using IsHurwitzStable.isUnit_neg hT_hurw
    have h0_eq := hformula 0 (zero_mem_nonnegOrthant n) h0_unit
    have hdiag0 : Matrix.diagonal (0 : Fin m → ℝ) = 0 := Matrix.diagonal_zero
    rw [jointLaplace_zero, Matrix.mulVec_zero, hdiag0, add_zero,
      IsHurwitzStable.neg_inv_mulVec_neg_mulVec_one hT_hurw] at h0_eq
    have hp₀_eq : p₀ = 1 - α ⬝ᵥ 1 := by linarith
    have hp₀_nn : 0 ≤ p₀ := MeasureTheory.measureReal_nonneg
    have hp₀_le1 : p₀ ≤ 1 := by
      dsimp only [p₀]
      rw [MeasureTheory.measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using measure_mono (μ := μ) (Set.subset_univ ({0} : Set (Fin n → ℝ))))
    refine ⟨hsupp, m, hm, α, T, K, hT_hurw, by linarith, by linarith, hK_nn, fun s hs hU_full ↦ ?_⟩
    rw [hformula s hs hU_full, hp₀_eq]

/-- **Theorem 3.6 (`\label{thm-mvme}`, equality of $\mathrm{MVME}_n$ and normalized
$\mathrm{MME}^*_n$)** : `mvmeClass n = normalizedMMEStarClass n` for every `n : ℕ`. -/
theorem mvmeClass_eq_normalizedMMEStarClass (n : ℕ) :
    mvmeClass n = normalizedMMEStarClass n := by
  ext μ
  simp only [mem_mvmeClass_iff, mem_normalizedMMEStarClass_iff]
  exact ⟨IsMVME.exists_normalizedMMEStar, fun h ↦
    mmeStarClass_subset_mvmeClass n (normalizedMMEStarClass_subset_mmeStarClass n h)⟩

/-- **Theorem 3.6 (`\label{thm-mvme}`, equality of $\mathrm{MVME}_n$ and $\mathrm{MME}^*_n$)** :
`mvmeClass n = mmeStarClass n` for every `n : ℕ`. -/
theorem mvmeClass_eq_mmeStarClass (n : ℕ) :
    mvmeClass n = mmeStarClass n :=
  le_antisymm
    ((mvmeClass_eq_normalizedMMEStarClass n).subset.trans
      (normalizedMMEStarClass_subset_mmeStarClass n))
    (mmeStarClass_subset_mvmeClass n)

end Papers.arxiv_2605_15395
