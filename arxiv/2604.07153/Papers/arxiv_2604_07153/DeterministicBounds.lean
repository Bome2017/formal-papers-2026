module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.Spectral

/-!
# Deterministic RKHS, Empirical Eigenvalue, and Hoeffding Threshold Bounds

Deterministic inequalities and algebraic identities supporting `arXiv:2604.07153v1` under standard
Lean axioms:

1. **RKHS and empirical eigenvalue bounds** (Appendix B.3): `kernel_bound`,
   `norm_featureMap_sub_empiricalMeanEmbedding_le_sharp`,
   `norm_featureMap_sub_empiricalMeanEmbedding_le`,
   `inner_empiricalWithinGroupCovOp_balanced_decomp`, `empiricalEigenvalue_decomp`,
   `empiricalEigenvalue_lower_bound_sharp`, `empiricalEigenvalue_lower_bound`,
   `inner_empiricalCovOp_le`, `inner_empiricalWithinGroupCovOp_le`,
   `eigenvalue_ge_inner_sub_quad`, `empiricalEigenvalue_ge_target_decomp`,
   `denom_perturbation_24_le_quantileTermK1`, `denom_perturbation_le_quantileTermK1`,
   `n_ge_577_of_spectralGapCondition`, and `n_ge_two_of_spectralGapCondition`.
2. **Positivity and Hoeffding threshold lemmas** (Appendix B.3): `quantileTermK1_nonneg`,
   `quantileTermK2_nonneg`, `four_mul_sqrt_le_quantileTermK1`, `hp_positivity`,
   `nonAsymptoticQuantile_pos`, `condition_hoeffding_ge_sqrt_delta`, and
   `condition_hoeffding_literal`.

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Sections 3.1
  and Appendix B.3.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Deterministic RKHS & Empirical Eigenvalue Bounds -/

section DeterministicRKHSAndEigenvalues

variable {Z : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

/-- Pointwise feature-map norm bound `‖φ(z)‖ ≤ √M_k` under `IsBoundedKernel H Mk`
(Lemma `kernel_bound`, line 866). -/
theorem kernel_bound {Mk : ℝ} (hMk : IsBoundedKernel H Mk) (z : Z) :
    ‖featureMap H z‖ ≤ √Mk :=
  norm_featureMap_le_sqrt H hMk z

/-- Sharp centered feature-map bound `‖φ(X_i) - μ̂_X‖ ≤ 2 ((n - 1) / n) √M_k`
(sharpened Lemma `bound_kernel`). -/
theorem norm_featureMap_sub_empiricalMeanEmbedding_le_sharp {n : ℕ} {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (X : Fin n → Z) (i : Fin n) :
    ‖featureMap H (X i) - empiricalMeanEmbedding H X‖ ≤
      2 * (((n : ℝ) - 1) / (n : ℝ)) * √Mk := by
  have hn : 0 < n := i.pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : featureMap H (X i) - empiricalMeanEmbedding H X =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, (featureMap H (X i) - featureMap H (X j)) := by
    have hsum_c : ∑ _j : Fin n, featureMap H (X i) = (n : ℝ) • featureMap H (X i) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hfull : (n : ℝ)⁻¹ • ∑ j : Fin n, (featureMap H (X i) - featureMap H (X j)) =
        featureMap H (X i) - empiricalMeanEmbedding H X := by
      rw [Finset.sum_sub_distrib, hsum_c, smul_sub, smul_smul, inv_mul_cancel₀ hnR.ne',
        one_smul, empiricalMeanEmbedding_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, zero_add] at hfull
    exact hfull.symm
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnR.le)]
  have hnorm_sum : ‖∑ j ∈ Finset.univ.erase i, (featureMap H (X i) - featureMap H (X j))‖ ≤
      ∑ _j ∈ Finset.univ.erase i, (2 * √Mk) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_sub_le _ _).trans (by
      linarith [kernel_bound H hMk (X i), kernel_bound H hMk (X j)]))
  have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  calc (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, (featureMap H (X i) - featureMap H (X j))‖
      ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.univ.erase i, (2 * √Mk) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hnR.le)
    _ = (n : ℝ)⁻¹ * (((Finset.univ.erase i : Finset (Fin n)).card : ℝ) * (2 * √Mk)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (((n : ℝ) - 1) / (n : ℝ)) * √Mk := by rw [hcard]; ring

/-- Literal centered feature-map bound `‖φ(X_i) - μ̂_X‖ ≤ 2 √M_k`
(Lemma `bound_kernel`, line 879). -/
theorem norm_featureMap_sub_empiricalMeanEmbedding_le {n : ℕ} {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (X : Fin n → Z) (i : Fin n) :
    ‖featureMap H (X i) - empiricalMeanEmbedding H X‖ ≤ 2 * √Mk := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hratio : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by linarith)
  calc ‖featureMap H (X i) - empiricalMeanEmbedding H X‖
      ≤ 2 * (((n : ℝ) - 1) / (n : ℝ)) * √Mk :=
        norm_featureMap_sub_empiricalMeanEmbedding_le_sharp H hMk X i
    _ ≤ 2 * 1 * √Mk := by gcongr
    _ = 2 * √Mk := by ring

private lemma inner_empiricalCovOp_apply {n : ℕ} (X : Fin n → Z) (v : H) :
    ⟪v, (empiricalCovOp H X).toContinuousLinearMap v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i, ⟪v, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2 := by
  rw [empiricalCovOp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_sum, smul_apply, sum_apply, inner_smul_right, inner_sum]
  simp_rw [inner_apply_outerSq]

/-- Balanced empirical within-group covariance quadratic form identity for arbitrary `v : H`. -/
theorem inner_empiricalWithinGroupCovOp_balanced_decomp {n : ℕ} (hn : 0 < n)
    (X Y : Fin n → Z) (v : H) :
    ⟪v, (empiricalWithinGroupCovOp H X Y).toContinuousLinearMap v⟫_ℝ =
      (1 / (2 * (n : ℝ))) * ∑ i, ⟪v, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 -
        (1 / 2 : ℝ) * ⟪v, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 +
        (n : ℝ)⁻¹ *
          ∑ i, ⟪v, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ *
            ⟪v, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbal : ⟪v, (empiricalWithinGroupCovOp H X Y).toContinuousLinearMap v⟫_ℝ =
      (1 / (2 * (n : ℝ))) * ∑ i, (⟪v, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2 +
        ⟪v, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ^ 2) := by
    rw [empiricalWithinGroupCovOp_balanced H hn X Y,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply, smul_apply,
      inner_add_right, inner_smul_right, inner_smul_right, inner_empiricalCovOp_apply H X v,
      inner_empiricalCovOp_apply H Y v, Finset.sum_add_distrib]; ring
  let c : Fin n → ℝ := fun i ↦ ⟪v, featureMap H (X i) - featureMap H (Y i)⟫_ℝ
  let d : ℝ := ⟪v, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ
  have hsum_c : ∑ i, c i = (n : ℝ) * d := by
    have hvec : ∑ i : Fin n, (featureMap H (X i) - featureMap H (Y i)) =
        (n : ℝ) • (empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y) := by
      simp only [Finset.sum_sub_distrib, smul_sub, empiricalMeanEmbedding_def, smul_smul,
        mul_inv_cancel₀ hnR.ne', one_smul]
    simp only [c, d, ← inner_sum, hvec, inner_smul_right]
  have hpair : ∑ i, (⟪v, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2 +
        ⟪v, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ^ 2) =
      ∑ i, (c i - d) ^ 2 + 2 * ∑ i, ⟪v, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ *
        ⟪v, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : c i - d = ⟪v, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ -
        ⟪v, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
      simp only [c, d, ← inner_sub_right]; congr 1; abel
    rw [hdiff]; ring
  have hvar : ∑ i, (c i - d) ^ 2 = ∑ i, c i ^ 2 - (n : ℝ) * d ^ 2 := by
    have hconst : ∑ _i : Fin n, d ^ 2 = (n : ℝ) * d ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc ∑ i, (c i - d) ^ 2 = ∑ i, (c i ^ 2 - 2 * d * c i + d ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i, c i ^ 2 - 2 * d * ∑ i, c i + (n : ℝ) * d ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hconst]
    _ = ∑ i, c i ^ 2 - (n : ℝ) * d ^ 2 := by rw [hsum_c]; ring
  rw [hbal, hpair, hvar]; field_simp [hnR.ne']; ring

/-- Empirical eigenvalue decomposition (Lemma `lambda_t_chap_decompo`, line 1010). -/
theorem empiricalEigenvalue_decomp {n : ℕ} (hn : 0 < n) (X Y : Fin n → Z) (t : ℕ) :
    opEigenvalue (empiricalWithinGroupCovOp H X Y) t =
      (1 / (2 * (n : ℝ))) *
          ∑ i, ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
            featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 -
        (1 / 2 : ℝ) *
          ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
            empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 +
        (n : ℝ)⁻¹ *
          ∑ i, ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
              featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ *
            ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
              featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
  rw [← inner_opEigenvec_apply_self (isSymmNonnegHS_empiricalWithinGroupCovOp H X Y) t]
  exact inner_empiricalWithinGroupCovOp_balanced_decomp H hn X Y _

private lemma prod_inner_le_four_mul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r Mk : ℝ} (hMk : 0 ≤ Mk) {u v x y : E} (hu : ‖u‖ ≤ 1)
    (hx : ‖x‖ ≤ 2 * r * √Mk) (hy : ‖y‖ ≤ 2 * r * √Mk) :
    ⟪v, x⟫_ℝ * ⟪u, y⟫_ℝ ≤ 4 * r ^ 2 * Mk * ‖v‖ := by
  have hr : 0 ≤ 2 * r * √Mk := (norm_nonneg x).trans hx
  calc ⟪v, x⟫_ℝ * ⟪u, y⟫_ℝ ≤ |⟪v, x⟫_ℝ * ⟪u, y⟫_ℝ| := le_abs_self _
    _ = |⟪v, x⟫_ℝ| * |⟪u, y⟫_ℝ| := abs_mul _ _
    _ ≤ (‖v‖ * ‖x‖) * (‖u‖ * ‖y‖) := by gcongr <;> exact abs_real_inner_le_norm _ _
    _ ≤ (‖v‖ * (2 * r * √Mk)) * (1 * (2 * r * √Mk)) := by gcongr
    _ = 4 * r ^ 2 * (√Mk) ^ 2 * ‖v‖ := by ring
    _ = 4 * r ^ 2 * Mk * ‖v‖ := by rw [Real.sq_sqrt hMk]

/-- Sharp empirical eigenvalue lower bound replacing `f̂_t` by any `f` with `‖f‖ ≤ 1` in the
cross-covariance sum (sharpened Lemma `negligeble_terms`). -/
theorem empiricalEigenvalue_lower_bound_sharp {n : ℕ} (hn : 0 < n) {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (X Y : Fin n → Z) (t : ℕ) {f : H} (hf : ‖f‖ ≤ 1) :
    (1 / (2 * (n : ℝ))) *
        ∑ i, ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
          featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 -
      (1 / 2 : ℝ) * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 -
      8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk *
        ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ -
      (n : ℝ)⁻¹ *
        ∑ i, ⟪f, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
          ⟪f, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ≤
      opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  let fHat := opEigenvec (empiricalWithinGroupCovOp H X Y) t
  have hfHat : ‖fHat‖ ≤ 1 := norm_opEigenvec_le_one (empiricalWithinGroupCovOp H X Y) t
  have hmean : ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 ≤
      ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 := by
    calc ⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2
        = |⟪fHat, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖fHat‖ * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ ≤ (1 * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖) ^ 2 := by gcongr
    _ = ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 := by ring
  have hterm : ∀ i : Fin n,
      -8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk * ‖f - fHat‖ -
        ⟪f, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
          ⟪f, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ≤
        ⟪fHat, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ *
          ⟪fHat, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
    intro i
    let ux := featureMap H (X i) - empiricalMeanEmbedding H X
    let uy := featureMap H (Y i) - empiricalMeanEmbedding H Y
    have hux := norm_featureMap_sub_empiricalMeanEmbedding_le_sharp H hMk X i
    have huy := norm_featureMap_sub_empiricalMeanEmbedding_le_sharp H hMk Y i
    have hident : ⟪fHat, ux⟫_ℝ * ⟪fHat, uy⟫_ℝ =
        -⟪f - fHat, ux⟫_ℝ * ⟪fHat, uy⟫_ℝ - ⟪f, ux⟫_ℝ * ⟪f - fHat, uy⟫_ℝ -
          ⟪f, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ * ⟪f, uy⟫_ℝ := by
      rw [show empiricalMeanEmbedding H X - featureMap H (X i) = -ux by simp [ux],
        inner_neg_right, inner_sub_left, inner_sub_left]; ring
    have hb1 := prod_inner_le_four_mul_sq hMk0 hfHat hux huy (v := f - fHat)
    have hb2 := mul_comm ⟪f, ux⟫_ℝ ⟪f - fHat, uy⟫_ℝ ▸
      prod_inner_le_four_mul_sq hMk0 hf huy hux (v := f - fHat)
    rw [hident]; linarith
  have hsum : -8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk * ‖f - fHat‖ -
      (n : ℝ)⁻¹ * ∑ i, ⟪f, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
        ⟪f, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ≤
      (n : ℝ)⁻¹ * ∑ i, ⟪fHat, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ *
        ⟪fHat, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hconst : ∑ _i : Fin n, (-8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk * ‖f - fHat‖) =
        (n : ℝ) * (-8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk * ‖f - fHat‖) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_sub_distrib, hconst] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnR.le)
    rwa [mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul] at hmul
  rw [empiricalEigenvalue_decomp H hn X Y t]; change _ ≤ _ - _ + _; linarith

/-- Literal empirical eigenvalue lower bound (Lemma `negligeble_terms`, line 1029), covering both
`f = f_t` and `f = unitSign ⟪f_t, f̂_t⟫ • f_t`. -/
theorem empiricalEigenvalue_lower_bound {n : ℕ} (hn : 0 < n) {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (X Y : Fin n → Z) (t : ℕ) {f : H} (hf : ‖f‖ ≤ 1) :
    (1 / (2 * (n : ℝ))) *
        ∑ i, ⟪opEigenvec (empiricalWithinGroupCovOp H X Y) t,
          featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 -
      (1 / 2 : ℝ) * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 -
      8 * Mk * ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ -
      (n : ℝ)⁻¹ *
        ∑ i, ⟪f, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
          ⟪f, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ ≤
      opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  have hsq : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hnR.le)
      ((div_le_one hnR).mpr (by linarith))
  have hsharp := empiricalEigenvalue_lower_bound_sharp H hn hMk X Y t hf
  have herr : 8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk *
      ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ ≤
      8 * Mk * ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ := by
    calc 8 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * Mk *
          ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖
        ≤ 8 * 1 * Mk * ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ := by gcongr
    _ = 8 * Mk * ‖f - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ := by ring
  linarith

/-- Quadratic upper bound `⟪w, Σ̂_X w⟫_ℝ ≤ M_k ‖w‖^2` for `empiricalCovOp H X`. -/
theorem inner_empiricalCovOp_le {n : ℕ} {Mk : ℝ} (hMk : IsBoundedKernel H Mk)
    (X : Fin n → Z) (w : H) :
    ⟪w, (empiricalCovOp H X).toContinuousLinearMap w⟫_ℝ ≤ Mk * ‖w‖ ^ 2 := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [inner_empiricalCovOp_apply, CharP.cast_eq_zero, inv_zero, zero_mul]; positivity
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [inner_empiricalCovOp_apply]
    let a : Fin n → ℝ := fun i ↦ ⟪w, featureMap H (X i)⟫_ℝ
    let abar : ℝ := ⟪w, empiricalMeanEmbedding H X⟫_ℝ
    have habar : ∑ i, a i = (n : ℝ) * abar := by
      have hsum_v : ∑ i, featureMap H (X i) = (n : ℝ) • empiricalMeanEmbedding H X := by
        rw [empiricalMeanEmbedding_def, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
      simp only [a, abar, ← inner_sum, hsum_v, inner_smul_right]
    have hvar : ∑ i, ⟪w, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2 ≤ ∑ i, a i ^ 2 := by
      have hconst : ∑ _i : Fin n, abar ^ 2 = (n : ℝ) * abar ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hexp : ∑ i, ⟪w, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2 =
          ∑ i, a i ^ 2 - (n : ℝ) * abar ^ 2 := by
        calc ∑ i, ⟪w, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2
            = ∑ i, (a i ^ 2 - 2 * abar * a i + abar ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_right]; ring
        _ = ∑ i, a i ^ 2 - 2 * abar * ∑ i, a i + (n : ℝ) * abar ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hconst]
        _ = ∑ i, a i ^ 2 - (n : ℝ) * abar ^ 2 := by rw [habar]; ring
      rw [hexp]; linarith [mul_nonneg hnR.le (sq_nonneg abar)]
    have hpt : ∑ i, a i ^ 2 ≤ ∑ _i : Fin n, (Mk * ‖w‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
      calc a i ^ 2 = |⟪w, featureMap H (X i)⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖w‖ * ‖featureMap H (X i)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ ≤ (‖w‖ * √Mk) ^ 2 := by gcongr; exact kernel_bound H hMk (X i)
      _ = Mk * ‖w‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hMk0]; ring
    have hconst : ∑ _i : Fin n, (Mk * ‖w‖ ^ 2) = (n : ℝ) * (Mk * ‖w‖ ^ 2) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc (n : ℝ)⁻¹ * ∑ i, ⟪w, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Mk * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hvar.trans hpt) (inv_nonneg.mpr hnR.le)
    _ = Mk * ‖w‖ ^ 2 := by rw [hconst, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]

/-- Quadratic upper bound `⟪w, Σ̂ w⟫_ℝ ≤ M_k ‖w‖^2` for `empiricalWithinGroupCovOp H X Y`. -/
theorem inner_empiricalWithinGroupCovOp_le {n_X n_Y : ℕ} {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (X : Fin n_X → Z) (Y : Fin n_Y → Z) (w : H) :
    ⟪w, (empiricalWithinGroupCovOp H X Y).toContinuousLinearMap w⟫_ℝ ≤ Mk * ‖w‖ ^ 2 := by
  have hMk0 : 0 ≤ Mk := ((isBoundedKernel_iff H).mp hMk).1
  rw [empiricalWithinGroupCovOp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  have hX := inner_empiricalCovOp_le H hMk X w
  have hY := inner_empiricalCovOp_le H hMk Y w
  have hsum : (n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) +
      (n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) ≤ 1 := by
    by_cases h0 : (n_X : ℝ) + (n_Y : ℝ) = 0 <;> [simp [h0]; rw [← add_div, div_self h0]]
  calc (n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) * ⟪w, (empiricalCovOp H X).toContinuousLinearMap w⟫_ℝ +
        (n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) * ⟪w, (empiricalCovOp H Y).toContinuousLinearMap w⟫_ℝ
      ≤ (n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) * (Mk * ‖w‖ ^ 2) +
          (n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) * (Mk * ‖w‖ ^ 2) := by gcongr
  _ = ((n_X : ℝ) / ((n_X : ℝ) + (n_Y : ℝ)) + (n_Y : ℝ) / ((n_X : ℝ) + (n_Y : ℝ))) *
        (Mk * ‖w‖ ^ 2) := by ring
  _ ≤ 1 * (Mk * ‖w‖ ^ 2) := by gcongr
  _ = Mk * ‖w‖ ^ 2 := one_mul _

/-- Exact quadratic perturbation identity for symmetric positive semidefinite Hilbert–Schmidt
operators: `λ_t = ⟪u, C u⟫ + λ_t ‖u - v_t‖^2 - ⟪u - v_t, C (u - v_t)⟫`. -/
theorem eigenvalue_ge_inner_sub_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : TauCeti.HilbertSchmidtOp ℝ E E} (hC : IsSymmNonnegHS C) {t : ℕ}
    (ht : 0 < opEigenvalue C t) {u : E} (hu : ‖u‖ = 1) :
    opEigenvalue C t =
      ⟪u, C.toContinuousLinearMap u⟫_ℝ + opEigenvalue C t * ‖u - opEigenvec C t‖ ^ 2 -
        ⟪u - opEigenvec C t, C.toContinuousLinearMap (u - opEigenvec C t)⟫_ℝ := by
  let v := opEigenvec C t; let w := u - v
  obtain ⟨hv, hCv⟩ := opEigenvec_spec hC ht
  have hu_eq : u = v + w := by simp [w]
  have hinner_wv : 2 * ⟪w, v⟫_ℝ = -‖w‖ ^ 2 := by
    have hnorm_u : ‖v + w‖ ^ 2 = 1 := by rw [← hu_eq, hu, one_pow]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, hv, one_pow, real_inner_self_eq_norm_sq] at hnorm_u
    linarith [real_inner_comm v w]
  have hsymm : ⟪v, C.toContinuousLinearMap w⟫_ℝ = ⟪w, C.toContinuousLinearMap v⟫_ℝ := by
    have h := (isSymmNonnegHS_iff.mp hC).1 v w
    change ⟪C.toContinuousLinearMap v, w⟫_ℝ = ⟪v, C.toContinuousLinearMap w⟫_ℝ at h
    rw [← h, real_inner_comm]
  have hquad : ⟪u, C.toContinuousLinearMap u⟫_ℝ =
      opEigenvalue C t - opEigenvalue C t * ‖w‖ ^ 2 + ⟪w, C.toContinuousLinearMap w⟫_ℝ := by
    rw [hu_eq, map_add, inner_add_left, inner_add_right, inner_add_right, hsymm, hCv,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    linarith [congrArg (opEigenvalue C t * ·) hinner_wv]
  change opEigenvalue C t =
    ⟪u, C.toContinuousLinearMap u⟫_ℝ + opEigenvalue C t * ‖w‖ ^ 2 -
      ⟪w, C.toContinuousLinearMap w⟫_ℝ
  linarith

/-- Exact quadratic target-eigenvector eigenvalue lower bound for `empiricalWithinGroupCovOp`. -/
theorem empiricalEigenvalue_ge_target_decomp {n : ℕ} (hn : 0 < n) {Mk : ℝ}
    (hMk : IsBoundedKernel H Mk) (X Y : Fin n → Z) {t : ℕ}
    (ht : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) t) {u : H} (hu : ‖u‖ = 1) :
    (1 / (2 * (n : ℝ))) * ∑ i, ⟪u, featureMap H (X i) - featureMap H (Y i)⟫_ℝ ^ 2 -
      (1 / 2 : ℝ) * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 -
      (n : ℝ)⁻¹ *
        ∑ i, ⟪u, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
          ⟪u, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ -
      Mk * ‖u - opEigenvec (empiricalWithinGroupCovOp H X Y) t‖ ^ 2 ≤
      opEigenvalue (empiricalWithinGroupCovOp H X Y) t := by
  let C := empiricalWithinGroupCovOp H X Y; let v := opEigenvec C t
  have hquad := eigenvalue_ge_inner_sub_quad (isSymmNonnegHS_empiricalWithinGroupCovOp H X Y) ht hu
  have hquad_pos : 0 ≤ opEigenvalue C t * ‖u - v‖ ^ 2 := mul_nonneg ht.le (sq_nonneg _)
  have hcov_le : ⟪u - v, C.toContinuousLinearMap (u - v)⟫_ℝ ≤ Mk * ‖u - v‖ ^ 2 :=
    inner_empiricalWithinGroupCovOp_le H hMk X Y (u - v)
  have hdecomp := inner_empiricalWithinGroupCovOp_balanced_decomp H hn X Y u
  have hmean : ⟪u, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2 ≤
      ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 := by
    calc ⟪u, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ ^ 2
        = |⟪u, empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖u‖ * ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖empiricalMeanEmbedding H X - empiricalMeanEmbedding H Y‖ ^ 2 := by rw [hu, one_mul]
  have hcross : ∑ i, ⟪u, featureMap H (X i) - empiricalMeanEmbedding H X⟫_ℝ *
        ⟪u, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ =
      -∑ i, ⟪u, empiricalMeanEmbedding H X - featureMap H (X i)⟫_ℝ *
        ⟪u, featureMap H (Y i) - empiricalMeanEmbedding H Y⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show featureMap H (X i) - empiricalMeanEmbedding H X =
        -(empiricalMeanEmbedding H X - featureMap H (X i)) by abel, inner_neg_right]; ring
  rw [hcross] at hdecomp; change _ ≤ opEigenvalue C t; linarith

/-- Sharp `24`-constant denominator perturbation comparison against `quantileTermK1`. -/
theorem denom_perturbation_24_le_quantileTermK1 {n : ℕ} (hn : 2 ≤ n) {Mk δ Δt : ℝ}
    (hΔt : 0 < Δt) (hMk : 0 ≤ Mk) (hδ : 0 ≤ δ) :
    4 * Mk * √(δ / (n : ℝ)) +
      8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) +
      (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 +
      (24 * Mk ^ 2 / (Δt * √(n : ℝ))) * (1 + √(δ / 2)) ≤
      quantileTermK1 n Mk δ Δt := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hsq : (24 : ℝ) ≤ 96 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
    linarith [pow_le_pow_left₀ (by norm_num) hratio 2]
  have hMk2_nn : 0 ≤ Mk ^ 2 := pow_nonneg hMk 2
  have h1d2_nn : 0 ≤ 1 + √(δ / 2) :=
    add_nonneg zero_le_one (Real.le_sqrt_of_sq_le ((zero_pow two_ne_zero).le.trans
      (div_nonneg hδ zero_le_two)))
  have hmid1 : 0 ≤ (24 * Mk ^ 2 / Δt) * (√2 * (1 + √(2 * δ)) / (n : ℝ)) * (1 + √(δ / 2)) :=
    mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hMk2_nn) hΔt.le)
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
          (add_nonneg zero_le_one (Real.sqrt_nonneg (2 * δ)))) (Nat.cast_nonneg n)))
      h1d2_nn
  have hmid2 : (24 * Mk ^ 2 / (Δt * √(n : ℝ))) * (1 + √(δ / 2)) ≤
      (24 * Mk ^ 2 / Δt) * ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2)) := by
    have hcoeff : 24 * Mk ^ 2 / (Δt * √(n : ℝ)) ≤
        (24 * Mk ^ 2 / Δt) * ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) := by
      have hden_nn : 0 ≤ Mk ^ 2 / (Δt * √(n : ℝ)) :=
        div_nonneg hMk2_nn (mul_nonneg hΔt.le (Real.sqrt_nonneg (n : ℝ)))
      calc 24 * Mk ^ 2 / (Δt * √(n : ℝ)) = 24 * (Mk ^ 2 / (Δt * √(n : ℝ))) := by ring
      _ ≤ 96 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (Mk ^ 2 / (Δt * √(n : ℝ))) :=
          mul_le_mul_of_nonneg_right hsq hden_nn
      _ = (24 * Mk ^ 2 / Δt) * ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) := by ring
    exact mul_le_mul_of_nonneg_right hcoeff h1d2_nn
  rw [quantileTermK1_def,
    show 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) =
      4 * Mk * √(δ / (n : ℝ)) + 8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) by ring,
    show (24 * Mk ^ 2 / Δt) * (√2 * (1 + √(2 * δ)) / (n : ℝ) +
        (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2)) =
      (24 * Mk ^ 2 / Δt) * (√2 * (1 + √(2 * δ)) / (n : ℝ)) * (1 + √(δ / 2)) +
      (24 * Mk ^ 2 / Δt) * ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
        (1 + √(δ / 2)) by ring]
  linarith

/-- Comparison of denominator concentration error terms against `quantileTermK1` for `2 ≤ n`. -/
theorem denom_perturbation_le_quantileTermK1 {n : ℕ} (hn : 2 ≤ n) {Mk δ Δt : ℝ}
    (hΔt : 0 < Δt) (hMk : 0 ≤ Mk) (hδ : 0 ≤ δ) :
    4 * Mk * √(δ / (n : ℝ)) +
      8 * (((n : ℝ) - 1) / (n : ℝ)) * Mk * √(δ / (n : ℝ)) +
      (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 +
      (12 * Mk ^ 2 / (Δt * √(n : ℝ))) * (1 + √(δ / 2)) ≤
      quantileTermK1 n Mk δ Δt := by
  have h12 : (12 * Mk ^ 2 / (Δt * √(n : ℝ))) * (1 + √(δ / 2)) ≤
      (24 * Mk ^ 2 / (Δt * √(n : ℝ))) * (1 + √(δ / 2)) := by gcongr; norm_num
  exact (by linarith : _ ≤ _).trans (denom_perturbation_24_le_quantileTermK1 hn hΔt hMk hδ)

/-- Spectral gap `(SP1)` together with `Δ_t ≤ M_k / 2` forces `577 ≤ n`. -/
theorem n_ge_577_of_spectralGapCondition {n : ℕ} {Mk δ Δt : ℝ} (hMk : 0 < Mk) (hδ : 0 < δ)
    (hn : 0 < n) (hΔt_le : Δt ≤ Mk / 2)
    (hgap : (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < Δt) : 577 ≤ n := by
  have hsqrt_n : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : 12 * Mk / √(n : ℝ) < (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) :=
    lt_mul_of_one_lt_right (by positivity)
      (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < δ / 2)])
  have h2 : 12 * Mk / √(n : ℝ) < Mk / 2 := h1.trans (hgap.trans_le hΔt_le)
  have h3 : (24 : ℝ) < √(n : ℝ) := by
    rw [div_lt_div_iff₀ hsqrt_n zero_lt_two] at h2
    exact lt_of_mul_lt_mul_right (by linarith : 24 * Mk < √(n : ℝ) * Mk) hMk.le
  have h4 : (576 : ℝ) < (n : ℝ) := by
    have hsq : (24 : ℝ) ^ 2 < √(n : ℝ) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; linarith
  exact Nat.succ_le_of_lt (by exact_mod_cast h4)

/-- Spectral gap `(SP1)` together with `Δ_t ≤ M_k / 2` forces `2 ≤ n`. -/
theorem n_ge_two_of_spectralGapCondition {n : ℕ} {Mk δ Δt : ℝ} (hMk : 0 < Mk) (hδ : 0 < δ)
    (hn : 0 < n) (hΔt_le : Δt ≤ Mk / 2)
    (hgap : (12 * Mk / √(n : ℝ)) * (1 + √(δ / 2)) < Δt) : 2 ≤ n :=
  le_trans (by decide) (n_ge_577_of_spectralGapCondition hMk hδ hn hΔt_le hgap)

end DeterministicRKHSAndEigenvalues

/-! ### 2. Positivity & Hoeffding Threshold Lemmas -/

section PositivityAndHoeffding

/-- Nonnegativity of `quantileTermK1`. -/
theorem quantileTermK1_nonneg {n : ℕ} {Mk δ Δt : ℝ} (hMk : 0 ≤ Mk)
    (hΔt : 0 ≤ Δt) : 0 ≤ quantileTermK1 n Mk δ Δt := by
  rw [quantileTermK1_def]
  have h1 : 0 ≤ 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg n)
      positivity
  positivity

/-- Nonnegativity of `quantileTermK2`. -/
theorem quantileTermK2_nonneg {n : ℕ} {Mk δ : ℝ} (hMk : 0 ≤ Mk) :
    0 ≤ quantileTermK2 n Mk δ := by
  rw [quantileTermK2_def]; positivity

/-- Lower bound `4 M_k √(δ / n) ≤ K_{1,t}(n, M_k, δ, Δ_t)`. -/
theorem four_mul_sqrt_le_quantileTermK1 {n : ℕ} (hn : 0 < n) {Mk δ Δt : ℝ}
    (hMk : 0 ≤ Mk) (hΔt : 0 < Δt) :
    4 * Mk * √(δ / (n : ℝ)) ≤ quantileTermK1 n Mk δ Δt := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have hfirst : 4 * Mk * √(δ / (n : ℝ)) ≤
      4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) := by
    calc 4 * Mk * √(δ / (n : ℝ)) = 4 * Mk * 1 * √(δ / (n : ℝ)) := by ring
    _ ≤ 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) := by gcongr; linarith
  have hrem : 0 ≤ (24 * Mk ^ 2 / Δt) *
      (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
      (1 + √(δ / 2)) + (2 * Mk / (n : ℝ)) * (2 + √δ) ^ 2 := by positivity
  rw [quantileTermK1_def]; linarith

/-- Bundled positivity theorem matching Lemma `HP_positivity` (lines 1187–1192). -/
theorem hp_positivity {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {Mk δ : ℝ} (hMk : 0 ≤ Mk)
    (hδ : 0 < δ) {lam Δ : ℕ → ℝ} (hΔ : ∀ t < T, 0 < Δ t)
    (heig : EigenvalueCondition n T Mk δ lam Δ) :
    (∀ t < T, 0 < lam t - 4 * Mk * √(δ / (n : ℝ)) ∧
        0 < 2 * lam t - 8 * Mk * √(δ / (n : ℝ))) ∧
      (∀ t < T, 0 < Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))) ∧
        0 < Δ t * √(2 * lam t - 8 * Mk * √(δ / (n : ℝ)))) ∧
      0 < nonAsymptoticQuantile n T δ Mk lam Δ ∧
      (∀ t < T,
        0 < (lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ))) ∧
        0 < (2 * lam t - quantileTermK1 n Mk δ (Δ t)) / (2 * lam t - 8 * Mk * √(δ / (n : ℝ)))) := by
  have ha : ∀ t < T, 0 < lam t - 4 * Mk * √(δ / (n : ℝ)) := fun t ht ↦ by
    linarith [(eigenvalueCondition_iff.mp heig) t ht,
      four_mul_sqrt_le_quantileTermK1 hn (δ := δ) hMk (hΔ t ht)]
  have hb : ∀ t < T, 0 < Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))) := fun t ht ↦
    mul_pos (hΔ t ht) (Real.sqrt_pos.mpr (ha t ht))
  have hq : 0 < nonAsymptoticQuantile n T δ Mk lam Δ := by
    rw [nonAsymptoticQuantile_of_pos n hT]
    set hne := Finset.nonempty_range_iff.mpr hT.ne'
    have hsup : 0 < (Finset.range T).sup' hne
        (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) / (lam t - quantileTermK1 n Mk δ (Δ t))) :=
      lt_of_lt_of_le (div_pos (ha 0 hT) (sub_pos.mpr ((eigenvalueCondition_iff.mp heig) 0 hT)))
        (Finset.le_sup'
          (fun t ↦ (lam t - 4 * Mk * √(δ / (n : ℝ))) / (lam t - quantileTermK1 n Mk δ (Δ t)))
          (Finset.mem_range.mpr hT))
    have hinf : 0 < (Finset.range T).inf' hne (fun t ↦ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) :=
      (Finset.lt_inf'_iff hne).mpr fun t ht ↦ hb t (Finset.mem_range.mp ht)
    have hterm : 0 < √δ + quantileTermK2 n Mk δ /
        (Finset.range T).inf' hne (fun t ↦ Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hδ)
        (div_nonneg (quantileTermK2_nonneg hMk) hinf.le)
    exact mul_pos (mul_pos (by positivity) hsup) (sq_pos_of_pos hterm)
  refine ⟨fun t ht ↦ ⟨ha t ht, by linarith [ha t ht]⟩,
    fun t ht ↦ ⟨hb t ht, mul_pos (hΔ t ht) (Real.sqrt_pos.mpr (by linarith [ha t ht]))⟩, hq,
    fun t ht ↦ ⟨div_pos (sub_pos.mpr ((eigenvalueCondition_iff.mp heig) t ht)) (ha t ht), ?_⟩⟩
  have hk1_nn := quantileTermK1_nonneg (n := n) (δ := δ) hMk (hΔ t ht).le
  have hk1_lt := (eigenvalueCondition_iff.mp heig) t ht
  exact div_pos (by linarith) (by linarith [ha t ht])

/-- Positivity of `nonAsymptoticQuantile` under `(SP2)` (Lemma `HP_positivity`). -/
theorem nonAsymptoticQuantile_pos {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {Mk δ : ℝ} (hMk : 0 ≤ Mk)
    (hδ : 0 < δ) {lam Δ : ℕ → ℝ} (hΔ : ∀ t < T, 0 < Δ t)
    (heig : EigenvalueCondition n T Mk δ lam Δ) :
    0 < nonAsymptoticQuantile n T δ Mk lam Δ :=
  (hp_positivity hn hT hMk hδ hΔ heig).2.2.1

/-- Exact Hoeffding lower bound `√δ ≤ ...` needed in Theorem `the_theorem`
(sharpened Lemma `condition_Hoeffding`, lines 1219–1228). -/
theorem condition_hoeffding_ge_sqrt_delta {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {Mk δ : ℝ}
    (hMk : 0 ≤ Mk) (hδ : 0 < δ) {lam Δ : ℕ → ℝ} (hΔ : ∀ t < T, 0 < Δ t)
    (heig : EigenvalueCondition n T Mk δ lam Δ) {t : ℕ} (ht : t < T) :
    √δ ≤
      √(nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ))) *
          √((lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ)))) -
        quantileTermK2 n Mk δ / (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) := by
  have hhp := hp_positivity hn hT hMk hδ hΔ heig
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTR : 2 * (T : ℝ) ≠ 0 := by positivity
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  let fsup : ℕ → ℝ := fun s ↦
    (lam s - 4 * Mk * √(δ / (n : ℝ))) / (lam s - quantileTermK1 n Mk δ (Δ s))
  let finf : ℕ → ℝ := fun s ↦ Δ s * √(lam s - 4 * Mk * √(δ / (n : ℝ)))
  let M : ℝ := (Finset.range T).sup' hne fsup
  let m : ℝ := (Finset.range T).inf' hne finf
  have ha_pos := (hhp.1 t ht).1
  have hb_pos : 0 < lam t - quantileTermK1 n Mk δ (Δ t) :=
    sub_pos.mpr ((eigenvalueCondition_iff.mp heig) t ht)
  have hM_ge : fsup t ≤ M := Finset.le_sup' fsup (Finset.mem_range.mpr ht)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos ha_pos hb_pos) hM_ge
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hne).mpr fun s hs ↦ (hhp.2.1 s (Finset.mem_range.mp hs)).1
  have hm_le : m ≤ finf t := Finset.inf'_le finf (Finset.mem_range.mpr ht)
  have hk2_nn : 0 ≤ quantileTermK2 n Mk δ := quantileTermK2_nonneg hMk
  have hterm_pos : 0 < √δ + quantileTermK2 n Mk δ / m :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hδ) (div_nonneg hk2_nn hm_pos.le)
  have hq_div : nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ)) =
      M * (√δ + quantileTermK2 n Mk δ / m) ^ 2 := by
    rw [nonAsymptoticQuantile_of_pos n hT]
    change (2 * (T : ℝ) * M * (√δ + quantileTermK2 n Mk δ / m) ^ 2) / (2 * (T : ℝ)) = _
    field_simp [hTR]
  have hsqrt_q : √(nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ))) =
      √M * (√δ + quantileTermK2 n Mk δ / m) := by
    rw [hq_div, Real.sqrt_mul hM_pos.le, Real.sqrt_sq hterm_pos.le]
  have hprod_ge_one : 1 ≤ √M * √((lam t - quantileTermK1 n Mk δ (Δ t)) /
      (lam t - 4 * Mk * √(δ / (n : ℝ)))) := by
    have hinv_pos : 0 < (lam t - quantileTermK1 n Mk δ (Δ t)) /
        (lam t - 4 * Mk * √(δ / (n : ℝ))) := div_pos hb_pos ha_pos
    have hid : fsup t * ((lam t - quantileTermK1 n Mk δ (Δ t)) /
        (lam t - 4 * Mk * √(δ / (n : ℝ)))) = 1 := by
      dsimp [fsup]; field_simp [ha_pos.ne', hb_pos.ne']
    rw [← Real.sqrt_mul hM_pos.le, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hid ▸ mul_le_mul_of_nonneg_right hM_ge hinv_pos.le)
  have hmul_term : √δ + quantileTermK2 n Mk δ / m ≤
      √(nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ))) *
        √((lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ)))) := by
    rw [hsqrt_q]
    calc √δ + quantileTermK2 n Mk δ / m
        = 1 * (√δ + quantileTermK2 n Mk δ / m) := (one_mul _).symm
    _ ≤ (√M * √((lam t - quantileTermK1 n Mk δ (Δ t)) /
          (lam t - 4 * Mk * √(δ / (n : ℝ))))) * (√δ + quantileTermK2 n Mk δ / m) :=
        mul_le_mul_of_nonneg_right hprod_ge_one hterm_pos.le
    _ = (√M * (√δ + quantileTermK2 n Mk δ / m)) *
        √((lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ)))) := by ring
  have hdiv_le : quantileTermK2 n Mk δ / finf t ≤ quantileTermK2 n Mk δ / m :=
    div_le_div_of_nonneg_left hk2_nn hm_pos hm_le
  change √δ ≤ _ - quantileTermK2 n Mk δ / finf t; linarith

/-- Literal Lemma `condition_Hoeffding` (line 1212) with doubled numerator and denominator. -/
theorem condition_hoeffding_literal {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {Mk δ : ℝ}
    (hMk : 0 ≤ Mk) (hδ : 0 < δ) {lam Δ : ℕ → ℝ} (hΔ : ∀ t < T, 0 < Δ t)
    (heig : EigenvalueCondition n T Mk δ lam Δ) {t : ℕ} (ht : t < T) :
    0 <
      √(nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ))) *
          √((2 * lam t - quantileTermK1 n Mk δ (Δ t)) /
            (2 * lam t - 8 * Mk * √(δ / (n : ℝ)))) -
        quantileTermK2 n Mk δ / (Δ t * √(2 * lam t - 8 * Mk * √(δ / (n : ℝ)))) := by
  have ha_pos := ((hp_positivity hn hT hMk hδ hΔ heig).1 t ht).1
  have hk1_nn := quantileTermK1_nonneg (n := n) (δ := δ) hMk (hΔ t ht).le
  have hratio_le :
      (lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ))) ≤
        (2 * lam t - quantileTermK1 n Mk δ (Δ t)) / (2 * lam t - 8 * Mk * √(δ / (n : ℝ))) := by
    have hpos_prod : 0 ≤ quantileTermK1 n Mk δ (Δ t) * (lam t - 4 * Mk * √(δ / (n : ℝ))) :=
      mul_nonneg hk1_nn ha_pos.le
    rw [show 2 * lam t - 8 * Mk * √(δ / (n : ℝ)) = 2 * (lam t - 4 * Mk * √(δ / (n : ℝ))) by ring,
      div_le_div_iff₀ ha_pos (by linarith)]
    linarith
  have hden_le : Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ))) ≤
      Δ t * √(2 * lam t - 8 * Mk * √(δ / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (hΔ t ht).le
  have hdiv_le : quantileTermK2 n Mk δ / (Δ t * √(2 * lam t - 8 * Mk * √(δ / (n : ℝ)))) ≤
      quantileTermK2 n Mk δ / (Δ t * √(lam t - 4 * Mk * √(δ / (n : ℝ)))) :=
    div_le_div_of_nonneg_left (quantileTermK2_nonneg hMk)
      ((hp_positivity hn hT hMk hδ hΔ heig).2.1 t ht).1 hden_le
  have hprod_le :
      √(nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ))) *
          √((lam t - quantileTermK1 n Mk δ (Δ t)) / (lam t - 4 * Mk * √(δ / (n : ℝ)))) ≤
        √(nonAsymptoticQuantile n T δ Mk lam Δ / (2 * (T : ℝ))) *
          √((2 * lam t - quantileTermK1 n Mk δ (Δ t)) /
            (2 * lam t - 8 * Mk * √(δ / (n : ℝ)))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_le) (Real.sqrt_nonneg _)
  linarith [condition_hoeffding_ge_sqrt_delta hn hT hMk hδ hΔ heig ht, Real.sqrt_pos.mpr hδ]

end PositivityAndHoeffding

end Papers.arxiv_2604_07153
