module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613
   (v2), https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.ErrataWitnesses
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples: Stability Step Size, Endpoint Strictness, and Cutoff Index
  (`arXiv:2605.28613v2`)

Formalizes explicit counterexamples for Formalization notes 5–7 in
`main_ACHA.tex` (documented in
`Papers/arxiv_2605_28613/README.md` under `## Formalization Notes`):

5. **Note 5 (`main_ACHA.tex` Theorem 5.1, `thm:gd-dp-ib`, line 844)**:
   - Step-size bound ignoring negative eigenvalues `|λ̃_n|` (`erratum5_thm_gd_dp_ib_neg_stepSize`).
6. **Note 6 (`main_ACHA.tex` Theorem 5.2, `thm:noise-ib-time`, line 972)**:
   - Strict `<` on `|T̃_1 - T_1|` fails at `E = 0` (`erratum6_thm_noise_ib_time_zero_E`).
7. **Note 7 (`main_ACHA.tex` Theorem 5.1, `thm:gd-dp-ib`, line 843)**:
   - Cutoff index `(λ̃_L)_+` vs `(λ̃_{L+1})_+` (`erratum7a_thm_gd_dp_ib_tail_zero`,
     `erratum7b_thm_gd_dp_ib_alpha_tail`).
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Filter Topology

namespace Papers.arxiv_2605_28613

private lemma sortedEig_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    sortedEig hA = sortedEig hB := by
  subst h; rfl

/-! ### 5. Note 5: Negative-Eigenvalue Step Size in `thm:gd-dp-ib` (`main_ACHA.tex` line 844) -/

/-- Note 5 (`main_ACHA.tex` Theorem 5.1, line 844): the printed step-size bound
`η < 1 / ((3N - 2) max{α^{N-2}, (λ̃_1)_+^{2 - 2/N}})` ignores negative eigenvalues `|λ̃_n|`.
At `N = 2`, `n = 8`, `L = 1`, `What = diag(16, 751/50, 0, 0, 0, 0, 0, 0)`, `E = -15 I_8`,
`ε = 1/2`, `ε' = 1/4`, `α = 1/25`, `η = 1/5 < 1/4`, and `k = 150`, all standing hypotheses
including `t0ThresholdN 2 ≤ k ≤ t1ThresholdN 2` and `t0Threshold ≤ k ≤ t1Threshold` hold, yet
the negative eigenvalues blow up so `|r(What_1) - r(W(k))| ≥ 5 > RHS(eq:effective-rank-bound)`. -/
theorem erratum5_thm_gd_dp_ib_neg_stepSize :
    let What : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal ![16, 751 / 50, 0, 0, 0, 0, 0, 0]
    let E : Matrix (Fin 8) (Fin 8) ℝ := (-15 : ℝ) • 1
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hE : E.IsHermitian := Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
    let hWtilde : (What + E).IsHermitian := hWhat.add hE
    let ε : ℝ := 1 / 2
    let ε' : ℝ := 1 / 4
    let α : ℝ := 1 / 25
    let η : ℝ := 1 / 5
    let k : ℕ := 150
    let L' := (Finset.univ.filter
      (fun i : Fin 8 ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    let lam0 := sortedEig hWhat 0
    let mu0 := max (sortedEig hWtilde 0) 0
    let muL := max (sortedEig hWtilde 1) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 1)
    (∀ i, 0 ≤ sortedEig hWhat i) ∧
      0 < sortedEig hWhat 0 ∧
      0 < max (sortedEig hWtilde 1) 0 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε' ∈ Set.Ioo (0 : ℝ) (cConst 2) ∧
      0 < α ∧
      α ^ 2 < ε' * max (sortedEig hWtilde 1) 0 ∧
      0 < η ∧
      η < 1 / ((3 * (2 : ℝ) - 2) *
        max (α ^ (2 - 2)) ((max (sortedEig hWtilde 0) 0) ^ (2 - 2 / (2 : ℝ)))) ∧
      t0ThresholdN 2 (by omega : 0 < 1)
        (fun j : Fin 1 ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ) ∧
      (k : ℝ) ≤ t1ThresholdN 2 (max (sortedEig hWtilde 1) 0) ε' α η ∧
      t0Threshold (by omega : 0 < 1)
        (fun j : Fin 1 ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ) ∧
      (k : ℝ) ≤ t1Threshold (max (sortedEig hWtilde 1) 0) ε' α η ∧
      2 * (1 : ℝ) * (Matrix.spectralNorm E / lam0) +
          ε * rWtildeL +
          (2 * ((L' : ℝ) - (1 : ℝ)) / cConst 2) * (muL / mu0) * ε' +
          ((8 : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) <
        |nuclearEffectiveRank (rankLTrunc hWhat 1) -
          nuclearEffectiveRank (dmfProdTraj 2 8 α η (What + E) k)| := by
  intro What E hWhat hE hWtilde ε ε' α η k L' lam0 mu0 muL rWtildeL
  let lamVec : Fin 8 → ℝ := ![16, 751 / 50, 0, 0, 0, 0, 0, 0]
  let muVec : Fin 8 → ℝ := ![1, 1 / 50, -15, -15, -15, -15, -15, -15]
  have hlam : sortedEig hWhat = lamVec := funext (sortedEig_diagonal_of_antitone
    (antitone_fin8_const_tail (by norm_num) (by norm_num)) hWhat)
  have hWtilde_eq : What + E = Matrix.diagonal muVec := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [What, E, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      fin_cases i <;> norm_num [muVec]
    · simp [What, E, muVec, hij]
  have hmu : sortedEig hWtilde = muVec := by
    have hD : (Matrix.diagonal muVec : Matrix (Fin 8) (Fin 8) ℝ).IsHermitian := by
      rw [← hWtilde_eq]; exact hWtilde
    ext i
    rw [congrFun (sortedEig_congr hWtilde hD hWtilde_eq) i]
    exact sortedEig_diagonal_of_antitone
      (antitone_fin8_const_tail (by norm_num) (by norm_num)) hD i
  have hnonneg : ∀ i, 0 ≤ sortedEig hWhat i := fun i ↦ by
    rw [hlam]; fin_cases i <;> norm_num [lamVec]
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hE_diag : E = Matrix.diagonal (fun _ : Fin 8 ↦ (-15 : ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [E, hij]
  have hEn : Matrix.spectralNorm E = 15 := by
    open scoped Matrix.Norms.L2Operator in
    rw [hE_diag, Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by simp) ?_
    exact le_trans (by rw [Real.norm_eq_abs]; norm_num)
      (norm_le_pi_norm (fun _ : Fin 8 ↦ (-15 : ℝ)) 0)
  have hmu0_eq : max (sortedEig hWtilde 0) 0 = 1 := by rw [hmu]; norm_num [muVec]
  have hmu0_le : ∀ j : Fin 1, max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0 = 1 :=
    fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; exact hmu0_eq
  have hmu1_eq : max (sortedEig hWtilde 1) 0 = 1 / 50 := by rw [hmu]; norm_num [muVec]
  have hsq_hi : Real.sqrt (1 / 3) < 58 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 58 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_ge_25 : (2 / 5 : ℝ) ≤ Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hk_hi : kEps (1 / 2) < 48 / 25 := kEps_half_bounds.2
  have hk_eq : Real.log 16 - |Real.log (1 - Real.sqrt (1 / 3))| = kEps (1 / 2) := by
    rw [kEps_def]; norm_num
  have hden_ge : 2 / 15 ≤ |Real.log (13 / 15 : ℝ)| := by
    simpa [show (1 : ℝ) - 2 / 15 = 13 / 15 by norm_num] using
      abs_log_one_sub_ge (r := (2 / 15 : ℝ)) (by norm_num) (by norm_num)
  have hphase2_ub :
      (Real.log 16 - |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (13 / 15 : ℝ)| ≤ 15 := by
    rw [hk_eq]
    calc
      kEps (1 / 2) / |Real.log (13 / 15 : ℝ)|
          ≤ (48 / 25) / (2 / 15) := div_le_div₀ (by norm_num) hk_hi.le (by norm_num) hden_ge
      _ ≤ 15 := by norm_num
  have htN0_le : t0ThresholdN 2 (by omega : 0 < 1)
      (fun j : Fin 1 ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ) := by
    rw [t0ThresholdN_def]
    have hsup : Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun l : Fin 1 ↦ tNId 2 (max (sortedEig hWtilde (Fin.castLE (by omega) l)) 0)
          ((max (sortedEig hWtilde (Fin.castLE (by omega) l)) 0) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) /
            (4 * ((2 : ℕ) : ℝ)) * ε) α η) =
        tNId 2 1 (1 / 16) (1 / 25) (1 / 5) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton]
      simp_rw [hmu0_le]; norm_num [ε, α, η]
    rw [hsup, tNId_def, ite_eq_left (by norm_num), ite_eq_left (by rw [hc2]; norm_num), hc2]
    push_cast
    have hxc : ((1 / 3 : ℝ) * 1) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 3) := by
      rw [mul_one, ← Real.sqrt_eq_rpow]
    have hc_pow : (1 / 3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 3) := by rw [← Real.sqrt_eq_rpow]
    rw [hxc, hc_pow]
    have hsplit : tNPlus 2 1 (Real.sqrt (1 / 3)) (1 / 25) =
        tNPlus 2 1 (1 / 12) (1 / 25) + tNPlus 2 1 (1 / 5) (1 / 12) +
          tNPlus 2 1 (2 / 5) (1 / 5) + tNPlus 2 1 (Real.sqrt (1 / 3)) (2 / 5) := by
      have h12 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 25) (b := 1 / 12) (c := 1 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h13 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 25) (b := 1 / 5) (c := 2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h14 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 25) (b := 2 / 5)
        (c := Real.sqrt (1 / 3)) (by norm_num) (by norm_num) hsq_ge_25
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      linarith only [h12, h13, h14]
    have hb1 : tNPlus 2 1 (1 / 12) (1 / 25) ≤ (1 / 12 - 1 / 25) / ((1 / 25) * (1 - (1 / 25) ^ 2)) :=
      tNPlus_two_le_of_le (by norm_num) (by norm_num) (by linarith only [hsq_ge_25])
    have hb2 : tNPlus 2 1 (1 / 5) (1 / 12) ≤ (1 / 5 - 1 / 12) / ((1 / 12) * (1 - (1 / 12) ^ 2)) :=
      tNPlus_two_le_of_le (by norm_num) (by norm_num) (by linarith only [hsq_ge_25])
    have hb3 : tNPlus 2 1 (2 / 5) (1 / 5) ≤ (2 / 5 - 1 / 5) / ((1 / 5) * (1 - (1 / 5) ^ 2)) :=
      tNPlus_two_le_of_le (by norm_num) (by norm_num) hsq_ge_25
    have hb4 : tNPlus 2 1 (Real.sqrt (1 / 3)) (2 / 5) ≤
        (58 / 100 - 2 / 5) / ((2 / 5) * (1 - (2 / 5) ^ 2)) := by
      refine le_trans (tNPlus_two_le_of_le (by norm_num) hsq_ge_25 le_rfl) ?_
      exact div_le_div_of_nonneg_right (by linarith only [hsq_hi]) (by norm_num)
    have hp1_ub : (1 / (1 / 5 : ℝ)) * tNPlus 2 1 (Real.sqrt (1 / 3)) (1 / 25) ≤ 21 := by
      rw [hsplit]
      have hnum : (1 / (1 / 5 : ℝ)) * ((1 / 12 - 1 / 25) / ((1 / 25) * (1 - (1 / 25) ^ 2)) +
          (1 / 5 - 1 / 12) / ((1 / 12) * (1 - (1 / 12) ^ 2)) +
          (2 / 5 - 1 / 5) / ((1 / 5) * (1 - (1 / 5) ^ 2)) +
          (58 / 100 - 2 / 5) / ((2 / 5) * (1 - (2 / 5) ^ 2))) ≤ 21 := by norm_num
      linarith only [hb1, hb2, hb3, hb4, hnum]
    have hceil_ub : (⌈(Real.sqrt (1 / 3) - 1 / 25) /
        ((1 / 5 : ℝ) * (1 / 25) ^ (2 - 1) * (1 - 1 / 3) * 1)⌉ : ℝ) ≤ 102 := by
      have harg_le : (Real.sqrt (1 / 3) - 1 / 25) /
          ((1 / 5 : ℝ) * (1 / 25) ^ (2 - 1) * (1 - 1 / 3) * 1) ≤ 102 := by
        rw [pow_one, div_le_iff₀ (by norm_num)]; linarith only [hsq_hi]
      exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast harg_le)
    have hp2_ub : (Real.log ((1 : ℝ) ^ ((1 : ℝ) / 2) / (1 / 16)) -
        |Real.log (1 - Real.sqrt (1 / 3))|) /
        |Real.log (1 - (1 / 5 : ℝ) * 2 * (1 / 3) * (1 : ℝ) ^ (2 - 2 / (2 : ℝ)))| ≤ 15 := by
      rw [Real.one_rpow, Real.one_rpow,
        show (1 : ℝ) / (1 / 16 : ℝ) = 16 by norm_num,
        show (1 : ℝ) - (1 / 5 : ℝ) * 2 * (1 / 3) * 1 = 13 / 15 by norm_num]
      exact hphase2_ub
    dsimp only [k]; linarith only [hp1_ub, hceil_ub, hp2_ub]
  have ht0_le : t0Threshold (by omega : 0 < 1)
      (fun j : Fin 1 ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ) := by
    rw [t0Threshold_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton]
    simp_rw [hmu0_le]
    have hhead_le : t2Id 1 (1 / 2) α η ≤ t2Id 1 (Real.sqrt 1 / 8 * ε) α η := by
      refine t2Id_antitone_eps (by norm_num [η]) zero_lt_one (by norm_num [η]) (by norm_num [ε]) ?_
      norm_num [ε]
    rw [max_eq_right hhead_le, t2Id_def]
    have hA_ub : 1 / (2 * η * 1) * (Real.log (1 / α ^ 2 - 1) - Real.log 2) ≤ 16 := by
      have hdiv : Real.log (1 / α ^ 2 - 1) - Real.log 2 = Real.log 312 := by
        rw [show 1 / α ^ 2 - 1 = (624 : ℝ) by dsimp only [α]; norm_num,
          ← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      have h312 : Real.log 312 < 9 * Real.log 2 := by
        have hlt := Real.log_lt_log (by norm_num) (show (312 : ℝ) < 2 ^ 9 by norm_num)
        rwa [Real.log_pow] at hlt
      have hlog2_hi : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
      rw [hdiv]; dsimp only [η]; nlinarith only [h312, hlog2_hi]
    have hB_ub : (⌈Real.sqrt (1 / 3) * (1 / α)⌉ : ℝ) ≤ 15 := by
      have harg : Real.sqrt (1 / 3) * (1 / α) ≤ 15 := by dsimp only [α]; linarith only [hsq_hi]
      exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast harg)
    have hC_ub : (Real.log (Real.sqrt 1 / (Real.sqrt 1 / 8 * ε)) -
        |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - 2 * η * 1 / 3)| ≤ 15 := by
      rw [Real.sqrt_one, show (1 : ℝ) / (1 / 8 * ε) = 16 by norm_num [ε],
        show 1 - 2 * η * 1 / 3 = (13 / 15 : ℝ) by norm_num [η]]
      exact hphase2_ub
    dsimp only [k]; linarith only [hA_ub, hB_ub, hC_ub]
  have ht1_ge : (k : ℝ) ≤ t1Threshold (max (sortedEig hWtilde 1) 0) ε' α η := by
    rw [hmu1_eq, t1Threshold_def]
    have hdiv : Real.log ((1 / 50 : ℝ) / α ^ 2 - 1) - Real.log (1 / ε' - 1) =
        Real.log (23 / 6) := by
      rw [show (1 / 50 : ℝ) / α ^ 2 - 1 = 23 / 2 by norm_num [α],
        show 1 / ε' - 1 = (3 : ℝ) by norm_num [ε'],
        ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlog23 : 6 / 5 < Real.log (23 / 6 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num),
        ← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show 5 ≠ 0 by omega),
        ← Real.exp_nat_mul]
      have hpow6 : Real.exp ((5 : ℕ) * (6 / 5 : ℝ)) = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt6 : (Real.exp 1) ^ 6 < (2719 / 1000 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by omega)
      rw [hpow6]; norm_num at hlt6 ⊢; linarith only [hlt6]
    rw [hdiv]; dsimp only [η, k]; nlinarith only [hlog23]
  have ht1N_ge : (k : ℝ) ≤ t1ThresholdN 2 (max (sortedEig hWtilde 1) 0) ε' α η := by
    rw [hmu1_eq, t1ThresholdN_two_eq (by norm_num [α]) (by norm_num [ε']) (by norm_num [ε'])
      (by norm_num [α, ε']), ← hmu1_eq]
    exact ht1_ge
  have hfilt : L' = 2 := by
    have hset : Finset.univ.filter (fun i : Fin 8 ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0) =
        {0, 1} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, hmu]
      fin_cases i <;> norm_num [α, ε', muVec]
    dsimp only [L']; rw [hset]; decide
  have hrWtilde : rWtildeL = 1 := by
    dsimp only [rWtildeL]
    rw [nuclearEffectiveRank_posPart_rankLTrunc (n := 8) (L := 1) le_rfl (by omega) hWtilde]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h0' : ∀ p, max (sortedEig hWtilde ⟨0, p⟩) 0 = 1 := fun _ ↦ hmu0_eq
    rw [hmu0_le _, h0' _]; norm_num
  have hrWhat : nuclearEffectiveRank (rankLTrunc hWhat 1) = 1 := by
    rw [nuclearEffectiveRank_rankLTrunc (n := 8) (L := 1) le_rfl (by omega) hWhat hnonneg]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hlam0_le : sortedEig hWhat (Fin.castLE (by omega) (0 : Fin 1)) = 16 := by
      rw [hlam]; rfl
    have hlam0_nat : ∀ p, sortedEig hWhat ⟨0, p⟩ = 16 := fun _ ↦ by rw [hlam]; rfl
    rw [hlam0_le, hlam0_nat _]; norm_num
  let d : Fin 8 → ℝ := fun i ↦ scalarRec 2 α η (sortedEig hWtilde i) k
  have hd0_le : 0 ≤ d 0 ∧ d 0 ≤ 1 := by
    have hinv := scalarRec_mem_Icc_of_gt (N := 2) (α := α) (η := η) (μ := 1)
      le_rfl (by norm_num [α]) (by norm_num [α]) (by norm_num [η]) (by norm_num [η]) k
    have hd0_eq : d 0 = scalarRec 2 α η 1 k := by
      dsimp only [d]; rw [hmu, show muVec 0 = 1 by norm_num [muVec]]
    have ha := hinv.1; dsimp only [α] at ha
    have hb := hinv.2.2; rw [Real.one_rpow] at hb
    rw [hd0_eq]; exact ⟨by linarith only [ha], hb⟩
  have hd1_le : 0 ≤ d 1 ∧ d 1 ≤ (1 / 50 : ℝ) ^ ((1 : ℝ) / 2) := by
    have hinv := scalarRec_mem_Icc_of_gt (N := 2) (α := α) (η := η) (μ := 1 / 50)
      le_rfl (by norm_num [α]) (by norm_num [α]) (by norm_num [η]) (by norm_num [η]) k
    have hd1_eq : d 1 = scalarRec 2 α η (1 / 50) k := by
      dsimp only [d]; rw [hmu, show muVec 1 = 1 / 50 by norm_num [muVec]]
    have ha := hinv.1; dsimp only [α] at ha
    have hb := hinv.2.2; push_cast at hb
    rw [hd1_eq]; exact ⟨by linarith only [ha], hb⟩
  have hd0_sq : (d 0) ^ 2 ≤ 1 := by nlinarith only [hd0_le.1, hd0_le.2]
  have hd1_sq : (d 1) ^ 2 ≤ 1 := by
    have hsq1 : (d 1) ^ 2 ≤ ((1 / 50 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ hd1_le.1 hd1_le.2 2
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)] at hsq1
    linarith only [hsq1]
  have hd_neg_lb : ∀ m : ℕ, (2 : ℝ) ^ m * (1 / 25) ≤ |scalarRec 2 α η (-15) m| := by
    intro m
    induction m with
    | zero => rw [scalarRec_zero, pow_zero, one_mul, abs_of_pos (by norm_num [α])]
    | succ m ih =>
      set x := scalarRec 2 α η (-15) m
      have hrec : scalarRec 2 α η (-15) (m + 1) = -x * (2 + x ^ 2 / 5) := by
        rw [scalarRec_succ]; dsimp only [x, η]; norm_num; ring
      have h2_nn : 0 ≤ 2 + x ^ 2 / 5 := by positivity
      rw [hrec, abs_mul, abs_neg, abs_of_nonneg h2_nn, pow_succ', mul_assoc]
      calc
        (2 : ℝ) * ((2 : ℝ) ^ m * (1 / 25)) ≤ 2 * |x| := by linarith only [ih]
        _ ≤ |x| * (2 + x ^ 2 / 5) := by nlinarith only [abs_nonneg x, sq_nonneg x]
  let dneg := scalarRec 2 α η (-15) k
  have hdneg_gt : (1 : ℝ) < dneg ^ 2 := by
    have hpow : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by decide : 7 ≤ k)
    have hlb : (2 : ℝ) ^ 7 * (1 / 25) ≤ |dneg| :=
      le_trans (by linarith only [hpow]) (hd_neg_lb k)
    have hgt1 : 1 < |dneg| := by linarith only [hlb]
    nlinarith only [hgt1, sq_abs dneg]
  have hd_tail : ∀ i : Fin 8, 2 ≤ i.1 → d i = dneg := fun i hi ↦ by
    have hmu_i : muVec i = -15 := by
      rcases i with ⟨idx, hidx⟩
      interval_cases idx <;> first | omega | norm_num [muVec]
    dsimp only [d, dneg]; rw [hmu, hmu_i]
  have hd_le_dneg : ∀ i : Fin 8, (d i) ^ 2 ≤ dneg ^ 2 := fun i ↦ by
    rcases Nat.lt_or_ge i.1 2 with hi | hi
    · rcases i with ⟨idx, hidx⟩
      interval_cases idx
      · exact le_trans hd0_sq hdneg_gt.le
      · exact le_trans hd1_sq hdneg_gt.le
    · rw [hd_tail i hi]
  have hW_prod :
      dmfProdTraj 2 8 α η (What + E) k =
        eigMatrix hWtilde * Matrix.diagonal (fun i : Fin 8 ↦ (d i) ^ 2) * (eigMatrix hWtilde)ᵀ :=
    lemma_dp_dynamics_prod 2 8 α η hWtilde k
  have hspec_W : Matrix.spectralNorm (dmfProdTraj 2 8 α η (What + E) k) = dneg ^ 2 := by
    have hVorth : (eigMatrix hWtilde).IsOrthonormalCols := eigMatrix_isOrthonormalCols hWtilde
    rw [hW_prod, hVorth.spectralNorm_mul_transpose_right, hVorth.spectralNorm_mul_left]
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (sq_nonneg dneg)]
      intro i; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hd_le_dneg i
    · have h2 := norm_le_pi_norm (fun i : Fin 8 ↦ (d i) ^ 2) 2
      have hd2 : d 2 = dneg := hd_tail 2 (by decide)
      rwa [Real.norm_eq_abs, hd2, abs_of_nonneg (sq_nonneg _)] at h2
  have hnuc_W :
      6 * dneg ^ 2 ≤
        TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ (Fin 8))
          (EuclideanSpace ℝ (Fin 8)) (dmfProdTraj 2 8 α η (What + E) k).toEuclideanLin := by
    rw [hW_prod, nuclearNorm_conj_diagonal (eigMatrix_transpose_mul_self hWtilde)
      (fun i ↦ sq_nonneg (d i)), Fin.sum_univ_eight]
    rw [hd_tail 2 (by decide), hd_tail 3 (by decide), hd_tail 4 (by decide),
      hd_tail 5 (by decide), hd_tail 6 (by decide), hd_tail 7 (by decide)]
    linarith only [sq_nonneg (d 0), sq_nonneg (d 1)]
  have hr_pos : 0 < dneg ^ 2 := lt_trans zero_lt_one hdneg_gt
  have hr_ge6 : (6 : ℝ) ≤ nuclearEffectiveRank (dmfProdTraj 2 8 α η (What + E) k) := by
    rw [nuclearEffectiveRank_def, hspec_W, le_div_iff₀ hr_pos]
    exact hnuc_W
  refine ⟨hnonneg, by rw [hlam]; norm_num [lamVec], by rw [hmu1_eq]; norm_num,
    by norm_num [ε], by rw [hc2]; norm_num [ε'], by norm_num [α],
    by rw [hmu1_eq]; norm_num [α, ε'], by norm_num [η], ?_, htN0_le, ht1N_ge, ht0_le, ht1_ge, ?_⟩
  · rw [hmu0_eq]; norm_num [α, η]
  · dsimp only [mu0, muL, lam0]
    rw [hrWhat, hrWtilde, hEn, hfilt, hc2, hmu0_eq, hmu1_eq]
    have hlam0_eq : sortedEig hWhat 0 = 16 := by rw [hlam]; norm_num [lamVec]
    rw [hlam0_eq]
    have hrhs : 2 * (1 : ℝ) * (15 / 16) + ε * 1 +
        (2 * ((2 : ℝ) - 1) / (1 / 3)) * ((1 / 50 : ℝ) / 1) * ε' +
        ((8 : ℝ) - 2) * (2 * α ^ 2 / (ε' * 1)) < 5 := by
      norm_num [ε, ε', α]
    have hnn : 0 ≤ nuclearEffectiveRank (dmfProdTraj 2 8 α η (What + E) k) - 1 :=
      sub_nonneg.mpr (le_trans (by norm_num) hr_ge6)
    have hdiff_ge : (5 : ℝ) ≤ |1 - nuclearEffectiveRank (dmfProdTraj 2 8 α η (What + E) k)| := by
      rw [abs_sub_comm, abs_of_nonneg hnn]
      linarith only [hr_ge6]
    exact lt_of_lt_of_le hrhs hdiff_ge

/-! ### 6. Note 6: Strict `<` on `|T̃_1 - T_1|` in `main_ACHA.tex` line 972 -/

/-- Note 6 (`main_ACHA.tex` Theorem 5.2, line 972): the printed strict inequality
`|T̃_1 - T_1| < RHS_1` fails when `E = 0`, where both sides equal `0`, even when all standing
hypotheses of `thm_noise_ib_time` (including `0 < (2/3) η (λ_{L+1} + ‖E‖) < 1`, `T_0 < T_1`, and
`T̃_0 < T̃_1`) hold simultaneously. -/
theorem erratum6_thm_noise_ib_time_zero_E :
    let What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := 0
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hE : E.IsHermitian := Matrix.isHermitian_zero
    let hWtilde : (What + E).IsHermitian := hWhat.add hE
    let ε : ℝ := 1 / 2
    let ε' : ℝ := 1 / 4
    let α : ℝ := 1 / 20
    let η : ℝ := 1 / 100
    let En := Matrix.spectralNorm E
    let lamNext := sortedEig hWhat 1
    let muNext := max (sortedEig hWtilde 1) 0
    let T0 := t0Threshold (by omega : 0 < 1)
      (fun j : Fin 1 ↦ sortedEig hWhat (Fin.castLE (by omega) j)) ε α η
    let T1 := t1Threshold lamNext ε' α η
    let T0tilde := t0Threshold (by omega : 0 < 1)
      (fun j : Fin 1 ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η
    let T1tilde := t1Threshold muNext ε' α η
    (∀ i, 0 ≤ sortedEig hWhat i) ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε' ∈ Set.Ioo (0 : ℝ) (1 / 3) ∧
      0 < α ∧
      0 < η ∧
      1 ≤ sortedEig hWhat 0 ∧
      2 * (Real.exp 1 + 1) * α ^ 2 ≤ sortedEig hWhat 0 ∧
      α ^ 2 < ε' * sortedEig hWhat 1 ∧
      η < 1 / (4 * max 1 (sortedEig hWhat 0)) ∧
      (∀ l : Fin (1 - 1),
        (1 / kappaBound ε η (sortedEig hWhat ⟨l.1 + 1, by omega⟩)
            (sortedEig hWhat ⟨l.1, by omega⟩)) *
          (bFun α (sortedEig hWhat ⟨l.1, by omega⟩) -
            bFun α (sortedEig hWhat ⟨l.1 + 1, by omega⟩)) ≤
            sortedEig hWhat ⟨l.1, by omega⟩ - sortedEig hWhat ⟨l.1 + 1, by omega⟩) ∧
      1 ≤ max (sortedEig hWtilde 0) 0 ∧
      2 * (Real.exp 1 + 1) * α ^ 2 ≤ max (sortedEig hWtilde 0) 0 ∧
      α ^ 2 < ε' * max (sortedEig hWtilde 1) 0 ∧
      η < 1 / (4 * max 1 (max (sortedEig hWtilde 0) 0)) ∧
      (∀ l : Fin (1 - 1),
        (1 / kappaBound ε η (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)
            (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0)) *
          (bFun α (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0) -
            bFun α (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)) ≤
            max (sortedEig hWtilde ⟨l.1, by omega⟩) 0 -
              max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0) ∧
      α ^ 2 < sortedEig hWhat 1 - En ∧
      0 < (2 / 3 : ℝ) * η * (lamNext + En) ∧
      (2 / 3 : ℝ) * η * (lamNext + En) < 1 ∧
      T0 < T1 ∧
      T0tilde < T1tilde ∧
      ¬ (|T1tilde - T1| < (En / (2 * η * (lamNext - En))) *
          (1 / (lamNext - En - α ^ 2) + |hFun α lamNext - Real.log (1 / ε' - 1)| / lamNext)) := by
  intro What E hWhat hE hWtilde ε ε' α η En lamNext muNext T0 T1 T0tilde T1tilde
  have hlam : sortedEig hWhat = ![10, 1] := funext (sortedEig_diag2 (by norm_num) hWhat)
  have hW_eq : What + E = What := by simp [E]
  have hmu : sortedEig hWtilde = ![10, 1] :=
    (sortedEig_congr hWtilde hWhat hW_eq).trans hlam
  have hnonneg : ∀ i, 0 ≤ sortedEig hWhat i := fun i ↦ by rw [hlam]; fin_cases i <;> norm_num
  have hEn : En = 0 := by dsimp only [En]; simp [E]
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_hi : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hk_hi : kEps ε < 48 / 25 := kEps_half_bounds.2
  have hT0_lt : T0 < 105 := by
    dsimp only [T0]
    rw [t0Threshold_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton]
    have h0_eq : ∀ j : Fin 1, sortedEig hWhat (Fin.castLE (by omega) j) = 10 := fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0; rw [hlam]; rfl
    simp_rw [h0_eq]
    have hhead_le : t2Id 10 (10 / 2) α η ≤ t2Id 10 (Real.sqrt 10 / 8 * ε) α η := by
      refine t2Id_antitone_eps (by norm_num [η]) (by norm_num) (by norm_num [η]) (by positivity) ?_
      have hsq10 : Real.sqrt 10 ≤ 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by norm_num)
      dsimp only [ε]; linarith only [hsq10]
    rw [max_eq_right hhead_le, t2Id_def]
    have hA_ub : 1 / (2 * η * 10) * (Real.log (10 / α ^ 2 - 1) - Real.log 2) < 39 := by
      have hdiv : Real.log (10 / α ^ 2 - 1) - Real.log 2 = Real.log (3999 / 2) := by
        rw [show (10 : ℝ) / α ^ 2 - 1 = 3999 by norm_num [α],
          ← Real.log_div (by norm_num) (by norm_num)]
      have hlt2048 : Real.log (3999 / 2 : ℝ) < 11 * Real.log 2 := by
        have h1 := Real.log_lt_log (by norm_num) (show (3999 / 2 : ℝ) < 2 ^ 11 by norm_num)
        rwa [Real.log_pow] at h1
      rw [hdiv]; dsimp only [η]; nlinarith only [hlt2048, hlog2_hi]
    have hB_ub : (⌈Real.sqrt (10 / 3) * (1 / α)⌉ : ℝ) ≤ 37 := by
      have hle : Real.sqrt (10 / 3) * (1 / α) ≤ 37 := by
        have hsq : Real.sqrt (10 / 3) * 20 ≤ 37 := by
          rw [show (37 : ℝ) = Real.sqrt (37 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
            show (20 : ℝ) = Real.sqrt (20 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by norm_num)
        simpa [α] using hsq
      exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast hle)
    have hC_ub : (Real.log (Real.sqrt 10 / (Real.sqrt 10 / 8 * ε)) -
        |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - 2 * η * 10 / 3)| < 29 := by
      have hsq10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hnum_eq : Real.log (Real.sqrt 10 / (Real.sqrt 10 / 8 * ε)) -
          |Real.log (1 - Real.sqrt (1 / 3))| = kEps ε := by
        rw [kEps_def, show Real.sqrt 10 / (Real.sqrt 10 / 8 * ε) = 8 / ε by field_simp [hsq10]]
      have hden_ge : 1 / 15 ≤ |Real.log (1 - 2 * η * 10 / 3)| := by
        simpa [show 1 - 2 * η * 10 / 3 = (1 : ℝ) - 1 / 15 by norm_num [η]] using
          abs_log_one_sub_ge (r := (1 / 15 : ℝ)) (by norm_num) (by norm_num)
      rw [hnum_eq]
      calc
        kEps ε / |Real.log (1 - 2 * η * 10 / 3)|
            < (48 / 25) / (1 / 15) := by
              rw [div_lt_div_iff₀ (by linarith only [hden_ge]) (by norm_num)]
              nlinarith only [hk_hi, hden_ge]
        _ = 144 / 5 := by norm_num
        _ < 29 := by norm_num
    linarith only [hA_ub, hB_ub, hC_ub]
  have hT1_gt : 240 < T1 := by
    have hlog2_lo : 693 / 1000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    dsimp only [T1, lamNext]
    rw [show sortedEig hWhat 1 = 1 by rw [hlam]; rfl, t1Threshold_def]
    have hdiv : Real.log (1 / α ^ 2 - 1) - Real.log (1 / ε' - 1) = Real.log 133 := by
      rw [show (1 : ℝ) / α ^ 2 - 1 = 399 by norm_num [α],
        show (1 : ℝ) / ε' - 1 = 3 by norm_num [ε'], ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have h133 : 7 * Real.log 2 < Real.log 133 := by
      have h1 := Real.log_lt_log (by positivity) (show (2 ^ 7 : ℝ) < 133 by norm_num)
      rwa [Real.log_pow] at h1
    rw [hdiv]; dsimp only [η]; nlinarith only [h133, hlog2_lo]
  have hT0tilde_eq : T0tilde = T0 := by
    dsimp only [T0tilde, T0]
    have hfun_eq : (fun j : Fin 1 ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) =
        (fun j : Fin 1 ↦ sortedEig hWhat (Fin.castLE (by omega) j)) := by
      funext j; rw [hlam, hmu]; fin_cases j; norm_num
    rw [hfun_eq]
  have hT1tilde_eq : T1tilde = T1 := by
    dsimp only [T1tilde, T1, muNext, lamNext]
    rw [show max (sortedEig hWtilde 1) 0 = sortedEig hWhat 1 by rw [hlam, hmu]; norm_num]
  refine ⟨hnonneg, by norm_num [ε], by norm_num [ε'], by norm_num [α], by norm_num [η],
    by rw [hlam]; norm_num,
    by rw [hlam]; dsimp only [α]; change _ ≤ (10 : ℝ); nlinarith only [hexp_lt],
    by rw [hlam]; norm_num [α, ε'], by rw [hlam]; norm_num [η], fun l ↦ Fin.elim0 l,
    by rw [hmu]; norm_num,
    by rw [hmu]; change 2 * (Real.exp 1 + 1) * α ^ 2 ≤ max (10 : ℝ) 0
       rw [max_eq_left (by norm_num)]; dsimp only [α]; nlinarith only [hexp_lt],
    by rw [hmu]; norm_num [α, ε'], by rw [hmu]; norm_num [η], fun l ↦ Fin.elim0 l,
    by rw [hlam, hEn]; norm_num [α],
    by dsimp only [lamNext]; rw [hlam, hEn]; norm_num [η],
    by dsimp only [lamNext]; rw [hlam, hEn]; norm_num [η],
    lt_trans hT0_lt (lt_trans (by norm_num) hT1_gt),
    by rw [hT0tilde_eq, hT1tilde_eq]; exact lt_trans hT0_lt (lt_trans (by norm_num) hT1_gt), ?_⟩
  rw [hEn, hT1tilde_eq]
  simp

/-! ### 7. Note 7: Cutoff Index `(λ̃_L)_+` vs `(λ̃_{L+1})_+` (`main_ACHA.tex` line 843) -/

private lemma sortedEig_diag3 {a b c : ℝ} (hba : b ≤ a) (hcb : c ≤ b)
    (hD : (Matrix.diagonal ![a, b, c]).IsHermitian) (i : Fin 3) :
    sortedEig hD i = ![a, b, c] i := by
  refine sortedEig_diagonal_of_antitone (fun j k hjk ↦ ?_) hD i
  fin_cases j <;> fin_cases k <;>
    first | exact absurd hjk (by decide) | exact le_rfl | exact hba | exact hcb |
      exact le_trans hcb hba

/-- Note 7a (`main_ACHA.tex` Theorem 5.1, line 843): when `L = 1` satisfies `(λ̃_1)_+ > 0` and
`α^2 < ε' (λ̃_1)_+` alongside `1 ≤ L ≤ n`, `(λ̃_{L+1})_+` can still vanish (`(λ̃_2)_+ = 0`),
making the `(λ̃_{L+1})_+` denominator in `T̃_1` (`eq:tilde_T01`) and `eq:simp-bound-setting`
singular (`What = diag(4, 1, 0)`, `E = diag(0, -1, 0)`). -/
theorem erratum7a_thm_gd_dp_ib_tail_zero :
    let What : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 1, 0]
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, -1, 0]
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hE : E.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian := hWhat.add hE
    let ε : ℝ := 1 / 2
    let ε' : ℝ := 1 / 4
    let α : ℝ := 1 / 2
    let η : ℝ := 1 / 20
    (∀ i, 0 ≤ sortedEig hWhat i) ∧
      (1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3) ∧
      0 < max (sortedEig hWtilde 0) 0 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε' ∈ Set.Ioo (0 : ℝ) (cConst 2) ∧
      0 < α ∧
      α ^ 2 < ε' * max (sortedEig hWtilde 0) 0 ∧
      0 < η ∧
      η < 1 / ((3 * (2 : ℝ) - 2) *
        max (α ^ (2 - 2)) ((max (sortedEig hWtilde 0) 0) ^ (2 - 2 / (2 : ℝ)))) ∧
      max (sortedEig hWtilde 1) 0 = 0 ∧
      ¬ (0 < max (sortedEig hWtilde 1) 0) := by
  intro What E hWhat hE hWtilde ε ε' α η
  have hlam : sortedEig hWhat = ![4, 1, 0] :=
    funext (sortedEig_diag3 (by norm_num) (by norm_num) hWhat)
  have hWtilde_eq : What + E = Matrix.diagonal ![4, 0, 0] := by
    rw [diag_add_diag]; congr 1; ext i; fin_cases i <;> norm_num
  have hmu : sortedEig hWtilde = ![4, 0, 0] := by
    have hD : (Matrix.diagonal ![4, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := by
      rw [← hWtilde_eq]; exact hWtilde
    ext i; rw [congrFun (sortedEig_congr hWtilde hD hWtilde_eq) i]
    exact sortedEig_diag3 (by norm_num) (by norm_num) hD i
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hmu0 : max (sortedEig hWtilde 0) 0 = 4 := by rw [hmu]; norm_num
  have hmu1 : max (sortedEig hWtilde 1) 0 = 0 := by rw [hmu]; norm_num
  refine ⟨fun i ↦ by rw [hlam]; fin_cases i <;> norm_num, by decide, ?_, by norm_num [ε],
    by rw [hc2]; norm_num [ε'], by norm_num [α], ?_, by norm_num [η], ?_, hmu1, ?_⟩
  · rw [hmu0]; norm_num
  · rw [hmu0]; norm_num [α, ε']
  · rw [hmu0]; norm_num [α, η]
  · rw [hmu1]; norm_num

/-- Note 7b (`main_ACHA.tex` Theorem 5.1, line 843, and Theorem 5.3, line 1168): even when
`0 < (λ̃_{L+1})_+` and `0 < δ_s`, `(λ̃_L)_+ > 0` and `α^N < ε' (λ̃_L)_+` permit
`(λ̃_{L+1})_+ < α^N` (`What = diag(4, 1/2, 0)`, `E = 0`, `α = 3/4`), making
`ln((λ̃_{L+1})_+ / α^2 - 1)` in `T̃_1` evaluate at `-1/9 < 0` and falsifying `α^N < ε' (λ̃_{L+1})_+`
used in `main_ACHA.tex:1168`. -/
theorem erratum7b_thm_gd_dp_ib_alpha_tail :
    let What : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 1 / 2, 0]
    let E : Matrix (Fin 3) (Fin 3) ℝ := 0
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hE : E.IsHermitian := Matrix.isHermitian_zero
    let hWtilde : (What + E).IsHermitian := hWhat.add hE
    let ε : ℝ := 1 / 2
    let ε' : ℝ := 1 / 4
    let α : ℝ := 3 / 4
    let η : ℝ := 1 / 20
    (∀ i, 0 ≤ sortedEig hWhat i) ∧
      0 < spectralGap (sortedEig hWhat) ∧
      (1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3) ∧
      0 < max (sortedEig hWtilde 0) 0 ∧
      0 < max (sortedEig hWtilde 1) 0 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε' ∈ Set.Ioo (0 : ℝ) (cConst 2) ∧
      0 < α ∧
      α ^ 2 < ε' * max (sortedEig hWtilde 0) 0 ∧
      0 < η ∧
      η < 1 / ((3 * (2 : ℝ) - 2) *
        max (α ^ (2 - 2)) ((max (sortedEig hWtilde 0) 0) ^ (2 - 2 / (2 : ℝ)))) ∧
      max (sortedEig hWtilde 1) 0 / α ^ 2 - 1 < 0 ∧
      ¬ (α ^ 2 < ε' * max (sortedEig hWtilde 1) 0) := by
  intro What E hWhat hE hWtilde ε ε' α η
  have hlam : sortedEig hWhat = ![4, 1 / 2, 0] :=
    funext (sortedEig_diag3 (by norm_num) (by norm_num) hWhat)
  have hW_eq : What + E = What := by simp [E]
  have hmu : sortedEig hWtilde = ![4, 1 / 2, 0] :=
    (sortedEig_congr hWtilde hWhat hW_eq).trans hlam
  have hgap : 0 < spectralGap (sortedEig hWhat) := by
    rw [hlam, spectralGap_def]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (le_csInf ⟨7 / 2, 0, 1, by decide, by norm_num⟩ ?_)
    rintro r ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hmu0 : max (sortedEig hWtilde 0) 0 = 4 := by rw [hmu]; norm_num
  have hmu1 : max (sortedEig hWtilde 1) 0 = 1 / 2 := by rw [hmu]; norm_num
  refine ⟨fun i ↦ by rw [hlam]; fin_cases i <;> norm_num, hgap, by decide, ?_, ?_,
    by norm_num [ε], by rw [hc2]; norm_num [ε'], by norm_num [α], ?_, by norm_num [η], ?_, ?_, ?_⟩
  · rw [hmu0]; norm_num
  · rw [hmu1]; norm_num
  · rw [hmu0]; norm_num [α, ε']
  · rw [hmu0]; norm_num [α, η]
  · rw [hmu1]; norm_num [α]
  · rw [hmu1]; norm_num [α, ε']

end Papers.arxiv_2605_28613
