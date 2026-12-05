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

public import Papers.arxiv_2605_28613.Stability
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples: Spectral Intervals and Convergence (`arXiv:2605.28613v2`)

Formalizes explicit counterexamples for Formalization notes 1–2 in
`main_ACHA.tex` (companion modules: `ErrataConvergenceWitnesses`
for notes 3–4, `ErrataStabilityWitnesses` for notes 5–7; documented in
`Papers/arxiv_2605_28613/README.md` under `## Formalization Notes`):

1. **Note 1 (`main_ACHA.tex`, `thm:spectral-time`, lines 460, 465, 481, 487)**:
   - `1a`: `- 3 K_ε` sign in `alphaStar` / `etaStar` (`thm_spectral_time_gap_counterexample`,
     `thm_spectral_time_gap_matrix_counterexample`).
   - `1b`: Swapped `κ(λ_ℓ, λ_{ℓ+1})` argument order in Theorem 3.6 Part 1 `eq:x_gap3`
     (`erratum1b_lemma_suff_decay_gap_order`; `v2` fixed `lemma:suff_decay_gap` at line 422).
2. **Note 2 (`main_ACHA.tex` Lemma 4.2, `lemma:convergence`, lines 583, 590, 595, 596)**:
   - `2a`: Missing `|·|` around `α - λ̃` for `N = 1` (`erratum2a_lemma_convergence_N1_abs`).
   - `2b`: Insufficient `η < α^{-2N+2}` for `λ̃ < 0 < |λ̃|^{1/N} ≤ α`
     (`erratum2b_lemma_convergence_neg_stepSize`).
   - `2c`: Missing `- 1` in `(min(λ̃_+, λ_+))^{1/N}` (`erratum2c_lemma_convergence_limit_exponent`).
   - `2d`: Lower endpoint `λ_+^{1/N} - ‖E‖` vs `(max(λ_+ - ‖E‖, 0))^{1/N}`
     (`erratum2d_lemma_convergence_lower_endpoint`).
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### Shared Diagonal-Matrix and Analytic Bounds for Errata Counterexamples -/

/-- Sorted eigenvalue of a `1 × 1` diagonal matrix. -/
theorem sortedEig_diag1 {a : ℝ} (hD : (Matrix.diagonal ![a]).IsHermitian) :
    sortedEig hD 0 = a :=
  sortedEig_diagonal_of_antitone (fun i j _ ↦ by fin_cases i; fin_cases j; rfl) hD 0

/-- Sorted eigenvalues of an antitone `2 × 2` diagonal matrix. -/
theorem sortedEig_diag2 {a b : ℝ} (hba : b ≤ a)
    (hD : (Matrix.diagonal ![a, b]).IsHermitian) (i : Fin 2) :
    sortedEig hD i = ![a, b] i := by
  refine sortedEig_diagonal_of_antitone (fun j k hjk ↦ ?_) hD i
  fin_cases j <;> fin_cases k
  · exact le_rfl
  · exact hba
  · exact absurd hjk (by decide)
  · exact le_rfl

/-- Sum of two diagonal matrices as a diagonal matrix. -/
theorem diag_add_diag {n : ℕ} (a b : Fin n → ℝ) :
    Matrix.diagonal a + Matrix.diagonal b = Matrix.diagonal (fun i ↦ a i + b i) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Spectral norm of a `1 × 1` diagonal matrix. -/
theorem spectralNorm_diag1 (x : ℝ) :
    Matrix.spectralNorm (Matrix.diagonal ![x]) = |x| := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg x)).mpr fun i ↦ by
    fin_cases i; simp [Real.norm_eq_abs]) ?_
  simpa [Real.norm_eq_abs] using norm_le_pi_norm ![x] 0

/-- Spectral norm of an antitone nonnegative `2 × 2` diagonal matrix. -/
theorem spectralNorm_diag2 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Matrix.spectralNorm (Matrix.diagonal ![a, b]) = a := by
  have ha : 0 ≤ a := le_trans hb hba
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ by
    fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, hba]) ?_
  simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0

/-- Spectral gap of a strictly decreasing pair `![a, b]`. -/
theorem spectralGap_diag2 {a b : ℝ} (hba : b < a) :
    spectralGap ![a, b] = a - b := by
  rw [spectralGap_def]
  have hset : {r : ℝ | ∃ (i j : Fin 2), i ≠ j ∧ r = |![a, b] i - ![a, b] j|} = {a - b} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact abs_of_pos (sub_pos.mpr hba)
      · dsimp; rw [abs_of_neg (sub_neg.mpr hba), neg_sub]
      · exact absurd rfl hij
    · rintro rfl; exact ⟨0, 1, by decide, by simp [abs_of_pos (sub_pos.mpr hba)]⟩
  rw [hset, csInf_singleton]

/-- Elementary lower bound `r ≤ |log (1 - r)|` for `0 < r < 1`. -/
theorem abs_log_one_sub_ge {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    r ≤ |Real.log (1 - r)| := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  rw [abs_of_neg (Real.log_neg h1r (by linarith))]
  linarith [Real.log_le_sub_one_of_pos h1r]

/-- Explicit numeric bounds on `|log (1 - √(1/3))|`. -/
theorem abs_log_one_sub_sqrt_third_bounds :
    (6 / 7 : ℝ) < |Real.log (1 - Real.sqrt (1 / 3))| ∧
      |Real.log (1 - Real.sqrt (1 / 3))| < 7 / 8 := by
  have hsq_lo : 577 / 1000 < Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 577 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_hi : Real.sqrt (1 / 3) < 58 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 58 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 - Real.sqrt (1 / 3) := by linarith
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [abs_of_neg (Real.log_neg hpos (by linarith)), ← Real.log_inv]
  constructor
  · have hinv_gt : (1000 / 423 : ℝ) < (1 - Real.sqrt (1 / 3))⁻¹ := by
      rw [show (1000 / 423 : ℝ) = (423 / 1000 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ hpos (by linarith)
    have hlog_gt : (6 / 7 : ℝ) < Real.log (1000 / 423) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num),
        ← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show 7 ≠ 0 by omega),
        ← Real.exp_nat_mul]
      have hpow6 : Real.exp ((7 : ℕ) * (6 / 7 : ℝ)) = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt6 : (Real.exp 1) ^ 6 < (2719 / 1000 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by omega)
      rw [hpow6]; norm_num at hlt6 ⊢; linarith
    exact lt_trans hlog_gt (Real.log_lt_log (by norm_num) hinv_gt)
  · have hinv_lt : (1 - Real.sqrt (1 / 3))⁻¹ < 50 / 21 := by
      rw [show (50 / 21 : ℝ) = (21 / 50 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    have hlog_lt : Real.log (50 / 21 : ℝ) < 7 / 8 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num),
        ← pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (show 8 ≠ 0 by omega),
        ← Real.exp_nat_mul]
      have hpow7 : Real.exp ((8 : ℕ) * (7 / 8 : ℝ)) = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hgt7 : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
      rw [hpow7]; norm_num at hgt7 ⊢; linarith
    exact lt_trans (Real.log_lt_log (inv_pos.mpr hpos) hinv_lt) hlog_lt

/-- Explicit numeric bounds on `kEps (1 / 2)`. -/
theorem kEps_half_bounds : (189 / 100 : ℝ) < kEps (1 / 2) ∧ kEps (1 / 2) < 48 / 25 := by
  rw [kEps_def, show (8 / (1 / 2 : ℝ)) = 2 ^ 4 by norm_num, Real.log_pow]
  push_cast
  have hlog2_lo : 693 / 1000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsqrt := abs_log_one_sub_sqrt_third_bounds
  exact ⟨by linarith, by linarith⟩

/-- Monotone rectangle lower bound for `tNPlus 2 1 b a`. -/
theorem tNPlus_two_ge_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.sqrt (1 / 3)) :
    (b - a) / (b * (1 - b ^ 2)) ≤ tNPlus 2 1 b a := by
  have hb2 : b ^ 2 ≤ 1 / 3 := by
    have h := pow_le_pow_left₀ (lt_of_lt_of_le ha hab).le hb 2
    rwa [Real.sq_sqrt (by norm_num)] at h
  have hb1 : b ^ 2 < 1 := by linarith
  have hconst : (b - a) / (b * (1 - b ^ 2)) =
      ∫ _ in a..b, (1 : ℝ) / (b * (1 - b ^ 2)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst, tNPlus_def]
  refine intervalIntegral.integral_mono_on hab continuousOn_const.intervalIntegrable
    (tNPlus_integrable ha hab hb1) fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have h1 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
  have hx_pos : 0 < x * (1 - x ^ 2) := mul_pos hx0 (by linarith)
  rw [pow_one]
  refine one_div_le_one_div_of_le hx_pos ?_
  have hbx : 0 ≤ (b - x) * (1 - (b ^ 2 + b * x + x ^ 2)) :=
    mul_nonneg (by linarith [hx.2]) (by nlinarith [hx.2, hb2])
  linarith

/-- Monotone rectangle upper bound for `tNPlus 2 1 b a`. -/
theorem tNPlus_two_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.sqrt (1 / 3)) :
    tNPlus 2 1 b a ≤ (b - a) / (a * (1 - a ^ 2)) := by
  have hb2 : b ^ 2 ≤ 1 / 3 := by
    have h := pow_le_pow_left₀ (lt_of_lt_of_le ha hab).le hb 2
    rwa [Real.sq_sqrt (by norm_num)] at h
  have ha2 : a ^ 2 ≤ 1 / 3 := le_trans (pow_le_pow_left₀ ha.le hab 2) hb2
  have hb1 : b ^ 2 < 1 := by linarith
  have hden_pos : 0 < a * (1 - a ^ 2) := mul_pos ha (by linarith)
  have hconst : (b - a) / (a * (1 - a ^ 2)) =
      ∫ _ in a..b, (1 : ℝ) / (a * (1 - a ^ 2)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [tNPlus_def, hconst]
  refine intervalIntegral.integral_mono_on hab (tNPlus_integrable ha hab hb1)
    continuousOn_const.intervalIntegrable fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
  rw [pow_one]
  refine one_div_le_one_div_of_le hden_pos ?_
  have hax : 0 ≤ (x - a) * (1 - (x ^ 2 + x * a + a ^ 2)) :=
    mul_nonneg (by linarith [hx.1]) (by nlinarith [hx.1, hx2, hb2])
  linarith

/-- Antitonicity of a `Fin 8` vector with constant tail. -/
theorem antitone_fin8_const_tail {a b c : ℝ} (hba : b ≤ a) (hcb : c ≤ b) :
    Antitone (![a, b, c, c, c, c, c, c] : Fin 8 → ℝ) := by
  have heq : (![a, b, c, c, c, c, c, c] : Fin 8 → ℝ) =
      fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  intro i j hij
  have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
  dsimp only
  split_ifs <;> first | exact le_rfl | exact hba | exact hcb | exact le_trans hcb hba | omega

/-! ### 1. Note 1: Sign of `3 K_ε` and Swapped `κ` Order in Section 3 -/

/-- Explicit counterexample to the un-repaired `- 3 K_ε` thresholds `alphaStar` / `etaStar` in
`main_ACHA.tex` `eq:alpha-bound` (line 481) and `eq:eta-bound` (line 487) (Theorem 3.6, Part 2):
for `L = 1`, `λ = (2, 1)`, `ε = 1/20`, `ε' = 1/4`, `α = 1/100`, `η = 1/1000`, all standing
hypotheses of Theorem 3.6 Part 2 hold (including `α < alphaStar` and `η < etaStar`), yet
`T_1 < T_0` (the low-rank interval is empty). -/
theorem thm_spectral_time_gap_counterexample :
    let lams : Fin 2 → ℝ := ![2, 1]
    let ε : ℝ := 1 / 20
    let ε' : ℝ := 1 / 4
    let α : ℝ := 1 / 100
    let η : ℝ := 1 / 1000
    Antitone lams ∧
      1 ≤ lams 0 ∧
      2 * (Real.exp 1 + 1) * α ^ 2 ≤ lams 0 ∧
      α ^ 2 < ε' * lams 1 ∧
      η < 1 / (4 * max 1 (lams 0)) ∧
      lams 1 < lams 0 ∧
      α < alphaStar (lams 0) (lams 1) ε ε' ∧
      η < etaStar (lams 0) (lams 1) ε ε' α ∧
      t1Threshold (lams 1) ε' α η <
        t0Threshold Nat.one_pos (fun j : Fin 1 ↦ lams j.castSucc) ε α η := by
  intro lams ε ε' α η
  have hlam0_val : lams 0 = 2 := rfl
  have hlam1_val : lams 1 = 1 := rfl
  have hanti : Antitone lams := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [lams] at hab ⊢
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hk_gt : 4 < kEps ε := by
    rw [kEps_def]
    have hlog160 : 5 < Real.log (8 / ε) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 8 / ε)]
      have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have : (Real.exp 1) ^ 5 < (27183 / 10000 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by omega)
      norm_num at this ⊢; linarith
    have habs_log : |Real.log (1 - Real.sqrt (1 / 3))| < 1 := by
      have hsq_lt5 : Real.sqrt (1 / 3) < 3 / 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hpos : 0 < 1 - Real.sqrt (1 / 3) := by linarith
      have hlt1 : 1 - Real.sqrt (1 / 3) < 1 := by
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]
      rw [abs_of_neg (Real.log_neg hpos hlt1)]
      have he1 : Real.exp (-1) < 2 / 5 := by
        have h1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) hexp_gt
        rw [Real.exp_neg, show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]
        exact inv_strictAnti₀ (by norm_num) h1
      have hlog_gt : -1 < Real.log (1 - Real.sqrt (1 / 3)) :=
        (Real.lt_log_iff_exp_lt hpos).mpr (by linarith)
      linarith
    linarith
  have hlog3333_lt : Real.log 3333 < 9 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have : (2718 / 1000 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
    norm_num at this ⊢; linarith
  have hlog19999_lt : Real.log 19999 < 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have : (2718 / 1000 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
    norm_num at this ⊢; linarith
  have hlog9999_gt : 9 < Real.log 9999 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have : (Real.exp 1) ^ 9 < (2719 / 1000 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by omega)
    norm_num at this ⊢; linarith
  refine ⟨hanti, by norm_num [hlam0_val], ?_, by rw [hlam1_val]; norm_num [α, ε'],
    by rw [hlam0_val]; norm_num [η], by norm_num [hlam0_val, hlam1_val], ?_, ?_, ?_⟩
  · have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [hlam0_val]; dsimp only [α]; nlinarith
  · rw [alphaStar_def, hlam0_val, hlam1_val]
    have hlog_quarter : -2 < Real.log (ε' * 1) := by
      have : Real.log (1 / 4 : ℝ) = -Real.log 4 := by simp [one_div]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      dsimp only [ε']; rw [mul_one, this, h4]; linarith
    have hexp_pos : (0 : ℝ) < 1 / (2 * (2 - 1)) *
        (2 * Real.log (ε' * 1) - 1 * (Real.log 2 - Real.log 2 - 3 * kEps ε)) := by
      have hsub : 0 < 2 * Real.log (ε' * 1) - 1 * (Real.log 2 - Real.log 2 - 3 * kEps ε) := by
        linarith
      exact mul_pos (by norm_num) hsub
    have hgt1 : (1 : ℝ) < Real.exp (1 / (2 * (2 - 1)) *
        (2 * Real.log (ε' * 1) - 1 * (Real.log 2 - Real.log 2 - 3 * kEps ε))) :=
      Real.one_lt_exp_iff.mpr hexp_pos
    dsimp only [α]; linarith
  · rw [etaStar_def, hlam0_val, hlam1_val]
    have hceil_le : (⌈Real.sqrt (2 / 3) * (1 / α)⌉ : ℝ) ≤ 100 := by
      have hle100 : Real.sqrt (2 / 3) * (1 / α) ≤ 100 := by
        have hsq1 : Real.sqrt (2 / 3) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        dsimp only [α]; nlinarith
      exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast hle100)
    have hceil_pos : 0 < (⌈Real.sqrt (2 / 3) * (1 / α)⌉ : ℝ) := by
      have : (1 : ℤ) ≤ ⌈Real.sqrt (2 / 3) * (1 / α)⌉ :=
        Int.one_le_ceil_iff.mpr (by dsimp only [α]; positivity)
      have : (1 : ℝ) ≤ (⌈Real.sqrt (2 / 3) * (1 / α)⌉ : ℝ) := by exact_mod_cast this
      linarith
    have hnum_gt : 3 < (1 / 1) * (Real.log (1 / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
        (1 / 2) * (Real.log (2 / α ^ 2 - 1) - Real.log 2 - 3 * kEps ε) := by
      have h1 : 1 / α ^ 2 - 1 = 9999 := by dsimp only [α]; norm_num
      have h2 : 1 / ε' - 1 = 3 := by dsimp only [ε']; norm_num
      have h3 : 2 / α ^ 2 - 1 = 19999 := by dsimp only [α]; norm_num
      have hlog3_lt : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        have : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
        norm_num at this ⊢; linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [h1, h2, h3]; linarith
    rw [lt_div_iff₀ (by positivity)]
    dsimp only [η]; nlinarith
  · rw [t1Threshold_def, t0Threshold_def]
    have hT1_lt : 1 / (2 * η * lams 1) *
        (Real.log (lams 1 / α ^ 2 - 1) - Real.log (1 / ε' - 1)) < 4500 := by
      have h1 : 1 / α ^ 2 - 1 = 9999 := by dsimp only [α]; norm_num
      have h2 : 1 / ε' - 1 = 3 := by dsimp only [ε']; norm_num
      have hdiv : Real.log 9999 - Real.log 3 = Real.log 3333 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      rw [hlam1_val, h1, h2, hdiv]; dsimp only [η]; nlinarith
    have hT0_ge : 4500 < t2Id 2 (Real.sqrt 2 / 8 * ε) α η := by
      rw [t2Id_def]
      have h3 : 2 / α ^ 2 - 1 = 19999 := by dsimp only [α]; norm_num
      have hterm1 : 2000 < 1 / (2 * η * 2) * (Real.log 19999 - Real.log 2) := by
        have h19 : Real.log 9999 < Real.log 19999 := Real.log_lt_log (by norm_num) (by norm_num)
        have hη_eq : 1 / (2 * η * 2) = 250 := by dsimp only [η]; norm_num
        rw [hη_eq]; nlinarith
      have hterm2 : 0 ≤ (⌈Real.sqrt (2 / 3) * (1 / α)⌉ : ℝ) := by
        have : (0 : ℤ) ≤ ⌈Real.sqrt (2 / 3) * (1 / α)⌉ :=
          Int.ceil_nonneg (by dsimp only [α]; positivity)
        exact_mod_cast this
      have hterm3 : 2500 < (Real.log (Real.sqrt 2 / (Real.sqrt 2 / 8 * ε)) -
          |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - 2 * η * 2 / 3)| := by
        have hnum_eq : Real.log (Real.sqrt 2 / (Real.sqrt 2 / 8 * ε)) -
            |Real.log (1 - Real.sqrt (1 / 3))| = kEps ε := by
          rw [kEps_def]
          have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          rw [show Real.sqrt 2 / (Real.sqrt 2 / 8 * ε) = 8 / ε by field_simp [hsq2]]
        let u := 2 * η * 2 / 3
        have hu_pos : 0 < u := by dsimp only [u, η]; norm_num
        have hu_lt1 : u < 1 := by dsimp only [u, η]; norm_num
        have h1u : 0 < 1 - u := by linarith
        have habs_u : |Real.log (1 - u)| ≤ u / (1 - u) := by
          rw [abs_of_neg (Real.log_neg h1u (by linarith))]
          have hinv : (1 - u)⁻¹ ≤ 1 + u / (1 - u) := by
            rw [inv_eq_one_div, div_le_iff₀ h1u]
            have : (1 + u / (1 - u)) * (1 - u) = 1 := by field_simp [h1u.ne']; ring
            linarith
          rw [← Real.log_inv (1 - u)]
          linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)]
        have hden_pos : 0 < |Real.log (1 - 2 * η * 2 / 3)| := by
          change 0 < |Real.log (1 - u)|
          exact abs_pos.mpr (Real.log_neg h1u (by linarith)).ne
        rw [hnum_eq, lt_div_iff₀ hden_pos]
        change 2500 * |Real.log (1 - u)| < kEps ε
        have h500_le : 2500 * |Real.log (1 - u)| ≤ 2500 * (u / (1 - u)) :=
          mul_le_mul_of_nonneg_left habs_u (by norm_num)
        have hu_bound : 2500 * (u / (1 - u)) < 4 := by dsimp only [u, η]; norm_num
        exact lt_trans (lt_of_le_of_lt h500_le hu_bound) hk_gt
      rw [h3]; linarith
    have hsup : t2Id 2 (Real.sqrt 2 / 8 * ε) α η ≤
        Finset.sup' Finset.univ ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩
          (fun l : Fin 1 ↦ t2Id (lams l.castSucc)
            (Real.sqrt (lams l.castSucc) / 8 * ε) α η) := by
      have h0 : lams (⟨0, Nat.one_pos⟩ : Fin 1).castSucc = 2 := rfl
      have hs := Finset.le_sup'
        (fun l : Fin 1 ↦ t2Id (lams l.castSucc)
          (Real.sqrt (lams l.castSucc) / 8 * ε) α η)
        (Finset.mem_univ (⟨0, Nat.one_pos⟩ : Fin 1))
      rwa [h0] at hs
    exact lt_of_lt_of_le (lt_trans hT1_lt hT0_ge) (le_trans hsup (le_max_right _ _))

/-- Matrix realization of `thm_spectral_time_gap_counterexample` for
`What = Matrix.diagonal ![2, 1]`, `L = 1`. -/
theorem thm_spectral_time_gap_matrix_counterexample :
    let What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let ε : ℝ := 1 / 20
    let ε' : ℝ := 1 / 4
    let α : ℝ := 1 / 100
    let η : ℝ := 1 / 1000
    1 ≤ sortedEig hWhat 0 ∧
      2 * (Real.exp 1 + 1) * α ^ 2 ≤ sortedEig hWhat 0 ∧
      α ^ 2 < ε' * sortedEig hWhat 1 ∧
      η < 1 / (4 * max 1 (sortedEig hWhat 0)) ∧
      sortedEig hWhat 1 < sortedEig hWhat 0 ∧
      α < alphaStar (sortedEig hWhat 0) (sortedEig hWhat 1) ε ε' ∧
      η < etaStar (sortedEig hWhat 0) (sortedEig hWhat 1) ε ε' α ∧
      t1Threshold (sortedEig hWhat 1) ε' α η <
        t0Threshold Nat.one_pos (fun j : Fin 1 ↦ sortedEig hWhat j.castSucc) ε α η := by
  intro What hWhat ε ε' α η
  have hfun : sortedEig hWhat = ![2, 1] := funext (sortedEig_diag2 (by norm_num) hWhat)
  have hc := thm_spectral_time_gap_counterexample
  dsimp only at hc
  rcases hc with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa only [hfun] using ‹_›

/-- Note 1b (`main_ACHA.tex` Theorem 3.6 Part 1, lines 460 and 465 `eq:x_gap3`; note that `v2`
fixed the corresponding mismatch in Lemma 3.5 `lemma:suff_decay_gap` at line 422): printing
`κ(λ_ℓ, λ_{ℓ+1})` instead of `κ(λ_{ℓ+1}, λ_ℓ)` makes the consecutive gap inequality hold while
`T(λ_2) < T(λ_1)` and `T_0 ≠ T(λ_L)`. At `L = 2`, `What = diag(5, 2, 1/2)`, `ε = 1/2`,
`ε' = 1/4`, `α = 1/100`, `η = 1/21`, the swapped gap condition holds (`48 / κ(5, 2) < 3`), yet
`T(2) < T(5) ≤ T_0`. -/
theorem erratum1b_lemma_suff_decay_gap_order :
    let What : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5, 2, 1 / 2]
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let ε : ℝ := 1 / 2
    let ε' : ℝ := 1 / 4
    let α : ℝ := 1 / 100
    let η : ℝ := 1 / 21
    sortedEig hWhat = ![5, 2, 1 / 2] ∧
      1 ≤ sortedEig hWhat 0 ∧
      2 * (Real.exp 1 + 1) * α ^ 2 ≤ sortedEig hWhat 1 ∧
      α ^ 2 < ε' * sortedEig hWhat 2 ∧
      η < 1 / (4 * max 1 (sortedEig hWhat 0)) ∧
      (1 / kappaBound ε η (sortedEig hWhat 0) (sortedEig hWhat 1)) *
        (bFun α (sortedEig hWhat 0) - bFun α (sortedEig hWhat 1)) ≤
          sortedEig hWhat 0 - sortedEig hWhat 1 ∧
      tFun ε α η (sortedEig hWhat 1) < tFun ε α η (sortedEig hWhat 0) ∧
      t0Threshold (by omega : 0 < 2) (fun j : Fin 2 ↦ sortedEig hWhat j.castSucc) ε α η ≠
        tFun ε α η (sortedEig hWhat 1) := by
  intro What hWhat ε ε' α η
  have hanti : Antitone (![5, 2, 1 / 2] : Fin 3 → ℝ) := fun i j hij ↦ by
    rw [Fin.le_def] at hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> first | omega | norm_num
  have hfun : sortedEig hWhat = ![5, 2, 1 / 2] :=
    funext (sortedEig_diagonal_of_antitone hanti hWhat)
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hk_lo : 189 / 100 < kEps ε := kEps_half_bounds.1
  have hk_hi : kEps ε < 48 / 25 := kEps_half_bounds.2
  have hb5 : bFun α 5 = 130 := by
    rw [bFun_def]
    have hlo : (129 : ℝ) < Real.sqrt (5 / 3) * (1 / α) := by
      have : (129 : ℝ) / 100 < Real.sqrt (5 / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 129 / 100)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      dsimp only [α]; linarith
    have hhi : Real.sqrt (5 / 3) * (1 / α) ≤ 130 := by
      have : Real.sqrt (5 / 3) ≤ 130 / 100 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 130 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num)
      dsimp only [α]; linarith
    have h129 : ((130 : ℤ) : ℝ) - 1 = 129 := by norm_num
    have h130 : ((130 : ℤ) : ℝ) = 130 := by norm_num
    exact_mod_cast Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hb2 : bFun α 2 = 82 := by
    rw [bFun_def]
    have hlo : (81 : ℝ) < Real.sqrt (2 / 3) * (1 / α) := by
      have : (81 : ℝ) / 100 < Real.sqrt (2 / 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 81 / 100)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      dsimp only [α]; linarith
    have hhi : Real.sqrt (2 / 3) * (1 / α) ≤ 82 := by
      have : Real.sqrt (2 / 3) ≤ 82 / 100 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 82 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num)
      dsimp only [α]; linarith
    have h81 : ((82 : ℤ) : ℝ) - 1 = 81 := by norm_num
    have h82 : ((82 : ℤ) : ℝ) = 82 := by norm_num
    exact_mod_cast Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hlog59_lt : |Real.log (59 / 63 : ℝ)| < 1 / 15 := by
    rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
      show (59 / 63 : ℝ)⁻¹ = 63 / 59 by norm_num, Real.log_lt_iff_lt_exp (by norm_num),
      ← pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (show 15 ≠ 0 by omega),
      ← Real.exp_nat_mul]
    norm_num; exact lt_trans (by norm_num) hexp_gt
  have hlog59_gt : 1 / 16 < |Real.log (59 / 63 : ℝ)| := by
    rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
      show (59 / 63 : ℝ)⁻¹ = 63 / 59 by norm_num, Real.lt_log_iff_exp_lt (by norm_num),
      ← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show 16 ≠ 0 by omega),
      ← Real.exp_nat_mul]
    have harg : (16 : ℕ) * (1 / 16 : ℝ) = 1 := by norm_num
    rw [harg]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog53_lt : |Real.log (53 / 63 : ℝ)| < 2 / 11 := by
    rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
      show (53 / 63 : ℝ)⁻¹ = 63 / 53 by norm_num, Real.log_lt_iff_lt_exp (by norm_num),
      ← pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (show 11 ≠ 0 by omega),
      ← Real.exp_nat_mul]
    have hpow2 : Real.exp ((11 : ℕ) * (2 / 11 : ℝ)) = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hgt2 : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
    rw [hpow2]; norm_num at hgt2 ⊢; linarith
  have hgap_bad : (1 / kappaBound ε η 5 2) * (bFun α 5 - bFun α 2) ≤ 5 - 2 := by
    rw [hb5, hb2, kappaBound_def]
    have harg1 : 1 - 2 / 3 * η * 5 = (53 / 63 : ℝ) := by norm_num [η]
    have harg2 : 1 - 2 / 3 * η * 2 = (59 / 63 : ℝ) := by norm_num [η]
    rw [harg1, harg2, ← sq_abs (Real.log (59 / 63 : ℝ))]
    have hsq_lt : |Real.log (59 / 63 : ℝ)| ^ 2 < (1 / 15 : ℝ) ^ 2 := by
      nlinarith [abs_nonneg (Real.log (59 / 63 : ℝ))]
    have hnum_gt : (0 : ℝ) < 2 * η * kEps ε := by dsimp only [η]; linarith
    have hdiv_lt : 1 / (2 * η * kEps ε / (3 * (53 / 63) * |Real.log (59 / 63 : ℝ)| ^ 2)) *
        (130 - 82) < 3 := by
      rw [one_div_div, div_mul_eq_mul_div, div_lt_iff₀ hnum_gt]
      dsimp only [η]; nlinarith
    exact le_trans hdiv_lt.le (by norm_num)
  have hT2_lt_T5 : tFun ε α η 2 < tFun ε α η 5 := by
    rw [tFun_eq_add (by norm_num [ε]) (by norm_num), tFun_eq_add (by norm_num [ε]) (by norm_num),
      hb2, hb5]
    have hA2_ub : aFun α η 2 < 581 / 12 := by
      rw [aFun_def]
      have harg : 2 / α ^ 2 - 1 = (19999 : ℝ) := by dsimp only [α]; norm_num
      have hdiv : Real.log 19999 - Real.log 2 = Real.log (19999 / 2) :=
        (Real.log_div (by norm_num) (by norm_num)).symm
      have he9 : (2718 / 1000 : ℝ) ^ 9 < Real.exp 9 := by
        rw [show Real.exp 9 = (Real.exp 1) ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
      have he2 : (1236 / 1000 : ℝ) ^ 9 < Real.exp 2 := by
        have hgt2 : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ hexp_gt (by norm_num) (by omega)
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        norm_num at hgt2 ⊢; linarith
      have hlog1236 : Real.log (1236 / 1000 : ℝ) < 2 / 9 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num),
          ← pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (show 9 ≠ 0 by omega),
          ← Real.exp_nat_mul]
        have h9 : ((9 : ℕ) * (2 / 9 : ℝ)) = 2 := by norm_num
        rw [h9]; exact he2
      have hprod : (19999 / 2 : ℝ) < Real.exp 9 * (1236 / 1000) := by
        norm_num at he9 ⊢; nlinarith
      have hlog_lt : Real.log (19999 / 2 : ℝ) < 83 / 9 := by
        have h1 := Real.log_lt_log (by norm_num) hprod
        rw [Real.log_mul (Real.exp_ne_zero 9) (by norm_num), Real.log_exp] at h1
        linarith
      rw [harg, hdiv]; dsimp only [η]; nlinarith
    have hA5_lb : 21 < aFun α η 5 := by
      rw [aFun_def]
      have harg : 5 / α ^ 2 - 1 = (49999 : ℝ) := by dsimp only [α]; norm_num
      have hdiv : Real.log 49999 - Real.log 2 = Real.log (49999 / 2) :=
        (Real.log_div (by norm_num) (by norm_num)).symm
      have hlog_gt : 10 < Real.log (49999 / 2 : ℝ) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num),
          show Real.exp 10 = (Real.exp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
        have hlt10 : (Real.exp 1) ^ 10 < (2719 / 1000 : ℝ) ^ 10 :=
          pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le
            (by omega)
        norm_num at hlt10 ⊢; linarith
      rw [harg, hdiv]; dsimp only [η]; nlinarith
    have hC2_ub : cFun ε η 2 < 16 * kEps ε := by
      rw [cFun_def, show 1 - 2 / 3 * η * 2 = (59 / 63 : ℝ) by norm_num [η],
        div_lt_iff₀ (by linarith)]
      have : 0 < kEps ε := by linarith
      nlinarith
    have hC5_lb : (11 / 2 : ℝ) * kEps ε < cFun ε η 5 := by
      rw [cFun_def, show 1 - 2 / 3 * η * 5 = (53 / 63 : ℝ) by norm_num [η],
        lt_div_iff₀ (abs_pos.mpr (Real.log_neg (by norm_num) (by norm_num)).ne)]
      have : 0 < kEps ε := by linarith
      nlinarith
    have hC_diff : cFun ε η 2 - cFun ε η 5 < 504 / 25 := by
      have h1 : cFun ε η 2 - cFun ε η 5 < (21 / 2 : ℝ) * kEps ε := by linarith
      linarith
    linarith
  have hv0 : (![5, 2, 1 / 2] : Fin 3 → ℝ) 0 = 5 := rfl
  have hv1 : (![5, 2, 1 / 2] : Fin 3 → ℝ) 1 = 2 := rfl
  refine ⟨hfun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]; norm_num
  · rw [hfun]; dsimp only [α]; change _ ≤ (2 : ℝ); nlinarith
  · rw [hfun]; norm_num [α, ε']
  · rw [hfun]; norm_num [η]
  · rw [hfun, hv0, hv1]; exact hgap_bad
  · rw [hfun, hv0, hv1]; exact hT2_lt_T5
  · rw [hfun, hv1]
    have hT5_le : tFun ε α η 5 ≤
        t0Threshold (by omega : 0 < 2) (fun j : Fin 2 ↦ (![5, 2, 1 / 2] : Fin 3 → ℝ) j.castSucc)
          ε α η := by
      rw [t0Threshold_def]
      refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup'
        (fun l : Fin 2 ↦ tFun ε α η ((![5, 2, 1 / 2] : Fin 3 → ℝ) l.castSucc))
        (Finset.mem_univ (0 : Fin 2))
    exact ne_of_gt (lt_of_lt_of_le hT2_lt_T5 hT5_le)

/-! ### 2. Note 2: Lemma 4.2 (`main_ACHA.tex` lines 583, 590, 595, 596) -/

/-- Note 2a (`main_ACHA.tex` line 583): omitting `|·|` around `α - λ̃` in Lemma 4.2 Part 1 fails
for `What = Matrix.diagonal ![2]`, `E = 0`, `α = 1`, `η = 1/2`, `k = 0` (`1 ≤ -1` is false). -/
theorem erratum2a_lemma_convergence_N1_abs :
    let What : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let E : Matrix (Fin 1) (Fin 1) ℝ := 0
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian := hWhat.add Matrix.isHermitian_zero
    let α : ℝ := 1
    let η : ℝ := 1 / 2
    0 < α ∧ 0 < η ∧ η < 1 ∧
      ¬ (|scalarRec 1 α η (sortedEig hWtilde 0) 0 - sortedEig hWhat 0| ≤
        (1 - η) ^ 0 * (α - sortedEig hWtilde 0) + Matrix.spectralNorm E) := by
  intro What E hWhat hWtilde α η
  have hlam : sortedEig hWhat 0 = 2 := sortedEig_diag1 hWhat
  have hmu : sortedEig hWtilde 0 = 2 := by
    have hEq : What + E = Matrix.diagonal ![2] := by simp [What, E]
    have hD : (Matrix.diagonal ![2] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
      rw [← hEq]; exact hWtilde
    simpa [hEq] using sortedEig_diag1 hD
  have hEn : Matrix.spectralNorm E = 0 := by simp [E]
  refine ⟨by norm_num [α], by norm_num [η], by norm_num [η], ?_⟩
  rw [hlam, hmu, hEn, scalarRec_zero]
  norm_num [α, η]

/-- Note 2b (`main_ACHA.tex` line 590): the printed step-size bound `η < α^{-2N + 2}` is
insufficient for `λ̃ < 0 < |λ̃|^{1/N} ≤ α`. At `N = 3`, `What = Matrix.diagonal ![-1]`, `E = 0`,
`α = 1`, `η = 11/20 < 1 = α^{-4}`, the sequence stays inside `[-6/5, -1/10]` for all `k ≥ 1`
and fails to converge to `0 = (max λ 0)^{1/3}`. -/
theorem erratum2b_lemma_convergence_neg_stepSize :
    let What : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
    let E : Matrix (Fin 1) (Fin 1) ℝ := 0
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian := hWhat.add Matrix.isHermitian_zero
    let α : ℝ := 1
    let η : ℝ := 11 / 20
    0 < α ∧
      sortedEig hWtilde 0 < 0 ∧
      |sortedEig hWtilde 0| ^ ((1 : ℝ) / 3) ≤ α ∧
      0 < η ∧
      η < α ^ (-(2 * (3 : ℝ)) + 2) ∧
      (∀ k : ℕ, 1 ≤ k →
        scalarRec 3 α η (sortedEig hWtilde 0) k ∈ Set.Icc (-6 / 5 : ℝ) (-1 / 10)) ∧
      ¬ Tendsto (scalarRec 3 α η (sortedEig hWtilde 0)) atTop
          (nhds ((max (sortedEig hWhat 0) 0) ^ ((1 : ℝ) / 3))) := by
  intro What E hWhat hWtilde α η
  have hlam : sortedEig hWhat 0 = -1 := sortedEig_diag1 hWhat
  have hmu : sortedEig hWtilde 0 = -1 := by
    have hEq : What + E = Matrix.diagonal ![-1] := by simp [What, E]
    have hD : (Matrix.diagonal ![-1] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
      rw [← hEq]; exact hWtilde
    simpa [hEq] using sortedEig_diag1 hD
  have hstep : ∀ x : ℝ, x ∈ Set.Icc (-6 / 5 : ℝ) (-1 / 10) →
      x - η * x ^ 2 * (x ^ 3 - (-1)) ∈ Set.Icc (-6 / 5 : ℝ) (-1 / 10) := by
    intro x ⟨hx_lb, hx_ub⟩
    by_cases hx1 : x ≤ -1
    · set s := -x
      have hs1 : 1 ≤ s := by linarith
      have hs2 : s ≤ 6 / 5 := by linarith
      have hs3_ge : 1 ≤ s ^ 3 := one_le_pow₀ hs1
      have hs2_le : s ^ 2 ≤ (6 / 5) ^ 2 := pow_le_pow_left₀ (by linarith) hs2 2
      have hs3_le : s ^ 3 ≤ (6 / 5) ^ 3 := pow_le_pow_left₀ (by linarith) hs2 3
      have hprod_nn : 0 ≤ s ^ 2 * (s ^ 3 - 1) := mul_nonneg (sq_nonneg s) (by linarith)
      have hprod_le : s ^ 2 * (s ^ 3 - 1) ≤ (6 / 5) ^ 2 * ((6 / 5) ^ 3 - 1) :=
        mul_le_mul hs2_le (by linarith) (by linarith) (by norm_num)
      have hrew : x - η * x ^ 2 * (x ^ 3 - (-1)) = -s + η * (s ^ 2 * (s ^ 3 - 1)) := by
        dsimp only [s]; ring
      rw [hrew]
      refine ⟨by dsimp only [η]; nlinarith, ?_⟩
      have : η * (s ^ 2 * (s ^ 3 - 1)) ≤ (11 / 20) * ((6 / 5) ^ 2 * ((6 / 5) ^ 3 - 1)) :=
        mul_le_mul_of_nonneg_left hprod_le (by dsimp only [η]; norm_num)
      linarith [show (11 / 20 : ℝ) * ((6 / 5) ^ 2 * ((6 / 5) ^ 3 - 1)) < 9 / 10 by norm_num]
    · push Not at hx1
      set t := -x
      have ht0 : 1 / 10 ≤ t := by linarith
      have ht1 : t < 1 := by linarith
      have ht3_le : t ^ 3 ≤ 1 := by
        simpa using pow_le_pow_left₀ (by linarith : 0 ≤ t) ht1.le 3
      have hprod_nn : 0 ≤ t ^ 2 * (1 - t ^ 3) := mul_nonneg (sq_nonneg t) (by linarith)
      have hrew : x - η * x ^ 2 * (x ^ 3 - (-1)) = -t - η * (t ^ 2 * (1 - t ^ 3)) := by
        dsimp only [t]; ring
      rw [hrew]
      refine ⟨?_, by dsimp only [η]; nlinarith⟩
      have hpoly : 20 * t + 11 * t ^ 2 * (1 - t ^ 3) ≤ 24 := by
        have piece : ∀ {a b : ℝ}, 0 ≤ a → t ≤ b → a ≤ t →
            20 * b + 11 * b ^ 2 * (1 - a ^ 3) ≤ 24 →
            20 * t + 11 * t ^ 2 * (1 - t ^ 3) ≤ 24 := by
          intro a b ha htb hat hnum
          have hsq : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) htb 2
          have hcub : a ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha hat 3
          have hmul : t ^ 2 * (1 - t ^ 3) ≤ b ^ 2 * (1 - a ^ 3) :=
            mul_le_mul hsq (by linarith) (by linarith) (sq_nonneg b)
          linarith
        by_cases h1 : t ≤ 3 / 5
        · exact piece (a := 0) (b := 3 / 5) le_rfl h1 (by linarith) (by norm_num)
        · by_cases h2 : t ≤ 4 / 5
          · exact piece (a := 3 / 5) (b := 4 / 5) (by norm_num) h2 (by linarith) (by norm_num)
          · by_cases h3 : t ≤ 9 / 10
            · exact piece (a := 4 / 5) (b := 9 / 10) (by norm_num) h3 (by linarith) (by norm_num)
            · exact piece (a := 9 / 10) (b := 1) (by norm_num) ht1.le (by linarith) (by norm_num)
      dsimp only [η]; linarith
  have hinv : ∀ k : ℕ, 1 ≤ k → scalarRec 3 α η (-1) k ∈ Set.Icc (-6 / 5 : ℝ) (-1 / 10) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      have hd1 : scalarRec 3 α η (-1) 1 = -1 / 10 := by
        simp only [scalarRec_succ, scalarRec_zero]; norm_num [α, η]
      rw [Nat.zero_add, hd1]; exact ⟨by norm_num, le_rfl⟩
    | succ m ih =>
      rw [scalarRec_succ]
      simpa [show (3 - 1 : ℕ) = 2 by rfl] using hstep _ (ih (by omega))
  refine ⟨by norm_num [α], by rw [hmu]; norm_num, ?_, by norm_num [η], ?_, ?_, ?_⟩
  · rw [hmu]; norm_num [α]
  · norm_num [α, η]
  · rwa [hmu]
  · rw [hlam, hmu]
    norm_num [Real.zero_rpow]
    intro htend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 10) (by norm_num)
    have hm := (hinv (max K 1) (le_max_right K 1)).2
    have hd := hK (max K 1) (le_max_left K 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith)] at hd
    linarith

/-- Note 2c (`main_ACHA.tex` line 595): `(min(λ̃_+, λ_+))^{1/N}` omits `- 1` from the exponent
`1/N - 1`. At `N = 2`, `What = Matrix.diagonal ![1/100]`, `E = Matrix.diagonal ![3/100]`,
`α = 1/10`, `η = 1/2`, the limit `1/5` satisfies `|1/5 - 1/10| = 1/10 > 3/2000`. -/
theorem erratum2c_lemma_convergence_limit_exponent :
    let What : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 100]
    let E : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3 / 100]
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian := hWhat.add (Matrix.isHermitian_diagonal _)
    let α : ℝ := 1 / 10
    let η : ℝ := 1 / 2
    0 < α ∧
      0 < sortedEig hWtilde 0 ∧
      0 < η ∧
      η < 1 / ((2 : ℝ) *
        (max α (|sortedEig hWtilde 0| ^ ((1 : ℝ) / 2))) ^ (2 * 2 - 2)) ∧
      ∃ L : ℝ, Tendsto (scalarRec 2 α η (sortedEig hWtilde 0)) atTop (nhds L) ∧
        ¬ (|L - (max (sortedEig hWhat 0) 0) ^ ((1 : ℝ) / 2)| ≤
          (1 / 2 : ℝ) * (min (max (sortedEig hWtilde 0) 0) (max (sortedEig hWhat 0) 0)) ^
            ((1 : ℝ) / 2) * Matrix.spectralNorm E) := by
  intro What E hWhat hWtilde α η
  have hlam : sortedEig hWhat 0 = 1 / 100 := sortedEig_diag1 hWhat
  have hmu : sortedEig hWtilde 0 = 1 / 25 := by
    have hEq : What + E = Matrix.diagonal ![1 / 25] := by
      rw [diag_add_diag]; congr 1; ext i; fin_cases i; norm_num
    have hD : (Matrix.diagonal ![1 / 25] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
      rw [← hEq]; exact hWtilde
    simpa [hEq] using sortedEig_diag1 hD
  have hEn : Matrix.spectralNorm E = 3 / 100 := by
    rw [show E = Matrix.diagonal ![3 / 100] from rfl, spectralNorm_diag1]
    norm_num
  have hsqrt25 : (1 / 25 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 5 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt100 : (1 / 100 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 10 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hreg : regimeStepCond 2 α η (1 / 25) := by
    refine ⟨by norm_num [η], ?_⟩
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 1 / 25)]
    push_cast; rw [hsqrt25]; norm_num [α, η]
  refine ⟨by norm_num [α], by rw [hmu]; norm_num, by norm_num [η], ?_, 1 / 5, ?_, ?_⟩
  · rw [hmu, abs_of_nonneg (by norm_num), hsqrt25]; norm_num [α, η]
  · have ht := tendsto_scalarRec_of_regimeStepCond (N := 2) (by norm_num) (by norm_num [α]) hreg
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 25)] at ht
    push_cast at ht
    rw [hsqrt25] at ht
    rwa [hmu]
  · rw [hlam, hmu, hEn, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 25),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 100),
      min_eq_right (by norm_num : (1 / 100 : ℝ) ≤ 1 / 25), hsqrt100]
    norm_num

/-- Note 2d (`main_ACHA.tex` line 596): the lower endpoint `λ_+^{1/N} - ‖E‖` when `λ̃ < α^N` can
exceed `d(k)`. At `N = 2`, `What = Matrix.diagonal ![1/4]`, `E = Matrix.diagonal ![-1/4]`,
`α = 1/4`, `η = 3 < α^{-2} = 16`, `d(1) = 13/64 < 1/4 = (1/4)^{1/2} - 1/4`. -/
theorem erratum2d_lemma_convergence_lower_endpoint :
    let What : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 4]
    let E : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1 / 4]
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian := hWhat.add (Matrix.isHermitian_diagonal _)
    let α : ℝ := 1 / 4
    let η : ℝ := 3
    0 < α ∧
      sortedEig hWtilde 0 < α ^ 2 ∧
      0 < η ∧
      η < α ^ (-(2 * (2 : ℝ)) + 2) ∧
      ¬ ((max (sortedEig hWhat 0) 0) ^ ((1 : ℝ) / 2) - Matrix.spectralNorm E ≤
        scalarRec 2 α η (sortedEig hWtilde 0) 1) := by
  intro What E hWhat hWtilde α η
  have hlam : sortedEig hWhat 0 = 1 / 4 := sortedEig_diag1 hWhat
  have hmu : sortedEig hWtilde 0 = 0 := by
    have hEq : What + E = Matrix.diagonal ![0] := by
      rw [diag_add_diag]; congr 1; ext i; fin_cases i; norm_num
    have hD : (Matrix.diagonal ![0] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
      rw [← hEq]; exact hWtilde
    simpa [hEq] using sortedEig_diag1 hD
  have hEn : Matrix.spectralNorm E = 1 / 4 := by
    rw [show E = Matrix.diagonal ![-1 / 4] from rfl, spectralNorm_diag1]
    norm_num
  have hsqrt4 : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num [α], by rw [hmu]; norm_num [α], by norm_num [η], by norm_num [α, η], ?_⟩
  rw [hlam, hmu, hEn, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), hsqrt4, scalarRec_succ,
    scalarRec_zero]
  norm_num [α, η]

end Papers.arxiv_2605_28613
