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
# Counterexamples: Iteration Complexity and Recovery (`arXiv:2605.28613v2`)

Formalizes explicit counterexamples for Formalization notes 3–4 in
`main_ACHA.tex` (documented in
`Papers/arxiv_2605_28613/README.md` under `## Formalization Notes`):

3. **Note 3 (`main_ACHA.tex` Theorem 4.3, `thm:iter-complexity`, lines 643, 649–662)**:
   - `3a`: Unproved constant `b_N = |ln(1 / (2 c_N) - c_N^{1/N})|`
     (`erratum3a_thm_iter_complexity_bConst`).
   - `3b`: Denominator `(c_N λ̃)^{2 - 2/N}` vs `λ̃^{2 - 2/N}` when `α^N ≥ c_N λ̃`
     (`erratum3b_thm_iter_complexity_else_denom`).
   - `3c`: Missing ceiling `⌈·⌉` in `T̃ ≤ T_N^{Id}` (`erratum3c_thm_iter_complexity_no_ceil`).
   - `3d`: Missing inflection-phase guard `ε̃ + 2β ≤ λ̃^{1/N} - (c_N λ̃)^{1/N}`
     (`erratum3d_thm_iter_complexity_guard`).
   - `3e`: For `N ≥ 4` and `c_N λ̃ < α^N < λ̃`, `⌈tNId⌉_+` can strictly undercount `T̃`
     (`erratum3e_thm_iter_complexity_N4`).
4. **Note 4 (`main_ACHA.tex` Theorem 4.4, `thm:dp-pos-eigen-recov`, lines 724, 728, 732)**:
   - `4a`: Limit target `V Σ_+ Vᵀ` vs `Ṽ Σ̃_+ Ṽᵀ` (`erratum4a_thm_dp_pos_eigen_recov_limit`).
   - `4b`: Unconditional tolerance when `α^N > λ̃_i` (`erratum4b_thm_dp_pos_eigen_recov_init`).
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Filter Topology

namespace Papers.arxiv_2605_28613

/-! ### 3. Note 3: Theorem 4.3 (`main_ACHA.tex` lines 643, 649–662) -/

private lemma cConst_two_eq : cConst 2 = 1 / 3 := by
  rw [cConst_def]; norm_num

private lemma chouStepCond_two_one {α η : ℝ} (hη₀ : 0 < η) (hα₁ : α ≤ 1) (hη₁ : η < 1 / 4) :
    chouStepCond 2 α η 1 := by
  refine ⟨hη₀, ?_⟩
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1), abs_one, Real.one_rpow, max_eq_right hα₁]
  norm_num; exact hη₁

/-- Note 3a (`main_ACHA.tex` lines 653, 662): the lower-bound constant
`b_N = |ln(1 / (2 c_N) - c_N^{1/N})|` makes the printed Phase-1 lower bound strictly exceed `T`.
At `N = 2`, `λ = λ̃ = 1`, `α = 1/2`, `η = 1/10`, `ε̃ = 2/5`, `T ≤ 3 < printedRHS`. -/
theorem erratum3a_thm_iter_complexity_bConst :
    let α : ℝ := 1 / 2
    let η : ℝ := 1 / 10
    let εtilde : ℝ := 2 / 5
    let lamtilde : ℝ := 1
    let lam : ℝ := 1
    let β := |(max lamtilde 0) ^ ((1 : ℝ) / 2) - (max lam 0) ^ ((1 : ℝ) / 2)|
    let T := minHitTime (scalarRec 2 α η lamtilde) ((max lam 0) ^ ((1 : ℝ) / 2)) (εtilde + β)
    chouStepCond 2 α η lamtilde ∧
      εtilde ∈ Set.Ioo 0 |α - (max lamtilde 0) ^ ((1 : ℝ) / 2)| ∧
      α ^ 2 < cConst 2 * lamtilde ∧
      (T : ℝ) ≤ 3 ∧
      ¬ ((1 / η) * tNPlus 2 lamtilde ((cConst 2 * lamtilde) ^ ((1 : ℝ) / 2)) α +
          (Real.log (lamtilde ^ ((1 : ℝ) / 2) / (εtilde + 2 * β)) - bConst 2) /
            |Real.log (1 - η * 2 * lamtilde ^ (2 - 2 / (2 : ℝ)))| ≤ (T : ℝ)) := by
  intro α η εtilde lamtilde lam β T
  have hc2 : cConst 2 = 1 / 3 := cConst_two_eq
  have hβ : β = 0 := by dsimp only [β, lamtilde, lam]; norm_num
  have hchou : chouStepCond 2 α η lamtilde :=
    chouStepCond_two_one (by norm_num [η]) (by norm_num [α]) (by norm_num [η])
  have hd3 : |scalarRec 2 α η 1 3 - 1| ≤ 2 / 5 := by
    simp only [scalarRec_succ, scalarRec_zero]; norm_num [α, η]
  have hT_le : T ≤ 3 := by
    dsimp only [T]; rw [hβ, add_zero]
    simpa [lam, lamtilde] using minHitTime_le_of_le (tol := (2 / 5 : ℝ)) hd3
  have htN_nn : 0 ≤ tNPlus 2 1 ((cConst 2 * 1) ^ ((1 : ℝ) / 2)) α := by
    rw [hc2, mul_one, ← Real.sqrt_eq_rpow]
    refine tNPlus_nonneg (by norm_num [α]) ?_ ?_
    · rw [← Real.sqrt_sq (by norm_num [α] : 0 ≤ α)]
      exact Real.sqrt_le_sqrt (by norm_num [α])
    · rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hb2_lt : bConst 2 ≤ 1 / 9 := by
    rw [bConst_def, hc2, show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsq_lt : Real.sqrt (1 / 3) ≤ 3 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsq_gt : 1 / 2 ≤ Real.sqrt (1 / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have harg_pos : 0 < 1 / (2 * (1 / 3)) - Real.sqrt (1 / 3) := by linarith
    have harg_le : 1 / (2 * (1 / 3)) - Real.sqrt (1 / 3) ≤ 1 := by linarith
    have harg_ge : 9 / 10 ≤ 1 / (2 * (1 / 3)) - Real.sqrt (1 / 3) := by linarith
    rw [abs_of_nonpos (Real.log_nonpos harg_pos.le harg_le), ← Real.log_inv]
    have hinv_le : (1 / (2 * (1 / 3)) - Real.sqrt (1 / 3))⁻¹ ≤ 10 / 9 := by
      rw [show (10 / 9 : ℝ) = (9 / 10 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) harg_ge
    exact le_trans (Real.log_le_log (inv_pos.mpr harg_pos) hinv_le)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)])
  have hlog52 : 9 / 10 < Real.log (5 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    rw [← pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show 10 ≠ 0 by omega),
      ← Real.exp_nat_mul]
    have hexp_lt : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he9 : Real.exp ((10 : ℕ) * (9 / 10 : ℝ)) = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he9]
    have hpow := pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (show 9 ≠ 0 by omega)
    norm_num at hpow ⊢; linarith
  have hden : |Real.log (4 / 5)| ≤ 1 / 4 := by
    rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv]
    have hinv : ((4 / 5 : ℝ)⁻¹) = 5 / 4 := by norm_num
    rw [hinv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have hden_pos : 0 < |Real.log (4 / 5)| :=
    abs_pos.mpr (Real.log_neg (by norm_num) (by norm_num)).ne
  have hterm_gt : 3 < (Real.log (5 / 2) - bConst 2) / |Real.log (4 / 5)| := by
    rw [lt_div_iff₀ hden_pos]
    have : 3 * |Real.log (4 / 5)| ≤ 3 / 4 := by linarith
    linarith
  refine ⟨hchou, ?_, ?_, by exact_mod_cast hT_le, ?_⟩
  · dsimp only [lamtilde]; rw [max_eq_left (by norm_num), Real.one_rpow]; norm_num [α, εtilde]
  · rw [hc2]; norm_num [α, lamtilde]
  · have hT_real : (T : ℝ) ≤ 3 := by exact_mod_cast hT_le
    have h1 : 0 ≤ (1 / η) * tNPlus 2 lamtilde ((cConst 2 * lamtilde) ^ ((1 : ℝ) / 2)) α :=
      mul_nonneg (by norm_num [η]) (by simpa [lamtilde] using htN_nn)
    have h2 : (Real.log (lamtilde ^ ((1 : ℝ) / 2) / (εtilde + 2 * β)) - bConst 2) /
        |Real.log (1 - η * 2 * lamtilde ^ (2 - 2 / (2 : ℝ)))| =
        (Real.log (5 / 2) - bConst 2) / |Real.log (4 / 5)| := by
      dsimp only [lamtilde]; rw [hβ, mul_zero, add_zero, Real.one_rpow]
      norm_num [η, εtilde]
    rw [h2]; linarith

/-- Note 3b (`main_ACHA.tex` line 658): in the `α^N ≥ c_N λ̃` branch, the printed denominator
contains `(c_N λ̃)^{2 - 2/N}` instead of `λ̃^{2 - 2/N}`, making the RHS too large. At `N = 2`,
`λ = λ̃ = 1`, `α = 4/5`, `η = 1/5`, `ε̃ = 3/20`, `T ≤ 1 < 2 < printedRHS`. -/
theorem erratum3b_thm_iter_complexity_else_denom :
    let α : ℝ := 4 / 5
    let η : ℝ := 1 / 5
    let εtilde : ℝ := 3 / 20
    let lamtilde : ℝ := 1
    let lam : ℝ := 1
    let β := |(max lamtilde 0) ^ ((1 : ℝ) / 2) - (max lam 0) ^ ((1 : ℝ) / 2)|
    let T := minHitTime (scalarRec 2 α η lamtilde) ((max lam 0) ^ ((1 : ℝ) / 2)) (εtilde + β)
    chouStepCond 2 α η lamtilde ∧
      εtilde ∈ Set.Ioo 0 |α - (max lamtilde 0) ^ ((1 : ℝ) / 2)| ∧
      cConst 2 * lamtilde ≤ α ^ 2 ∧
      α ^ 2 < lamtilde ∧
      (T : ℝ) ≤ 1 ∧
      ¬ (Real.log ((lamtilde ^ ((1 : ℝ) / 2) - α) / (εtilde + 2 * β)) /
          |Real.log (1 - η * 2 * (cConst 2 * lamtilde) ^ (2 - 2 / (2 : ℝ)))| ≤ (T : ℝ)) := by
  intro α η εtilde lamtilde lam β T
  have hc2 : cConst 2 = 1 / 3 := cConst_two_eq
  have hβ : β = 0 := by dsimp only [β, lamtilde, lam]; norm_num
  have hchou : chouStepCond 2 α η lamtilde :=
    chouStepCond_two_one (by norm_num [η]) (by norm_num [α]) (by norm_num [η])
  have hd1 : |scalarRec 2 α η 1 1 - 1| ≤ 3 / 20 := by
    simp only [scalarRec_succ, scalarRec_zero]; norm_num [α, η]
  have hT_le : T ≤ 1 := by
    dsimp only [T]; rw [hβ, add_zero]
    simpa [lam, lamtilde] using minHitTime_le_of_le (tol := (3 / 20 : ℝ)) hd1
  have hnum_gt : 2 * |Real.log (13 / 15)| < Real.log (4 / 3) := by
    have h2 : 2 * |Real.log (13 / 15)| = Real.log ((15 / 13 : ℝ) ^ (2 : ℕ)) := by
      rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
        show (13 / 15 : ℝ)⁻¹ = 15 / 13 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hden_pos : 0 < |Real.log (13 / 15)| :=
    abs_pos.mpr (Real.log_neg (by norm_num) (by norm_num)).ne
  refine ⟨hchou, ?_, by rw [hc2]; norm_num [α, lamtilde], by norm_num [α, lamtilde],
    by exact_mod_cast hT_le, ?_⟩
  · dsimp only [lamtilde]; rw [max_eq_left (by norm_num), Real.one_rpow]; norm_num [α, εtilde]
  · have hT_real : (T : ℝ) ≤ 1 := by exact_mod_cast hT_le
    dsimp only [lamtilde]
    rw [hβ, mul_zero, add_zero, Real.one_rpow, mul_one, hc2]
    norm_num [α, η, εtilde]
    have hgt2 : 2 < Real.log (4 / 3) / |Real.log (13 / 15)| :=
      (lt_div_iff₀ hden_pos).mpr hnum_gt
    linarith

/-- Note 3c (`main_ACHA.tex` Theorem 4.3, line 643): the printed upper bound `T̃ ≤ T_N^{Id}` omits
the ceiling `⌈·⌉_+`. At `N = 2`, `λ = λ̃ = 1`, `α = 3/5`, `η = 1/5`, `ε̃ = 19/50`, `T̃ = 1`
whereas `tNId 2 1 (19/50) (3/5) (1/5) < 1`. -/
theorem erratum3c_thm_iter_complexity_no_ceil :
    let α : ℝ := 3 / 5
    let η : ℝ := 1 / 5
    let εtilde : ℝ := 19 / 50
    let lamtilde : ℝ := 1
    let Ttilde :=
      minHitTime (scalarRec 2 α η lamtilde) ((max lamtilde 0) ^ ((1 : ℝ) / 2)) εtilde
    chouStepCond 2 α η lamtilde ∧
      εtilde ∈ Set.Ioo 0 |α - (max lamtilde 0) ^ ((1 : ℝ) / 2)| ∧
      Ttilde = 1 ∧
      tNId 2 lamtilde εtilde α η < (Ttilde : ℝ) := by
  intro α η εtilde lamtilde Ttilde
  have hc2 : cConst 2 = 1 / 3 := cConst_two_eq
  have hchou : chouStepCond 2 α η lamtilde :=
    chouStepCond_two_one (by norm_num [η]) (by norm_num [α]) (by norm_num [η])
  have hd0 : ¬ (|scalarRec 2 α η 1 0 - 1| ≤ εtilde) := by
    rw [scalarRec_zero]; norm_num [α, εtilde]
  have hd1 : |scalarRec 2 α η 1 1 - 1| ≤ εtilde := by
    simp only [scalarRec_succ, scalarRec_zero]; norm_num [α, η, εtilde]
  have hT_eq : Ttilde = 1 := by
    dsimp only [Ttilde, lamtilde]
    rw [max_eq_left (by norm_num), Real.one_rpow]
    refine le_antisymm (minHitTime_le_of_le hd1) ?_
    rw [minHitTime_def]
    refine le_csInf ⟨1, hd1⟩ fun k hk ↦ ?_
    cases k with
    | zero => exact absurd hk hd0
    | succ m => omega
  have hsq_lo : 57 / 100 < Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 57 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos_sub : 0 < 1 - Real.sqrt (1 / 3) := by
    have : Real.sqrt (1 / 3) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hnum_le : Real.log (50 / 19 : ℝ) - |Real.log (1 - Real.sqrt (1 / 3))| ≤ 5 / 38 := by
    have hlt1 : 1 - Real.sqrt (1 / 3) < 1 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [abs_of_neg (Real.log_neg hpos_sub hlt1), sub_neg_eq_add,
      ← Real.log_mul (by norm_num) hpos_sub.ne']
    have hprod_lt : (50 / 19 : ℝ) * (1 - Real.sqrt (1 / 3)) < 43 / 38 := by nlinarith
    have hlog_le := Real.log_le_sub_one_of_pos
      (mul_pos (by norm_num : (0 : ℝ) < 50 / 19) hpos_sub)
    linarith
  have hden_ge : 2 / 15 ≤ |Real.log (13 / 15 : ℝ)| := by
    simpa [show (1 : ℝ) - 2 / 15 = 13 / 15 by norm_num] using
      abs_log_one_sub_ge (r := (2 / 15 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨hchou, ?_, hT_eq, ?_⟩
  · dsimp only [lamtilde]; rw [max_eq_left (by norm_num), Real.one_rpow]; norm_num [α, εtilde]
  · rw [hT_eq]
    dsimp only [lamtilde]
    rw [tNId_def, ite_eq_left (by norm_num [α]), ite_eq_right (by rw [hc2]; norm_num [α]), hc2]
    push_cast
    rw [show (1 / 3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 3) by rw [← Real.sqrt_eq_rpow],
      Real.one_rpow, show (1 : ℝ) / εtilde = 50 / 19 by norm_num [εtilde],
      show (1 : ℝ) ^ (2 - 2 / (2 : ℝ)) = 1 by norm_num,
      show 1 - η * 2 * (1 / 3) * 1 = (13 / 15 : ℝ) by norm_num [η], zero_add,
      div_lt_one (by linarith)]
    linarith

/-- Note 3d (`main_ACHA.tex` Theorem 4.3, lines 649–655): the Phase-1 lower bound fails without the
guard `ε̃ + 2β ≤ λ̃^{1/N} - (c_N λ̃)^{1/N}`, even with the repaired Phase-2 constant
`bTrue = |ln(1 - c_N^{1/N} - 1 / (2N))|`. At `N = 2`, `λ = λ̃ = 1`, `α = 1/10`, `η = 1/100`,
`ε̃ = 4/5`, `T ≤ 72 < printedRHS`. -/
theorem erratum3d_thm_iter_complexity_guard :
    let α : ℝ := 1 / 10
    let η : ℝ := 1 / 100
    let εtilde : ℝ := 4 / 5
    let lamtilde : ℝ := 1
    let lam : ℝ := 1
    let β := |(max lamtilde 0) ^ ((1 : ℝ) / 2) - (max lam 0) ^ ((1 : ℝ) / 2)|
    let T := minHitTime (scalarRec 2 α η lamtilde) ((max lam 0) ^ ((1 : ℝ) / 2)) (εtilde + β)
    let bTrue := |Real.log (1 - (cConst 2) ^ ((1 : ℝ) / 2) - 1 / (2 * (2 : ℝ)))|
    chouStepCond 2 α η lamtilde ∧
      εtilde ∈ Set.Ioo 0 |α - (max lamtilde 0) ^ ((1 : ℝ) / 2)| ∧
      α ^ 2 < cConst 2 * lamtilde ∧
      εtilde + 2 * β < lamtilde ^ ((1 : ℝ) / 2) - α ∧
      (T : ℝ) ≤ 72 ∧
      ¬ ((1 / η) * tNPlus 2 lamtilde ((cConst 2 * lamtilde) ^ ((1 : ℝ) / 2)) α +
          (Real.log (lamtilde ^ ((1 : ℝ) / 2) / (εtilde + 2 * β)) - bTrue) /
            |Real.log (1 - η * 2 * lamtilde ^ (2 - 2 / (2 : ℝ)))| ≤ (T : ℝ)) := by
  intro α η εtilde lamtilde lam β T bTrue
  have hc2 : cConst 2 = 1 / 3 := cConst_two_eq
  have hβ : β = 0 := by dsimp only [β, lamtilde, lam]; norm_num
  have hchou : chouStepCond 2 α η lamtilde :=
    chouStepCond_two_one (by norm_num [η]) (by norm_num [α]) (by norm_num [η])
  have hinv := scalarRec_mem_Icc_of_gt (N := 2) (α := α) (η := η) (μ := 1)
    le_rfl (by norm_num [α]) (by norm_num [α]) (by norm_num [η]) (by norm_num [η])
  have hmono : Monotone (scalarRec 2 α η 1) := monotone_nat_of_le_succ fun k ↦ (hinv k).2.1
  have hd72_ge : 1 / 5 ≤ scalarRec 2 α η 1 72 := by
    by_contra hlt; push Not at hlt
    have hd_lt72 : ∀ k : ℕ, k ≤ 72 → scalarRec 2 α η 1 k < 1 / 5 := fun k hk ↦
      lt_of_le_of_lt (hmono hk) hlt
    have hd36_ge : 1419 / 10000 ≤ scalarRec 2 α η 1 36 := by
      by_cases h36 : 3 / 20 ≤ scalarRec 2 α η 1 36
      · linarith
      · push Not at h36
        have hstep36 : ∀ j : ℕ, j ≤ 36 →
            (40391 / 40000 : ℝ) ^ j * (1 / 10) ≤ scalarRec 2 α η 1 j := by
          intro j hj
          induction j with
          | zero => rw [pow_zero, one_mul, scalarRec_zero]
          | succ j ih =>
            have hj_le : j ≤ 36 := by omega
            have hdj_ub : scalarRec 2 α η 1 j ≤ 3 / 20 := le_trans (hmono hj_le) h36.le
            have hdj_nn : 0 ≤ scalarRec 2 α η 1 j := by
              have ha := (hinv j).1; dsimp only [α] at ha; linarith
            have h1_sq : 391 / 400 ≤ 1 - scalarRec 2 α η 1 j ^ 2 := by nlinarith
            have hstep : (40391 / 40000 : ℝ) * scalarRec 2 α η 1 j ≤
                scalarRec 2 α η 1 (j + 1) := by
              rw [scalarRec_succ]
              dsimp only [η]
              nlinarith
            have hmul := mul_le_mul_of_nonneg_left (ih hj_le)
              (by norm_num : (0 : ℝ) ≤ 40391 / 40000)
            rw [pow_succ']
            linarith
        have hpow36 : (1419 / 10000 : ℝ) ≤ (40391 / 40000 : ℝ) ^ 36 * (1 / 10) := by norm_num
        exact le_trans hpow36 (hstep36 36 le_rfl)
    have hstep72 : ∀ m : ℕ, m ≤ 36 →
        (631 / 625 : ℝ) ^ m * (1419 / 10000) ≤ scalarRec 2 α η 1 (36 + m) := by
      intro m hm
      induction m with
      | zero => simpa using hd36_ge
      | succ m ih =>
        have hm_le : m ≤ 36 := by omega
        have hdm_ub : scalarRec 2 α η 1 (36 + m) ≤ 1 / 5 := (hd_lt72 (36 + m) (by omega)).le
        have hdm_nn : 0 ≤ scalarRec 2 α η 1 (36 + m) := by
          have ha := (hinv (36 + m)).1; dsimp only [α] at ha; linarith
        have hstep : (631 / 625 : ℝ) * scalarRec 2 α η 1 (36 + m) ≤
            scalarRec 2 α η 1 (36 + m + 1) := by
          rw [scalarRec_succ]
          dsimp only [η]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left (ih hm_le) (by norm_num : (0 : ℝ) ≤ 631 / 625)
        rw [pow_succ', show 36 + (m + 1) = 36 + m + 1 by omega]
        linarith
    have hpow72 : (1 / 5 : ℝ) ≤ (631 / 625 : ℝ) ^ 36 * (1419 / 10000) := by norm_num
    linarith [hstep72 36 le_rfl]
  have hd72_abs : |scalarRec 2 α η 1 72 - 1| ≤ 4 / 5 := by
    have hle1 : scalarRec 2 α η 1 72 ≤ 1 := by simpa using (hinv 72).2.2
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hT_le : T ≤ 72 := by
    dsimp only [T]; rw [hβ, add_zero]
    simpa [lam, lamtilde] using minHitTime_le_of_le (tol := (4 / 5 : ℝ)) hd72_abs
  have hsq_lo : 57 / 100 < Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 57 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_hi : Real.sqrt (1 / 3) < 58 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 58 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp1_ge : 171 ≤ (1 / η) * tNPlus 2 1 (Real.sqrt (1 / 3)) (1 / 10) := by
    have hsplit : tNPlus 2 1 (Real.sqrt (1 / 3)) (1 / 10) =
        tNPlus 2 1 (7 / 50) (1 / 10) + tNPlus 2 1 (1 / 5) (7 / 50) +
          tNPlus 2 1 (7 / 25) (1 / 5) + tNPlus 2 1 (2 / 5) (7 / 25) +
          tNPlus 2 1 (57 / 100) (2 / 5) + tNPlus 2 1 (Real.sqrt (1 / 3)) (57 / 100) := by
      have h1 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 10) (b := 7 / 50) (c := 1 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 10) (b := 1 / 5) (c := 7 / 25)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 10) (b := 7 / 25) (c := 2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h4 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 10) (b := 2 / 5) (c := 57 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h5 := tNPlus_add (N := 2) (μ := 1) (a := 1 / 10) (b := 57 / 100)
        (c := Real.sqrt (1 / 3)) (by norm_num) (by norm_num) hsq_lo.le
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      linarith
    have hb1 := tNPlus_two_ge_of_le (a := 1 / 10) (b := 7 / 50) (by norm_num) (by norm_num)
      (by linarith)
    have hb2 := tNPlus_two_ge_of_le (a := 7 / 50) (b := 1 / 5) (by norm_num) (by norm_num)
      (by linarith)
    have hb3 := tNPlus_two_ge_of_le (a := 1 / 5) (b := 7 / 25) (by norm_num) (by norm_num)
      (by linarith)
    have hb4 := tNPlus_two_ge_of_le (a := 7 / 25) (b := 2 / 5) (by norm_num) (by norm_num)
      (by linarith)
    have hb5 := tNPlus_two_ge_of_le (a := 2 / 5) (b := 57 / 100) (by norm_num) (by norm_num)
      hsq_lo.le
    have hb6 : 0 ≤ tNPlus 2 1 (Real.sqrt (1 / 3)) (57 / 100) :=
      tNPlus_nonneg (by norm_num) hsq_lo.le (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hnum : (171 / 100 : ℝ) ≤ (7 / 50 - 1 / 10) / ((7 / 50) * (1 - (7 / 50) ^ 2)) +
        (1 / 5 - 7 / 50) / ((1 / 5) * (1 - (1 / 5) ^ 2)) +
        (7 / 25 - 1 / 5) / ((7 / 25) * (1 - (7 / 25) ^ 2)) +
        (2 / 5 - 7 / 25) / ((2 / 5) * (1 - (2 / 5) ^ 2)) +
        (57 / 100 - 2 / 5) / ((57 / 100) * (1 - (57 / 100) ^ 2)) := by norm_num
    have hη_eq : 1 / η = 100 := by norm_num [η]
    rw [hsplit, hη_eq]; linarith
  have hbTrue_lt : bTrue < 9 / 5 := by
    dsimp only [bTrue]
    rw [hc2, show (1 : ℝ) / 2 = 1 / 2 by rfl, ← Real.sqrt_eq_rpow]
    have hpos_arg : 0 < 1 - Real.sqrt (1 / 3) - 1 / (2 * 2) := by linarith
    have hlt1_arg : 1 - Real.sqrt (1 / 3) - 1 / (2 * 2) < 1 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [abs_of_neg (Real.log_neg hpos_arg hlt1_arg), ← Real.log_inv]
    have hinv_lt : (1 - Real.sqrt (1 / 3) - 1 / (2 * (2 : ℝ)))⁻¹ < 100 / 17 := by
      rw [show (100 / 17 : ℝ) = (17 / 100 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    have hlog100 : Real.log (100 / 17 : ℝ) < 9 / 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num),
        ← pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (show 5 ≠ 0 by omega),
        ← Real.exp_nat_mul]
      have hpow9 : Real.exp ((5 : ℕ) * (9 / 5 : ℝ)) = (Real.exp 1) ^ 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hgt9 : (2718 / 1000 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by omega)
      rw [hpow9]; norm_num at hgt9 ⊢; linarith
    exact lt_trans (Real.log_lt_log (inv_pos.mpr hpos_arg) hinv_lt) hlog100
  have hlog54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hnum_gt : -(9 / 5 : ℝ) < Real.log (5 / 4 : ℝ) - bTrue := by linarith
  have hden_ge : 1 / 50 ≤ |Real.log (49 / 50 : ℝ)| := by
    have h49 : (1 : ℝ) - 1 / 50 = 49 / 50 := by norm_num
    have h := abs_log_one_sub_ge (r := (1 / 50 : ℝ)) (by norm_num) (by norm_num)
    rwa [h49] at h
  have hp2_ge : -90 ≤ (Real.log (5 / 4 : ℝ) - bTrue) / |Real.log (49 / 50 : ℝ)| := by
    by_cases hnonpos : Real.log (5 / 4 : ℝ) - bTrue ≤ 0
    · have hdiv : (-(Real.log (5 / 4 : ℝ) - bTrue)) / |Real.log (49 / 50 : ℝ)| ≤ 90 := by
        calc
          (-(Real.log (5 / 4 : ℝ) - bTrue)) / |Real.log (49 / 50 : ℝ)|
              ≤ (9 / 5) / (1 / 50) := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden_ge
          _ = 90 := by norm_num
      rw [neg_div] at hdiv; linarith
    · push Not at hnonpos
      have hpos : 0 ≤ (Real.log (5 / 4 : ℝ) - bTrue) / |Real.log (49 / 50 : ℝ)| := by positivity
      linarith
  refine ⟨hchou, ?_, ?_, ?_, by exact_mod_cast hT_le, ?_⟩
  · dsimp only [lamtilde]; rw [max_eq_left (by norm_num), Real.one_rpow]; norm_num [α, εtilde]
  · rw [hc2]; norm_num [α, lamtilde]
  · dsimp only [lamtilde]; rw [hβ, mul_zero, add_zero, Real.one_rpow]; norm_num [α, εtilde]
  · have hT_real : (T : ℝ) ≤ 72 := by exact_mod_cast hT_le
    dsimp only [lamtilde]
    rw [hc2, mul_one, show (1 / 3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 3) by
      rw [← Real.sqrt_eq_rpow], hβ, mul_zero, add_zero, Real.one_rpow]
    have hp1' : 171 ≤ 100 * tNPlus 2 1 (Real.sqrt (1 / 3)) (1 / 10) := by
      simpa [η] using hp1_ge
    norm_num [η, εtilde]
    have hsqrt_inv : (Real.sqrt 3)⁻¹ = Real.sqrt (1 / 3) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
    rw [hsqrt_inv]
    linarith

/-- Note 3e (`main_ACHA.tex` Theorem 4.3, line 643): for `N ≥ 4` with `c_N λ̃ < α^N < λ̃`, `tNId`
uses contraction factor `c_N` rather than `c_N^{2 - 2/N}`, so `⌈tNId⌉_+` strictly undercounts
`T̃`. At `N = 4`, `λ = λ̃ = 1`, `α = 2023/2500`, `η = 1/10`, `ε̃ = 4/25`, all standing
hypotheses hold yet `⌈tNId 4 1 (4/25) (2023/2500) (1/10)⌉₊ = 1 < 2 ≤ Ttilde`. -/
theorem erratum3e_thm_iter_complexity_N4 :
    let α : ℝ := 2023 / 2500
    let η : ℝ := 1 / 10
    let εtilde : ℝ := 4 / 25
    let lamtilde : ℝ := 1
    let Ttilde :=
      minHitTime (scalarRec 4 α η lamtilde) ((max lamtilde 0) ^ ((1 : ℝ) / 4)) εtilde
    chouStepCond 4 α η lamtilde ∧
      εtilde ∈ Set.Ioo 0 |α - (max lamtilde 0) ^ ((1 : ℝ) / 4)| ∧
      cConst 4 * lamtilde < α ^ 4 ∧
      α ^ 4 < lamtilde ∧
      ⌈tNId 4 lamtilde εtilde α η⌉₊ = 1 ∧
      2 ≤ Ttilde ∧
      (⌈tNId 4 lamtilde εtilde α η⌉₊ : ℝ) < (Ttilde : ℝ) := by
  intro α η εtilde lamtilde Ttilde
  have hc4 : cConst 4 = 3 / 7 := by rw [cConst_def]; norm_num
  have hchou : chouStepCond 4 α η lamtilde := by
    refine ⟨by norm_num [η], ?_⟩
    dsimp only [lamtilde]; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num [α, η]
  have hne : {k : ℕ | |scalarRec 4 α η 1 k - 1| ≤ εtilde}.Nonempty := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_scalarRec (by decide : 2 ≤ 4) (by norm_num [α]) hchou) εtilde
      (by norm_num [εtilde])
    have hk := (hK K le_rfl).le
    rw [Real.dist_eq] at hk
    refine ⟨K, ?_⟩
    simpa [lamtilde] using hk
  have hd0 : ¬ (|scalarRec 4 α η 1 0 - 1| ≤ εtilde) := by
    rw [scalarRec_zero]; norm_num [α, εtilde]
  have hd1 : ¬ (|scalarRec 4 α η 1 1 - 1| ≤ εtilde) := by
    simp only [scalarRec_succ, scalarRec_zero]; norm_num [α, η, εtilde]
  have hT_ge : 2 ≤ Ttilde := by
    dsimp only [Ttilde, lamtilde]
    rw [max_eq_left (by norm_num), Real.one_rpow, minHitTime_def]
    refine le_csInf hne fun k hk ↦ ?_
    rcases k with _ | _ | m
    · exact absurd hk hd0
    · exact absurd hk hd1
    · omega
  have hu_lo : 101 / 125 < (3 / 7 : ℝ) ^ ((1 : ℝ) / 4) := by
    by_contra hle; push Not at hle
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 4
    have h4 := rpow_one_div_pow_nat (N := 4) (by norm_num : (0 : ℝ) ≤ 3 / 7) (by decide)
    push_cast at h4; rw [h4] at hp; norm_num at hp
  have hu_hi : (3 / 7 : ℝ) ^ ((1 : ℝ) / 4) < 21 / 25 := by
    by_contra hle; push Not at hle
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 25) hle 4
    have h4 := rpow_one_div_pow_nat (N := 4) (by norm_num : (0 : ℝ) ≤ 3 / 7) (by decide)
    push_cast at h4; rw [h4] at hp; norm_num at hp
  have h1u_pos : 0 < 1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have h1u_lt1 : 1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4) < 1 := by linarith
  have habs_eq :
      |Real.log (1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4))| =
        -Real.log (1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4)) :=
    abs_of_neg (Real.log_neg h1u_pos h1u_lt1)
  have hnum_pos :
      0 < Real.log (25 / 4) - |Real.log (1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4))| := by
    rw [habs_eq, sub_neg_eq_add, ← Real.log_mul (by norm_num) h1u_pos.ne']
    exact Real.log_pos (by linarith)
  have hnum_lt :
      Real.log (25 / 4) - |Real.log (1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4))| < Real.log (35 / 29) := by
    rw [habs_eq, sub_neg_eq_add, ← Real.log_mul (by norm_num) h1u_pos.ne']
    exact Real.log_lt_log (mul_pos (by norm_num) h1u_pos) (by linarith)
  have ht_eq :
      tNId 4 lamtilde εtilde α η =
        (Real.log (25 / 4) - |Real.log (1 - (3 / 7 : ℝ) ^ ((1 : ℝ) / 4))|) /
          |Real.log (29 / 35)| := by
    dsimp only [lamtilde]
    rw [tNId_def, ite_eq_left (by norm_num [α]), ite_eq_right (by rw [hc4]; norm_num [α]), hc4]
    push_cast; rw [Real.one_rpow, Real.one_rpow, zero_add]; norm_num [α, η, εtilde]
  have hden_eq : |Real.log (29 / 35 : ℝ)| = Real.log (35 / 29) := by
    rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv]; norm_num
  have hden_pos : 0 < |Real.log (29 / 35 : ℝ)| := by
    rw [hden_eq]; exact Real.log_pos (by norm_num)
  have ht_pos : 0 < tNId 4 lamtilde εtilde α η := by rw [ht_eq]; positivity
  have ht_lt : tNId 4 lamtilde εtilde α η < 1 := by
    rw [ht_eq, div_lt_one hden_pos, hden_eq]; exact hnum_lt
  have hceil_eq : ⌈tNId 4 lamtilde εtilde α η⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast ht_lt.le)) (Nat.ceil_pos.mpr ht_pos)
  refine ⟨hchou, ?_, by rw [hc4]; norm_num [α, lamtilde], by norm_num [α, lamtilde], hceil_eq,
    hT_ge, ?_⟩
  · dsimp only [lamtilde]; rw [max_eq_left (by norm_num), Real.one_rpow]; norm_num [α, εtilde]
  · rw [hceil_eq]; exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hT_ge

/-! ### 4. Note 4: Theorem 4.4 (`main_ACHA.tex` lines 724, 728, 732) -/

/-- Note 4a (`main_ACHA.tex` line 724): for `E ≠ 0`, `dmfProdTraj` converges to `posPart hWtilde`,
not `posPart hWhat`. At `N = 2`, `What = Matrix.diagonal ![2, 1]`, `E = Matrix.diagonal ![1/4, 0]`,
`α = 1/2`, `η = 1/10`, `dmfProdTraj` does not converge to `posPart hWhat`. -/
theorem erratum4a_thm_dp_pos_eigen_recov_limit :
    let What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 0]
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let α : ℝ := 1 / 2
    let η : ℝ := 1 / 10
    E.IsHermitian ∧
      (What + E).IsHermitian ∧
      0 < spectralGap (sortedEig hWhat) ∧
      Matrix.spectralNorm E ≤ spectralGap (sortedEig hWhat) / 2 ∧
      0 < η ∧
      η < 1 / ((3 * (2 : ℝ) - 2) *
        (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 2))) ^ (2 * 2 - 2)) ∧
      ¬ Tendsto (dmfProdTraj 2 2 α η (What + E)) atTop (nhds (posPart hWhat)) := by
  intro What E hWhat α η
  have hE : E.IsHermitian := Matrix.isHermitian_diagonal _
  have hWtilde : (What + E).IsHermitian := hWhat.add hE
  have hlam : sortedEig hWhat = ![2, 1] := funext (sortedEig_diag2 (by norm_num) hWhat)
  have hWtilde_eq : What + E = Matrix.diagonal ![9 / 4, 1] := by
    rw [diag_add_diag]; congr 1; ext i; fin_cases i <;> norm_num
  have hmu : sortedEig hWtilde = ![9 / 4, 1] := by
    have hD : (Matrix.diagonal ![9 / 4, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      rw [← hWtilde_eq]; exact hWtilde
    ext i; simpa [hWtilde_eq] using sortedEig_diag2 (by norm_num : (1 : ℝ) ≤ 9 / 4) hD i
  have hgap : spectralGap (sortedEig hWhat) = 1 := by
    rw [hlam, spectralGap_diag2 (by norm_num)]; norm_num
  have hEn : Matrix.spectralNorm E = 1 / 4 :=
    spectralNorm_diag2 le_rfl (by norm_num)
  have hWtn : Matrix.spectralNorm (What + E) = 9 / 4 := by
    rw [hWtilde_eq]; exact spectralNorm_diag2 (by norm_num) (by norm_num)
  have hsqrt94 : (9 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 3 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη₁ : η < 1 / ((3 * (2 : ℝ) - 2) *
      (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 2))) ^ (2 * 2 - 2)) := by
    rw [hWtn, hsqrt94]; norm_num [α, η]
  refine ⟨hE, hWtilde, by rw [hgap]; norm_num, by rw [hEn, hgap]; norm_num, by norm_num [η],
    hη₁, ?_⟩
  have hη₁' : η < 1 / ((3 * ((2 : ℕ) : ℝ) - 2) *
      (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2)) := by
    push_cast; exact hη₁
  have htend := (thm_dp_pos_eigen_recov (N := 2) le_rfl (by norm_num [α])
    (by norm_num : (0 : ℝ) < 1) hWhat hE hWtilde (by norm_num [η]) hη₁').1
  have hpos_What : posPart hWhat = What := by
    rw [posPart_def,
      show (fun i : Fin 2 ↦ max (sortedEig hWhat i) 0) = sortedEig hWhat from
        funext fun i ↦ max_eq_left (by rw [hlam]; fin_cases i <;> norm_num)]
    exact (spectral_decomp_eigMatrix hWhat).symm
  have hpos_Wtilde : posPart hWtilde = What + E := by
    rw [posPart_def,
      show (fun i : Fin 2 ↦ max (sortedEig hWtilde i) 0) = sortedEig hWtilde from
        funext fun i ↦ max_eq_left (by rw [hmu]; fin_cases i <;> norm_num)]
    exact (spectral_decomp_eigMatrix hWtilde).symm
  intro hbad
  have heq := tendsto_nhds_unique htend hbad
  rw [hpos_Wtilde, hpos_What, hWtilde_eq] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [What] at h00
  norm_num at h00

/-- Note 4b (`main_ACHA.tex` lines 728, 732): without `α^N ≤ λ̃_i`, the linear bound
`(4√2 M^N / δ_s + 1) ‖E‖ + ε̃ N λ̃_i^{1 - 1/N}` fails for `k ≥ T_N^{Id}(λ̃_i, ε̃, α, η)`.
At `N = 2`, `What = Matrix.diagonal ![2, 1/25]`, `E = 0`, `α = 1`, `η = 1/10`, `ε̃ = 199/200`,
`k = 2 ≥ tNId`, the error exceeds `2 ε̃ (1/25)^{1/2} = 199/500`. -/
theorem erratum4b_thm_dp_pos_eigen_recov_init :
    let What : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 25]
    let E : Matrix (Fin 2) (Fin 2) ℝ := 0
    let hWhat : What.IsHermitian := Matrix.isHermitian_diagonal _
    let hWtilde : (What + E).IsHermitian := hWhat.add Matrix.isHermitian_zero
    let α : ℝ := 1
    let η : ℝ := 1 / 10
    let εtilde : ℝ := 199 / 200
    let M := max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / 2))
    let δs := spectralGap (sortedEig hWhat)
    0 < δs ∧
      Matrix.spectralNorm E ≤ δs / 2 ∧
      0 < η ∧
      η < 1 / ((3 * (2 : ℝ) - 2) * M ^ (2 * 2 - 2)) ∧
      tNId 2 (sortedEig hWtilde 1) εtilde α η ≤ (2 : ℕ) ∧
      (4 * Real.sqrt 2 * M ^ 2 / δs + 1) * Matrix.spectralNorm E +
          εtilde * 2 * (sortedEig hWtilde 1) ^ (1 - 1 / (2 : ℝ)) <
        |((eigMatrix hWhat)ᵀ * dmfProdTraj 2 2 α η (What + E) 2 * eigMatrix hWhat) 1 1 -
          max (sortedEig hWhat 1) 0| := by
  intro What E hWhat hWtilde α η εtilde M δs
  have hlam : sortedEig hWhat = ![2, 1 / 25] := funext (sortedEig_diag2 (by norm_num) hWhat)
  have hWtilde_eq : What + E = What := by simp [E]
  have hmu1 : sortedEig hWtilde 1 = 1 / 25 := by simp [hWtilde_eq, hlam]
  have hgap : δs = 49 / 25 := by
    dsimp only [δs]; rw [hlam, spectralGap_diag2 (by norm_num)]; norm_num
  have hEn : Matrix.spectralNorm E = 0 := by simp [E]
  have hWtn : Matrix.spectralNorm (What + E) = 2 := by
    rw [hWtilde_eq]; exact spectralNorm_diag2 (by norm_num) (by norm_num)
  have hM_sq : M ^ 2 = 2 := by
    have hge1 : 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hM_eq : M = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp only [M]; rw [hWtn]; exact max_eq_right (by simpa [α] using hge1)
    rw [hM_eq, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
  have hη₁ : η < 1 / ((3 * (2 : ℝ) - 2) * M ^ (2 * 2 - 2)) := by
    rw [show 2 * 2 - 2 = 2 by rfl, hM_sq]; norm_num [η]
  have htN_le : tNId 2 (sortedEig hWtilde 1) εtilde α η ≤ (2 : ℕ) := by
    rw [hmu1, tNId_def, ite_eq_right (by norm_num [α] : ¬ α ^ 2 < 1 / 25),
      ite_eq_left (by norm_num : (0 : ℝ) < 1 / 25)]
    have hlog_num : Real.log (α / εtilde) ≤ 1 / 199 := by
      have : α / εtilde = 200 / 199 := by norm_num [α, εtilde]
      rw [this]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200 / 199)]
    have hlog_den :
        1 / 125 ≤ |Real.log (1 - η * (2 : ℝ) * (1 / 25 : ℝ) ^ (2 - 2 / (2 : ℝ)))| := by
      have harg : 1 - η * (2 : ℝ) * (1 / 25 : ℝ) ^ (2 - 2 / (2 : ℝ)) = 124 / 125 := by
        norm_num [η]
      rw [harg, abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
        show (124 / 125 : ℝ)⁻¹ = 125 / 124 by norm_num]
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 124 / 125)
      rw [Real.log_div (by norm_num) (by norm_num)] at hle ⊢
      linarith
    have hdiv : Real.log (α / εtilde) /
        |Real.log (1 - η * (2 : ℝ) * (1 / 25 : ℝ) ^ (2 - 2 / (2 : ℝ)))| ≤ 125 / 199 := by
      calc
        Real.log (α / εtilde) /
            |Real.log (1 - η * (2 : ℝ) * (1 / 25 : ℝ) ^ (2 - 2 / (2 : ℝ)))|
            ≤ (1 / 199) / (1 / 125) :=
              div_le_div₀ (by norm_num) hlog_num (by norm_num) hlog_den
        _ = 125 / 199 := by norm_num
    norm_num at hdiv ⊢; linarith
  have hdiag_val :
      ((eigMatrix hWhat)ᵀ * dmfProdTraj 2 2 α η (What + E) 2 * eigMatrix hWhat) 1 1 =
        (scalarRec 2 α η (1 / 25) 2) ^ 2 := by
    rw [hWtilde_eq, lemma_dp_dynamics_prod 2 2 α η hWhat 2]
    have hassoc : (eigMatrix hWhat)ᵀ * (eigMatrix hWhat *
          Matrix.diagonal (fun i ↦ (scalarRec 2 α η (sortedEig hWhat i) 2) ^ 2) *
          (eigMatrix hWhat)ᵀ) * eigMatrix hWhat =
        ((eigMatrix hWhat)ᵀ * eigMatrix hWhat) *
          Matrix.diagonal (fun i ↦ (scalarRec 2 α η (sortedEig hWhat i) 2) ^ 2) *
          ((eigMatrix hWhat)ᵀ * eigMatrix hWhat) := by
      simp only [Matrix.mul_assoc]
    change ((eigMatrix hWhat)ᵀ * (eigMatrix hWhat *
        Matrix.diagonal (fun i ↦ (scalarRec 2 α η (sortedEig hWhat i) 2) ^ 2) *
        (eigMatrix hWhat)ᵀ) * eigMatrix hWhat) 1 1 = _
    rw [hassoc, eigMatrix_transpose_mul_self hWhat, Matrix.one_mul, Matrix.mul_one,
      Matrix.diagonal_apply_eq, hlam]
    rfl
  refine ⟨by rw [hgap]; norm_num, by rw [hEn, hgap]; norm_num, by norm_num [η], hη₁, htN_le, ?_⟩
  have hrpow : (1 / 25 : ℝ) ^ (1 - 1 / (2 : ℝ)) = 1 / 5 := by
    rw [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hEn, hmu1, hrpow, hdiag_val]
  have hlam1 : sortedEig hWhat 1 = 1 / 25 := by rw [hlam]; rfl
  rw [hlam1, max_eq_left (by norm_num)]
  simp only [scalarRec_succ, scalarRec_zero]
  norm_num [α, η, εtilde]

end Papers.arxiv_2605_28613
