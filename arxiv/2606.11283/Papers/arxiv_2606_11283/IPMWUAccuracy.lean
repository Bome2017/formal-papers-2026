module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.IPMWU
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1: Accuracy Rates of `IPMWU` (arXiv:2606.11283)

Formalization of **Theorem 1 (`thm:implicit_pmwu_accuracy`, Section 4, `main.tex:502-540`)** of
Ghazi, Guzmán, Kamath, Knop, Kumar, and Manurangsi (`arXiv:2606.11283`).

## Main results

* `implicit_pmwu_accuracy_pure`: pure `(ε, 0)`-DP rate
  `30 · ((d / (n ε)) · ln (|F| · d · n · ε))^{1/3}` with explicit polynomial parameters `m, 1 / τ`.
* `implicit_pmwu_accuracy_approx`: approximate `(ε, δ)`-DP rate
  `84 · ((√(d · ln (1 / δ)) / (n ε)) · ln (|F| · d · n · ε))^{1/2}` with explicit polynomial
  parameters `m, 1 / τ`.
* `ipmwu_accuracy_nonvacuity_witness`: concrete non-vacuity witness satisfying all joint hypotheses.

Note: `thm:IPMWU_run_time_accuracy` (`main.tex:544-546`) depends strictly on the refuted FPT Gibbs
sampler `thm:Gibbs_sampler_correctness_runtime` (see `DynamicProgram.lean` and `README.md`) and is
omitted here.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2606_11283

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    nlinarith
  have h := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at h

/-- Shared parameter bounds for `IPMWU` in the nontrivial regime `0 < τ < 1 / 2` with `M ≥ 2`,
`1 / τ ≤ M`, and `|F| · d ≤ M`. -/
private theorem ipmwu_param_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (hd : 1 ≤ d) {τ M : ℝ} (hτ0 : 0 < τ) (hτ_half : τ < 1 / 2) (hM2 : 2 ≤ M)
    (hinv_le : 1 / τ ≤ M) (hFd_le : (Fintype.card ι : ℝ) * d ≤ M) :
    ((ipmwuRounds d τ : ℝ) ≤ 21 * (d : ℝ) / τ ^ 2) ∧
    (Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M)) ≤ 11 * Real.log M) ∧
    (Real.sqrt ((1 / ((Nat.ceil ((9 / τ ^ 2) *
      Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M))) + 1 : ℕ) : ℝ)) *
      Real.log (2 * (Fintype.card ι : ℝ) / ((1 / M) / (3 * (ipmwuRounds d τ : ℝ))))) ≤ τ / 3) ∧
    (((Nat.ceil ((9 / τ ^ 2) *
      Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M))) + 1 : ℕ) : ℝ) ≤
      100 * M ^ 3) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hF1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hM0 : 0 < M := by linarith
  have hT_pos : 0 < ipmwuRounds d τ := ipmwuRounds_pos d τ
  have hT1 : (1 : ℝ) ≤ ipmwuRounds d τ := by exact_mod_cast hT_pos
  have hT_le : (ipmwuRounds d τ : ℝ) ≤ 21 * (d : ℝ) / τ ^ 2 := by
    rw [ipmwuRounds_eq]
    have hceil : (Nat.ceil (20 * (d : ℝ) / τ ^ 2) : ℝ) < 20 * (d : ℝ) / τ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h4 : 4 < 1 / τ ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hτ0)]
      nlinarith
    have hd4 : 2 ≤ (d : ℝ) / τ ^ 2 := by
      have : (d : ℝ) / τ ^ 2 = (d : ℝ) * (1 / τ ^ 2) := by ring
      rw [this]; nlinarith
    have hsum : 20 * (d : ℝ) / τ ^ 2 + (d : ℝ) / τ ^ 2 = 21 * (d : ℝ) / τ ^ 2 := by ring
    push_cast
    linarith
  have hinv_sq : 1 / τ ^ 2 ≤ M ^ 2 := by
    have h1 : (1 / τ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
    simpa [one_div, inv_pow] using h1
  have harg_le : 6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M) ≤ M ^ 11 := by
    have h126 : (126 : ℝ) ≤ M ^ 7 := by
      have h27 : (2 : ℝ) ^ 7 ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM2 7
      norm_num at h27
      linarith
    calc 6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M)
        = 6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) * M := by field_simp
      _ ≤ 6 * (Fintype.card ι : ℝ) * (21 * (d : ℝ) / τ ^ 2) * M := by gcongr
      _ = 126 * ((Fintype.card ι : ℝ) * d) * (1 / τ ^ 2) * M := by ring
      _ ≤ M ^ 7 * M * M ^ 2 * M := by gcongr
      _ = M ^ 11 := by ring
  have hlog_le :
      Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M)) ≤ 11 * Real.log M := by
    calc Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M))
        ≤ Real.log (M ^ 11) := Real.log_le_log (by positivity) harg_le
      _ = 11 * Real.log M := by rw [Real.log_pow]; norm_num
  have harg_eq : 2 * (Fintype.card ι : ℝ) / ((1 / M) / (3 * (ipmwuRounds d τ : ℝ))) =
      6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M) := by
    field_simp; ring
  have harg_ge1 : 1 ≤ 6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M) := by
    have h2 : 6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M) =
        6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) * M := by field_simp
    rw [h2]
    have h12 : 1 ≤ (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) := by nlinarith
    nlinarith
  have hlog_nonneg :
      0 ≤ Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M)) :=
    Real.log_nonneg harg_ge1
  set L : ℝ := Real.log (6 * (Fintype.card ι : ℝ) * (ipmwuRounds d τ : ℝ) / (1 / M))
  set m : ℕ := Nat.ceil ((9 / τ ^ 2) * L) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_sub : Real.sqrt ((1 / (m : ℝ)) *
      Real.log (2 * (Fintype.card ι : ℝ) / ((1 / M) / (3 * (ipmwuRounds d τ : ℝ))))) ≤ τ / 3 := by
    rw [harg_eq, Real.sqrt_le_left (by positivity)]
    have hm_ge : (9 / τ ^ 2) * L ≤ m := by
      have h1 : (9 / τ ^ 2) * L ≤ (Nat.ceil ((9 / τ ^ 2) * L) : ℝ) := Nat.le_ceil _
      have h2 : (m : ℝ) = (Nat.ceil ((9 / τ ^ 2) * L) : ℝ) + 1 := by
        dsimp [m]; push_cast; rfl
      linarith
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [one_div_mul_eq_div, div_le_iff₀ hmR]
    have hsq : (τ / 3) ^ 2 = τ ^ 2 / 9 := by ring
    rw [hsq]
    have hmul : (τ ^ 2 / 9) * ((9 / τ ^ 2) * L) = L := by field_simp
    have hprod := mul_le_mul_of_nonneg_left hm_ge (show 0 ≤ τ ^ 2 / 9 by positivity)
    change L ≤ τ ^ 2 / 9 * (m : ℝ)
    linarith only [hmul, hprod]
  have hm_poly : (m : ℝ) ≤ 100 * M ^ 3 := by
    have hceil : (Nat.ceil ((9 / τ ^ 2) * L) : ℝ) < (9 / τ ^ 2) * L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlogM_le : Real.log M ≤ M := by linarith [Real.log_le_sub_one_of_pos hM0]
    have hterm : (9 / τ ^ 2) * L ≤ 99 * M ^ 3 := by
      have h1 : 9 / τ ^ 2 ≤ 9 * M ^ 2 := by
        have : 9 / τ ^ 2 = 9 * (1 / τ ^ 2) := by ring
        rw [this]; linarith
      have h2 : L ≤ 11 * M := by linarith
      calc (9 / τ ^ 2) * L ≤ (9 * M ^ 2) * (11 * M) :=
            mul_le_mul h1 h2 hlog_nonneg (by positivity)
        _ = 99 * M ^ 3 := by ring
    have hM3 : 2 ≤ M ^ 3 := by nlinarith
    have hm_eq : (m : ℝ) = (Nat.ceil ((9 / τ ^ 2) * L) : ℝ) + 1 := by
      dsimp [m]; push_cast; rfl
    linarith
  exact ⟨hT_le, hlog_le, hm_sub, hm_poly⟩

/-- **Theorem 1 (Pure-DP, `thm:implicit_pmwu_accuracy`, `main.tex:502-510`)**:
for any nonempty finite query family `F` on `{0, 1}^d` (`d ≥ 1`), dataset size `n ≥ 1`, and
privacy parameter `ε > 0` with `2 ≤ |F| · d · n · ε`, there exist parameters `(τ, η, m)` with
`1 / τ ≤ |F| · d · n · max ε 1` and `m ≤ 100 · (|F| · d · n · max ε 1)³` such that Algorithm 1
(`alg:IPMWU`) is `(ε, 0)`-DP and achieves expected `ℓ∞` error at most
`30 · ((d / (n ε)) · ln (|F| · d · n · ε))^{1/3}`. -/
theorem implicit_pmwu_accuracy_pure {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (F : ι → BoolQuery d) {ε : ℝ} (hε : 0 < ε)
    (hM : 2 ≤ (Fintype.card ι : ℝ) * d * n * ε) :
    ∃ (τ η : ℝ) (m : ℕ), 0 < τ ∧ 0 < η ∧ 0 < m ∧
      (1 / τ ≤ (Fintype.card ι : ℝ) * d * n * max ε 1) ∧
      ((m : ℝ) ≤ 100 * ((Fintype.card ι : ℝ) * d * n * max ε 1) ^ 3) ∧
      ∃ (hstep : 0 < 1 / ((n : ℝ) * ipmwuEpsStep (ipmwuRounds d τ) ε 0)),
        DifferentiallyPrivate HammingAdjacent
          (ipmwu F m τ η (ipmwuEpsStep (ipmwuRounds d τ) ε 0) hstep) ε 0 ∧
        ∀ X : Dataset n d,
          expectedOptionQueryError F X
            (ipmwu F m τ η (ipmwuEpsStep (ipmwuRounds d τ) ε 0) hstep X) ≤
              30 * ((d : ℝ) / ((n : ℝ) * ε) *
                Real.log ((Fintype.card ι : ℝ) * d * n * ε)) ^ ((1 : ℝ) / 3) := by
  set M : ℝ := (Fintype.card ι : ℝ) * d * n * ε
  set M' : ℝ := (Fintype.card ι : ℝ) * d * n * max ε 1
  have hM_le_M' : M ≤ M' := mul_le_mul_of_nonneg_left (le_max_left ε 1) (by positivity)
  have hM0 : 0 < M := by linarith
  have hlogM_gt : 1 / 2 < Real.log M :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hM)
  set A : ℝ := (d : ℝ) / ((n : ℝ) * ε) * Real.log M
  have hA_pos : 0 < A := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [A]; positivity
  set τ₀ : ℝ := 15 * A ^ ((1 : ℝ) / 3)
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; positivity
  by_cases hbig : 1 / 2 ≤ τ₀
  · have hstep : 0 < 1 / ((n : ℝ) * ipmwuEpsStep (ipmwuRounds d 1) ε 0) := by
      have h1 := ipmwuEpsStep_pos_pure (ipmwuRounds_pos d 1) hε
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    refine ⟨1, 1 / 3, 1, one_pos, by norm_num, one_pos, ?_, ?_, hstep,
      ipmwu_pure_dp (by omega) F 1 1 (1 / 3) hε hstep, fun X ↦ ?_⟩
    · have : (1 : ℝ) ≤ M' := by linarith
      simpa using this
    · have hM'2 : 2 ≤ M' := by linarith only [hM, hM_le_M']
      have hM'3 : (2 : ℝ) ^ 3 ≤ M' ^ 3 := pow_le_pow_left₀ (by norm_num) hM'2 3
      norm_num at hM'3
      push_cast; linarith only [hM'3]
    · have herr1 := expectedOptionQueryError_le_one F X
        (ipmwu F 1 1 (1 / 3) (ipmwuEpsStep (ipmwuRounds d 1) ε 0) hstep X)
      have h2τ : 30 * A ^ ((1 : ℝ) / 3) = 2 * τ₀ := by dsimp [τ₀]; ring
      linarith only [herr1, hbig, h2τ]
  · push Not at hbig
    have hτ_cube : τ₀ ^ 3 = 3375 * A := by
      dsimp [τ₀]
      rw [mul_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hA_pos.le]
      norm_num
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hF1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnε_gt1 : 1 < (n : ℝ) * ε := by
      have hcube_lt : τ₀ ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hbig hτ₀_pos.le (by norm_num)
      norm_num at hcube_lt
      have hA_lt : A < 1 / 27000 := by linarith only [hcube_lt, hτ_cube]
      have hd_div : (d : ℝ) / ((n : ℝ) * ε) * (1 / 2) < A := by
        dsimp [A]
        exact mul_lt_mul_of_pos_left hlogM_gt (by positivity)
      have hdnε : (d : ℝ) / ((n : ℝ) * ε) < 1 / 13500 := by linarith only [hd_div, hA_lt]
      rw [div_lt_iff₀ (by positivity)] at hdnε
      linarith only [hdnε, hdR]
    have hFd_le : (Fintype.card ι : ℝ) * d ≤ M := by
      have hMeq : M = ((Fintype.card ι : ℝ) * d) * ((n : ℝ) * ε) := by dsimp [M]; ring
      rw [hMeq]
      exact le_mul_of_one_le_right (by positivity) hnε_gt1.le
    have hτ_ge_3ζ : 3 / M ≤ τ₀ := by
      have hAd : A = ((Fintype.card ι : ℝ) * (d : ℝ) ^ 2 / M) * Real.log M := by
        dsimp [A, M]; field_simp
      have hA_low : (1 / 2) / M ≤ A := by
        rw [hAd]
        have h1 : 1 / M ≤ (Fintype.card ι : ℝ) * (d : ℝ) ^ 2 / M := by
          refine div_le_div_of_nonneg_right ?_ hM0.le
          have hd2 : 1 ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
          exact one_le_mul_of_one_le_of_one_le hF1 hd2
        have hmul := mul_le_mul h1 hlogM_gt.le (by norm_num) (by positivity)
        have heq : 1 / M * (1 / 2) = (1 / 2) / M := by ring
        linarith only [hmul, heq]
      have hcube_low : (3 / M) ^ 3 ≤ τ₀ ^ 3 := by
        rw [hτ_cube, div_pow]
        have hM2_ge : 4 ≤ M ^ 2 := by nlinarith only [hM]
        have h1 : 27 / M ^ 3 ≤ 3375 / (2 * M) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM3 : 4 * M ≤ M ^ 3 := by
            have : M ^ 3 = M ^ 2 * M := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right hM2_ge hM0.le
          linarith only [hM3, hM0]
        have h2 : 3375 / (2 * M) ≤ 3375 * A := by
          have : 3375 * ((1 / 2) / M) = 3375 / (2 * M) := by ring
          linarith only [this, mul_le_mul_of_nonneg_left hA_low (by norm_num : (0 : ℝ) ≤ 3375)]
        norm_num
        linarith only [h1, h2]
      by_contra hlt
      push Not at hlt
      have hcube : τ₀ ^ 3 < (3 / M) ^ 3 := pow_lt_pow_left₀ hlt hτ₀_pos.le (by norm_num)
      linarith only [hcube, hcube_low]
    have hinv_le : 1 / τ₀ ≤ M := by
      rw [div_le_iff₀ hτ₀_pos]
      have h3 : 3 ≤ τ₀ * M := (div_le_iff₀ hM0).mp hτ_ge_3ζ
      linarith
    obtain ⟨hT_le, hlog_le, hm_sub, hm_poly⟩ :=
      ipmwu_param_bounds (ι := ι) hd hτ₀_pos hbig hM hinv_le hFd_le
    set T := ipmwuRounds d τ₀
    set m := Nat.ceil ((9 / τ₀ ^ 2) *
      Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M))) + 1
    set εstep := ipmwuEpsStep T ε 0
    have hεstep_pos : 0 < εstep := ipmwuEpsStep_pos_pure (ipmwuRounds_pos d τ₀) hε
    have hstep : 0 < 1 / ((n : ℝ) * εstep) := by positivity
    have h_exp : 2 * (1 / (n : ℝ)) / εstep *
        (Real.log (2 * (Fintype.card ι : ℝ)) + Real.log (3 * (T : ℝ) / (1 / M))) ≤ τ₀ / 3 := by
      have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (ipmwuRounds_pos d τ₀)
      have hlog_add : Real.log (2 * (Fintype.card ι : ℝ)) + Real.log (3 * (T : ℝ) / (1 / M)) =
          Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp; ring
      rw [hlog_add]
      have hcoef : 2 * (1 / (n : ℝ)) / εstep = 4 * (T : ℝ) / ((n : ℝ) * ε) := by
        dsimp [εstep]
        rw [ipmwuEpsStep_pure_eq]
        field_simp; ring
      rw [hcoef]
      have hlog_nonneg : 0 ≤ Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M)) := by
        have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (ipmwuRounds_pos d τ₀)
        have hge : 1 ≤ 6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M) := by
          have : 6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M) =
              6 * (Fintype.card ι : ℝ) * (T : ℝ) * M := by field_simp
          rw [this]
          have h12 : 1 ≤ (Fintype.card ι : ℝ) * (T : ℝ) := by nlinarith
          nlinarith
        exact Real.log_nonneg hge
      have hA_eq : A = τ₀ ^ 3 / 3375 := by linarith
      calc 4 * (T : ℝ) / ((n : ℝ) * ε) * Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M))
          ≤ 4 * (21 * (d : ℝ) / τ₀ ^ 2) / ((n : ℝ) * ε) * (11 * Real.log M) := by gcongr
        _ = (924 / τ₀ ^ 2) * A := by dsimp [A]; ring
        _ = (924 / τ₀ ^ 2) * (τ₀ ^ 3 / 3375) := by rw [hA_eq]
        _ = (924 / 3375) * τ₀ := by field_simp
        _ ≤ τ₀ / 3 := by linarith
    refine ⟨τ₀, τ₀ / 3, m, hτ₀_pos, by positivity, Nat.succ_pos _,
      hinv_le.trans hM_le_M',
      hm_poly.trans (by gcongr), hstep,
      ipmwu_pure_dp (by omega) F m τ₀ (τ₀ / 3) hε hstep, fun X ↦ ?_⟩
    have herr := ipmwu_expected_error_le (by omega) F (Nat.succ_pos _) hτ₀_pos hεstep_pos
      (by positivity : 0 < 1 / M) hstep hm_sub h_exp X
    have h2τ : 30 * A ^ ((1 : ℝ) / 3) = 2 * τ₀ := by dsimp [τ₀]; ring
    have h3M : 3 / M = 3 * (1 / M) := by ring
    have hζ_le : 1 / M ≤ τ₀ / 3 := by linarith only [hτ_ge_3ζ, h3M]
    linarith only [herr, h2τ, hζ_le]

/-- **Theorem 1 (Approximate-DP, `thm:implicit_pmwu_accuracy`, `main.tex:502-510`)**:
for any nonempty finite query family `F` on `{0, 1}^d` (`d ≥ 1`), dataset size `n ≥ 1`, and
privacy parameters `ε > 0`, `0 < δ ≤ 1 / 2` with `ε ≤ 8 ln(1 / δ)` and `2 ≤ |F| · d · n · ε`,
there exist parameters `(τ, η, m)` with `1 / τ ≤ |F| · d · n · max ε 1` and
`m ≤ 100 · (|F| · d · n · max ε 1)³` such that Algorithm 1 (`alg:IPMWU`) is `(ε, δ)`-DP and
achieves expected `ℓ∞` error at most
`84 · ((√(d · ln(1 / δ)) / (n ε)) · ln (|F| · d · n · ε))^{1/2}`. -/
theorem implicit_pmwu_accuracy_approx {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (F : ι → BoolQuery d) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hεδ : ε ≤ 8 * Real.log (1 / δ))
    (hM : 2 ≤ (Fintype.card ι : ℝ) * d * n * ε) :
    ∃ (τ η : ℝ) (m : ℕ), 0 < τ ∧ 0 < η ∧ 0 < m ∧
      (1 / τ ≤ (Fintype.card ι : ℝ) * d * n * max ε 1) ∧
      ((m : ℝ) ≤ 100 * ((Fintype.card ι : ℝ) * d * n * max ε 1) ^ 3) ∧
      ∃ (hstep : 0 < 1 / ((n : ℝ) * ipmwuEpsStep (ipmwuRounds d τ) ε δ)),
        DifferentiallyPrivate HammingAdjacent
          (ipmwu F m τ η (ipmwuEpsStep (ipmwuRounds d τ) ε δ) hstep) ε (ENNReal.ofReal δ) ∧
        ∀ X : Dataset n d,
          expectedOptionQueryError F X
            (ipmwu F m τ η (ipmwuEpsStep (ipmwuRounds d τ) ε δ) hstep X) ≤
              84 * (Real.sqrt ((d : ℝ) * Real.log (1 / δ)) / ((n : ℝ) * ε) *
                Real.log ((Fintype.card ι : ℝ) * d * n * ε)) ^ ((1 : ℝ) / 2) := by
  set M : ℝ := (Fintype.card ι : ℝ) * d * n * ε
  set M' : ℝ := (Fintype.card ι : ℝ) * d * n * max ε 1
  have hM_le_M' : M ≤ M' := mul_le_mul_of_nonneg_left (le_max_left ε 1) (by positivity)
  have hM0 : 0 < M := by linarith
  have hδ_lt1 : δ < 1 := by linarith
  have hlogδ_gt : 1 / 2 < Real.log (1 / δ) := by
    have h2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact half_lt_log_two.trans_le (Real.log_le_log (by norm_num) h2)
  have hlogM_gt : 1 / 2 < Real.log M :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hM)
  set B : ℝ := Real.sqrt ((d : ℝ) * Real.log (1 / δ)) / ((n : ℝ) * ε) * Real.log M
  have hB_pos : 0 < B := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [B]; positivity
  set τ₀ : ℝ := 42 * B ^ ((1 : ℝ) / 2)
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; positivity
  by_cases hbig : 1 / 2 ≤ τ₀
  · have hstep : 0 < 1 / ((n : ℝ) * ipmwuEpsStep (ipmwuRounds d 1) ε δ) := by
      have h1 := ipmwuEpsStep_pos_approx (ipmwuRounds_pos d 1) hε hδ0 hδ_lt1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    refine ⟨1, 1 / 3, 1, one_pos, by norm_num, one_pos, ?_, ?_, hstep,
      ipmwu_approx_dp (by omega) F 1 1 (1 / 3) hε hδ0 hδ_lt1 hεδ hstep, fun X ↦ ?_⟩
    · have : (1 : ℝ) ≤ M' := by linarith
      simpa using this
    · have hM'2 : 2 ≤ M' := by linarith only [hM, hM_le_M']
      have hM'3 : (2 : ℝ) ^ 3 ≤ M' ^ 3 := pow_le_pow_left₀ (by norm_num) hM'2 3
      norm_num at hM'3
      push_cast; linarith only [hM'3]
    · have herr1 := expectedOptionQueryError_le_one F X
        (ipmwu F 1 1 (1 / 3) (ipmwuEpsStep (ipmwuRounds d 1) ε δ) hstep X)
      have h2τ : 84 * B ^ ((1 : ℝ) / 2) = 2 * τ₀ := by dsimp [τ₀]; ring
      linarith only [herr1, hbig, h2τ]
  · push Not at hbig
    have hτ_sq : τ₀ ^ 2 = 1764 * B := by
      dsimp [τ₀]
      rw [mul_pow, ← Real.rpow_natCast (B ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hB_pos.le]
      norm_num
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hF1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt ((d : ℝ) * Real.log (1 / δ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hnε_gt1 : 1 < (n : ℝ) * ε := by
      have hsq_lt : τ₀ ^ 2 < 1 / 4 := by nlinarith
      have hB_lt : B < 1 / 7056 := by linarith
      have hB_low : (1 / 4) / ((n : ℝ) * ε) ≤ B := by
        have h1 : (1 / 2) / ((n : ℝ) * ε) * (1 / 2) ≤ B :=
          mul_le_mul (div_le_div_of_nonneg_right hsqrt_ge (by positivity)) hlogM_gt.le
            (by norm_num) (by positivity)
        have h2 : (1 / 2) / ((n : ℝ) * ε) * (1 / 2) = (1 / 4) / ((n : ℝ) * ε) := by ring
        linarith
      have h1 : (1 / 4) / ((n : ℝ) * ε) < 1 / 7056 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    have hFd_le : (Fintype.card ι : ℝ) * d ≤ M := by
      have hMeq : M = ((Fintype.card ι : ℝ) * d) * ((n : ℝ) * ε) := by dsimp [M]; ring
      rw [hMeq]
      nlinarith [mul_nonneg (show 0 ≤ (Fintype.card ι : ℝ) by positivity)
        (show 0 ≤ (d : ℝ) by positivity)]
    have hτ_ge_3ζ : 3 / M ≤ τ₀ := by
      have hBd : B = ((Fintype.card ι : ℝ) * d * Real.sqrt ((d : ℝ) * Real.log (1 / δ)) / M) *
          Real.log M := by
        dsimp [B, M]; field_simp
      have hB_low : (1 / 4) / M ≤ B := by
        rw [hBd]
        have h1 : (1 / 2) / M ≤ (Fintype.card ι : ℝ) * d *
            Real.sqrt ((d : ℝ) * Real.log (1 / δ)) / M := by
          refine div_le_div_of_nonneg_right ?_ hM0.le
          have h12 : 1 ≤ (Fintype.card ι : ℝ) * d := one_le_mul_of_one_le_of_one_le hF1 hdR
          nlinarith only [h12, hsqrt_ge]
        have hmul := mul_le_mul h1 hlogM_gt.le (by norm_num) (by positivity)
        have heq : (1 / 2) / M * (1 / 2) = (1 / 4) / M := by ring
        linarith only [hmul, heq]
      have hsq_low : (3 / M) ^ 2 ≤ τ₀ ^ 2 := by
        rw [hτ_sq, div_pow]
        have h1 : 9 / M ^ 2 ≤ 1764 / (4 * M) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hM, hM0]
        have h2 : 1764 / (4 * M) ≤ 1764 * B := by
          have : 1764 * ((1 / 4) / M) = 1764 / (4 * M) := by ring
          linarith only [this, mul_le_mul_of_nonneg_left hB_low (by norm_num : (0 : ℝ) ≤ 1764)]
        norm_num
        linarith only [h1, h2]
      nlinarith only [hsq_low, hτ₀_pos, div_pos (by norm_num : (0 : ℝ) < 3) hM0]
    have hinv_le : 1 / τ₀ ≤ M := by
      rw [div_le_iff₀ hτ₀_pos]
      have h3 : 3 ≤ τ₀ * M := (div_le_iff₀ hM0).mp hτ_ge_3ζ
      linarith
    obtain ⟨hT_le, hlog_le, hm_sub, hm_poly⟩ :=
      ipmwu_param_bounds (ι := ι) hd hτ₀_pos hbig hM hinv_le hFd_le
    set T := ipmwuRounds d τ₀
    set m := Nat.ceil ((9 / τ₀ ^ 2) *
      Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M))) + 1
    set εstep := ipmwuEpsStep T ε δ
    have hεstep_pos : 0 < εstep := ipmwuEpsStep_pos_approx (ipmwuRounds_pos d τ₀) hε hδ0 hδ_lt1
    have hstep : 0 < 1 / ((n : ℝ) * εstep) := by positivity
    have h_exp : 2 * (1 / (n : ℝ)) / εstep *
        (Real.log (2 * (Fintype.card ι : ℝ)) + Real.log (3 * (T : ℝ) / (1 / M))) ≤ τ₀ / 3 := by
      have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (ipmwuRounds_pos d τ₀)
      have hlog_add : Real.log (2 * (Fintype.card ι : ℝ)) + Real.log (3 * (T : ℝ) / (1 / M)) =
          Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp; ring
      rw [hlog_add]
      have hcoef : 2 * (1 / (n : ℝ)) / εstep =
          2 * Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ)) / ((n : ℝ) * ε) := by
        dsimp [εstep]
        rw [ipmwuEpsStep_approx_eq T ε hδ0.ne']
        have hsqpos : 0 < Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ)) := by positivity
        field_simp
      rw [hcoef]
      have hsqrt_T : Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ)) ≤
          (26 / τ₀) * Real.sqrt ((d : ℝ) * Real.log (1 / δ)) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), div_pow]
        have h32 : 32 * (T : ℝ) ≤ 676 * (d : ℝ) / τ₀ ^ 2 := by
          calc 32 * (T : ℝ) ≤ 32 * (21 * (d : ℝ) / τ₀ ^ 2) :=
                mul_le_mul_of_nonneg_left hT_le (by norm_num)
            _ = 672 * ((d : ℝ) / τ₀ ^ 2) := by ring
            _ ≤ 676 * ((d : ℝ) / τ₀ ^ 2) := by
                have hdτ : 0 ≤ (d : ℝ) / τ₀ ^ 2 := by positivity
                linarith
            _ = 676 * (d : ℝ) / τ₀ ^ 2 := by ring
        have hmul2 := mul_le_mul_of_nonneg_right h32 (show 0 ≤ Real.log (1 / δ) by linarith)
        have h676 : (26 : ℝ) ^ 2 / τ₀ ^ 2 * ((d : ℝ) * Real.log (1 / δ)) =
            676 * (d : ℝ) / τ₀ ^ 2 * Real.log (1 / δ) := by ring
        rw [h676]
        exact hmul2
      have hlog_nonneg : 0 ≤ Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M)) := by
        have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (ipmwuRounds_pos d τ₀)
        have hge : 1 ≤ 6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M) := by
          have heq : 6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M) =
              6 * ((Fintype.card ι : ℝ) * (T : ℝ)) * M := by field_simp
          rw [heq]
          have h12 : 1 ≤ (Fintype.card ι : ℝ) * (T : ℝ) := one_le_mul_of_one_le_of_one_le hF1 hT1
          have h123 : 1 ≤ ((Fintype.card ι : ℝ) * (T : ℝ)) * M :=
            one_le_mul_of_one_le_of_one_le h12 (by linarith only [hM])
          linarith only [h123]
        exact Real.log_nonneg hge
      have hB_eq : B = τ₀ ^ 2 / 1764 := by linarith only [hτ_sq]
      calc 2 * Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ)) / ((n : ℝ) * ε) *
            Real.log (6 * (Fintype.card ι : ℝ) * (T : ℝ) / (1 / M))
          ≤ 2 * ((26 / τ₀) * Real.sqrt ((d : ℝ) * Real.log (1 / δ))) / ((n : ℝ) * ε) *
              (11 * Real.log M) := by gcongr
        _ = (572 / τ₀) * B := by dsimp [B]; ring
        _ = (572 / τ₀) * (τ₀ ^ 2 / 1764) := by rw [hB_eq]
        _ = (572 / 1764) * τ₀ := by field_simp
        _ ≤ τ₀ / 3 := by linarith only [hτ₀_pos]
    refine ⟨τ₀, τ₀ / 3, m, hτ₀_pos, by positivity, Nat.succ_pos _,
      hinv_le.trans hM_le_M',
      hm_poly.trans (by gcongr), hstep,
      ipmwu_approx_dp (by omega) F m τ₀ (τ₀ / 3) hε hδ0 hδ_lt1 hεδ hstep, fun X ↦ ?_⟩
    have herr := ipmwu_expected_error_le (by omega) F (Nat.succ_pos _) hτ₀_pos hεstep_pos
      (by positivity : 0 < 1 / M) hstep hm_sub h_exp X
    have h2τ : 84 * B ^ ((1 : ℝ) / 2) = 2 * τ₀ := by dsimp [τ₀]; ring
    have h3M : 3 / M = 3 * (1 / M) := by ring
    have hζ_le : 1 / M ≤ τ₀ / 3 := by linarith only [hτ_ge_3ζ, h3M]
    linarith only [herr, h2τ, hζ_le]

/-- Non-vacuity witness for `implicit_pmwu_accuracy_pure` and `implicit_pmwu_accuracy_approx`
on a concrete 2-variable query family (`n = 10`, `d = 2`, `ε = 1`, `δ = 1 / 4`). -/
theorem ipmwu_accuracy_nonvacuity_witness :
    let F : Fin 2 → BoolQuery 2 := fun q x ↦ x q
    (1 ≤ (10 : ℕ)) ∧ (1 ≤ (2 : ℕ)) ∧ ((0 : ℝ) < 1) ∧ ((0 : ℝ) < 1 / 4) ∧
    ((1 / 4 : ℝ) ≤ 1 / 2) ∧ ((1 : ℝ) ≤ 8 * Real.log (1 / (1 / 4))) ∧
    ((2 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) * (2 : ℕ) * (10 : ℕ) * (1 : ℝ)) ∧
    F 0 (fun _ ↦ true) = true := by
  refine ⟨by omega, by omega, one_pos, by norm_num, by norm_num, ?_, by norm_num, rfl⟩
  have h2 : (2 : ℝ) ≤ 1 / (1 / 4 : ℝ) := by norm_num
  have hlog := half_lt_log_two.trans_le (Real.log_le_log (by norm_num) h2)
  linarith

end Papers.arxiv_2606_11283
