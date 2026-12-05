module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.RecursionAndIFT
public import Papers.arxiv_2602_19510.DeterministicConvergence
public import Papers.arxiv_2602_19510.StochasticOracles
public import Papers.arxiv_2602_19510.StochasticNonasymptotic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Convergence of Unrolled Data Mixing and Optimal Horizon Scaling

Main convergence theorems for Algorithm 3 under stochastic gradient oracles:
logarithmic inner step-size bound, detailed stochastic convergence with optimal horizon
$T = \lceil \sqrt{N \log N} \rceil$ (Theorem D.1), main stochastic
convergence (Theorem 5.7), and horizon scaling dichotomy (Remark 5.8).

## Main declarations

* `Papers.arxiv_2602_19510.stocLogStepsizeThreshold`, `thm_stochastic_log_stepsize` — explicit
  bound at $\eta = \frac{4 \log T}{\mu T}$ and $\alpha = \frac{\widehat{\mu} \sqrt{\log m}}
  {\sqrt{K} \widetilde{G} \widetilde{G}_{\mathrm{V}}}$ for all $\sigma \ge 0$.
* `Papers.arxiv_2602_19510.stocReducibleError`, `stocBudgetError`, `stocOptHorizon`,
  `isBigO_stocBudgetError_optHorizon`, `thm_stochastic_detailed` — **Theorem D.1**.
* `Papers.arxiv_2602_19510.thm_stoc_main` — **Theorem 5.7**.
* `Papers.arxiv_2602_19510.rmk_stoc_horizon_scaling` — **Remark 5.8**.

## Formalization Notes

See `README.md#formalization-notes` regarding the localized gradient-norm domain
`trajectoryTube` repairing the global Lipschitzness contradiction in Assumption 5.1.
-/

public section
namespace Papers.arxiv_2602_19510

open Set Filter Asymptotics MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient BigOperators InnerProductSpace Topology Ring NNReal ENNReal

/-- Explicit lower threshold on the inner horizon $T$ ensuring that $\eta = \frac{4 \log T}{\mu T}$
satisfies $\frac{\log 9}{\mu T} \le \eta \le \min(1/\widehat{L}, \mu/L^2, \mu \overline{R}^2 /
(9 \sigma^2))$. -/
noncomputable def stocLogStepsizeThreshold (μ L L_hat σ R_bar : ℝ) : ℕ :=
  max 2 (Nat.ceil (max (8 * L_hat / μ * Real.log (8 * L_hat / μ))
    (max (8 * L ^ 2 / μ ^ 2 * Real.log (8 * L ^ 2 / μ ^ 2))
      (72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) * Real.log (72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2))))))

lemma stocLogStepsizeThreshold_def (μ L L_hat σ R_bar : ℝ) :
    stocLogStepsizeThreshold μ L L_hat σ R_bar =
      max 2 (Nat.ceil (max (8 * L_hat / μ * Real.log (8 * L_hat / μ))
        (max (8 * L ^ 2 / μ ^ 2 * Real.log (8 * L ^ 2 / μ ^ 2))
          (72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) *
            Real.log (72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2)))))) := by
  rfl

private lemma mul_log_le_of_le_two_mul_log {M : ℝ} {T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (hle : 2 * M * Real.log (2 * M) ≤ (T : ℝ)) : M * Real.log (T : ℝ) ≤ (T : ℝ) := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2Mp : 0 < 2 * M := by positivity
  conv_lhs =>
    rw [show (T : ℝ) = (2 * M) * ((T : ℝ) / (2 * M)) by field_simp,
      Real.log_mul h2Mp.ne' (div_pos hTp h2Mp).ne']
  have h1 : M * Real.log (2 * M) ≤ (T : ℝ) / 2 := by linarith
  have h2 : M * Real.log ((T : ℝ) / (2 * M)) ≤ (T : ℝ) / 2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hTp h2Mp)
    exact (mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) hM.le).trans_eq (by field_simp)
  linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne', Real.exp_pos (1 / 2 : ℝ)]
  simpa using Real.log_le_log (Real.exp_pos _) h1

private lemma one_le_log_of_four_le {N : ℕ} (hN : 4 ≤ N) : 1 ≤ Real.log N := by
  have h4N : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  linarith [half_le_log_two, Real.log_le_log (by norm_num) h4N]

private lemma log_stepsize_conds {μ L L_hat σ R_bar : ℝ} {T : ℕ} (hμ : 0 < μ) (hL : 0 < L)
    (hL_hat : 0 < L_hat) (hR : 0 < R_bar) (hT : stocLogStepsizeThreshold μ L L_hat σ R_bar ≤ T) :
    let η := 4 * Real.log T / (μ * (T : ℝ))
    2 ≤ T ∧ Real.log 9 / (μ * (T : ℝ)) ≤ η ∧ η ≤ 1 / L_hat ∧ η ≤ μ / L ^ 2 ∧
      9 * σ ^ 2 * η ≤ μ * R_bar ^ 2 := by
  intro η
  have h2le : 2 ≤ T := (le_max_left _ _).trans hT
  have hTp : (0 : ℝ) < T := by positivity
  have hceil : max (8 * L_hat / μ * Real.log (8 * L_hat / μ))
      (max (8 * L ^ 2 / μ ^ 2 * Real.log (8 * L ^ 2 / μ ^ 2))
        (72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) * Real.log (72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2)))) ≤ T :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  have hlog9 : Real.log 9 ≤ 4 * Real.log T := by
    have h1 : (9 : ℝ) ≤ (T : ℝ) ^ 4 := by
      have h2 : (2 : ℝ) ≤ T := by exact_mod_cast h2le
      have h4 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      nlinarith
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) h1
  have hM1 : 4 * L_hat / μ * Real.log T ≤ T :=
    mul_log_le_of_le_two_mul_log (by positivity) (by omega)
      (by simpa [show 2 * (4 * L_hat / μ) = 8 * L_hat / μ by ring] using
        (le_max_left _ _).trans hceil)
  have hM2 : 4 * L ^ 2 / μ ^ 2 * Real.log T ≤ T :=
    mul_log_le_of_le_two_mul_log (by positivity) (by omega)
      (by simpa [show 2 * (4 * L ^ 2 / μ ^ 2) = 8 * L ^ 2 / μ ^ 2 by ring] using
        ((le_max_left _ _).trans (le_max_right _ _)).trans hceil)
  refine ⟨h2le, div_le_div_of_nonneg_right hlog9 (by positivity), ?_, ?_, ?_⟩
  · dsimp only [η]; rw [div_le_div_iff₀ (by positivity) hL_hat]
    have hmul := mul_le_mul_of_nonneg_right hM1 hμ.le
    have hid : (4 * L_hat / μ * Real.log T) * μ = 4 * Real.log T * L_hat := by field_simp
    linarith
  · dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hL)]
    have hmul := mul_le_mul_of_nonneg_right hM2 (sq_nonneg μ)
    have hid : (4 * L ^ 2 / μ ^ 2 * Real.log T) * μ ^ 2 = 4 * Real.log T * L ^ 2 := by field_simp
    linarith
  · by_cases hσ0 : σ = 0
    · subst hσ0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
      positivity
    · have hσ_sq : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
      have hM3 : 36 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) * Real.log T ≤ T :=
        mul_log_le_of_le_two_mul_log (by positivity) (by omega)
          (by simpa [show 2 * (36 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2)) =
              72 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) by ring] using
            ((le_max_right _ _).trans (le_max_right _ _)).trans hceil)
      dsimp only [η]
      rw [show 9 * σ ^ 2 * (4 * Real.log T / (μ * T)) =
          36 * σ ^ 2 * Real.log T / (μ * T) by ring, div_le_iff₀ (by positivity)]
      calc 36 * σ ^ 2 * Real.log T =
          (36 * σ ^ 2 / (μ ^ 2 * R_bar ^ 2) * Real.log T) * (μ ^ 2 * R_bar ^ 2) := by
            have := hμ.ne'; have := hR.ne'; field_simp
        _ ≤ T * (μ ^ 2 * R_bar ^ 2) := mul_le_mul_of_nonneg_right hM3 (by positivity)
        _ = μ * R_bar ^ 2 * (μ * T) := by ring

private lemma one_sub_log_pows_le {μ : ℝ} {T : ℕ} (hμ : 0 < μ) (hT : 2 ≤ T)
    (h1_μ : 0 ≤ 1 - (4 * Real.log T / (μ * (T : ℝ))) * μ) :
    (1 - (4 * Real.log T / (μ * (T : ℝ))) * μ / 2) ^ (T - 1) ≤ 2 / (T : ℝ) ^ 2 ∧
      (1 - (4 * Real.log T / (μ * (T : ℝ))) * μ) ^ T ≤ 1 / (T : ℝ) ^ 4 := by
  set η := 4 * Real.log T / (μ * (T : ℝ))
  have hTp : (0 : ℝ) < T := by positivity
  have hTημ : (T : ℝ) * (η * μ) = 4 * Real.log T := by
    dsimp only [η]; have := hμ.ne'; have := hTp.ne'; field_simp
  have hhalf : 1 / 2 ≤ 1 - η * μ / 2 := by linarith
  have hqT : (1 - η * μ / 2) ^ T ≤ 1 / (T : ℝ) ^ 2 := by
    refine (pow_one_sub_le_exp_neg (x := η * μ / 2) (by linarith) T).trans ?_
    rw [show -(T : ℝ) * (η * μ / 2) = ((2 : ℕ) : ℝ) * (-Real.log T) by push_cast; linarith,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hTp, inv_pow, one_div]
  have h1 : (1 - η * μ / 2) ^ (T - 1) ≤ 2 / (T : ℝ) ^ 2 := by
    have hpow : (1 - η * μ / 2) ^ (T - 1) * (1 - η * μ / 2) = (1 - η * μ / 2) ^ T := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul := mul_le_mul_of_nonneg_left hhalf
      (pow_nonneg (by linarith : 0 ≤ 1 - η * μ / 2) (T - 1))
    rw [hpow] at hmul
    calc (1 - η * μ / 2) ^ (T - 1) = 2 * ((1 - η * μ / 2) ^ (T - 1) * (1 / 2)) := by ring
      _ ≤ 2 * (1 - η * μ / 2) ^ T := by gcongr
      _ ≤ 2 * (1 / (T : ℝ) ^ 2) := by gcongr
      _ = 2 / (T : ℝ) ^ 2 := by ring
  have h2 : (1 - η * μ) ^ T ≤ 1 / (T : ℝ) ^ 4 := by
    refine (pow_one_sub_le_exp_neg (x := η * μ) h1_μ T).trans ?_
    rw [show -(T : ℝ) * (η * μ) = ((4 : ℕ) : ℝ) * (-Real.log T) by push_cast; linarith,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hTp, inv_pow, one_div]
  exact ⟨h1, h2⟩

private lemma tail_terms_le_sqrt2_q_div_T {T : ℕ} (hT : 2 ≤ T) :
    let q := Real.sqrt (Real.log T) / Real.sqrt T
    Real.log T / (T : ℝ) ^ 2 ≤ Real.sqrt 2 * (q / (T : ℝ)) ∧
      1 / (T : ℝ) ^ 2 ≤ Real.sqrt 2 * (q / (T : ℝ)) ∧
      1 / (T : ℝ) ^ 4 ≤ Real.sqrt 2 * (q / (T : ℝ)) := by
  intro q
  have hTp : (0 : ℝ) < T := by positivity
  have h2T : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog_lo : 1 / 2 ≤ Real.log T := half_le_log_two.trans (Real.log_le_log (by norm_num) h2T)
  have hlog_hi : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTp).trans (by linarith)
  have hsqrt2 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqT : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt hTp.le
  have h1_sqrt : 1 ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le_T : Real.sqrt T ≤ T := by nlinarith
  have hq0 : 0 ≤ q := by positivity
  have hlog_div : Real.log T / (T : ℝ) ≤ Real.sqrt 2 * q := by
    have h1 : Real.log T / (T : ℝ) ≤ Real.sqrt (Real.log T) * Real.sqrt T / (T : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hTp.le
      calc Real.log T = Real.sqrt (Real.log T) * Real.sqrt (Real.log T) :=
            (Real.mul_self_sqrt (by linarith : 0 ≤ Real.log T)).symm
        _ ≤ Real.sqrt (Real.log T) * Real.sqrt T :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_hi) (Real.sqrt_nonneg _)
    have heq : Real.sqrt (Real.log T) * Real.sqrt T / (T : ℝ) = q := by
      dsimp only [q]; field_simp [(Real.sqrt_pos.mpr hTp).ne']; nlinarith
    exact (h1.trans_eq heq).trans (le_mul_of_one_le_left hq0 hsqrt2)
  have hinv_div : 1 / (T : ℝ) ≤ Real.sqrt 2 * q := by
    have h1 : 1 ≤ Real.sqrt 2 * Real.sqrt (Real.log T) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hTp]
    calc (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (Real.log T) := h1
      _ = Real.sqrt 2 * q * Real.sqrt T := by
          dsimp only [q]; field_simp [(Real.sqrt_pos.mpr hTp).ne']
      _ ≤ Real.sqrt 2 * q * T := mul_le_mul_of_nonneg_left hsqrt_le_T (by positivity)
  have hA : Real.log T / (T : ℝ) ^ 2 ≤ Real.sqrt 2 * (q / (T : ℝ)) := by
    rw [show Real.log T / (T : ℝ) ^ 2 = (Real.log T / (T : ℝ)) / (T : ℝ) by ring,
      show Real.sqrt 2 * (q / (T : ℝ)) = (Real.sqrt 2 * q) / (T : ℝ) by ring]
    exact div_le_div_of_nonneg_right hlog_div hTp.le
  have hB : 1 / (T : ℝ) ^ 2 ≤ Real.sqrt 2 * (q / (T : ℝ)) := by
    rw [show (1 : ℝ) / (T : ℝ) ^ 2 = (1 / (T : ℝ)) / (T : ℝ) by ring,
      show Real.sqrt 2 * (q / (T : ℝ)) = (Real.sqrt 2 * q) / (T : ℝ) by ring]
    exact div_le_div_of_nonneg_right hinv_div hTp.le
  have hT2_le_T4 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 4 := by
    have h4 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hC : 1 / (T : ℝ) ^ 4 ≤ Real.sqrt 2 * (q / (T : ℝ)) :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hT2_le_T4).trans hB
  exact ⟨hA, hB, hC⟩

/-- Stochastic reducible error $\mathcal{E}(K, T)$ in terms of outer rounds $K$ and inner horizon
$T$ (`main.tex:1362`). -/
noncomputable def stocReducibleError (m K T : ℕ) (G G_V L L_V μ μ_hat σ : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + σ ^ 2) * Real.sqrt (G_V ^ 2 + σ ^ 2) * Real.sqrt (Real.log m) /
      (μ_hat * Real.sqrt K) +
    5 * σ * (L * G_V / μ ^ 2 + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (μ * μ_hat)) *
      (Real.sqrt (Real.log T) / Real.sqrt T)

lemma stocReducibleError_def (m K T : ℕ) (G G_V L L_V μ μ_hat σ : ℝ) :
    stocReducibleError m K T G G_V L L_V μ μ_hat σ =
      2 * Real.sqrt (G ^ 2 + σ ^ 2) * Real.sqrt (G_V ^ 2 + σ ^ 2) * Real.sqrt (Real.log m) /
          (μ_hat * Real.sqrt K) +
        5 * σ * (L * G_V / μ ^ 2 + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (μ * μ_hat)) *
          (Real.sqrt (Real.log T) / Real.sqrt T) := by
  rfl

/-- Stochastic reducible error $\mathcal{E}(N, T)$ as a function of total parameter update budget
$N = K T$ and inner horizon $T$ (`main.tex:1366`). -/
noncomputable def stocBudgetError (m N T : ℕ) (G G_V L L_V μ μ_hat σ : ℝ) : ℝ :=
  2 * Real.sqrt (G ^ 2 + σ ^ 2) * Real.sqrt (G_V ^ 2 + σ ^ 2) * Real.sqrt (Real.log m) *
      Real.sqrt T / (μ_hat * Real.sqrt N) +
    5 * σ * (L * G_V / μ ^ 2 + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (μ * μ_hat)) *
      (Real.sqrt (Real.log T) / Real.sqrt T)

lemma stocBudgetError_def (m N T : ℕ) (G G_V L L_V μ μ_hat σ : ℝ) :
    stocBudgetError m N T G G_V L L_V μ μ_hat σ =
      2 * Real.sqrt (G ^ 2 + σ ^ 2) * Real.sqrt (G_V ^ 2 + σ ^ 2) * Real.sqrt (Real.log m) *
          Real.sqrt T / (μ_hat * Real.sqrt N) +
        5 * σ * (L * G_V / μ ^ 2 + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (μ * μ_hat)) *
          (Real.sqrt (Real.log T) / Real.sqrt T) := by
  rfl

/-- Under $K T = N$ with $T > 0$, `stocReducibleError` coincides with `stocBudgetError`. -/
theorem stocReducibleError_eq_stocBudgetError {m K T N : ℕ} (hT : 0 < T) (hN : K * T = N)
    (G G_V L L_V μ μ_hat σ : ℝ) :
    stocReducibleError m K T G G_V L L_V μ μ_hat σ =
      stocBudgetError m N T G G_V L L_V μ μ_hat σ := by
  subst hN; rw [stocReducibleError_def, stocBudgetError_def, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg K), ← mul_assoc μ_hat,
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne']

/-- Optimal stochastic inner horizon $T^*(N) = \lceil \sqrt{N \log N} \rceil$ (`main.tex:1368`). -/
noncomputable def stocOptHorizon (N : ℕ) : ℕ := Nat.ceil (Real.sqrt ((N : ℝ) * Real.log N))

lemma stocOptHorizon_def (N : ℕ) :
    stocOptHorizon N = Nat.ceil (Real.sqrt ((N : ℝ) * Real.log N)) := by rfl

private lemma stocOptHorizon_bounds {N : ℕ} (hN : 4 ≤ N) :
    2 ≤ stocOptHorizon N ∧
      Real.sqrt ((N : ℝ) * Real.log N) ≤ (stocOptHorizon N : ℝ) ∧
      (stocOptHorizon N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) * Real.log N) ∧
      1 / 2 * Real.log N ≤ Real.log (stocOptHorizon N) ∧
      Real.log (stocOptHorizon N) ≤ 2 * Real.log N := by
  have hNp : (0 : ℝ) < N := by positivity
  have h4N : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := one_le_log_of_four_le hN
  have hlog2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  have hS1 : 1 < Real.sqrt ((N : ℝ) * Real.log N) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2T : 2 ≤ stocOptHorizon N := by
    rw [stocOptHorizon_def]; exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hS1))
  have hlo : Real.sqrt ((N : ℝ) * Real.log N) ≤ (stocOptHorizon N : ℝ) := Nat.le_ceil _
  have hhi : (stocOptHorizon N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) * Real.log N) :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
  have hlogN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hNp).trans (by linarith)
  have hT_le_2N : (stocOptHorizon N : ℝ) ≤ 2 * N := hhi.trans <| mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogN hNp.le)).trans_eq
      (Real.sqrt_mul_self hNp.le)) zero_le_two
  have hlog_hi : Real.log (stocOptHorizon N) ≤ 2 * Real.log N := by
    have := Real.log_le_log (by positivity) hT_le_2N
    rw [Real.log_mul (by norm_num) hNp.ne'] at this; linarith
  have hS_ge_sqrtN : Real.sqrt N ≤ (stocOptHorizon N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans hlo
  have hlog_lo : 1 / 2 * Real.log N ≤ Real.log (stocOptHorizon N) := by
    have := Real.log_le_log (Real.sqrt_pos.mpr hNp) hS_ge_sqrtN
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hNp] at this
  exact ⟨h2T, hlo, hhi, hlog_lo, hlog_hi⟩

private lemma quarter_rate_eq {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (Real.sqrt (Real.log N)) / Real.sqrt (Real.sqrt N) =
      Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog0, ← Real.rpow_mul hN0]
  norm_num

/-- At $T^*(N) = \lceil \sqrt{N \log N} \rceil$, `stocBudgetError` is
$O((\log N)^{1/4} / N^{1/4})$ (`main.tex:1370`). -/
theorem isBigO_stocBudgetError_optHorizon (m : ℕ) (G G_V L L_V μ μ_hat σ : ℝ) :
    (fun N : ℕ ↦ stocBudgetError m N (stocOptHorizon N) G G_V L L_V μ μ_hat σ) =O[atTop]
      (fun N : ℕ ↦ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) := by
  set G_til := Real.sqrt (G ^ 2 + σ ^ 2); set G_til_V := Real.sqrt (G_V ^ 2 + σ ^ 2)
  set A := |2 * G_til * G_til_V * Real.sqrt (Real.log m) / μ_hat|
  set B := |5 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat))|
  refine IsBigO.of_bound (Real.sqrt 2 * (A + B)) ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  obtain ⟨_, hlo, hhi, _, hlog_hi⟩ := stocOptHorizon_bounds hN
  have hNp : (0 : ℝ) < N := by positivity
  have hlog1 : 1 ≤ Real.log N := one_le_log_of_four_le hN
  have hquarter : 0 ≤ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [← quarter_rate_eq (by omega : 1 ≤ N)] at hquarter ⊢
  rw [stocBudgetError_def, Real.norm_eq_abs, Real.norm_of_nonneg hquarter]
  set q := Real.sqrt (Real.sqrt (Real.log N)) / Real.sqrt (Real.sqrt N)
  have ht1_ratio : Real.sqrt (stocOptHorizon N) / Real.sqrt N ≤ Real.sqrt 2 * q := by
    have hs := (Real.sqrt_le_sqrt hhi).trans_eq (Real.sqrt_mul zero_le_two _)
    rw [Real.sqrt_mul hNp.le (Real.log N), Real.sqrt_mul (Real.sqrt_nonneg N) _] at hs
    have hd : Real.sqrt (Real.sqrt N) ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg N)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hNp)]
    calc Real.sqrt (stocOptHorizon N) ≤
        Real.sqrt 2 * (Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt (Real.log N))) := hs
      _ = Real.sqrt 2 * q * Real.sqrt N := by
          dsimp only [q]
          field_simp [(Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNp)).ne']
          nlinarith [hd]
  have ht2_ratio : Real.sqrt (Real.log (stocOptHorizon N)) / Real.sqrt (stocOptHorizon N) ≤
      Real.sqrt 2 * q := by
    have hnum := (Real.sqrt_le_sqrt hlog_hi).trans_eq (Real.sqrt_mul zero_le_two _)
    have hden' : Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt (Real.log N)) ≤
        Real.sqrt (stocOptHorizon N) := by
      rw [← Real.sqrt_mul (Real.sqrt_nonneg N), ← Real.sqrt_mul hNp.le]
      exact Real.sqrt_le_sqrt hlo
    have hpos : 0 < Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt (Real.log N)) := by positivity
    calc Real.sqrt (Real.log (stocOptHorizon N)) / Real.sqrt (stocOptHorizon N) ≤
        (Real.sqrt 2 * Real.sqrt (Real.log N)) /
          (Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt (Real.log N))) :=
          div_le_div₀ (by positivity) hnum hpos hden'
      _ = Real.sqrt 2 * q := by
          have hs := Real.sq_sqrt (Real.sqrt_nonneg (Real.log N))
          have ha := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNp)
          have hb := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < Real.log N))
          dsimp only [q]; field_simp [ha.ne', hb.ne']; nlinarith [hs]
  refine (abs_add_le _ _).trans ?_
  have ha : |2 * G_til * G_til_V * Real.sqrt (Real.log m) * Real.sqrt (stocOptHorizon N) /
      (μ_hat * Real.sqrt N)| ≤ A * (Real.sqrt 2 * q) := by
    rw [show 2 * G_til * G_til_V * Real.sqrt (Real.log m) * Real.sqrt (stocOptHorizon N) /
          (μ_hat * Real.sqrt N) =
        (2 * G_til * G_til_V * Real.sqrt (Real.log m) / μ_hat) *
          (Real.sqrt (stocOptHorizon N) / Real.sqrt N) by ring, abs_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left ht1_ratio (abs_nonneg _)
  have hb : |5 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat)) *
      (Real.sqrt (Real.log (stocOptHorizon N)) / Real.sqrt (stocOptHorizon N))| ≤
      B * (Real.sqrt 2 * q) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left ht2_ratio (abs_nonneg _)
  dsimp only [G_til, G_til_V] at ha hb ⊢; linarith

section MainTheorems
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*} [MeasurableSpace Z]

/-- Explicit non-asymptotic bound at the logarithmic inner step size $\eta = \frac{4 \log T}{\mu T}$
and outer step size $\alpha = \frac{\widehat{\mu} \sqrt{\log m}}{\sqrt{K} \widetilde{G}
\widetilde{G}_{\mathrm{V}}}$, valid for all $\sigma \ge 0$ (`\label{eq:122-jan17}`,
`main.tex:1582-1586`). -/
theorem thm_stochastic_log_stepsize [Nontrivial E] {m K T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D μ_hat L_hat δ L_V G G_V σ R_bar : ℝ}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst)
    (hiid : IsIIDRoundSeq ν T P ξ) (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss))
    (hm : 2 ≤ m) (hK : 0 < K) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (θ₀ : E)
    (hR : 3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D) ≤ R_bar)
    (hR_pos : 0 < R_bar) (hG_pos : 0 < G ∨ 0 < σ) (hGV_pos : 0 < G_V ∨ 0 < σ)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss)
    (hT : stocLogStepsizeThreshold μ L L_hat σ R_bar ≤ T) :
    let G_til := Real.sqrt (G ^ 2 + σ ^ 2)
    let G_til_V := Real.sqrt (G_V ^ 2 + σ ^ 2)
    let α := μ_hat * Real.sqrt (Real.log m) / (Real.sqrt K * G_til * G_til_V)
    let η := 4 * Real.log T / (μ * (T : ℝ))
    0 < α ∧ 0 < η ∧
      Integrable (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
        (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K)) P ∧
      ∫ ω, outerObj ℓ valLoss (ergodicWeights
          (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K)
          ∂P - outerOptVal ℓ valLoss ≤
        2 * G_til * G_til_V * Real.sqrt (Real.log m) / (μ_hat * Real.sqrt K) +
          4 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat)) *
            (Real.sqrt (Real.log T) / Real.sqrt T) +
          4 * R_bar * (4 * L * G_V / μ * (Real.log T / (T : ℝ) ^ 2) +
            L_V * G_til / (μ_hat * (T : ℝ) ^ 2)) +
          2 * G_V * G / (μ * (T : ℝ) ^ 4) +
          2 * δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2) := by
  intro G_til G_til_V α η
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hLV0 := (hasValLossSmoothness_iff.mp hval).1
  obtain ⟨hμ_hat, hL_hat, _, _⟩ := isHessianApproximator_iff.mp hhess
  have hm1 : 0 < m := by omega
  have hG0 := (hasGradNormBoundOn_iff.mp (hG ⟨0, hm1⟩)).1
  have hGV0 := (hasGradNormBoundOn_iff.mp hGV).1
  have hσ0 : 0 ≤ σ := (isUnbiasedBoundedVarOracle_def ν σ valLoss valGradEst ▸ hval_oracle).1
  have hGtil_pos : 0 < G_til := Real.sqrt_pos.mpr <| by
    rcases hG_pos with h | h <;> nlinarith [sq_nonneg G, sq_nonneg σ]
  have hGtilV_pos : 0 < G_til_V := Real.sqrt_pos.mpr <| by
    rcases hGV_pos with h | h <;> nlinarith [sq_nonneg G_V, sq_nonneg σ]
  have hlogm_pos : 0 < Real.log m := Real.log_pos (Nat.one_lt_cast.mpr hm)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hα : 0 < α := by dsimp only [α]; positivity
  obtain ⟨h2T, hη_low, hη_hat, hη_curv, hη_var⟩ := log_stepsize_conds hμ hL hL_hat hR_pos hT
  have hη0 : 0 < η :=
    (div_pos (Real.log_pos (by norm_num)) (mul_pos hμ (by positivity))).trans_le hη_low
  obtain ⟨hint, hbd⟩ := thm_stochastic_nonasymptotic hcurv hval hhess hH_meas horacle has_noise
    hval_oracle hiid hconv hm1 hK (by omega) hD hdist θ₀ hR hG hGV hα hη_low hη_hat hη_curv hη_var
  refine ⟨hα, hη0, hint, hbd.trans ?_⟩
  have htermI : Real.log m / ((K : ℝ) * α) + α * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 =
      2 * G_til * G_til_V * Real.sqrt (Real.log m) / (μ_hat * Real.sqrt K) := by
    have hsq1 : G ^ 2 + σ ^ 2 = G_til ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hsq2 : G_V ^ 2 + σ ^ 2 = G_til_V ^ 2 := (Real.sq_sqrt (by positivity)).symm
    dsimp only [α]; rw [hsq1, hsq2]
    have h1 := (Real.sqrt_pos.mpr hlogm_pos).ne'; have h2 := (Real.sqrt_pos.mpr hK_pos).ne'
    have h3 := hGtil_pos.ne'; have h4 := hGtilV_pos.ne'; have h5 := hμ_hat.ne'
    field_simp; rw [Real.sq_sqrt hlogm_pos.le, Real.sq_sqrt hK_pos.le]; ring
  have h1_μ := (one_sub_mul_mu_nonneg hcurv (uniformWeights_mem_simplexSet hm1) hη0.le hη_curv).1
  obtain ⟨hpow_half, hpow_full⟩ := one_sub_log_pows_le hμ h2T h1_μ
  have hTp : (0 : ℝ) < T := by positivity
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hsqrtη : Real.sqrt η = 2 * Real.sqrt (Real.log T) / (Real.sqrt μ * Real.sqrt T) := by
    dsimp only [η]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul hμ.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hterm_noise : 2 * Real.sqrt η * σ * (L * G_V / (μ * Real.sqrt μ) +
      L_V * G_til / (Real.sqrt μ * μ_hat)) =
      4 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat)) *
        (Real.sqrt (Real.log T) / Real.sqrt T) := by
    rw [hsqrtη]; have := (Real.sqrt_pos.mpr hμ).ne'; have := hμ.ne'; have := hμ_hat.ne'
    have := (Real.sqrt_pos.mpr hTp).ne'; field_simp; rw [Real.sq_sqrt hμ.le]; ring
  have hterm_R : 2 * R_bar * (L * G_V * η * (T : ℝ) + L_V * G_til / μ_hat) *
      (1 - η * μ / 2) ^ (T - 1) ≤
      4 * R_bar * (4 * L * G_V / μ * (Real.log T / (T : ℝ) ^ 2) +
        L_V * G_til / (μ_hat * (T : ℝ) ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_half (by positivity :
      0 ≤ 2 * R_bar * (L * G_V * η * (T : ℝ) + L_V * G_til / μ_hat))
    refine h1.trans_eq ?_
    dsimp only [η]; have := hμ.ne'; have := hμ_hat.ne'; have := hTp.ne'; field_simp; ring
  have hterm_tail : 2 * G_V * G / μ * (1 - η * μ) ^ T ≤ 2 * G_V * G / (μ * (T : ℝ) ^ 4) :=
    (mul_le_mul_of_nonneg_left hpow_full (by positivity)).trans_eq (by ring)
  dsimp only [G_til, G_til_V] at htermI hterm_noise hterm_R ⊢; linarith

/-- **Theorem D.1** (`\label{thm:stochastic-case}`, `main.tex:1357-1373`): detailed stochastic
convergence guarantee under $0 < \sigma$, optimal stepsizes $\alpha, \eta$, budget identity
$N = K T$, and reducible rate $O((\log N)^{1/4} / N^{1/4})$ at
$T = \lceil \sqrt{N \log N} \rceil$. -/
theorem thm_stochastic_detailed [Nontrivial E] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D μ_hat L_hat δ L_V G G_V σ : ℝ} {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ}
    {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E}
    {valGradEst : E → Z → E} (θ₀ : E) (hm : 0 < m)
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst)
    (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss)) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (hσ : 0 < σ)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧
      (∀ (K T N : ℕ) (ξ : ℕ → Ω → (Fin T → Z) × Z), 0 < K → K * T = N → T₀ ≤ T →
        IsIIDRoundSeq ν T P ξ →
        let G_til := Real.sqrt (G ^ 2 + σ ^ 2)
        let G_til_V := Real.sqrt (G_V ^ 2 + σ ^ 2)
        let α := μ_hat * Real.sqrt (Real.log m) / (Real.sqrt K * G_til * G_til_V)
        let η := 4 * Real.log T / (μ * (T : ℝ))
        Integrable (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
          (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m)
            ξ k ω) K)) P ∧
        ∫ ω, outerObj ℓ valLoss (ergodicWeights
            (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K)
            ∂P - outerOptVal ℓ valLoss ≤
          stocBudgetError m N T G G_V L L_V μ μ_hat σ +
            2 * δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2)) ∧
      ((fun N : ℕ ↦ stocBudgetError m N (stocOptHorizon N) G G_V L L_V μ μ_hat σ) =O[atTop]
        (fun N : ℕ ↦ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ))) := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hLV0 := (hasValLossSmoothness_iff.mp hval).1
  obtain ⟨hμ_hat, _, hδ0, _⟩ := isHessianApproximator_iff.mp hhess
  have hG0 := (hasGradNormBoundOn_iff.mp (hG ⟨0, hm⟩)).1
  have hGV0 := (hasGradNormBoundOn_iff.mp hGV).1
  have hmin_pos : 0 < min (μ ^ 2) (μ_hat ^ 2) := lt_min (sq_pos_of_pos hμ) (sq_pos_of_pos hμ_hat)
  set R_bar := 3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D)
  have hconst_goal : (∀ w ∈ simplexSet m, outerObj ℓ valLoss w = outerOptVal ℓ valLoss) →
      ∃ T₀ : ℕ, 2 ≤ T₀ ∧
        (∀ (K T N : ℕ) (ξ : ℕ → Ω → (Fin T → Z) × Z), 0 < K → K * T = N → T₀ ≤ T →
          IsIIDRoundSeq ν T P ξ →
          let G_til := Real.sqrt (G ^ 2 + σ ^ 2)
          let G_til_V := Real.sqrt (G_V ^ 2 + σ ^ 2)
          let α := μ_hat * Real.sqrt (Real.log m) / (Real.sqrt K * G_til * G_til_V)
          let η := 4 * Real.log T / (μ * (T : ℝ))
          Integrable (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
            (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m)
              ξ k ω) K)) P ∧
          ∫ ω, outerObj ℓ valLoss (ergodicWeights
              (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m)
                ξ k ω) K) ∂P - outerOptVal ℓ valLoss ≤
            stocBudgetError m N T G G_V L L_V μ μ_hat σ +
              2 * δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2)) ∧
        ((fun N : ℕ ↦ stocBudgetError m N (stocOptHorizon N) G G_V L L_V μ μ_hat σ) =O[atTop]
          (fun N : ℕ ↦ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ))) := by
    intro hF_const
    refine ⟨2, le_rfl, fun K T N ξ hK _ hT _ ↦ ?_,
      isBigO_stocBudgetError_optHorizon m G G_V L L_V μ μ_hat σ⟩
    intro G_til G_til_V α η
    have hid : (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
        (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K)) =
        fun _ ↦ outerOptVal ℓ valLoss := funext fun ω ↦ hF_const _
      (ergodicWeights_mem_simplexSet hK fun k _ ↦ alg3Weights_mem_simplexSet H_approx gradEst
        valGradEst η α T θ₀ (uniformWeights_mem_simplexSet hm) ξ k ω)
    refine ⟨by rw [hid]; exact integrable_const _, ?_⟩
    rw [hid, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, stocBudgetError_def]
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    positivity
  by_cases hm1 : m = 1
  · subst hm1
    refine hconst_goal fun w hw ↦ ?_
    obtain ⟨wStar, hwStar, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval zero_lt_one
    rw [← hwStar_eq]; congr 1; ext i; rw [Subsingleton.elim i 0,
      show w 0 = 1 by simpa using (mem_simplexSet_iff.mp hw).2,
      show wStar 0 = 1 by simpa using (mem_simplexSet_iff.mp hwStar).2]
  have hm2 : 2 ≤ m := by omega
  by_cases hR_pos : 0 < R_bar
  · set G_til := Real.sqrt (G ^ 2 + σ ^ 2)
    set C_tail := 4 * R_bar * (4 * L * G_V / μ + L_V * G_til / μ_hat) + 2 * G_V * G / μ
    set C_noise := σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat))
    set T_base := stocLogStepsizeThreshold μ L L_hat σ R_bar
    have hTbase2 : 2 ≤ T_base := le_max_left _ _
    by_cases hzero : G_V = 0 ∧ L_V = 0
    · obtain ⟨rfl, rfl⟩ := hzero
      refine ⟨T_base, hTbase2, fun K T N ξ hK _ hT hiid ↦ ?_,
        isBigO_stocBudgetError_optHorizon m G 0 L 0 μ μ_hat σ⟩
      intro G_til' G_til_V' α η
      have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (hTbase2.trans hT |>.trans'
        (by decide : 1 ≤ 2)))
      obtain ⟨_, _, hint, _⟩ := thm_stochastic_log_stepsize hcurv hval hhess hH_meas horacle
        has_noise hval_oracle hiid hconv hm2 hK hD hdist θ₀ le_rfl hR_pos (Or.inr hσ) (Or.inr hσ)
        hG hGV hT
      refine ⟨hint, ?_⟩
      have hconst : ∀ θ : E, ∇ valLoss θ = 0 := fun θ ↦ by
        have hlip := (hasValLossSmoothness_iff.mp hval).2.2.lipschitz θ
          (thetaStar ℓ (uniformWeights m))
        have hθ0 :
            thetaStar ℓ (uniformWeights m) ∈ trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀) :=
          mem_trajectoryTube_iff.mpr ⟨uniformWeights m, uniformWeights_mem_simplexSet hm, by
            rw [sub_self, norm_zero, stocTubeRadius_def]
            exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left _ _))⟩
        have h0 := (hasGradNormBoundOn_iff.mp hGV).2 _ hθ0
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
        rw [hlip]; exact norm_le_zero_iff.mp h0
      have hval_const : ∀ θ θ' : E, valLoss θ = valLoss θ' := fun θ θ' ↦ by
        have h1 := (hasValLossSmoothness_iff.mp hval).2.2.apply_le_add_inner_add_div_norm_sq θ θ'
        have h2 := (hasValLossSmoothness_iff.mp hval).2.2.apply_le_add_inner_add_div_norm_sq θ' θ
        rw [hconst θ, inner_zero_left, add_zero, zero_div, zero_mul, add_zero] at h1
        rw [hconst θ', inner_zero_left, add_zero, zero_div, zero_mul, add_zero] at h2
        linarith
      obtain ⟨_, _, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval hm
      have hf_eq : ∀ ω, outerObj ℓ valLoss (ergodicWeights
          (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K) =
          outerOptVal ℓ valLoss := fun _ ↦ by
        rw [← hwStar_eq, outerObj_apply, outerObj_apply]; exact hval_const _ _
      simp_rw [hf_eq, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      rw [stocBudgetError_def]; positivity
    · have hCnoise_pos : 0 < C_noise := by
        have hpos : 0 < L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat) := by
          rcases not_and_or.mp hzero with hGVp | hLVp
          · have : 0 < G_V := lt_of_le_of_ne hGV0 (Ne.symm hGVp)
            have : 0 ≤ L_V * G_til / (μ * μ_hat) := by positivity
            have : 0 < L * G_V / μ ^ 2 := by positivity
            linarith
          · have : 0 < L_V := lt_of_le_of_ne hLV0 (Ne.symm hLVp)
            have : 0 < G_til := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg G, sq_nonneg σ])
            have : 0 ≤ L * G_V / μ ^ 2 := by positivity
            have : 0 < L_V * G_til / (μ * μ_hat) := by positivity
            linarith
        exact mul_pos hσ hpos
      set T_abs := Nat.ceil (Real.sqrt 2 * C_tail / C_noise)
      refine ⟨max T_base T_abs, hTbase2.trans (le_max_left _ _),
        fun K T N ξ hK hN hT hiid ↦ ?_,
        isBigO_stocBudgetError_optHorizon m G G_V L L_V μ μ_hat σ⟩
      intro G_til' G_til_V' α η
      have hT_base : T_base ≤ T := (le_max_left _ _).trans hT
      have hT_abs : T_abs ≤ T := (le_max_right _ _).trans hT
      have h2T : 2 ≤ T := hTbase2.trans hT_base
      obtain ⟨_, _, hint, hbd⟩ := thm_stochastic_log_stepsize hcurv hval hhess hH_meas horacle
        has_noise hval_oracle hiid hconv hm2 hK hD hdist θ₀ le_rfl hR_pos (Or.inr hσ) (Or.inr hσ)
        hG hGV hT_base
      refine ⟨hint, hbd.trans ?_⟩
      obtain ⟨hr1, hr2, hr3⟩ := tail_terms_le_sqrt2_q_div_T h2T
      set q := Real.sqrt (Real.log T) / Real.sqrt T
      have hq0 : 0 ≤ q := by positivity
      have hR0 : 0 ≤ R_bar := hR_pos.le
      have htail_bd : 4 * R_bar * (4 * L * G_V / μ * (Real.log T / (T : ℝ) ^ 2) +
          L_V * G_til / (μ_hat * (T : ℝ) ^ 2)) + 2 * G_V * G / (μ * (T : ℝ) ^ 4) ≤
          Real.sqrt 2 * C_tail * (q / (T : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 4 * L * G_V / μ)
        have hb := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ L_V * G_til / μ_hat)
        have hc := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ 2 * G_V * G / μ)
        dsimp only [C_tail]
        linarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ 4 * R_bar),
          show 4 * R_bar * (4 * L * G_V / μ * (Real.log T / (T : ℝ) ^ 2) +
              L_V * G_til / (μ_hat * (T : ℝ) ^ 2)) + 2 * G_V * G / (μ * (T : ℝ) ^ 4) =
            4 * R_bar * (4 * L * G_V / μ * (Real.log T / (T : ℝ) ^ 2) +
              L_V * G_til / μ_hat * (1 / (T : ℝ) ^ 2)) + 2 * G_V * G / μ * (1 / (T : ℝ) ^ 4) by
            ring,
          show 4 * R_bar * (4 * L * G_V / μ * (Real.sqrt 2 * (q / (T : ℝ))) +
              L_V * G_til / μ_hat * (Real.sqrt 2 * (q / (T : ℝ)))) +
            2 * G_V * G / μ * (Real.sqrt 2 * (q / (T : ℝ))) =
            Real.sqrt 2 * (4 * R_bar * (4 * L * G_V / μ + L_V * G_til / μ_hat) +
              2 * G_V * G / μ) * (q / (T : ℝ)) by ring]
      have hT_ge_abs : Real.sqrt 2 * C_tail / C_noise ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hT_abs)
      have hT1 : (0 : ℝ) < T := by positivity
      have hCtail_le : Real.sqrt 2 * C_tail * (q / (T : ℝ)) ≤ C_noise * q := by
        rw [show Real.sqrt 2 * C_tail * (q / (T : ℝ)) = (Real.sqrt 2 * C_tail / (T : ℝ)) * q by
          ring]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hT1).mpr ?_) hq0
        linarith [(div_le_iff₀ hCnoise_pos).mp hT_ge_abs]
      rw [← stocReducibleError_eq_stocBudgetError (by omega : 0 < T) hN, stocReducibleError_def]
      dsimp only [G_til, C_noise] at htail_bd hCtail_le ⊢; linarith
  · refine hconst_goal fun w hw ↦ ?_
    have hD0 : D = 0 := by
      have hfac : 0 < 2 * L / μ + 1 := by positivity
      have hle : (2 * L / μ + 1) * D ≤ 0 := by
        have h1 : (2 * L / μ + 1) * D ≤ R_bar := by
          dsimp only [R_bar]
          nlinarith [le_max_right ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D)]
        linarith [not_lt.mp hR_pos]
      exact le_antisymm (by by_contra! hDp; linarith [mul_pos hfac hDp]) hD
    set θ_common := domainOpt ℓ ⟨0, hm⟩
    have hgrad_dom : ∀ j : Fin m, ∇ (ℓ j) θ_common = 0 := fun j ↦ by
      have heq : domainOpt ℓ j = θ_common :=
        sub_eq_zero.mp (norm_le_zero_iff.mp ((hdist j ⟨0, hm⟩).trans hD0.le))
      rw [← heq]; exact gradient_domainOpt_eq_zero hcurv j
    have htheta_eq : ∀ u ∈ simplexSet m, thetaStar ℓ u = θ_common := fun u hu ↦
      (thetaStar_eq_iff_gradient_eq_zero hcurv hu θ_common).mpr <| by
        rw [gradient_trainLoss hcurv u θ_common]; simp [hgrad_dom]
    obtain ⟨wStar, hwStar, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval hm
    rw [← hwStar_eq, outerObj_apply, outerObj_apply, htheta_eq w hw, htheta_eq wStar hwStar]

/-- **Theorem 5.7** (`\label{thm:stoc-main}`, `main.tex:539-549`): stochastic convergence bound
for Algorithm 3 under total budget $N = K T$, for all $\sigma \ge 0$ and all $m \ge 1$. -/
theorem thm_stoc_main [Nontrivial E] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D μ_hat L_hat δ L_V G G_V σ : ℝ} {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ}
    {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E}
    {valGradEst : E → Z → E} (θ₀ : E) (hm : 0 < m)
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst)
    (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss)) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0,
      ∀ (K T N : ℕ) (ξ : ℕ → Ω → (Fin T → Z) × Z),
        0 < K → K * T = N → T₀ ≤ T → IsIIDRoundSeq ν T P ξ →
        ∃ α > 0, ∃ η > 0,
          Integrable (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
            (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m)
              ξ k ω) K)) P ∧
          ∫ ω, outerObj ℓ valLoss (ergodicWeights
              (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m)
                ξ k ω) K) ∂P - outerOptVal ℓ valLoss ≤
            c₁ * Real.sqrt T / Real.sqrt N +
              c₂ * Real.sqrt (Real.log T) / Real.sqrt T + c₃ * δ := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hLV0 := (hasValLossSmoothness_iff.mp hval).1
  obtain ⟨hμ_hat, hL_hat, hδ0, _⟩ := isHessianApproximator_iff.mp hhess
  have hσ0 : 0 ≤ σ := (isUnbiasedBoundedVarOracle_def ν σ valLoss valGradEst ▸ hval_oracle).1
  set G' := max G 1; set G_V' := max G_V 1
  set R' := max (3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D)) 1
  have hG'p : 0 < G' := zero_lt_one.trans_le (le_max_right G 1)
  have hGV'p : 0 < G_V' := zero_lt_one.trans_le (le_max_right G_V 1)
  have hR'p : 0 < R' := zero_lt_one.trans_le (le_max_right _ 1)
  have hG' : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G' (ℓ j) :=
    fun j ↦ hasGradNormBoundOn_iff.mpr ⟨hG'p.le, fun _ h ↦
      ((hasGradNormBoundOn_iff.mp (hG j)).2 _ h).trans (le_max_left G 1)⟩
  have hGV' : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V' valLoss :=
    hasGradNormBoundOn_iff.mpr ⟨hGV'p.le, fun _ h ↦
      ((hasGradNormBoundOn_iff.mp hGV).2 _ h).trans (le_max_left G_V 1)⟩
  set G_til := Real.sqrt (G' ^ 2 + σ ^ 2); set G_til_V := Real.sqrt (G_V' ^ 2 + σ ^ 2)
  set T₀ := stocLogStepsizeThreshold μ L L_hat σ R'
  set c₁ := 2 * G_til * G_til_V * Real.sqrt (Real.log m) / μ_hat
  set c₂ := 4 * σ * (L * G_V' / μ ^ 2 + L_V * G_til / (μ * μ_hat)) +
    Real.sqrt 2 * (4 * R' * (4 * L * G_V' / μ + L_V * G_til / μ_hat) + 2 * G_V' * G' / μ)
  set c₃ := 2 * G_V' * G' / min (μ ^ 2) (μ_hat ^ 2)
  have := lt_min (sq_pos_of_pos hμ) (sq_pos_of_pos hμ_hat)
  refine ⟨T₀, le_max_left _ _, c₁, by positivity, c₂, by positivity, c₃, by positivity, ?_⟩
  intro K T N ξ hK hN hT hiid
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hF_const : ∀ u ∈ simplexSet 1, outerObj ℓ valLoss u = outerOptVal ℓ valLoss := by
      intro u hu
      obtain ⟨wStar, hwStar, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval zero_lt_one
      rw [← hwStar_eq]; congr 1; ext i; rw [Subsingleton.elim i 0,
        show u 0 = 1 by simpa using (mem_simplexSet_iff.mp hu).2,
        show wStar 0 = 1 by simpa using (mem_simplexSet_iff.mp hwStar).2]
    have hid : (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
        (fun k ↦ alg3Weights H_approx gradEst valGradEst 1 1 T θ₀ (uniformWeights 1) ξ k ω) K)) =
        fun _ ↦ outerOptVal ℓ valLoss := funext fun ω ↦ hF_const _
      (ergodicWeights_mem_simplexSet hK fun k _ ↦ alg3Weights_mem_simplexSet H_approx gradEst
        valGradEst 1 1 T θ₀ (uniformWeights_mem_simplexSet zero_lt_one) ξ k ω)
    refine ⟨1, zero_lt_one, 1, zero_lt_one, by rw [hid]; exact integrable_const _, ?_⟩
    rw [hid, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]; positivity
  · obtain ⟨hα, hη, hint, hbd⟩ := thm_stochastic_log_stepsize hcurv hval hhess hH_meas horacle
      has_noise hval_oracle hiid hconv hm2 hK hD hdist θ₀ (le_max_left _ _) hR'p (Or.inl hG'p)
      (Or.inl hGV'p) hG' hGV' hT
    refine ⟨_, hα, _, hη, hint, hbd.trans ?_⟩
    have h2T : 2 ≤ T := (le_max_left _ _).trans hT
    have hT_pos : 0 < T := by omega
    have h1_eq : 2 * G_til * G_til_V * Real.sqrt (Real.log m) / (μ_hat * Real.sqrt K) =
        c₁ * Real.sqrt T / Real.sqrt N := by
      have hsqrtN : Real.sqrt N = Real.sqrt K * Real.sqrt T := by
        rw [← hN, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg K)]
      rw [hsqrtN]; dsimp only [c₁]
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)).ne',
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)).ne', hμ_hat.ne']
    obtain ⟨hr1, hr2, hr3⟩ := tail_terms_le_sqrt2_q_div_T h2T
    set q := Real.sqrt (Real.log T) / Real.sqrt T
    have hq_div : q / (T : ℝ) ≤ q :=
      div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ T))
    have hmul_q : Real.sqrt 2 * (q / (T : ℝ)) ≤ Real.sqrt 2 * q :=
      mul_le_mul_of_nonneg_left hq_div (Real.sqrt_nonneg 2)
    have ha := mul_le_mul_of_nonneg_left (hr1.trans hmul_q) (by positivity : 0 ≤ 4 * L * G_V' / μ)
    have hb :=
      mul_le_mul_of_nonneg_left (hr2.trans hmul_q) (by positivity : 0 ≤ L_V * G_til / μ_hat)
    have hc := mul_le_mul_of_nonneg_left (hr3.trans hmul_q) (by positivity : 0 ≤ 2 * G_V' * G' / μ)
    have hR_bd : 4 * R' * (4 * L * G_V' / μ * (Real.log T / (T : ℝ) ^ 2) +
          L_V * G_til / (μ_hat * (T : ℝ) ^ 2)) + 2 * G_V' * G' / (μ * (T : ℝ) ^ 4) ≤
        Real.sqrt 2 * (4 * R' * (4 * L * G_V' / μ + L_V * G_til / μ_hat) +
          2 * G_V' * G' / μ) * q := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ 4 * R'),
        show 4 * R' * (4 * L * G_V' / μ * (Real.log T / (T : ℝ) ^ 2) +
            L_V * G_til / (μ_hat * (T : ℝ) ^ 2)) + 2 * G_V' * G' / (μ * (T : ℝ) ^ 4) =
          4 * R' * (4 * L * G_V' / μ * (Real.log T / (T : ℝ) ^ 2) +
            L_V * G_til / μ_hat * (1 / (T : ℝ) ^ 2)) + 2 * G_V' * G' / μ * (1 / (T : ℝ) ^ 4) by
          ring,
        show 4 * R' * (4 * L * G_V' / μ * (Real.sqrt 2 * q) +
            L_V * G_til / μ_hat * (Real.sqrt 2 * q)) + 2 * G_V' * G' / μ * (Real.sqrt 2 * q) =
          Real.sqrt 2 * (4 * R' * (4 * L * G_V' / μ + L_V * G_til / μ_hat) +
            2 * G_V' * G' / μ) * q by ring]
    have hsplit : c₂ * Real.sqrt (Real.log T) / Real.sqrt T =
        4 * σ * (L * G_V' / μ ^ 2 + L_V * G_til / (μ * μ_hat)) * q +
        Real.sqrt 2 * (4 * R' * (4 * L * G_V' / μ + L_V * G_til / μ_hat) +
          2 * G_V' * G' / μ) * q := by
      dsimp only [c₂, q]; ring
    have h3_eq : 2 * δ * G_V' * G' / min (μ ^ 2) (μ_hat ^ 2) = c₃ * δ := by
      dsimp only [c₃]; ring
    dsimp only [c₁, c₃, G_til, G_til_V, R', q] at h1_eq h3_eq hR_bd hbd hsplit ⊢
    linarith

end MainTheorems

private lemma log_le_four_mul_sqrt {N : ℕ} (hN : 1 ≤ N) : Real.log N ≤ 4 * Real.sqrt N := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  conv_lhs => rw [show (N : ℝ) = (Real.sqrt N) ^ 2 by rw [Real.sq_sqrt hNp.le], Real.log_pow]
  push_cast; nlinarith [Real.log_le_sub_one_of_pos hp]

private lemma tendsto_quarter_rate_zero :
    Tendsto (fun N : ℕ ↦ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max 0 b ^ 2, fun x hx ↦ (le_max_right 0 b).trans
      ((Real.sqrt_sq (le_max_left 0 b)).symm.le.trans (Real.sqrt_le_sqrt hx))⟩
  have hupper : Tendsto (fun N : ℕ ↦ Real.sqrt 2 * (Real.sqrt (Real.sqrt (Real.sqrt N)))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (hsqrt_top.comp (hsqrt_top.comp (hsqrt_top.comp tendsto_natCast_atTop_atTop)))).const_mul
      (Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← quarter_rate_eq hN]; set u := Real.sqrt (Real.sqrt (Real.sqrt N))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hu_sq : u ^ 2 = Real.sqrt (Real.sqrt N) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlog14 : Real.sqrt (Real.sqrt (Real.log N)) ≤ Real.sqrt 2 * u := by
    have h1 : Real.sqrt (Real.log N) ≤ 2 * Real.sqrt (Real.sqrt N) :=
      (Real.sqrt_le_sqrt (log_le_four_mul_sqrt hN)).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul zero_le_two _)
  rw [← hu_sq]; exact (div_le_div_of_nonneg_right hlog14 (sq_nonneg u)).trans_eq
    (by field_simp [hu_pos.ne'])

private lemma isTheta_stocOptHorizon :
    (fun N : ℕ ↦ (stocOptHorizon N : ℝ)) =Θ[atTop]
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log N)) := by
  refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound 1 ?_⟩ <;>
    filter_upwards [eventually_ge_atTop 4] with N hN <;>
    have hb := stocOptHorizon_bounds hN <;>
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · exact hb.2.2.1
  · linarith [hb.2.1]

/-- **Remark 5.8** (`\label{rmk-stoc}`, `main.tex:557-560`): horizon scaling dichotomy contrasting
any bounded horizon $T(N) \le T_{\max}$ (whose non-asymptotic Eq. `(98-jan11)` noise-plus-tail
floor remains bounded below by $c_0 > 0$, as does `stocBudgetError` for $2 \le T(N) \le T_{\max}$)
with $T^*(N) = \lceil \sqrt{N \log N} \rceil = \Theta(\sqrt{N \log N})$, which strictly dominates
$\Theta(\log N)$ (`=o`) and drives `stocBudgetError` to zero at the exact rate
$\Theta((\log N)^{1/4} / N^{1/4})$. -/
theorem rmk_stoc_horizon_scaling {m : ℕ} {G G_V L L_V μ μ_hat σ : ℝ} (hm : 2 ≤ m) (hG : 0 < G)
    (hGV : 0 < G_V) (hμ : 0 < μ) (hμ_hat : 0 < μ_hat) (hL : 0 < L) (hLV : 0 ≤ L_V) (hσ : 0 < σ) :
    (∀ (T : ℕ → ℕ) (T_max : ℕ) (η : ℕ → ℝ), (∀ N, 1 ≤ T N) → (∀ N, T N ≤ T_max) →
      (∀ N, Real.log 9 / (μ * (T N : ℝ)) ≤ η N) → (∀ N, η N * μ ≤ 1) →
      ∃ c₀ > 0, ∀ N : ℕ, 1 ≤ N → c₀ ≤ 2 * G_V * G / μ * (1 - η N * μ) ^ T N +
        2 * Real.sqrt (η N) * σ * (L * G_V / (μ * Real.sqrt μ) +
          L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (Real.sqrt μ * μ_hat))) ∧
    (∀ (T : ℕ → ℕ) (T_max : ℕ), (∀ N, 2 ≤ T N) → (∀ N, T N ≤ T_max) →
      ∃ c₀ > 0, ∀ N : ℕ, 1 ≤ N → c₀ ≤ stocBudgetError m N (T N) G G_V L L_V μ μ_hat σ) ∧
    ((fun N : ℕ ↦ (stocOptHorizon N : ℝ)) =Θ[atTop]
      (fun N : ℕ ↦ Real.sqrt ((N : ℝ) * Real.log N))) ∧
    ((fun N : ℕ ↦ Real.log N) =o[atTop] (fun N : ℕ ↦ (stocOptHorizon N : ℝ))) ∧
    ((fun N : ℕ ↦ stocBudgetError m N (stocOptHorizon N) G G_V L L_V μ μ_hat σ) =Θ[atTop]
      (fun N : ℕ ↦ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ))) ∧
    Tendsto (fun N : ℕ ↦ stocBudgetError m N (stocOptHorizon N) G G_V L L_V μ μ_hat σ)
      atTop (𝓝 0) := by
  set G_til := Real.sqrt (G ^ 2 + σ ^ 2)
  have hbigO := isBigO_stocBudgetError_optHorizon m G G_V L L_V μ μ_hat σ
  have hcoeff_pos : 0 < 2 * σ * (L * G_V / (μ * Real.sqrt μ) +
      L_V * G_til / (Real.sqrt μ * μ_hat)) := by
    have : 0 < L * G_V / (μ * Real.sqrt μ) := by positivity
    have : 0 ≤ L_V * G_til / (Real.sqrt μ * μ_hat) := by positivity
    positivity
  have hnoise_pos : 0 < 5 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat)) := by
    have : 0 < L * G_V / μ ^ 2 := by positivity
    have : 0 ≤ L_V * G_til / (μ * μ_hat) := by positivity
    positivity
  refine ⟨?_, ?_, isTheta_stocOptHorizon, ?_, ⟨hbigO, ?_⟩,
    hbigO.trans_tendsto tendsto_quarter_rate_zero⟩
  · intro T T_max η hT1 hTmax hη_low hη_ub
    set c_coeff := 2 * σ * (L * G_V / (μ * Real.sqrt μ) + L_V * G_til / (Real.sqrt μ * μ_hat))
    have hTmax_ge1 : 1 ≤ max T_max 1 := le_max_right _ _
    refine ⟨c_coeff * Real.sqrt (Real.log 9 / (μ * (max T_max 1 : ℕ))),
      mul_pos hcoeff_pos (Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num))
        (mul_pos hμ (by positivity)))), fun N _ ↦ ?_⟩
    have hη_ge : Real.log 9 / (μ * (max T_max 1 : ℕ)) ≤ η N := (div_le_div_of_nonneg_left
      (Real.log_pos (by norm_num)).le (mul_pos hμ (by exact_mod_cast hT1 N))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hTmax N).trans (le_max_left _ _))
        hμ.le)).trans (hη_low N)
    have ht1 : 0 ≤ 2 * G_V * G / μ * (1 - η N * μ) ^ T N :=
      mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (hη_ub N)) _)
    have ht2 : c_coeff * Real.sqrt (Real.log 9 / (μ * (max T_max 1 : ℕ))) ≤
        2 * Real.sqrt (η N) * σ *
          (L * G_V / (μ * Real.sqrt μ) + L_V * G_til / (Real.sqrt μ * μ_hat)) :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη_ge) hcoeff_pos.le).trans_eq
        (by dsimp only [c_coeff]; ring)
    dsimp only [G_til] at ht2 ⊢; linarith
  · intro T T_max hT2 hTmax
    have h2Tmax : 2 ≤ T_max := (hT2 0).trans (hTmax 0)
    set c_noise := 5 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat))
    refine ⟨c_noise * (Real.sqrt (Real.log 2) / Real.sqrt T_max),
      mul_pos hnoise_pos (div_pos (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
        (Real.sqrt_pos.mpr (by positivity))), fun N hN ↦ ?_⟩
    rw [stocBudgetError_def]
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have ht1_nn : 0 ≤ 2 * G_til * Real.sqrt (G_V ^ 2 + σ ^ 2) * Real.sqrt (Real.log m) *
        Real.sqrt (T N) / (μ_hat * Real.sqrt N) := by positivity
    have hnum := Real.sqrt_le_sqrt
      (Real.log_le_log (by norm_num) (by exact_mod_cast hT2 N : (2 : ℝ) ≤ T N))
    have hden := Real.sqrt_le_sqrt (by exact_mod_cast hTmax N : (T N : ℝ) ≤ T_max)
    have hdiv : Real.sqrt (Real.log 2) / Real.sqrt T_max ≤
        Real.sqrt (Real.log (T N)) / Real.sqrt (T N) :=
      div_le_div₀ (Real.sqrt_nonneg _) hnum
        (Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (hT2 N))) hden
    linarith [mul_le_mul_of_nonneg_left hdiv hnoise_pos.le]
  · rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [eventually_ge_atTop (max 4 (Nat.ceil ((2 / c) ^ 4) + 1))] with N hN
    have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
    have hNc : (2 / c) ^ 4 ≤ N := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN)))
    have hNp : (0 : ℝ) < N := by positivity
    have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hN4)
    have hS_le := (stocOptHorizon_bounds hN4).2.1
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hquarter : 2 / c ≤ Real.sqrt (Real.sqrt N) := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.sqrt_nonneg (Real.sqrt N)) ?_
      rw [show (Real.sqrt (Real.sqrt N)) ^ 4 = (Real.sqrt (Real.sqrt N) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hNp.le]
      exact hNc
    have hsqrt_le : Real.sqrt (Real.log N) ≤ c * Real.sqrt N := by
      have h1 : Real.sqrt (Real.log N) ≤ 2 * Real.sqrt (Real.sqrt N) :=
        (Real.sqrt_le_sqrt (log_le_four_mul_sqrt (by omega : 1 ≤ N))).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
      have h2 : 2 ≤ c * Real.sqrt (Real.sqrt N) :=
        ((div_le_iff₀ hc).mp hquarter).trans_eq (mul_comm _ c)
      calc Real.sqrt (Real.log N) ≤ 2 * Real.sqrt (Real.sqrt N) := h1
        _ ≤ (c * Real.sqrt (Real.sqrt N)) * Real.sqrt (Real.sqrt N) :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
        _ = c * Real.sqrt N := by rw [mul_assoc, ← sq, Real.sq_sqrt (Real.sqrt_nonneg _)]
    calc Real.log N = Real.sqrt (Real.log N) * Real.sqrt (Real.log N) :=
          (Real.mul_self_sqrt hlog_pos.le).symm
      _ ≤ (c * Real.sqrt N) * Real.sqrt (Real.log N) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = c * Real.sqrt ((N : ℝ) * Real.log N) := by rw [Real.sqrt_mul hNp.le]; ring
      _ ≤ c * (stocOptHorizon N : ℝ) := mul_le_mul_of_nonneg_left hS_le hc.le
  · set c_noise := 5 * σ * (L * G_V / μ ^ 2 + L_V * G_til / (μ * μ_hat))
    set c := c_noise / 2
    have hc_pos : 0 < c := half_pos hnoise_pos
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop 4] with N hN
    obtain ⟨h2T, _, hhi, hlog_lo, _⟩ := stocOptHorizon_bounds hN
    have hNp : (0 : ℝ) < N := by positivity
    have hlog1 : 1 ≤ Real.log N := one_le_log_of_four_le hN
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hq_nn : 0 ≤ Real.log N ^ (1 / 4 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [← quarter_rate_eq (by omega : 1 ≤ N)] at hq_nn ⊢
    set q := Real.sqrt (Real.sqrt (Real.log N)) / Real.sqrt (Real.sqrt N)
    have hratio_lo : (1 / 2 : ℝ) * q ≤
        Real.sqrt (Real.log (stocOptHorizon N)) / Real.sqrt (stocOptHorizon N) := by
      have hnum : Real.sqrt (1 / 2) * Real.sqrt (Real.log N) ≤
          Real.sqrt (Real.log (stocOptHorizon N)) :=
        (Real.sqrt_mul (by norm_num) (Real.log N)).symm.le.trans (Real.sqrt_le_sqrt hlog_lo)
      have hden : Real.sqrt (stocOptHorizon N) ≤
          Real.sqrt 2 * (Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt (Real.log N))) := by
        have h1 := (Real.sqrt_le_sqrt hhi).trans_eq (Real.sqrt_mul zero_le_two _)
        rwa [Real.sqrt_mul hNp.le, Real.sqrt_mul (Real.sqrt_nonneg N)] at h1
      have hdiv := div_le_div₀ (by positivity) hnum
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < stocOptHorizon N))) hden
      refine hdiv.trans_eq' ?_
      have hs := Real.sq_sqrt (Real.sqrt_nonneg (Real.log N))
      have ha := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNp)
      have hb := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < Real.log N))
      have hhalf : Real.sqrt (1 / 2) / Real.sqrt 2 = 1 / 2 := by
        rw [← Real.sqrt_div (by norm_num), show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      dsimp only [q]
      rw [mul_div_mul_comm (Real.sqrt (1 / 2)) (Real.sqrt (Real.log N)) (Real.sqrt 2), hhalf]
      field_simp [ha.ne', hb.ne']; nlinarith [hs]
    have herr_lo : c * q ≤ stocBudgetError m N (stocOptHorizon N) G G_V L L_V μ μ_hat σ := by
      rw [stocBudgetError_def]
      have ht1_nn : 0 ≤ 2 * G_til * Real.sqrt (G_V ^ 2 + σ ^ 2) * Real.sqrt (Real.log m) *
          Real.sqrt (stocOptHorizon N) / (μ_hat * Real.sqrt N) := by positivity
      have h2 := mul_le_mul_of_nonneg_left hratio_lo hnoise_pos.le
      have hc_eq : c_noise * (1 / 2 * q) = c * q := by dsimp only [c]; ring
      dsimp only [G_til, c_noise] at h2 hc_eq ⊢; linarith
    rw [Real.norm_of_nonneg hq_nn, Real.norm_of_nonneg ((mul_nonneg hc_pos.le hq_nn).trans herr_lo)]
    exact (le_inv_mul_iff₀ hc_pos).mpr herr_lo

end Papers.arxiv_2602_19510
