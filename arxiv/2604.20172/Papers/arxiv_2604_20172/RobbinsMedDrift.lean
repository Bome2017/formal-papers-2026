module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.RobbinsSmallDrift
public import Papers.arxiv_2604_20172.UniformMixture

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Medium-Drift Regret Bounds for the Modified Robbins Mixture

Proves the medium-drift (`√(2 V_n) ≤ |S_n| ≤ (β_l / 5) V_n`) hindsight-optimal bet bounds and
regret upper bounds for the modified Robbins mixture, together with their consequences on
`villeEvent` `E_α`, from Appendix A (`Bounded_CR_Appendix.tex`) of `arXiv:2604.20172v3`.

## Main declarations

* Medium-drift interiority and optimal-bet quadratic bound:
  `optimalBet_mem_interior_of_medDrift`, `abs_optimalBet_le_medDrift`.
* Medium-drift regret bounds and `villeEvent` corollaries:
  `robbinsMixture_regret_medDrift_alphaSide`, `robbinsMixture_regret_medDrift`,
  `robbinsMixture_regret_medDrift_ville_explicit`, `robbinsMixture_regret_medDrift_ville`.

## Source correspondence (`Bounded_CR_Appendix.tex`)

* Appendix A (`\label{lem:bounded_meddrift}`, lines 434–443):
  `optimalBet_mem_interior_of_medDrift`, `abs_optimalBet_le_medDrift`,
  `robbinsMixture_regret_medDrift_alphaSide`, and `robbinsMixture_regret_medDrift`.
* Appendix A (`\label{cor:bounded_meddrift_loglog_Kalpha}`, lines 508–511):
  `robbinsMixture_regret_medDrift_ville_explicit` and `robbinsMixture_regret_medDrift_ville`.

## Formalization notes

`0 < intrinsicVariance X m₀ n` in the medium-drift theorems guards division by `V_n` and
`Real.log (Real.log (1 + V_n))`, since the `V_n = 0` case has exact regret `0` by
`robbinsMixture_regret_of_intrinsicVariance_zero`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory Real
open scoped Topology

/-! ### Medium-drift interiority, optimal-bet quadratic bound, and regret bounds -/

/-- When `0 < V_n` and `|S_n| ≤ (β_l / 5) * V_n`, the hindsight-optimal bet lies strictly inside
the open admissible interval `I^\circ_{m₀}`. -/
theorem optimalBet_mem_interior_of_medDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n)
    (hS_hi : |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) :
    optimalBet X m₀ n ∈ betIntervalInterior m₀ := by
  rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
    hint | hbdry
  · exact hint
  · exfalso
    set lam := optimalBet X m₀ n
    set S := partialDrift X m₀ n
    set V := intrinsicVariance X m₀ n
    obtain ⟨hsign, hrat, _⟩ := optimalBet_boundary_bounds hm0 hm1 hX hV hbdry
    have hSne : S ≠ 0 := fun hS0 ↦ by
      change lam * S < 0 at hsign; rw [hS0, mul_zero] at hsign; exact lt_irrefl 0 hsign
    have h1 : V ≤ |lam| * |S| := (div_le_iff₀ (abs_pos.mpr hSne)).mp hrat
    have h2 : |lam| ≤ 1 / betaLow m₀ := by
      have habs : |lam| = 1 / alphaSide m₀ lam :=
        eq_one_div_of_mul_eq_one_left (abs_mul_alphaSide_eq_one_of_mem_boundary hm0 hm1 hbdry)
      rw [habs]
      exact one_div_le_one_div_of_le (betaLow_pos hm0 hm1) (betaLow_le_alphaSide m₀ lam)
    have h3 : |lam| * |S| ≤ (1 / betaLow m₀) * ((betaLow m₀ / 5) * V) :=
      mul_le_mul h2 hS_hi (abs_nonneg S) (one_div_nonneg.mpr (betaLow_pos hm0 hm1).le)
    have h4 : (1 / betaLow m₀) * ((betaLow m₀ / 5) * V) = V / 5 := by
      field_simp [(betaLow_pos hm0 hm1).ne']
    linarith

/-- Second-order upper bound `|λ^*_n| ≤ |S_n| / V_n + 5 β_n (|S_n| / V_n)^2` when `0 < V_n` and
`|S_n| ≤ (β_l / 5) * V_n`. -/
theorem abs_optimalBet_le_medDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n)
    (hS_hi : |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) :
    |optimalBet X m₀ n| ≤
      |partialDrift X m₀ n| / intrinsicVariance X m₀ n +
        5 * betaSide m₀ (optimalBet X m₀ n) *
          (|partialDrift X m₀ n| / intrinsicVariance X m₀ n) ^ 2 := by
  by_cases hS0 : partialDrift X m₀ n = 0
  · rw [optimalBet_eq_zero_of_partialDrift_eq_zero hm0 hm1 hX hV hS0, hS0]; simp
  · set lam := optimalBet X m₀ n
    set S := partialDrift X m₀ n
    set V := intrinsicVariance X m₀ n
    set αs := alphaSide m₀ lam
    set βs := betaSide m₀ lam
    have hint := optimalBet_mem_interior_of_medDrift hm0 hm1 hX hV hS_hi
    obtain ⟨_, _, hub, _⟩ := optimalBet_interior_bounds hm0 hm1 hX hint hS0
    have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
    have hβ_pos : 0 < βs := betaSide_pos hm0 hm1 lam
    have hβ_lt : βs < 1 := betaSide_lt_one hm0 hm1 lam
    set r : ℝ := |S| / V
    have hr_pos : 0 < r := div_pos (abs_pos.mpr hS0) hV
    have hr_le_bl : r ≤ betaLow m₀ / 5 := (div_le_iff₀ hV).mpr hS_hi
    have hr_le_α : r ≤ αs / 5 := hr_le_bl.trans
      (div_le_div_of_nonneg_right (betaLow_le_alphaSide m₀ lam) (by norm_num))
    set y : ℝ := βs * |lam|
    set q : ℝ := βs * r
    have hq_pos : 0 < q := mul_pos hβ_pos hr_pos
    have hq_le : q ≤ 1 / 5 := by
      have hr10 : r ≤ 1 / 10 := by have := betaLow_le_half m₀; linarith
      nlinarith
    have hy_quad : y ≤ q * (1 + y) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hub hβ_pos.le
      dsimp only [y, q, r]; linarith [show βs * (|S| / V * (1 + βs * |lam|) ^ 2) =
        βs * (|S| / V) * (1 + βs * |lam|) ^ 2 by ring]
    have hy_lt : 2 * q * y < 1 - 2 * q := by
      have hlam_lt : |lam| * αs < 1 := abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint
      have h2 : 2 * q ≤ (2 / 5) * (βs * αs) := by
        dsimp only [q]; nlinarith [mul_nonneg hβ_pos.le hr_pos.le]
      have h3 : 1 + y < 1 / αs := by
        rw [lt_div_iff₀ hα_pos]; have := alphaSide_add_betaSide m₀ lam
        dsimp only [y]; nlinarith [sub_pos.mpr (alphaSide_lt_one hm0 hm1 lam)]
      have hy_nn : 0 ≤ y := mul_nonneg hβ_pos.le (abs_nonneg lam)
      have h1 : 2 * q * (1 + y) < 1 := by
        calc 2 * q * (1 + y) ≤ ((2 / 5) * (βs * αs)) * (1 + y) :=
              mul_le_mul_of_nonneg_right h2 (by linarith)
          _ < ((2 / 5) * (βs * αs)) * (1 / αs) := mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (2 / 5) * βs := by field_simp [hα_pos.ne']
          _ < 1 := by linarith
      linarith
    have hy_le : y ≤ q + 5 * q ^ 2 := by
      by_contra hgt
      have hgt' : q + 5 * q ^ 2 < y := not_le.mp hgt
      set z₁ : ℝ := q + 5 * q ^ 2
      have hz₁_pos : 0 < z₁ - q * (1 + z₁) ^ 2 := by
        rw [show z₁ - q * (1 + z₁) ^ 2 = q ^ 2 * (3 - 11 * q - 10 * q ^ 2 - 25 * q ^ 3) by
          dsimp only [z₁]; ring]
        have : 0 < 3 - 11 * q - 10 * q ^ 2 - 25 * q ^ 3 := by nlinarith [sq_nonneg q]
        positivity
      have hmono : z₁ - q * (1 + z₁) ^ 2 < y - q * (1 + y) ^ 2 := by
        have hid : (y - q * (1 + y) ^ 2) - (z₁ - q * (1 + z₁) ^ 2) =
            (y - z₁) * (1 - 2 * q - q * y - q * z₁) := by ring
        have h2 : 2 * q * z₁ ≤ 4 / 25 := by dsimp only [z₁]; nlinarith [sq_nonneg q]
        have h3 : 0 < 1 - 2 * q - q * y - q * z₁ := by linarith
        nlinarith
      linarith
    have hdiv := div_le_div_of_nonneg_right hy_le hβ_pos.le
    have hlhs : y / βs = |lam| := by dsimp only [y]; field_simp [hβ_pos.ne']
    have hrhs : (q + 5 * q ^ 2) / βs = r + 5 * βs * r ^ 2 := by
      dsimp only [q]; field_simp [hβ_pos.ne']
    linarith

private lemma medDrift_basic_facts {m₀ S V lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hV : 0 < V) (hS_lo : sqrt (2 * V) ≤ |S|) (hS_hi : |S| ≤ (betaLow m₀ / 5) * V)
    (hint : lam ∈ betIntervalInterior m₀)
    (hlam_ub : |lam| ≤ |S| / V + 5 * betaSide m₀ lam * (|S| / V) ^ 2) :
    let αs := alphaSide m₀ lam
    0 < |S| ∧ 0 < αs ∧ αs < 1 ∧ 0 < 1 - αs * |lam| ∧ |S| ≤ V / 10 ∧
      |lam| ≤ 2 * (|S| / V) ∧ 3 / 5 ≤ 1 - αs * |lam| ∧ 0 < sqrt (1 + V) ∧ 2 * V ≤ |S| ^ 2 := by
  intro αs
  have hS_pos : 0 < |S| := (sqrt_pos.mpr (by linarith)).trans_le hS_lo
  have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
  have hα_lt : αs < 1 := alphaSide_lt_one hm0 hm1 lam
  have hden_pos : 0 < 1 - αs * |lam| := by
    simpa [mul_comm] using sub_pos.mpr (abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint)
  have hS_le_V10 : |S| ≤ V / 10 := hS_hi.trans (by have := betaLow_le_half m₀; nlinarith)
  have hr_le : |S| / V ≤ 1 / 10 := by rw [div_le_iff₀ hV]; linarith
  have hlam_two_r : |lam| ≤ 2 * (|S| / V) := by
    have hβ_lt := betaSide_lt_one hm0 hm1 lam
    nlinarith [sq_nonneg (|S| / V), div_nonneg (abs_nonneg S) hV.le]
  have hden_ge : 3 / 5 ≤ 1 - αs * |lam| := by nlinarith [div_nonneg (abs_nonneg S) hV.le]
  have hS_sq : 2 * V ≤ |S| ^ 2 :=
    (sq_sqrt (by linarith)).symm.trans_le (sq_le_sq' (by linarith [sqrt_nonneg (2 * V)]) hS_lo)
  exact ⟨hS_pos, hα_pos, hα_lt, hden_pos, hS_le_V10, hlam_two_r, hden_ge,
    sqrt_pos.mpr (by linarith), hS_sq⟩

private lemma medDrift_rho_quad_le {m₀ S V lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hV : 0 < V) (hS_lo : sqrt (2 * V) ≤ |S|) (hS_hi : |S| ≤ (betaLow m₀ / 5) * V)
    (hne : lam ≠ 0) (hint : lam ∈ betIntervalInterior m₀)
    (hlam_lb : |S| / (V + 2 * alphaSide m₀ lam * |S|) ≤ |lam|)
    (hlam_ub : |lam| ≤ |S| / V + 5 * betaSide m₀ lam * (|S| / V) ^ 2) :
    let αs := alphaSide m₀ lam
    let rho := min |lam| ((1 - αs * |lam|) / sqrt (1 + V))
    0 < rho ∧ rho ^ 2 * V / (2 * (1 - αs * |lam|) ^ 2) ≤ 1 / 2 ∧
      αs / (2 * (1 + sqrt V)) ≤ αs * rho := by
  intro αs rho
  obtain ⟨hS_pos, hα_pos, hα_lt, hden_pos, _, _, hden_ge, hsq1V_pos, hS_sq⟩ :=
    medDrift_basic_facts hm0 hm1 hV hS_lo hS_hi hint hlam_ub
  have hrho_pos : 0 < rho := lt_min (abs_pos.mpr hne) (div_pos hden_pos hsq1V_pos)
  have hquad_le : rho ^ 2 * V / (2 * (1 - αs * |lam|) ^ 2) ≤ 1 / 2 := by
    have hsq : rho ^ 2 ≤ (1 - αs * |lam|) ^ 2 / (1 + V) :=
      (sq_le_sq' (by linarith [hrho_pos, div_nonneg hden_pos.le hsq1V_pos.le])
        (min_le_right _ _)).trans_eq (by rw [div_pow, sq_sqrt (by linarith)])
    calc rho ^ 2 * V / (2 * (1 - αs * |lam|) ^ 2)
        ≤ ((1 - αs * |lam|) ^ 2 / (1 + V)) * V / (2 * (1 - αs * |lam|) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hV.le) (by positivity)
      _ = V / (2 * (1 + V)) := by
          have hne' : 1 - αs * |lam| ≠ 0 := hden_pos.ne'
          have h1V : 1 + V ≠ 0 := by linarith
          field_simp [hne', h1V]
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsq_le : sqrt (1 + V) ≤ 1 + sqrt V := by
    have h1 : sqrt (1 + V) ^ 2 ≤ (1 + sqrt V) ^ 2 := by
      rw [sq_sqrt (by linarith)]; nlinarith [sqrt_nonneg V, sq_sqrt hV.le]
    nlinarith [sqrt_nonneg V]
  refine ⟨hrho_pos, hquad_le, ?_⟩
  rcases le_total |lam| ((1 - αs * |lam|) / sqrt (1 + V)) with hle | hge
  · rw [show rho = |lam| from min_eq_left hle]
    have hV_div : V / |S| ≤ sqrt V := by
      have hsq : (V / |S|) ^ 2 ≤ sqrt V ^ 2 := by
        rw [div_pow, sq_sqrt hV.le, div_le_iff₀ (sq_pos_of_pos hS_pos)]; nlinarith
      nlinarith [div_nonneg hV.le hS_pos.le, sqrt_nonneg V]
    have h1 : αs * |S| / (V + 2 * αs * |S|) ≤ αs * |lam| := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlam_lb hα_pos.le
    have h2 : αs / (2 * (1 + sqrt V)) ≤ αs * |S| / (V + 2 * αs * |S|) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hV_le := (div_le_iff₀ hS_pos).mp hV_div
      have h3 : V + 2 * αs * |S| ≤ |S| * (2 * (1 + sqrt V)) := by
        nlinarith [abs_nonneg S, sqrt_nonneg V]
      exact (mul_le_mul_of_nonneg_left h3 hα_pos.le).trans_eq (by ring)
    exact h2.trans h1
  · rw [show rho = (1 - αs * |lam|) / sqrt (1 + V) from min_eq_right hge]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hsq1V_pos]
    have h1 : sqrt (1 + V) ≤ (1 - αs * |lam|) * (2 * (1 + sqrt V)) := by
      nlinarith [sqrt_nonneg V]
    exact (mul_le_mul_of_nonneg_left h1 hα_pos.le).trans_eq (by ring)

private lemma medDrift_rho_log_ratio {m₀ S V lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hV : 0 < V) (hS_lo : sqrt (2 * V) ≤ |S|) (hS_hi : |S| ≤ (betaLow m₀ / 5) * V)
    (hne : lam ≠ 0) (hint : lam ∈ betIntervalInterior m₀)
    (hlam_ub : |lam| ≤ |S| / V + 5 * betaSide m₀ lam * (|S| / V) ^ 2) :
    let αs := alphaSide m₀ lam
    let rho := min |lam| ((1 - αs * |lam|) / sqrt (1 + V))
    1 / 2 + log (|lam| / rho) ≤
      1 + log (20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V))) := by
  intro αs rho
  obtain ⟨_, _, _, hden_pos, hS_le_V10, hlam_two_r, hden_ge, hsq1V_pos, hS_sq⟩ :=
    medDrift_basic_facts hm0 hm1 hV hS_lo hS_hi hint hlam_ub
  have hD_pos : 0 < sqrt ((4 / 3) * |S| + 2 * V) := sqrt_pos.mpr (by linarith)
  rcases le_total |lam| ((1 - αs * |lam|) / sqrt (1 + V)) with hle | hge
  · rw [show rho = |lam| from min_eq_left hle, div_self (abs_ne_zero.mpr hne), log_one]
    have h1 : 1 ≤ 20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : (3 * sqrt ((4 / 3) * |S| + 2 * V)) ^ 2 ≤ (20 * |S|) ^ 2 := by
        rw [mul_pow, sq_sqrt (by linarith)]; nlinarith
      nlinarith [abs_nonneg S]
    have hlog := log_nonneg h1; linarith only [hlog]
  · rw [show rho = (1 - αs * |lam|) / sqrt (1 + V) from min_eq_right hge]
    have hrat_le : |lam| / ((1 - αs * |lam|) / sqrt (1 + V)) ≤
        20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V)) := by
      have h1 : |lam| / ((1 - αs * |lam|) / sqrt (1 + V)) ≤
          (10 * |S| / (3 * V)) * sqrt (1 + V) := by
        rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by positivity)]
        have hlamV : |lam| * V ≤ 2 * |S| := by
          have h := mul_le_mul_of_nonneg_right hlam_two_r hV.le
          rwa [mul_assoc, div_mul_cancel₀ _ hV.ne'] at h
        have h3 : |lam| * (3 * V) ≤ 10 * |S| * (1 - αs * |lam|) := by nlinarith [abs_nonneg S]
        have h4 := mul_le_mul_of_nonneg_right h3 hsq1V_pos.le; linarith only [h4]
      have hV200 : 200 ≤ V := by nlinarith
      have hsq_prod : sqrt (1 + V) * sqrt ((4 / 3) * |S| + 2 * V) ≤ 2 * V := by
        have hsq : (sqrt (1 + V) * sqrt ((4 / 3) * |S| + 2 * V)) ^ 2 ≤ (2 * V) ^ 2 := by
          rw [mul_pow, sq_sqrt (by linarith), sq_sqrt (by linarith)]; nlinarith [abs_nonneg S]
        nlinarith only [hsq, hV, hsq1V_pos, hD_pos]
      have h2 : (10 * |S| / (3 * V)) * sqrt (1 + V) ≤
          20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V)) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos (by norm_num) hV)
          (mul_pos (by norm_num) hD_pos)]
        have hmul := mul_le_mul_of_nonneg_left hsq_prod (abs_nonneg S); linarith only [hmul]
      exact h1.trans h2
    have hlog := log_le_log (by positivity) hrat_le; linarith only [hlog]

/-- Medium-drift regret upper bound in terms of `alphaSide` when `0 < V_n` and
`√(2 V_n) ≤ |S_n| ≤ (β_l / 5) V_n`. -/
theorem robbinsMixture_regret_medDrift_alphaSide {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n)
    (hS_lo : sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n|)
    (hS_hi : |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      1 + log (20 * |partialDrift X m₀ n| /
          (3 * sqrt ((4 / 3) * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n))) +
        log (4 / robbinsConstant) +
        log (log (14 * exp 1 /
          alphaSide m₀ (optimalBet X m₀ n) * (1 + sqrt (intrinsicVariance X m₀ n)))) +
        2 * log (log (log (14 * exp 1 /
          alphaSide m₀ (optimalBet X m₀ n) * (1 + sqrt (intrinsicVariance X m₀ n))))) := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set αs := alphaSide m₀ lam
  have hint := optimalBet_mem_interior_of_medDrift hm0 hm1 hX hV hS_hi
  have hS_pos : 0 < |S| := (sqrt_pos.mpr (by linarith)).trans_le hS_lo
  have hSne : S ≠ 0 := abs_pos.mp hS_pos
  have hne : lam ≠ 0 := fun h0 ↦ hSne (by
    have hd := logSingleBetWealthDeriv_optimalBet_eq_zero hm0 hm1 hX hint
    change logSingleBetWealthDeriv X m₀ lam n = 0 at hd
    rw [h0, logSingleBetWealthDeriv_def] at hd
    simp only [zero_mul, sub_zero, div_one, neg_eq_zero] at hd; exact hd)
  obtain ⟨_, _, _, hlam_lb⟩ := optimalBet_interior_bounds hm0 hm1 hX hint hSne
  have hlam_ub := abs_optimalBet_le_medDrift hm0 hm1 hX hV hS_hi
  obtain ⟨hrho_pos, hquad_le, hαrho_ge⟩ :=
    medDrift_rho_quad_le hm0 hm1 hV hS_lo hS_hi hne hint hlam_lb hlam_ub
  have hlog_ratio := medDrift_rho_log_ratio hm0 hm1 hV hS_lo hS_hi hne hint hlam_ub
  set rho : ℝ := min |lam| ((1 - αs * |lam|) / sqrt (1 + V))
  have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
  have hprior_bd := neg_log_robbinsPrior_mul_abs_le hm0 hm1 (optimalBet_mem hm0 hm1 n) hne
    (mul_pos hα_pos hrho_pos) (mul_le_mul_of_nonneg_left (min_le_left _ _) hα_pos.le)
  have harg_le : 6.6 * exp 1 / (αs * rho) ≤ 14 * exp 1 / αs * (1 + sqrt V) := by
    calc 6.6 * exp 1 / (αs * rho)
        ≤ 6.6 * exp 1 / (αs / (2 * (1 + sqrt V))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hαrho_ge
      _ = 13.2 * exp 1 / αs * (1 + sqrt V) := by field_simp [hα_pos.ne']; ring
      _ ≤ 14 * exp 1 / αs * (1 + sqrt V) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by nlinarith [exp_pos 1]) hα_pos.le) (by positivity)
  have h1 : αs * rho ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hα_pos.le).trans
      (by rw [mul_comm]; exact (abs_mul_alphaSide_lt_one_of_mem_interior hm0 hm1 hint).le)
  obtain ⟨hl2_le, hl3_le⟩ :=
    iterLog_mono (six_point_six_exp_div_gt (mul_pos hα_pos hrho_pos) h1).1 harg_le
  have hreg25 := robbinsMixture_regret_le_local_quad hm0 hm1 hX hint hne hrho_pos
  rw [min_eq_left (min_le_left _ _), mul_comm rho,
    log_mul (robbinsPrior_pos_of_ne_zero hm0 hm1 (optimalBet_mem hm0 hm1 n) hne).ne'
      hrho_pos.ne'] at hreg25
  rw [log_mul (robbinsPrior_pos_of_ne_zero hm0 hm1 (optimalBet_mem hm0 hm1 n) hne).ne'
    (abs_pos.mpr hne).ne'] at hprior_bd
  have hlog_lam : -log rho = -log |lam| + log (|lam| / rho) := by
    rw [log_div (abs_ne_zero.mpr hne) hrho_pos.ne']; ring
  linarith

/-- Medium-drift regret upper bound in terms of `betaLow` when `0 < V_n` and
`√(2 V_n) ≤ |S_n| ≤ (β_l / 5) V_n`. -/
theorem robbinsMixture_regret_medDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 < intrinsicVariance X m₀ n)
    (hS_lo : sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n|)
    (hS_hi : |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      1 + log (20 * |partialDrift X m₀ n| /
          (3 * sqrt ((4 / 3) * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n))) +
        log (4 / robbinsConstant) +
        log (log (14 * exp 1 /
          betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) +
        2 * log (log (log (14 * exp 1 /
          betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n))))) := by
  have hbl := betaLow_pos hm0 hm1
  have hle_α := betaLow_le_alphaSide m₀ (optimalBet X m₀ n)
  have harg : 14 * exp 1 / alphaSide m₀ (optimalBet X m₀ n) *
      (1 + sqrt (intrinsicVariance X m₀ n)) ≤
      14 * exp 1 / betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hbl hle_α) (by positivity)
  have hbase : exp 1 < 14 * exp 1 / alphaSide m₀ (optimalBet X m₀ n) *
      (1 + sqrt (intrinsicVariance X m₀ n)) := by
    have h1 : 14 * exp 1 ≤ 14 * exp 1 / alphaSide m₀ (optimalBet X m₀ n) :=
      (le_div_iff₀ (alphaSide_pos hm0 hm1 _)).mpr
        (mul_le_of_le_one_right (by positivity) (alphaSide_lt_one hm0 hm1 _).le)
    nlinarith [exp_pos 1, sqrt_nonneg (intrinsicVariance X m₀ n)]
  obtain ⟨hl2, hl3⟩ := iterLog_mono hbase harg
  linarith [robbinsMixture_regret_medDrift_alphaSide hm0 hm1 hX hV hS_lo hS_hi]

private lemma medDrift_ville_base_gt {m₀ V : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    exp (exp 1) < 14 * exp 1 / betaLow m₀ * (1 + sqrt V) ∧
      1 < log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)) ∧
      1 < log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))) := by
  have hbl := betaLow_pos hm0 hm1
  have h1 : 14 * exp 1 ≤ 14 * exp 1 / betaLow m₀ :=
    (le_div_iff₀ hbl).mpr (mul_le_of_le_one_right (by positivity)
      ((betaLow_le_half m₀).trans (by norm_num)))
  have hexp3 : exp (exp 1) < 14 * exp 1 := by
    have h3 : exp (exp 1) < exp 3 := exp_lt_exp.mpr (exp_one_lt_d9.trans (by norm_num))
    have h3' : exp 3 = exp 1 * exp 1 * exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    nlinarith [exp_pos 1, exp_one_lt_d9]
  have hbase : exp (exp 1) < 14 * exp 1 / betaLow m₀ * (1 + sqrt V) :=
    hexp3.trans_le
      (h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [sqrt_nonneg V])))
  exact ⟨hbase,
    one_lt_log_of_exp_one_lt ((exp_lt_exp.mpr (one_lt_exp_iff.mpr zero_lt_one)).trans hbase),
    one_lt_log_of_exp_one_lt
      ((log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hbase))⟩

/-- Explicit medium-drift regret upper bound on `villeEvent` `E_α`: eliminating the `|S_n|`-term via
`lowerBoundOptimalLogWealth` yields an explicit `O(ln ln (1 + V_n))` bound when `0 < V_n`. -/
theorem robbinsMixture_regret_medDrift_ville_explicit {X : ℕ → ℝ} {m₀ α : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hville : villeEvent (robbinsMixtureWealth X m₀) α) (hn : 1 ≤ n)
    (hV : 0 < intrinsicVariance X m₀ n)
    (hS_lo : sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n|)
    (hS_hi : |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      (1 / 3) * log (1 / α) + 4 / 3 + (4 / 3) * log (20 / 3) +
        (4 / 3) * log (4 / robbinsConstant) +
        (4 / 3) * log (log (14 * exp 1 /
          betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) +
        (8 / 3) * log (log (log (14 * exp 1 /
          betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n))))) := by
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  have hlog_mix : log (robbinsMixtureWealth X m₀ n) ≤ log (1 / α) :=
    log_le_log (robbinsMixtureWealth_pos hm0 hm1 hX) (hville n hn)
  have hmed := robbinsMixture_regret_medDrift hm0 hm1 hX hV hS_lo hS_hi
  have hS_pos : 0 < |S| := (sqrt_pos.mpr (by linarith)).trans_le hS_lo
  have hD_pos : 0 < sqrt ((4 / 3) * |S| + 2 * V) := sqrt_pos.mpr (by linarith)
  have hlog_split : log (20 * |S| / (3 * sqrt ((4 / 3) * |S| + 2 * V))) =
      log (20 / 3) + log (|S| / sqrt ((4 / 3) * |S| + 2 * V)) := by
    rw [← log_mul (by norm_num) (div_pos hS_pos hD_pos).ne']; congr 1; ring
  have hlog_sq : log (|S| / sqrt ((4 / 3) * |S| + 2 * V)) ≤
      (1 / 4) * (S ^ 2 / ((4 / 3) * |S| + 2 * V)) := by
    have h1 := log_le_sq_div_four (div_pos hS_pos hD_pos)
    have h2 : (|S| / sqrt ((4 / 3) * |S| + 2 * V)) ^ 2 / 4 =
        (1 / 4) * (S ^ 2 / ((4 / 3) * |S| + 2 * V)) := by
      rw [div_pow, sq_abs, sq_sqrt (by linarith)]; ring
    linarith
  have hlb_opt := lowerBoundOptimalLogWealth hm0 hm1 hX
  rw [regret_def] at hmed ⊢; linarith

/-- Existential `K_α + C ln ln (1 + V_n)` medium-drift regret upper bound on `villeEvent` `E_α`
for all `n ≥ 1` with `0 < V_n` (under which `V_n ≥ 200`, so `ln (1 + V_n) > 1`). -/
theorem robbinsMixture_regret_medDrift_ville {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∃ C > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∃ K : ℝ,
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n →
        (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) →
        villeEvent (robbinsMixtureWealth X m₀) α →
        0 < intrinsicVariance X m₀ n →
        sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          K + C * log (log (1 + intrinsicVariance X m₀ n)) := by
  have hbl := betaLow_pos hm0 hm1
  set M : ℝ := 28 * exp 1 / betaLow m₀
  have hM_gt : exp 1 < M := by
    have : 28 * exp 1 ≤ M := (le_div_iff₀ hbl).mpr
      (mul_le_of_le_one_right (by positivity) ((betaLow_le_half m₀).trans (by norm_num)))
    linarith [exp_pos 1]
  have hlogM_gt1 : 1 < log M := one_lt_log_of_exp_one_lt hM_gt
  refine ⟨4, by norm_num, fun α _ ↦ ⟨(1 / 3) * log (1 / α) + 4 / 3 + (4 / 3) * log (20 / 3) +
      (4 / 3) * log (4 / robbinsConstant) + 4 * log (log M + 1), ?_⟩⟩
  intro X n hn hX hville hV_pos hS_lo hS_hi
  set V := intrinsicVariance X m₀ n
  have hexp := robbinsMixture_regret_medDrift_ville_explicit hm0 hm1 hX
    hville hn hV_pos hS_lo hS_hi
  obtain ⟨_, hl1_gt1, hl2_gt1⟩ := medDrift_ville_base_gt hm0 hm1
  have hV_ge200 : 200 ≤ V := by
    have h1 : sqrt (2 * V) ≤ (1 / 10) * V :=
      hS_lo.trans (hS_hi.trans (by have := betaLow_le_half m₀; nlinarith))
    have hsq : sqrt (2 * V) ^ 2 ≤ ((1 / 10) * V) ^ 2 :=
      sq_le_sq' (by linarith [sqrt_nonneg (2 * V)]) h1
    rw [sq_sqrt (by linarith)] at hsq; nlinarith
  have hlog1V_gt1 : 1 < log (1 + V) := one_lt_log_of_exp_one_lt (by linarith [exp_one_lt_d9])
  have hll1V_pos : 0 < log (log (1 + V)) := log_pos hlog1V_gt1
  have harg_le : 14 * exp 1 / betaLow m₀ * (1 + sqrt V) ≤ M * (1 + V) := by
    have h1 : 1 + sqrt V ≤ 2 * (1 + V) := by
      have : sqrt V ≤ 1 + V := by nlinarith [sqrt_nonneg V, sq_sqrt hV_pos.le]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by dsimp only [M]; ring)
  have hll_le : log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))) ≤
      log (log M + 1) + log (log (1 + V)) := by
    have hl1 : log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)) ≤ (log M + 1) * log (1 + V) := by
      calc log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))
          ≤ log (M * (1 + V)) := log_le_log (by positivity) harg_le
        _ = log M + log (1 + V) := log_mul (by positivity) (by linarith)
        _ ≤ (log M + 1) * log (1 + V) := by nlinarith
    exact (log_le_log (zero_lt_one.trans hl1_gt1) hl1).trans_eq
      (log_mul (by linarith) (by linarith))
  have hlll_le : log (log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)))) ≤
      log (log M + 1) + log (log (1 + V)) :=
    (log_le_sub_one_of_pos (zero_lt_one.trans hl2_gt1)).trans (by linarith)
  linarith

end Papers.arxiv_2604_20172
