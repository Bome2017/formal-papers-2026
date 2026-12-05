module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31376.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First-Moment Asymptotics and Non-Existence Threshold for Rainbow Stackings

Formalization of Section 2 (First moment and non-existence) and the subcritical half of the main
sharp-threshold theorem of *The sharp threshold for rainbow stackings of random edge-colourings*
by Hong Liu, Guorui Ma, Yangrui Xiang, and Zhifei Yan
(`rainbow_stacking.tex`, lines 210–270).

## Main declarations

- **Real-palette expectation & monotonicity**: `realExpectedStackingProb`,
  `realExpectedStackingProb_natCast`, `realExpectedStackingProb_nonneg`,
  `realExpectedStackingProb_pos`, `realExpectedStackingProb_mono`, `expectedStackingProb_mono`,
  `rainbowStackingProb_le_pow_mul_realExpectedStackingProb`.
- **Logarithmic first-moment & Taylor expansion**: `log_pow_mul_realExpectedStackingProb`,
  `log_integral_rainbowStackingCount_div_factorial`, `abs_sum_log_one_sub_div_add_quadratic_le`,
  `abs_log_pow_mul_realExpectedStackingProb_sub_le`.
- **Shifted entropy-threshold expansions & constant cancellation**:
  `second_order_entropyThreshold_eq`, `first_order_shifted_threshold_eq`,
  `second_order_shifted_threshold_eq`, `main_term_criticalThreshold_sub_eq`.
- **Subcritical non-existence threshold**: `tendsto_pow_mul_realExpectedStackingProb_zero`,
  `tendsto_rainbowStackingProb_zero`, `tendsto_not_hasRainbowStacking_one`.

## Source correspondence

- Section 2 (`\label{sec:first_moment}`, lines 238–270):
  - Palette monotonicity reduction to $r = R_n + c_m - \eta_n$ (lines 241–243):
    `realExpectedStackingProb_mono`, `expectedStackingProb_mono`,
    `rainbowStackingProb_le_pow_mul_realExpectedStackingProb`.
  - Equation `\label{eq:log_first_moment}`: `log_pow_mul_realExpectedStackingProb`,
    `log_integral_rainbowStackingCount_div_factorial`.
  - Equation `\label{eq:taylor_expanded}`: `abs_sum_log_one_sub_div_add_quadratic_le`,
    `abs_log_pow_mul_realExpectedStackingProb_sub_le`.
  - Equations `\label{eq:exp_part1}` and `\label{eq:exp_part2}` and cancellation of $c_m$:
    `second_order_entropyThreshold_eq`, `first_order_shifted_threshold_eq`,
    `second_order_shifted_threshold_eq`, `main_term_criticalThreshold_sub_eq`.
- Section 1 (`\label{thm:main_stacking}`(a), lines 190–193):
  `tendsto_rainbowStackingProb_zero`, `tendsto_not_hasRainbowStacking_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Real-Palette Single-Stacking Formula and Monotonicity -/

section RealPalette

/-- Real-palette extension $E_{n, m}(r) = \left(\prod_{i=1}^{m-1} (1 - i / r)\right)^{\binom{n}{2}}$
of the single-stacking rainbow probability formula `expectedStackingProb`. -/
noncomputable def realExpectedStackingProb (n m : ℕ) (r : ℝ) : ℝ :=
  (∏ i ∈ Finset.Ico 1 m, (1 - (i : ℝ) / r)) ^ edgeCount n

theorem realExpectedStackingProb_def (n m : ℕ) (r : ℝ) :
    realExpectedStackingProb n m r =
      (∏ i ∈ Finset.Ico 1 m, (1 - (i : ℝ) / r)) ^ edgeCount n := by rfl

/-- Evaluating `realExpectedStackingProb` at a natural palette size `(r : ℝ)` recovers
`expectedStackingProb n m r`. -/
@[simp, grind =]
theorem realExpectedStackingProb_natCast (n m r : ℕ) :
    realExpectedStackingProb n m (r : ℝ) = expectedStackingProb n m r := by
  rw [realExpectedStackingProb_def, expectedStackingProb_def]

/-- When $m \le 1$, the product range `Finset.Ico 1 m` is empty and
`realExpectedStackingProb n m r = 1`. -/
theorem realExpectedStackingProb_of_layers_le_one (n : ℕ) {m : ℕ} (hm : m ≤ 1) (r : ℝ) :
    realExpectedStackingProb n m r = 1 := by
  have hemp : Finset.Ico 1 m = ∅ := by
    ext i; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
  simp [realExpectedStackingProb_def, hemp]

/-- Whenever $(m : \mathbb{R}) - 1 \le r$, `realExpectedStackingProb n m r` is nonnegative. -/
theorem realExpectedStackingProb_nonneg (n m : ℕ) {r : ℝ} (hr : (m : ℝ) - 1 ≤ r) :
    0 ≤ realExpectedStackingProb n m r := by
  rcases le_or_gt m 1 with hm1 | hm2
  · rw [realExpectedStackingProb_of_layers_le_one n hm1]
    positivity
  · have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hr_pos : 0 < r := by linarith
    rw [realExpectedStackingProb_def]
    refine pow_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) _
    rw [Finset.mem_Ico] at hi
    have hi_le : (i : ℝ) ≤ (m : ℝ) - 1 := by
      have : i + 1 ≤ m := hi.2
      have : (i : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    exact sub_nonneg.2 ((div_le_one hr_pos).2 (hi_le.trans hr))

/-- Whenever $(m : \mathbb{R}) \le r$, `realExpectedStackingProb n m r` is strictly positive. -/
theorem realExpectedStackingProb_pos (n m : ℕ) {r : ℝ} (hr : (m : ℝ) ≤ r) :
    0 < realExpectedStackingProb n m r := by
  rcases le_or_gt m 1 with hm1 | hm2
  · rw [realExpectedStackingProb_of_layers_le_one n hm1]
    positivity
  · have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hr_pos : 0 < r := by linarith
    rw [realExpectedStackingProb_def]
    refine pow_pos (Finset.prod_pos fun i hi ↦ ?_) _
    rw [Finset.mem_Ico] at hi
    have hi_lt : (i : ℝ) < r := lt_of_lt_of_le (Nat.cast_lt.2 hi.2) hr
    exact sub_pos.2 ((div_lt_one hr_pos).2 hi_lt)

/-- Monotonicity of `realExpectedStackingProb n m` on $[(m : \mathbb{R}) - 1, \infty)$. -/
theorem realExpectedStackingProb_mono (n m : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : (m : ℝ) - 1 ≤ r₁) (h : r₁ ≤ r₂) :
    realExpectedStackingProb n m r₁ ≤ realExpectedStackingProb n m r₂ := by
  rcases le_or_gt m 1 with hm1 | hm2
  · simp [realExpectedStackingProb_of_layers_le_one n hm1]
  · have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hr₁_pos : 0 < r₁ := by linarith
    rw [realExpectedStackingProb_def, realExpectedStackingProb_def]
    have hnonneg : ∀ i ∈ Finset.Ico 1 m, 0 ≤ 1 - (i : ℝ) / r₁ := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hi_le : (i : ℝ) ≤ (m : ℝ) - 1 := by
        have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi.2
        linarith
      exact sub_nonneg.2 ((div_le_one hr₁_pos).2 (hi_le.trans hr₁))
    have hprod :
        ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ 1 - (i : ℝ) / r₁) →
          ∏ i ∈ s, (1 - (i : ℝ) / r₁) ≤ ∏ i ∈ s, (1 - (i : ℝ) / r₂) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have ha0 := hs a (Finset.mem_cons_self a s)
        have hs0 : ∀ i ∈ s, 0 ≤ 1 - (i : ℝ) / r₁ :=
          fun i hi ↦ hs i (Finset.mem_cons_of_mem hi)
        have hale : 1 - (a : ℝ) / r₁ ≤ 1 - (a : ℝ) / r₂ :=
          sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg a) hr₁_pos h) 1
        exact mul_le_mul hale (ih hs0) (Finset.prod_nonneg hs0) (ha0.trans hale)
    exact pow_le_pow_left₀ (Finset.prod_nonneg hnonneg) (hprod _ hnonneg) _

/-- Palette monotonicity of `expectedStackingProb` over positive integer palette sizes. -/
theorem expectedStackingProb_mono {n m r₁ r₂ : ℕ} [NeZero r₁] [NeZero r₂] (h : r₁ ≤ r₂) :
    expectedStackingProb n m r₁ ≤ expectedStackingProb n m r₂ := by
  rcases le_or_gt n 1 with hn1 | hn2
  · have h0 : edgeCount n = 0 := by
      rw [edgeCount_def]
      exact Nat.choose_eq_zero_of_lt (by omega)
    simp [expectedStackingProb_def, h0]
  · rcases lt_or_ge r₁ m with hr₁_lt | hr₁_ge
    · rw [expectedStackingProb_eq_zero_of_lt hn2 hr₁_lt]
      exact expectedStackingProb_nonneg n m r₂
    · rw [← realExpectedStackingProb_natCast, ← realExpectedStackingProb_natCast]
      have hm_le : (m : ℝ) - 1 ≤ (r₁ : ℝ) := by
        have : (m : ℝ) ≤ (r₁ : ℝ) := Nat.cast_le.2 hr₁_ge
        linarith
      exact realExpectedStackingProb_mono n m hm_le (Nat.cast_le.2 h)

/-- Upper bound reducing `rainbowStackingProb m n r` for any natural palette size
$r \le r_{\mathrm{upper}}$ (including $r = 0$ and $1 \le r < m$) to
$(n!)^{m-1} E_{n,m}(r_{\mathrm{upper}})$ when $1 \le m$, $2 \le n$, and
$m \le r_{\mathrm{upper}}$. -/
theorem rainbowStackingProb_le_pow_mul_realExpectedStackingProb {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) {r : ℕ} {rUpper : ℝ}
    (hmr : (m : ℝ) ≤ rUpper) (hr : (r : ℝ) ≤ rUpper) :
    rainbowStackingProb m n r ≤
      (n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m rUpper := by
  have hnonneg : 0 ≤ (n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m rUpper := by
    have := realExpectedStackingProb_nonneg n m (r := rUpper) (by linarith)
    positivity
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [rainbowStackingProb_zero_palette_of_two_le hm hn]
    exact hnonneg
  · have : NeZero r := ⟨hr0⟩
    rcases lt_or_ge r m with hr_lt | hr_ge
    · rw [rainbowStackingProb_eq_card_div]
      have hemp : Finset.univ.filter (HasRainbowStacking (m := m) (n := n) (r := r)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro χ _
        exact not_hasRainbowStacking_of_palette_lt hn hr_lt χ
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      exact hnonneg
    · refine (rainbowStackingProb_le_pow_mul_expectedStackingProb hm).trans ?_
      rw [← realExpectedStackingProb_natCast]
      refine mul_le_mul_of_nonneg_left (realExpectedStackingProb_mono n m ?_ hr) (by positivity)
      have : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hr_ge
      linarith

end RealPalette

/-! ### 2. Exact Logarithmic First Moment and Quadratic Taylor Expansion -/

section TaylorExpansion

/-- Logarithmic scaled first-moment identity
$\log\left((n!)^{m-1} E_{n,m}(r)\right) = (m - 1) L + N \sum_{i=1}^{m-1} \log(1 - i / r)$
for $1 \le m$ and $(m : \mathbb{R}) \le r$. -/
theorem log_pow_mul_realExpectedStackingProb (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : (m : ℝ) ≤ r) :
    Real.log ((n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m r) =
      ((m - 1 : ℕ) : ℝ) * logFact n +
        (edgeCount n : ℝ) * ∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.cast_pos.2 hm) hr
  have hfac_pos : 0 < (n.factorial : ℝ) ^ (m - 1) := by positivity
  have hexp_pos : 0 < realExpectedStackingProb n m r := realExpectedStackingProb_pos n m hr
  have hterm_pos : ∀ i ∈ Finset.Ico 1 m, 0 < 1 - (i : ℝ) / r := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi_lt : (i : ℝ) < r := lt_of_lt_of_le (Nat.cast_lt.2 hi.2) hr
    exact sub_pos.2 ((div_lt_one hr_pos).2 hi_lt)
  rw [Real.log_mul hfac_pos.ne' hexp_pos.ne', Real.log_pow, ← logFact_def,
    realExpectedStackingProb_def, Real.log_pow,
    Real.log_prod (fun i hi ↦ (hterm_pos i hi).ne')]

/-- Natural-palette logarithmic scaled first-moment identity for
$\log\left(\mathbb{E}[Z] / n!\right)$ when $1 \le m$ and $m \le r$. -/
theorem log_integral_rainbowStackingCount_div_factorial (n : ℕ) {m r : ℕ}
    (hm : 1 ≤ m) (hr : m ≤ r) :
    Real.log
        ((∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) /
          (n.factorial : ℝ)) =
      ((m - 1 : ℕ) : ℝ) * logFact n +
        (edgeCount n : ℝ) * ∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / (r : ℝ)) := by
  have : NeZero r := ⟨by omega⟩
  rw [integral_rainbowStackingCount_div_factorial hm, ← realExpectedStackingProb_natCast]
  exact log_pow_mul_realExpectedStackingProb n hm (Nat.cast_le.2 hr)

private lemma abs_log_one_sub_add_add_sq_div_two_le {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ x ^ 3 := by
  have habs : |x| < 1 := by
    rw [abs_of_nonneg hx0]
    linarith
  have h4 := Real.abs_log_sub_add_sum_range_le habs 4
  rw [abs_of_nonneg hx0] at h4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h4
  norm_num at h4
  have h1mx : 1 / 2 ≤ 1 - x := by linarith
  have hrem5 : x ^ 5 / (1 - x) ≤ (1 / 2) * x ^ 3 := by
    have hle1 : x ^ 5 / (1 - x) ≤ x ^ 5 / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mx
    have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hle2 : 2 * x ^ 5 ≤ (1 / 2) * x ^ 3 := by
      calc
        2 * x ^ 5 = (2 * x ^ 2) * x ^ 3 := by ring
        _ ≤ (2 * (1 / 4)) * x ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2) * x ^ 3 := by ring
    linarith
  have hx4 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ (1 / 2) * x ^ 3 := by
    refine ⟨by positivity, ?_⟩
    calc
      x ^ 4 = x * x ^ 3 := by ring
      _ ≤ (1 / 2) * x ^ 3 := mul_le_mul_of_nonneg_right hx1 (by positivity)
  have hx3 : 0 ≤ x ^ 3 := by positivity
  rw [abs_le] at h4 ⊢
  constructor <;> linarith

private lemma sum_Ico_cast_eq {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Ico 1 m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

private lemma sum_Ico_cast_sq_eq {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Ico 1 m, (i : ℝ) ^ 2) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

private lemma sum_Ico_cast_cube_eq {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Ico 1 m, (i : ℝ) ^ 3) = ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

/-- Explicit quadratic Taylor approximation of $\sum_{i=1}^{m-1} \log(1 - i / r)$ with cubic error
bound when $1 \le m$ and $2 m \le r$. -/
theorem abs_sum_log_one_sub_div_add_quadratic_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 2 * (m : ℝ) ≤ r) :
    |(∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / r)) +
        (m : ℝ) * ((m : ℝ) - 1) / (2 * r) +
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / (12 * r ^ 2)| ≤
      ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 / r ^ 3 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hr_pos : 0 < r := by linarith
  have hlin : (∑ i ∈ Finset.Ico 1 m, (i : ℝ) / r) = (m : ℝ) * ((m : ℝ) - 1) / (2 * r) := by
    rw [← Finset.sum_div, sum_Ico_cast_eq hm, div_div]
  have hquad :
      (∑ i ∈ Finset.Ico 1 m, ((i : ℝ) / r) ^ 2 / 2) =
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / (12 * r ^ 2) := by
    have hrew :
        (∑ i ∈ Finset.Ico 1 m, ((i : ℝ) / r) ^ 2 / 2) =
          (∑ i ∈ Finset.Ico 1 m, (i : ℝ) ^ 2) / (2 * r ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, div_div, mul_comm]
    rw [hrew, sum_Ico_cast_sq_eq hm, div_div]
    ring
  have hcub :
      (∑ i ∈ Finset.Ico 1 m, ((i : ℝ) / r) ^ 3) =
        ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 / r ^ 3 := by
    have hrew :
        (∑ i ∈ Finset.Ico 1 m, ((i : ℝ) / r) ^ 3) =
          (∑ i ∈ Finset.Ico 1 m, (i : ℝ) ^ 3) / r ^ 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ div_pow _ _ 3
    rw [hrew, sum_Ico_cast_cube_eq hm]
  have hsum_eq :
      (∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / r)) +
          (m : ℝ) * ((m : ℝ) - 1) / (2 * r) +
          (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / (12 * r ^ 2) =
        ∑ i ∈ Finset.Ico 1 m,
          (Real.log (1 - (i : ℝ) / r) + (i : ℝ) / r + ((i : ℝ) / r) ^ 2 / 2) := by
    rw [← hlin, ← hquad, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum_eq, ← hcub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_Ico] at hi
  have hi_le : (i : ℝ) / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr_pos]
    have : (i : ℝ) ≤ m := Nat.cast_le.2 hi.2.le
    linarith
  exact abs_log_one_sub_add_add_sq_div_two_le (div_nonneg (Nat.cast_nonneg i) hr_pos.le) hi_le

/-- Explicit quadratic Taylor expansion of $\log\left((n!)^{m-1} E_{n,m}(r)\right)$ around
$(m - 1)\left(L - \frac{m N}{2 r} - \frac{m(2m - 1) N}{12 r^2}\right)$ with error bounded by
$N \cdot \left(\frac{m(m - 1)}{2}\right)^2 / r^3$ for $1 \le m$ and $2 m \le r$. -/
theorem abs_log_pow_mul_realExpectedStackingProb_sub_le (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 2 * (m : ℝ) ≤ r) :
    |Real.log ((n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m r) -
        ((m - 1 : ℕ) : ℝ) *
          (logFact n - (m : ℝ) * (edgeCount n : ℝ) / (2 * r) -
            (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) / (12 * r ^ 2))| ≤
      (edgeCount n : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 / r ^ 3 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmr : (m : ℝ) ≤ r := by linarith
  rw [log_pow_mul_realExpectedStackingProb n hm hmr, Nat.cast_sub hm, Nat.cast_one]
  let Q : ℝ :=
    (∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / r)) +
      (m : ℝ) * ((m : ℝ) - 1) / (2 * r) +
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / (12 * r ^ 2)
  have halg :
      ((m : ℝ) - 1) * logFact n +
          (edgeCount n : ℝ) * ∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / r) -
        ((m : ℝ) - 1) *
          (logFact n - (m : ℝ) * (edgeCount n : ℝ) / (2 * r) -
            (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) / (12 * r ^ 2)) =
      (edgeCount n : ℝ) * Q := by
    simp only [Q]
    ring
  rw [halg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (edgeCount n)), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sum_log_one_sub_div_add_quadratic_le hm hr)
    (Nat.cast_nonneg _)

end TaylorExpansion

/-! ### 3. Shifted Entropy-Threshold Expansions and Constant Cancellation -/

section ShiftedThreshold

/-- Exact identity $\frac{m(2m - 1) N}{12 R_n^2} = \frac{c_m L}{R_n}$ for $1 \le m$ and
$2 \le n$. -/
theorem second_order_entropyThreshold_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) / (12 * entropyThreshold m n ^ 2) =
      thresholdConst m * logFact n / entropyThreshold m n := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (edgeCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (edgeCount_pos hn).ne'
  have hL_ne : logFact n ≠ 0 := (logFact_pos hn).ne'
  rw [entropyThreshold_def, thresholdConst_def]
  field_simp
  ring

/-- Exact rational expansion of the first-order term $\frac{m N}{2(R_n + d)}$ around
$L - \frac{L d}{R_n}$ for $1 \le m$, $2 \le n$, and $R_n + d \ne 0$. -/
theorem first_order_shifted_threshold_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {d : ℝ}
    (hd : entropyThreshold m n + d ≠ 0) :
    (m : ℝ) * (edgeCount n : ℝ) / (2 * (entropyThreshold m n + d)) =
      logFact n - logFact n * d / entropyThreshold m n +
        logFact n * d ^ 2 / (entropyThreshold m n * (entropyThreshold m n + d)) := by
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm hn).ne'
  have hmN : (m : ℝ) * (edgeCount n : ℝ) = 2 * entropyThreshold m n * logFact n := by
    have hL_ne : logFact n ≠ 0 := (logFact_pos hn).ne'
    rw [entropyThreshold_def]
    field_simp
  rw [hmN]
  field_simp
  ring

/-- Exact rational expansion of the second-order term $\frac{m(2m - 1) N}{12(R_n + d)^2}$ around
$\frac{c_m L}{R_n}$ for $1 \le m$, $2 \le n$, and $R_n + d \ne 0$. -/
theorem second_order_shifted_threshold_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {d : ℝ}
    (hd : entropyThreshold m n + d ≠ 0) :
    (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) /
        (12 * (entropyThreshold m n + d) ^ 2) =
      thresholdConst m * logFact n / entropyThreshold m n -
        thresholdConst m * logFact n * d * (2 * entropyThreshold m n + d) /
          (entropyThreshold m n * (entropyThreshold m n + d) ^ 2) := by
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm hn).ne'
  have hmN :
      (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) =
        12 * thresholdConst m * entropyThreshold m n * logFact n := by
    have hL_ne : logFact n ≠ 0 := (logFact_pos hn).ne'
    rw [entropyThreshold_def, thresholdConst_def]
    field_simp
    ring
  rw [hmN]
  field_simp
  ring

/-- Exact cancellation of `thresholdConst m` in
$L - \frac{m N}{2 r} - \frac{m(2m - 1) N}{12 r^2}$ at $r = r_0(n) - \eta = R_n + c_m - \eta$,
isolating the leading negative drift $-\frac{\eta L}{R_n}$ up to two explicit rational
remainders. -/
theorem main_term_criticalThreshold_sub_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {η : ℝ}
    (hr : criticalThreshold m n - η ≠ 0) :
    logFact n -
        (m : ℝ) * (edgeCount n : ℝ) / (2 * (criticalThreshold m n - η)) -
        (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) /
          (12 * (criticalThreshold m n - η) ^ 2) =
      -η * logFact n / entropyThreshold m n -
        logFact n * (thresholdConst m - η) ^ 2 /
          (entropyThreshold m n * (criticalThreshold m n - η)) +
        thresholdConst m * logFact n * (thresholdConst m - η) *
          (2 * entropyThreshold m n + (thresholdConst m - η)) /
          (entropyThreshold m n * (criticalThreshold m n - η) ^ 2) := by
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm hn).ne'
  have hshift : criticalThreshold m n - η = entropyThreshold m n + (thresholdConst m - η) := by
    rw [criticalThreshold_def]; ring
  have hd : entropyThreshold m n + (thresholdConst m - η) ≠ 0 := hshift ▸ hr
  rw [hshift, first_order_shifted_threshold_eq hm hn hd,
    second_order_shifted_threshold_eq hm hn hd]
  field_simp
  ring

end ShiftedThreshold

/-! ### 4. Asymptotics and Proof of the Subcritical Non-Existence Threshold -/

section NonExistence

private lemma tendsto_zero_of_eventually_nonneg_le {f g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (h0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε, h0, hle] with n hgn hfn0 hfng
  rw [Real.dist_0_eq_abs, abs_of_nonneg hfn0]
  rw [Real.dist_0_eq_abs] at hgn
  exact lt_of_le_of_lt hfng ((le_abs_self _).trans_lt hgn)

private lemma tendsto_abs_zero_of_eventually_le {f g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ᶠ n in atTop, |f n| ≤ g n) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε, hle] with n hgn hfng
  rw [Real.dist_0_eq_abs] at hgn ⊢
  exact lt_of_le_of_lt hfng ((le_abs_self _).trans_lt hgn)

private lemma tendsto_pow_log_div_natCast (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_min_atTop {f g : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ min (f n) (g n)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hf.eventually_ge_atTop b, hg.eventually_ge_atTop b] with n hfb hgb
  exact le_min hfb hgb

private lemma edgeCount_cast_eq {n : ℕ} (hn : 1 ≤ n) :
    (edgeCount n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [edgeCount_def]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

private lemma tendsto_edgeCount_div_sq :
    Tendsto (fun n : ℕ ↦ (edgeCount n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have hsub : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [edgeCount_cast_eq hn]
  field_simp

private lemma tendsto_logFact_div_mul_log :
    Tendsto (fun n : ℕ ↦ logFact n / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.pi) / (2 * (n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.log (n : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1,
          tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 1 B)] with n hlog hnB
      have hn_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hB : B ≤ (n : ℝ) := (le_max_right 1 B).trans hnB
      nlinarith
    exact tendsto_const_nhds.div_atTop hden
  have h3 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hrem : Tendsto (fun n : ℕ ↦ Real.robbinsRem n / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 1 / (Real.log (n : ℝ))) atTop (𝓝 0) := h1
    refine tendsto_zero_of_eventually_nonneg_le hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hpos := (show (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) by positivity).trans
        (Real.one_div_twelve_mul_add_one_lt_robbinsRem (by omega))
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlt := Real.robbinsRem_lt_one_div_twelve_mul (n := n) (by omega)
      have hle1 : Real.robbinsRem n ≤ (n : ℝ) := by
        have : 1 / (12 * (n : ℝ)) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
        linarith
      calc
        Real.robbinsRem n / ((n : ℝ) * Real.log (n : ℝ)) ≤
            (n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hle1 (by positivity)
        _ = 1 / Real.log (n : ℝ) := by field_simp
  have hcomb :
      Tendsto
        (fun n : ℕ ↦
          (1 : ℝ) - 1 / Real.log (n : ℝ) +
            Real.log (2 * Real.pi) / (2 * (n : ℝ) * Real.log (n : ℝ)) +
            1 / (2 * (n : ℝ)) + Real.robbinsRem n / ((n : ℝ) * Real.log (n : ℝ)))
        atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds.sub h1).add h2).add h3).add hrem
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrob := Real.robbinsRem_def n
  have hlog2pi : Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * Real.pi) + Real.log (n : ℝ) :=
    Real.log_mul (by positivity) hn_pos.ne'
  have hL : logFact n = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
      (Real.log (2 * Real.pi) + Real.log (n : ℝ)) / 2 + Real.robbinsRem n := by
    rw [logFact_def, ← hlog2pi]
    linarith
  rw [hL]
  field_simp
  ring

private lemma tendsto_entropyThreshold_div_div_log (m : ℕ) :
    Tendsto (fun n : ℕ ↦ entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((m : ℝ) / 4)) := by
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          ((m : ℝ) / 2) * ((edgeCount n : ℝ) / (n : ℝ) ^ 2) /
            (logFact n / ((n : ℝ) * Real.log (n : ℝ))))
        atTop (𝓝 (((m : ℝ) / 2) * (1 / 2) / 1)) :=
    (tendsto_const_nhds.mul tendsto_edgeCount_div_sq).div tendsto_logFact_div_mul_log one_ne_zero
  have heq_val : ((m : ℝ) / 2) * (1 / 2) / 1 = (m : ℝ) / 4 := by ring
  rw [heq_val] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hL_ne : logFact n ≠ 0 := (logFact_pos (by omega)).ne'
  rw [entropyThreshold_def]
  field_simp

private lemma tendsto_logFact_div_entropyThreshold_mul_sq_log {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (fun n : ℕ ↦ logFact n / (entropyThreshold m n * (Real.log (n : ℝ)) ^ 2))
      atTop (𝓝 (4 / (m : ℝ))) := by
  have hm_ne : (m : ℝ) / 4 ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm
    positivity
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          (logFact n / ((n : ℝ) * Real.log (n : ℝ))) /
            (entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ))))
        atTop (𝓝 (1 / ((m : ℝ) / 4))) :=
    tendsto_logFact_div_mul_log.div (tendsto_entropyThreshold_div_div_log m) hm_ne
  have heq_val : (1 : ℝ) / ((m : ℝ) / 4) = 4 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  rw [heq_val] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm (by omega)).ne'
  field_simp

/-- At the truncated upper-endpoint sequence
$r_{\mathrm{upper}}(n) = r_0(n) - \frac{\min(\omega(n), \log n)}{(\log n)^2}$, the scaled first
moment $(n!)^{m-1} E_{n,m}(r_{\mathrm{upper}}(n))$ converges to $0$ whenever $2 \le m$ and
$\omega(n) \to \infty$. -/
theorem tendsto_pow_mul_realExpectedStackingProb_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦
        (n.factorial : ℝ) ^ (m - 1) *
          realExpectedStackingProb n m
            (criticalThreshold m n -
              min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  let ω₀ : ℕ → ℝ := fun n ↦ min (ω n) (Real.log (n : ℝ))
  let η : ℕ → ℝ := fun n ↦ ω₀ n / (Real.log (n : ℝ)) ^ 2
  let d : ℕ → ℝ := fun n ↦ thresholdConst m - η n
  let rU : ℕ → ℝ := fun n ↦ criticalThreshold m n - η n
  have hω₀_top : Tendsto ω₀ atTop atTop := tendsto_min_atTop hω tendsto_log_natCast_atTop
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    refine tendsto_zero_of_eventually_nonneg_le hinv_log ?_ ?_
    · filter_upwards [hω₀_top.eventually_ge_atTop 0] with n hn0
      exact div_nonneg hn0 (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 3, hω₀_top.eventually_ge_atTop 0] with n hn3 _
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc
        ω₀ n / (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 1 / Real.log (n : ℝ) := by field_simp
  have hd_lim : Tendsto d atTop (𝓝 (thresholdConst m)) := by
    simpa [d] using tendsto_const_nhds.sub hη_zero
  have hrU_ratio :
      Tendsto (fun n : ℕ ↦ rU n / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 ((m : ℝ) / 4)) := by
    have hshift : Tendsto (fun n : ℕ ↦ d n * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have hln1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_natCast 1
      have hmul := hd_lim.mul hln1
      rwa [mul_zero] at hmul
    have hsum := (tendsto_entropyThreshold_div_div_log m).add hshift
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hrU_eq : rU n = entropyThreshold m n + d n := by
      simp only [rU, d, criticalThreshold_def]; ring
    rw [hrU_eq]
    field_simp
  have hrU_top : Tendsto rU atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hratio_ev : ∀ᶠ (n : ℕ) in atTop, (m : ℝ) / 8 < rU n / ((n : ℝ) / Real.log (n : ℝ)) :=
      hrU_ratio.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 (by linarith [hm_pos])))
    have hlog_over_n :
        ∀ᶠ (n : ℕ) in atTop, Real.log (n : ℝ) / (n : ℝ) < ((m : ℝ) / 8) / max 1 B := by
      have hpos : 0 < ((m : ℝ) / 8) / max 1 B := by positivity
      have hln1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_natCast 1
      exact hln1.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.2 hpos))
    filter_upwards [eventually_ge_atTop 3, hratio_ev, hlog_over_n] with n hn3 hrat hln
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hdiv_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have h1 : ((m : ℝ) / 8) * ((n : ℝ) / Real.log (n : ℝ)) < rU n :=
      (lt_div_iff₀ hdiv_pos).1 hrat
    have h2 : max 1 B < ((m : ℝ) / 8) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hmax_pos : (0 : ℝ) < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [div_lt_div_iff₀ hn_pos hmax_pos] at hln
      rw [← mul_div_assoc, lt_div_iff₀ hlog_pos]
      linarith
    exact (le_max_right 1 B).trans (h2.trans h1).le
  have hcub_rem :
      Tendsto
        (fun n : ℕ ↦
          (edgeCount n : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 / (rU n) ^ 3)
        atTop (𝓝 0) := by
    have hm4_ne : ((m : ℝ) / 4) ^ 3 ≠ 0 := by positivity
    have hbase :
        Tendsto
          (fun n : ℕ ↦
            ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 *
              (((edgeCount n : ℝ) / (n : ℝ) ^ 2) /
                (rU n / ((n : ℝ) / Real.log (n : ℝ))) ^ 3 *
                ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))))
          atTop (𝓝 0) := by
      simpa using
        tendsto_const_nhds.mul
          ((tendsto_edgeCount_div_sq.div (hrU_ratio.pow 3) hm4_ne).mul
            (tendsto_pow_log_div_natCast 3))
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hrU_top.eventually_ge_atTop 1] with n hn3 hr1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hr_ne : rU n ≠ 0 := by linarith
    field_simp
  have hremA :
      Tendsto
        (fun n : ℕ ↦ logFact n * (d n) ^ 2 / (entropyThreshold m n * rU n))
        atTop (𝓝 0) := by
    have hm4_ne : (m : ℝ) / 4 ≠ 0 := by positivity
    have hbase :
        Tendsto
          (fun n : ℕ ↦
            (logFact n / (entropyThreshold m n * (Real.log (n : ℝ)) ^ 2)) * (d n) ^ 2 /
              (rU n / ((n : ℝ) / Real.log (n : ℝ))) *
              ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)))
          atTop (𝓝 0) := by
      simpa using
        (((tendsto_logFact_div_entropyThreshold_mul_sq_log hm1).mul (hd_lim.pow 2)).div
          hrU_ratio hm4_ne).mul (tendsto_pow_log_div_natCast 3)
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hrU_top.eventually_ge_atTop 1] with n hn3 hr1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm1 (by omega)).ne'
    have hr_ne : rU n ≠ 0 := by linarith
    field_simp
  have hremB :
      Tendsto
        (fun n : ℕ ↦
          thresholdConst m * logFact n * d n * (2 * entropyThreshold m n + d n) /
            (entropyThreshold m n * (rU n) ^ 2))
        atTop (𝓝 0) := by
    have hm4_ne : (m : ℝ) / 4 ≠ 0 := by positivity
    have htwo : Tendsto (fun n : ℕ ↦ (2 : ℝ) - d n / rU n) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub (hd_lim.div_atTop hrU_top)
    have hbase :
        Tendsto
          (fun n : ℕ ↦
            thresholdConst m *
              (logFact n / (entropyThreshold m n * (Real.log (n : ℝ)) ^ 2)) * d n *
              ((2 : ℝ) - d n / rU n) /
              (rU n / ((n : ℝ) / Real.log (n : ℝ))) *
              ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)))
          atTop (𝓝 0) := by
      simpa using
        (((((tendsto_const_nhds.mul
          (tendsto_logFact_div_entropyThreshold_mul_sq_log hm1)).mul hd_lim).mul htwo).div
          hrU_ratio hm4_ne).mul (tendsto_pow_log_div_natCast 3))
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hrU_top.eventually_ge_atTop 1] with n hn3 hr1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm1 (by omega)).ne'
    have hr_ne : rU n ≠ 0 := by linarith
    have h2R : 2 * entropyThreshold m n + d n = 2 * rU n - d n := by
      simp only [rU, d, criticalThreshold_def]; ring
    rw [h2R]
    field_simp
  have hdrift_top :
      Tendsto (fun n : ℕ ↦ η n * logFact n / entropyThreshold m n) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have h2m_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
    have hratio_ev := (tendsto_logFact_div_entropyThreshold_mul_sq_log hm1).eventually
      (isOpen_Ioi.mem_nhds
        (Set.mem_Ioi.2 (div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 4) hm_pos)))
    filter_upwards [eventually_ge_atTop 3, hratio_ev,
        hω₀_top.eventually_ge_atTop (max 0 (B * (m : ℝ) / 2))] with n hn3 hrat hωB
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm1 (by omega)).ne'
    have hω0_nonneg : 0 ≤ ω₀ n := (le_max_left 0 _).trans hωB
    have hωB' : B * (m : ℝ) / 2 ≤ ω₀ n := (le_max_right 0 _).trans hωB
    have heq :
        η n * logFact n / entropyThreshold m n =
          ω₀ n * (logFact n / (entropyThreshold m n * (Real.log (n : ℝ)) ^ 2)) := by
      simp only [η]
      field_simp
    rw [heq]
    calc
      B = (B * (m : ℝ) / 2) * (2 / (m : ℝ)) := by field_simp
      _ ≤ ω₀ n * (2 / (m : ℝ)) := mul_le_mul_of_nonneg_right hωB' h2m_pos.le
      _ ≤ ω₀ n * (logFact n / (entropyThreshold m n * (Real.log (n : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hrat.le hω0_nonneg
  let tayRem : ℕ → ℝ := fun n ↦
    Real.log ((n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m (rU n)) -
      ((m - 1 : ℕ) : ℝ) *
        (logFact n - (m : ℝ) * (edgeCount n : ℝ) / (2 * rU n) -
          (m : ℝ) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) / (12 * (rU n) ^ 2))
  have htay_zero : Tendsto tayRem atTop (𝓝 0) := by
    refine tendsto_abs_zero_of_eventually_le hcub_rem ?_
    filter_upwards [hrU_top.eventually_ge_atTop (2 * (m : ℝ))] with n hr2m
    exact abs_log_pow_mul_realExpectedStackingProb_sub_le n hm1 hr2m
  have hlog_bot :
      Tendsto
        (fun n : ℕ ↦
          Real.log ((n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m (rU n)))
        atTop atBot := by
    have hsmall :
        Tendsto
          (fun n : ℕ ↦
            tayRem n +
              ((m - 1 : ℕ) : ℝ) *
                (- (logFact n * (d n) ^ 2 / (entropyThreshold m n * rU n)) +
                  thresholdConst m * logFact n * d n * (2 * entropyThreshold m n + d n) /
                    (entropyThreshold m n * (rU n) ^ 2)))
          atTop (𝓝 0) := by
      simpa using htay_zero.add (tendsto_const_nhds.mul (hremA.neg.add hremB))
    rw [Filter.tendsto_atBot]
    intro B
    have hm1_pos : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      exact_mod_cast this
    have hsmall_ev := hsmall.eventually (isOpen_Iio.mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 3, hrU_top.eventually_ge_atTop 1, hsmall_ev,
        hdrift_top.eventually_ge_atTop (max 0 (1 - B))] with n hn3 hr1 hsm hdr
    have hr_ne : rU n ≠ 0 := by linarith
    have hmain := main_term_criticalThreshold_sub_eq (m := m) (n := n) hm1 (by omega)
      (η := η n) hr_ne
    have hdecomp :
        Real.log ((n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m (rU n)) =
          -((m - 1 : ℕ) : ℝ) * (η n * logFact n / entropyThreshold m n) +
            (tayRem n +
              ((m - 1 : ℕ) : ℝ) *
                (- (logFact n * (d n) ^ 2 / (entropyThreshold m n * rU n)) +
                  thresholdConst m * logFact n * d n * (2 * entropyThreshold m n + d n) /
                    (entropyThreshold m n * (rU n) ^ 2))) := by
      simp only [tayRem, rU, d]
      rw [hmain]
      ring
    have hdr0 : 0 ≤ η n * logFact n / entropyThreshold m n := (le_max_left 0 _).trans hdr
    have hdrB : 1 - B ≤ η n * logFact n / entropyThreshold m n := (le_max_right 0 _).trans hdr
    rw [hdecomp]
    nlinarith
  have hexp_zero := Real.tendsto_exp_atBot.comp hlog_bot
  refine hexp_zero.congr' ?_
  filter_upwards [hrU_top.eventually_ge_atTop (m : ℝ)] with n hmr
  have hpos : 0 < (n.factorial : ℝ) ^ (m - 1) * realExpectedStackingProb n m (rU n) :=
    mul_pos (by positivity) (realExpectedStackingProb_pos n m hmr)
  exact Real.exp_log hpos

/-- **Subcritical non-existence threshold**: for every fixed $m \ge 2$, any $\omega(n) \to \infty$,
and any palette sequence $r : \mathbb{N} \to \mathbb{N}$ eventually satisfying
$r(n) \le r_0(n) - \frac{\omega(n)}{(\log n)^2}$, the probability of admitting a rainbow stacking
converges to $0$ as $n \to \infty$. -/
theorem tendsto_rainbowStackingProb_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      (r n : ℝ) ≤ criticalThreshold m n - ω n / (Real.log (n : ℝ)) ^ 2) :
    Tendsto (fun n ↦ rainbowStackingProb m n (r n)) atTop (𝓝 0) := by
  let rU : ℕ → ℝ := fun n ↦
    criticalThreshold m n - min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2
  have hlim := tendsto_pow_mul_realExpectedStackingProb_zero hm hω
  have hrU_ev : ∀ᶠ n in atTop, (m : ℝ) ≤ rU n := by
    have hω0 : Tendsto (fun n : ℕ ↦ min (ω n) (Real.log (n : ℝ))) atTop atTop :=
      tendsto_min_atTop hω tendsto_log_natCast_atTop
    have hR_top : Tendsto (fun n : ℕ ↦ entropyThreshold m n) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
      have hrat := (tendsto_entropyThreshold_div_div_log m).eventually
        (isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 (show (m : ℝ) / 8 < (m : ℝ) / 4 by linarith)))
      have hln1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_natCast 1
      have hln := hln1.eventually
        (isOpen_Iio.mem_nhds
          (Set.mem_Iio.2 (show (0 : ℝ) < ((m : ℝ) / 8) / max 1 B by positivity)))
      filter_upwards [eventually_ge_atTop 3, hrat, hln] with n hn3 hr1 hln1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 : ((m : ℝ) / 8) * ((n : ℝ) / Real.log (n : ℝ)) < entropyThreshold m n :=
        (lt_div_iff₀ (div_pos hn_pos hlog_pos)).1 hr1
      have hmax_pos : (0 : ℝ) < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [div_lt_div_iff₀ hn_pos hmax_pos] at hln1
      have h2 : max 1 B < ((m : ℝ) / 8) * ((n : ℝ) / Real.log (n : ℝ)) := by
        rw [← mul_div_assoc, lt_div_iff₀ hlog_pos]
        linarith
      exact (le_max_right 1 B).trans (h2.trans h1).le
    filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1,
        hω0.eventually_ge_atTop 0,
        hR_top.eventually_ge_atTop ((m : ℝ) + 1)] with n hlog_ge _ hRm
    have hη_le : min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤ 1 := by
      have h1 : min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 ≤
          Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have h2 : Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      exact h1.trans h2
    have hc_pos : 0 < thresholdConst m := thresholdConst_pos (by omega)
    simp only [rU, criticalThreshold_def]
    linarith
  refine tendsto_zero_of_eventually_nonneg_le hlim
    (Eventually.of_forall fun n ↦ rainbowStackingProb_nonneg m n (r n)) ?_
  filter_upwards [eventually_ge_atTop 2, hr, hrU_ev] with n hn2 hrn hmrU
  have hr_le : (r n : ℝ) ≤ rU n := by
    refine hrn.trans ?_
    simp only [rU]
    gcongr
    exact min_le_left _ _
  exact rainbowStackingProb_le_pow_mul_realExpectedStackingProb (by omega) hn2 hmrU hr_le

/-- Complementary high-probability non-existence form: when palettes are eventually nonempty
($1 \le r(n)$) and $r(n) \le r_0(n) - \frac{\omega(n)}{(\log n)^2}$ with $\omega(n) \to \infty$,
the probability that $\chi_1, \dots, \chi_m$ admit *no* rainbow stacking converges to $1$. -/
theorem tendsto_not_hasRainbowStacking_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hr : ∀ᶠ n in atTop,
      (r n : ℝ) ≤ criticalThreshold m n - ω n / (Real.log (n : ℝ)) ^ 2) :
    Tendsto
      (fun n ↦ (uniformEdgeColoringMeasure m n (r n)).real {χ | ¬ HasRainbowStacking χ})
      atTop (𝓝 1) := by
  have hzero := tendsto_rainbowStackingProb_zero hm hω hr
  have hone : Tendsto (fun n ↦ 1 - rainbowStackingProb m n (r n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  refine hone.congr' ?_
  filter_upwards [hr_pos] with n hrn
  have : NeZero (r n) := ⟨by omega⟩
  exact (measureReal_not_hasRainbowStacking m n (r n)).symm

end NonExistence

end Papers.arxiv_2606_31376
