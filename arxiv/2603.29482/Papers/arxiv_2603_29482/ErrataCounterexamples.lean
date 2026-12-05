module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Papers.arxiv_2603_29482.SeriesCase1
public import Papers.arxiv_2603_29482.EnergyFormulas

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Typographical Errata in `arXiv:2603.29482v2`

Formal counterexample theorems establishing the four minor typographical discrepancies in the
compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`):

1. **Subscript typo in `\label{eq:SA1''}`**: the third sum in the recurrence for $a_n$ was
   printed with $a_m a_{n-1-m}$ instead of $a_m a_{n+1-m}$, causing $a_3$ to differ from the
   true power series coefficient of $u(t)$.
2. **Missing $+ a_0 = + 1$ in `\label{eq:SA2}`**: $a''_1$ was printed as
   $(a_2 - 2a_1)/(2\gamma)$ instead of $(a_2 - 2a_1 + 1)/(2\gamma)$, altering $\tilde{a}_1$ by
   $(2\gamma)^{-1}$.
3. **Index typo in `\label{eq:OA4}`**: the recurrence sum for $\overline{a}_n(\mu)$ was
   printed with $\tilde{a}_m$ instead of $\tilde{a}_{n-m}$, causing $\overline{a}_3(\mu)$ to
   differ from the true exponential expansion coefficient for every $\mu > 0$ (including
   $\mu = 1/\gamma$).
4. **Prefactor typo in `\label{eq:E4}`**: the closed-form expression printed for $c_4$ has leading
   factor `4` (`energyC4Paper`), which evaluates above $0.45$ near $(x_0, F(x_0))$ from
   `\label{eq:OA1}`, whereas the decimal value printed alongside it is $0.320\,593\,992$. Replacing
   `4` by $\frac{8}{3}$ (`energyC4Repaired`) while keeping the algebraically exact factor
   $(1 - \frac{1}{2} x_0 \sqrt{x_0 F(x_0)})^{-1/2}$ restores agreement with $0.320\,593\,992$.

## Main declarations

- `Papers.arxiv_2603_29482.erratum_SA1_double_prime_gap`,
  `Papers.arxiv_2603_29482.erratum_SA1_double_prime_counterexample`: exact gap and
  non-equality at $n = 3$ for `\label{eq:SA1''}`.
- `Papers.arxiv_2603_29482.erratum_SA2_a1_double_prime_gap`,
  `Papers.arxiv_2603_29482.erratum_SA2_a1_double_prime_counterexample`,
  `Papers.arxiv_2603_29482.erratum_SA2_a1_tilde_counterexample`: exact gap and non-equality
  for $a''_1$ and $\tilde{a}_1$ in `\label{eq:SA2}`.
- `Papers.arxiv_2603_29482.erratum_OA4_recurrence_gap`,
  `Papers.arxiv_2603_29482.erratum_OA4_recurrence_counterexample`,
  `Papers.arxiv_2603_29482.erratum_OA4_kappa_one_counterexample`: exact gap and non-equality
  at $n = 3$ for `\label{eq:OA4}`.
- `Papers.arxiv_2603_29482.erratum_E4_c4_lower_bound`,
  `Papers.arxiv_2603_29482.erratum_E4_c4_counterexample`,
  `Papers.arxiv_2603_29482.xF_second_deriv_at_extremum`,
  `Papers.arxiv_2603_29482.repaired_E4_c4_bounds`: lower bound $> 0.45$ on `energyC4Paper`,
  non-equality with $0.320\,593\,992$, exact extremum second-derivative verification, and
  enclosure $(0.3204, 0.3208)$ for `energyC4Repaired` in `\label{eq:E4}`.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`), and `\label{eq:E4}`.
-/

public section

namespace Papers.arxiv_2603_29482

/-! ### Sharp Rational Bounds on $\sqrt{73}$ and Early Series Coefficients -/

private lemma sqrt73_gt_854 : (8.54 : ℝ) < sqrt73 := by
  have h : (8.54 : ℝ) ^ 2 < 73 := by norm_num
  rw [← sqrt73_sq] at h
  nlinarith [sqrt73_nonneg]

private lemma sqrt73_lt_855 : sqrt73 < (8.55 : ℝ) := by
  have h : (73 : ℝ) < (8.55 : ℝ) ^ 2 := by norm_num
  rw [← sqrt73_sq] at h
  nlinarith [sqrt73_nonneg]

private lemma two_gamma_bounds : (1.54 : ℝ) < 2 * gamma ∧ 2 * gamma < (1.55 : ℝ) := by
  rw [gamma_def]
  constructor <;> linarith [sqrt73_gt_854, sqrt73_lt_855]

private lemma espositoA_one_bounds :
    (0.45 : ℝ) < espositoA 1 ∧ espositoA 1 < (0.46 : ℝ) := by
  rw [espositoA_one_eq_sqrt73]
  constructor <;> linarith [sqrt73_gt_854, sqrt73_lt_855]

private lemma espositoA_two_bounds :
    (0.27 : ℝ) < espositoA 2 ∧ espositoA 2 < (0.33 : ℝ) := by
  rw [espositoA_two_eq_sqrt73]
  constructor <;> linarith [sqrt73_gt_854, sqrt73_lt_855]

/-! ### Erratum 1: Subscript Typo in `\label{eq:SA1''}` -/

private lemma espositoAPaper_one_eq : espositoAPaper 1 = espositoA 1 := by
  rw [espositoAPaper_one, espositoA_one_eq_sqrt73]

private lemma espositoAPaper_two_eq : espositoAPaper 2 = espositoA 2 := by
  rw [espositoAPaper_rec (le_refl 2), espositoA_rec (le_refl 2)]
  have hr2p : ∑ m ∈ Finset.range 2, espositoAPaper m * espositoAPaper (2 - 1 - m) =
      2 * espositoA 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, espositoAPaper_zero,
      espositoAPaper_one_eq, one_mul, mul_one]
    ring
  have hr2 : ∑ m ∈ Finset.range 2, espositoA m * espositoA (2 - 1 - m) =
      2 * espositoA 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, espositoA_zero, one_mul, mul_one]
    ring
  have hico1p : ∑ m ∈ Finset.Ico 1 2, espositoAPaper m * espositoAPaper (2 - m) =
      espositoA 1 ^ 2 := by
    have hset : Finset.Ico 1 2 = {1} := by decide
    rw [hset, Finset.sum_singleton]
    simp only [Nat.reduceSub, espositoAPaper_one_eq]
    ring
  have hico1 : ∑ m ∈ Finset.Ico 1 2, espositoA m * espositoA (2 - m) =
      espositoA 1 ^ 2 := by
    have hset : Finset.Ico 1 2 = {1} := by decide
    rw [hset, Finset.sum_singleton]
    ring
  rw [hr2p, hr2, hico1p, hico1]
  simp only [Finset.Ico_self, Finset.sum_empty, espositoAPaper_one_eq]

private lemma espositoA_three_eq :
    espositoA 3 =
      (22 - 4 * espositoA 1)⁻¹ *
        (9 * (2 * espositoA 2 + espositoA 1 ^ 2) - 22 * espositoA 1 * espositoA 2 +
          2 * espositoA 2 ^ 2) := by
  rw [espositoA_rec (by omega : 2 ≤ 3)]
  have hr3 : ∑ m ∈ Finset.range 3, espositoA m * espositoA (3 - 1 - m) =
      2 * espositoA 2 + espositoA 1 ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, espositoA_zero, one_mul, mul_one]
    ring
  have hico1 : ∑ m ∈ Finset.Ico 1 3, espositoA m * espositoA (3 - m) =
      2 * espositoA 1 * espositoA 2 := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)]
    have h12 : Finset.Ico 1 2 = {1} := by decide
    have h23 : Finset.Ico 2 3 = {2} := by decide
    rw [h12, h23, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Nat.reduceSub]
    ring
  have hico2 : ∑ m ∈ Finset.Ico 2 3, espositoA m * espositoA (3 + 1 - m) =
      espositoA 2 ^ 2 := by
    have h23 : Finset.Ico 2 3 = {2} := by decide
    rw [h23, Finset.sum_singleton]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    ring
  rw [hr3, hico1, hico2]
  push_cast
  ring

private lemma espositoAPaper_three_eq :
    espositoAPaper 3 =
      (22 - 4 * espositoA 1)⁻¹ *
        (9 * (2 * espositoA 2 + espositoA 1 ^ 2) - 22 * espositoA 1 * espositoA 2 +
          2 * espositoA 2) := by
  rw [espositoAPaper_rec (by omega : 2 ≤ 3)]
  have hr3 : ∑ m ∈ Finset.range 3, espositoAPaper m * espositoAPaper (3 - 1 - m) =
      2 * espositoA 2 + espositoA 1 ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, espositoAPaper_zero,
      espositoAPaper_one_eq, espositoAPaper_two_eq, one_mul, mul_one]
    ring
  have hico1 : ∑ m ∈ Finset.Ico 1 3, espositoAPaper m * espositoAPaper (3 - m) =
      2 * espositoA 1 * espositoA 2 := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)]
    have h12 : Finset.Ico 1 2 = {1} := by decide
    have h23 : Finset.Ico 2 3 = {2} := by decide
    rw [h12, h23, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Nat.reduceSub, espositoAPaper_one_eq, espositoAPaper_two_eq]
    ring
  have hico2 : ∑ m ∈ Finset.Ico 2 3, espositoAPaper m * espositoAPaper (3 - 1 - m) =
      espositoA 2 := by
    have h23 : Finset.Ico 2 3 = {2} := by decide
    rw [h23, Finset.sum_singleton]
    simp only [Nat.reduceSub, espositoAPaper_zero, espositoAPaper_two_eq, mul_one]
  rw [hr3, hico1, hico2, espositoAPaper_one_eq]
  push_cast
  ring

/-- Exact discrepancy at $n = 3$ between the repaired coefficient $a_3$ (`espositoA 3`) and the
as-printed recurrence in `\label{eq:SA1''}` (`espositoAPaper 3`), caused by printing
$a_m a_{n-1-m}$ instead of $a_m a_{n+1-m}$ in the third sum. -/
theorem erratum_SA1_double_prime_gap :
    espositoA 3 - espositoAPaper 3 =
      (2 / (22 - 4 * espositoA 1)) * (espositoA 2 ^ 2 - espositoA 2) := by
  rw [espositoA_three_eq, espositoAPaper_three_eq]
  ring

/-- Counterexample for `\label{eq:SA1''}`: the recurrence as printed produces $a_3$ strictly
different from the genuine power series coefficient `espositoA 3` solving Majorana's ODE
(`espositoSeries_ode`). -/
theorem erratum_SA1_double_prime_counterexample :
    espositoAPaper 3 ≠ espositoA 3 := by
  have hgap := erratum_SA1_double_prime_gap
  obtain ⟨ha1_lo, ha1_hi⟩ := espositoA_one_bounds
  obtain ⟨ha2_lo, ha2_hi⟩ := espositoA_two_bounds
  have hden : (0 : ℝ) < 22 - 4 * espositoA 1 := by linarith
  have hquad : espositoA 2 ^ 2 - espositoA 2 < 0 := by nlinarith
  have hdiff : espositoA 3 - espositoAPaper 3 < 0 := by
    rw [hgap]
    exact mul_neg_of_pos_of_neg (div_pos (by norm_num) hden) hquad
  linarith

/-! ### Erratum 2: Missing $+ a_0 = + 1$ in $a''_1$ -/

/-- Exact discrepancy between the repaired $a''_1$ (`espositoADoublePrime 1`) and the formula
$(a_2 - 2a_1)/(2\gamma)$ printed in `\label{eq:SA2}` (`espositoADoublePrimePaper 1`). -/
theorem erratum_SA2_a1_double_prime_gap :
    espositoADoublePrime 1 - espositoADoublePrimePaper 1 = (2 * gamma)⁻¹ := by
  rw [espositoADoublePrime_of_le_one (le_refl 1),
    espositoADoublePrimePaper_of_le_one (le_refl 1)]
  have h2g : 2 * gamma ≠ 0 := by linarith [gamma_pos]
  field_simp [h2g]
  ring

/-- Counterexample for $a''_1$ in `\label{eq:SA2}`: omitting $+ a_0 = + 1$ changes $a''_1$. -/
theorem erratum_SA2_a1_double_prime_counterexample :
    (espositoA 2 - 2 * espositoA 1) / (2 * gamma) ≠
      (espositoA 2 - 2 * espositoA 1 + 1) / (2 * gamma) := by
  have hgap := erratum_SA2_a1_double_prime_gap
  rw [espositoADoublePrime_of_le_one (le_refl 1),
    espositoADoublePrimePaper_of_le_one (le_refl 1)] at hgap
  have hinv : (2 * gamma)⁻¹ ≠ 0 := inv_ne_zero (by linarith [gamma_pos])
  intro heq
  apply hinv
  linarith

/-- Consequence for $\tilde{a}_1$ in `\label{eq:SA2}`: using the printed $a''_1$ alters
$\tilde{a}_1 = a'_1 - a''_1$, breaking the power series identity `espositoATilde_series_eq`. -/
theorem erratum_SA2_a1_tilde_counterexample :
    espositoAPrime 1 - espositoADoublePrimePaper 1 ≠ espositoATilde 1 := by
  have hrec := espositoATilde_rec (le_refl 1)
  have hico : Finset.Ico 1 1 = ∅ := by decide
  rw [hico, Finset.sum_empty] at hrec
  simp only [Nat.cast_one, inv_one, one_mul, add_zero] at hrec
  have hgap := erratum_SA2_a1_double_prime_gap
  have hinv : (2 * gamma)⁻¹ ≠ 0 := inv_ne_zero (by linarith [gamma_pos])
  intro heq
  apply hinv
  linarith

/-! ### Erratum 3: Index Typo in `\label{eq:OA4}` -/

private lemma espositoA_three_bounds :
    (0.17 : ℝ) < espositoA 3 ∧ espositoA 3 < (0.27 : ℝ) := by
  obtain ⟨ha1_lo, ha1_hi⟩ := espositoA_one_bounds
  obtain ⟨ha2_lo, ha2_hi⟩ := espositoA_two_bounds
  have hden_lo : (20.16 : ℝ) < 22 - 4 * espositoA 1 := by linarith
  have hden_hi : 22 - 4 * espositoA 1 < (20.20 : ℝ) := by linarith
  have ha1_sq_lo : (0.2025 : ℝ) < espositoA 1 ^ 2 := by nlinarith
  have ha1_sq_hi : espositoA 1 ^ 2 < (0.2116 : ℝ) := by nlinarith
  have ha2_sq_lo : (0.0729 : ℝ) < espositoA 2 ^ 2 := by nlinarith
  have ha2_sq_hi : espositoA 2 ^ 2 < (0.1089 : ℝ) := by nlinarith
  have ha12_lo : (0.1215 : ℝ) < espositoA 1 * espositoA 2 := by nlinarith
  have ha12_hi : espositoA 1 * espositoA 2 < (0.1518 : ℝ) := by nlinarith
  set num := 9 * (2 * espositoA 2 + espositoA 1 ^ 2) - 22 * espositoA 1 * espositoA 2 +
    2 * espositoA 2 ^ 2
  have hnum_lo : (3.48 : ℝ) < num := by dsimp only [num]; linarith
  have hnum_hi : num < (5.39 : ℝ) := by dsimp only [num]; linarith
  have hpos_den : (0 : ℝ) < 22 - 4 * espositoA 1 := by linarith
  rw [espositoA_three_eq]
  change (0.17 : ℝ) < (22 - 4 * espositoA 1)⁻¹ * num ∧
    (22 - 4 * espositoA 1)⁻¹ * num < (0.27 : ℝ)
  constructor
  · rw [← div_eq_inv_mul, lt_div_iff₀ hpos_den]
    nlinarith
  · rw [← div_eq_inv_mul, div_lt_iff₀ hpos_den]
    nlinarith

private lemma espositoATilde_one_bounds :
    (0.26 : ℝ) < espositoATilde 1 ∧ espositoATilde 1 < (0.33 : ℝ) := by
  obtain ⟨h2g_lo, h2g_hi⟩ := two_gamma_bounds
  obtain ⟨ha1_lo, ha1_hi⟩ := espositoA_one_bounds
  obtain ⟨ha2_lo, ha2_hi⟩ := espositoA_two_bounds
  have hp1_lo : (0.54 : ℝ) < espositoAPrime 1 := by
    rw [espositoAPrime_of_le_one (le_refl 1)]; linarith
  have hp1_hi : espositoAPrime 1 < (0.55 : ℝ) := by
    rw [espositoAPrime_of_le_one (le_refl 1)]; linarith
  have hpp1_lo : (0.22 : ℝ) < espositoADoublePrime 1 := by
    rw [espositoADoublePrime_of_le_one (le_refl 1), lt_div_iff₀ (by linarith)]
    nlinarith
  have hpp1_hi : espositoADoublePrime 1 < (0.28 : ℝ) := by
    rw [espositoADoublePrime_of_le_one (le_refl 1), div_lt_iff₀ (by linarith)]
    nlinarith
  have hrec := espositoATilde_rec (le_refl 1)
  have hico : Finset.Ico 1 1 = ∅ := by decide
  rw [hico, Finset.sum_empty] at hrec
  simp only [Nat.cast_one, inv_one, one_mul, add_zero] at hrec
  rw [hrec]
  constructor <;> linarith

private lemma espositoATilde_two_bounds :
    (0.02 : ℝ) < espositoATilde 2 ∧ espositoATilde 2 < (0.16 : ℝ) := by
  obtain ⟨h2g_lo, h2g_hi⟩ := two_gamma_bounds
  obtain ⟨ha1_lo, ha1_hi⟩ := espositoA_one_bounds
  obtain ⟨ha2_lo, ha2_hi⟩ := espositoA_two_bounds
  obtain ⟨ha3_lo, ha3_hi⟩ := espositoA_three_bounds
  obtain ⟨ht1_lo, ht1_hi⟩ := espositoATilde_one_bounds
  have hp2_lo : (0.12 : ℝ) < espositoAPrime 2 := by
    rw [espositoAPrime_of_gt_one (by omega : 1 < 2)]
    simp only [Nat.reduceSub]
    linarith
  have hp2_hi : espositoAPrime 2 < (0.19 : ℝ) := by
    rw [espositoAPrime_of_gt_one (by omega : 1 < 2)]
    simp only [Nat.reduceSub]
    linarith
  have hpp1_lo : (0.22 : ℝ) < espositoADoublePrime 1 := by
    rw [espositoADoublePrime_of_le_one (le_refl 1), lt_div_iff₀ (by linarith)]
    nlinarith
  have hpp1_hi : espositoADoublePrime 1 < (0.28 : ℝ) := by
    rw [espositoADoublePrime_of_le_one (le_refl 1), div_lt_iff₀ (by linarith)]
    nlinarith
  have hpp2_lo : (-0.03 : ℝ) < espositoADoublePrime 2 := by
    rw [espositoADoublePrime_of_gt_one (by omega : 1 < 2), lt_div_iff₀ (by linarith)]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    nlinarith
  have hpp2_hi : espositoADoublePrime 2 < (0.13 : ℝ) := by
    rw [espositoADoublePrime_of_gt_one (by omega : 1 < 2), div_lt_iff₀ (by linarith)]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    nlinarith
  have hprod_lo : (0.05 : ℝ) < espositoATilde 1 * espositoADoublePrime 1 := by nlinarith
  have hprod_hi : espositoATilde 1 * espositoADoublePrime 1 < (0.10 : ℝ) := by nlinarith
  have hrec := espositoATilde_rec (by omega : 1 ≤ 2)
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton] at hrec
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Nat.reduceSub] at hrec
  rw [hrec]
  constructor <;> linarith

private lemma espositoABarPaper_two_eq (mu : ℝ) :
    espositoABarPaper mu 2 = espositoABar mu 2 := by
  rw [espositoABarPaper_rec mu (le_refl 2), espositoABar_rec mu (le_refl 2)]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton]
  simp

private lemma espositoABar_two_eq (mu : ℝ) :
    espositoABar mu 2 =
      mu * espositoATilde 2 - (1 / 2 : ℝ) * mu ^ 2 * espositoATilde 1 ^ 2 := by
  rw [espositoABar_rec mu (le_refl 2)]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton]
  simp only [Nat.reduceSub, espositoABar_one]
  push_cast
  ring

/-- Exact discrepancy at $n = 3$ between the repaired coefficient $\overline{a}_3(\mu)$
(`espositoABar mu 3`) and the as-printed recurrence in `\label{eq:OA4}`
(`espositoABarPaper mu 3`), caused by printing $\tilde{a}_m$ instead of $\tilde{a}_{n-m}$. -/
theorem erratum_OA4_recurrence_gap (mu : ℝ) :
    espositoABar mu 3 - espositoABarPaper mu 3 =
      -(1 / 3 : ℝ) * mu ^ 2 *
        (2 * espositoATilde 1 - espositoATilde 2 + (1 / 2 : ℝ) * mu * espositoATilde 1 ^ 2) *
        (espositoATilde 2 - espositoATilde 1) := by
  rw [espositoABar_rec mu (by omega : 2 ≤ 3), espositoABarPaper_rec mu (by omega : 2 ≤ 3)]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ 3),
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)]
  have h12 : Finset.Ico 1 2 = {1} := by decide
  have h23 : Finset.Ico 2 3 = {2} := by decide
  rw [h12, h23, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton]
  simp only [Nat.reduceSub, espositoABar_one, espositoABarPaper_one,
    espositoABarPaper_two_eq, espositoABar_two_eq]
  push_cast
  ring

/-- Counterexample for `\label{eq:OA4}`: for every $\mu > 0$, the recurrence as printed produces
$\overline{a}_3(\mu)$ strictly different from the genuine exponential expansion coefficient
`espositoABar mu 3` satisfying `espositoABar_series_ode`. -/
theorem erratum_OA4_recurrence_counterexample {mu : ℝ} (hmu : 0 < mu) :
    espositoABarPaper mu 3 ≠ espositoABar mu 3 := by
  obtain ⟨ht1_lo, ht1_hi⟩ := espositoATilde_one_bounds
  obtain ⟨ht2_lo, ht2_hi⟩ := espositoATilde_two_bounds
  have hmu_sq : (0 : ℝ) < mu ^ 2 := sq_pos_of_pos hmu
  have ht1_sq : (0 : ℝ) < espositoATilde 1 ^ 2 := by nlinarith
  have hlin : (0 : ℝ) <
      2 * espositoATilde 1 - espositoATilde 2 + (1 / 2 : ℝ) * mu * espositoATilde 1 ^ 2 := by
    nlinarith
  have hprod : (0 : ℝ) <
      (2 * espositoATilde 1 - espositoATilde 2 + (1 / 2 : ℝ) * mu * espositoATilde 1 ^ 2) *
        (espositoATilde 1 - espositoATilde 2) :=
    mul_pos hlin (by linarith)
  have hgap := erratum_OA4_recurrence_gap mu
  have hpos : (0 : ℝ) < espositoABar mu 3 - espositoABarPaper mu 3 := by
    rw [hgap]
    nlinarith
  linarith

/-- Specializing `erratum_OA4_recurrence_counterexample` to $\mu = 1/\gamma$ ($\kappa = 1$ in
`\label{eq:OA4}`). -/
theorem erratum_OA4_kappa_one_counterexample :
    espositoABarPaper (1 / gamma) 3 ≠ espositoABar (1 / gamma) 3 :=
  erratum_OA4_recurrence_counterexample (one_div_pos.mpr gamma_pos)

/-! ### Erratum 4: Prefactor Typo `4` vs. `8/3` in $c_4$ -/

private lemma pi_factor_gt : (9 / 16 : ℝ) < (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) := by
  have hpi_pos : (0 : ℝ) < 3 * Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hpi_lt : 3 * Real.pi / 4 < (4 / 3 : ℝ) ^ (3 : ℝ) := by
    have h4 : 3 * Real.pi / 4 < 3 * 3.15 / 4 := by linarith [Real.pi_lt_d2]
    have hcube : (3 * 3.15 / 4 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℝ) := by norm_num
    linarith
  have hpow := Real.rpow_lt_rpow_of_neg hpi_pos hpi_lt (by norm_num : -(2 / 3 : ℝ) < 0)
  have hrhs : ((4 / 3 : ℝ) ^ (3 : ℝ)) ^ (-(2 / 3 : ℝ)) = 9 / 16 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    have hexp : (3 : ℝ) * -(2 / 3 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast, zpow_neg]
    norm_num
  rwa [hrhs] at hpow

private lemma pi_factor_bounds :
    (10000 / 13307 : ℝ) ^ 2 < (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) ∧
      (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) < (10000 / 13306 : ℝ) ^ 2 := by
  have hpi_lo : (1.3306 : ℝ) ^ (3 : ℝ) < 3 * Real.pi / 4 := by
    have h1 : (1.3306 : ℝ) ^ (3 : ℝ) < 3 * 3.1415 / 4 := by norm_num
    linarith [Real.pi_gt_d4]
  have hpi_hi : 3 * Real.pi / 4 < (1.3307 : ℝ) ^ (3 : ℝ) := by
    have h1 : 3 * 3.1416 / 4 < (1.3307 : ℝ) ^ (3 : ℝ) := by norm_num
    linarith [Real.pi_lt_d4]
  have hpi_pos : (0 : ℝ) < 3 * Real.pi / 4 := by linarith [Real.pi_gt_d4]
  have h13306_pos : (0 : ℝ) < (1.3306 : ℝ) ^ (3 : ℝ) := by norm_num
  have hlo := Real.rpow_lt_rpow_of_neg hpi_pos hpi_hi (by norm_num : -(2 / 3 : ℝ) < 0)
  have hhi := Real.rpow_lt_rpow_of_neg h13306_pos hpi_lo (by norm_num : -(2 / 3 : ℝ) < 0)
  have hr1 : ((1.3307 : ℝ) ^ (3 : ℝ)) ^ (-(2 / 3 : ℝ)) = (10000 / 13307 : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1.3307)]
    have hexp : (3 : ℝ) * -(2 / 3 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast, zpow_neg]
    norm_num
  have hr2 : ((1.3306 : ℝ) ^ (3 : ℝ)) ^ (-(2 / 3 : ℝ)) = (10000 / 13306 : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1.3306)]
    have hexp : (3 : ℝ) * -(2 / 3 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast, zpow_neg]
    norm_num
  rw [hr1] at hlo
  rw [hr2] at hhi
  exact ⟨hlo, hhi⟩

/-- Rigorous lower bound `energyC4Paper x0 Fx0 > 0.45` throughout the enclosure
$2.104 \le x_0 \le 2.105$, $0.231 \le F(x_0) \le 0.232$ around `\label{eq:OA1}`. -/
theorem erratum_E4_c4_lower_bound {x0 Fx0 : ℝ}
    (hx0_lo : (2.104 : ℝ) ≤ x0) (hx0_hi : x0 ≤ 2.105)
    (hFx0_lo : (0.231 : ℝ) ≤ Fx0) (hFx0_hi : Fx0 ≤ 0.232) :
    (0.45 : ℝ) < energyC4Paper x0 Fx0 := by
  have hx0_pos : (0 : ℝ) < x0 := by linarith
  have hprod_lo : (0.697 : ℝ) ^ 2 < x0 * Fx0 := by nlinarith
  have hprod_hi : x0 * Fx0 < (0.7 : ℝ) ^ 2 := by nlinarith
  have hsqrt_lo : (0.697 : ℝ) < Real.sqrt (x0 * Fx0) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.697)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hprod_lo
  have hsqrt_hi : Real.sqrt (x0 * Fx0) < (0.7 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.7)]
    exact Real.sqrt_lt_sqrt (by nlinarith) hprod_hi
  set u := 1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * Fx0)
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; nlinarith
  have hu_lt : u < (13 / 25 : ℝ) ^ (2 : ℝ) := by dsimp only [u]; nlinarith
  have hupow := Real.rpow_lt_rpow_of_neg hu_pos hu_lt (by norm_num : -(1 / 2 : ℝ) < 0)
  have hurhs : ((13 / 25 : ℝ) ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = 25 / 13 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 13 / 25)]
    have hexp : (2 : ℝ) * -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 13 / 25), Real.rpow_one]
    norm_num
  rw [hurhs] at hupow
  have hratio : (109 / 1000 : ℝ) < Fx0 / x0 := by
    rw [lt_div_iff₀ hx0_pos]
    linarith
  have hpi := pi_factor_gt
  rw [energyC4Paper_apply]
  change (0.45 : ℝ) <
    4 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) * u ^ (-(1 / 2 : ℝ))
  have h1 : (0 : ℝ) < 4 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) := by linarith
  have h2 : (0 : ℝ) < 4 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) := by nlinarith
  nlinarith

/-- Counterexample for `\label{eq:E4}`: the closed-form expression printed for $c_4$ cannot
equal the decimal value $0.320\,593\,992$ printed alongside it at $(x_0, F(x_0))$ from
`\label{eq:OA1}`. -/
theorem erratum_E4_c4_counterexample {x0 Fx0 : ℝ}
    (hx0_lo : (2.104 : ℝ) ≤ x0) (hx0_hi : x0 ≤ 2.105)
    (hFx0_lo : (0.231 : ℝ) ≤ Fx0) (hFx0_hi : Fx0 ≤ 0.232) :
    energyC4Paper x0 Fx0 ≠ (0.320593992 : ℝ) := by
  have hlt := erratum_E4_c4_lower_bound hx0_lo hx0_hi hFx0_lo hFx0_hi
  linarith

/-- Exact second derivative of $x F(x)$ at an extremum $x_0 > 0$ along any positive Thomas--Fermi
solution: $\frac{d^2}{dx^2}(x F(x))|_{x_0} = -2 \frac{F(x_0)}{x_0}\bigl(1 - \frac{1}{2} x_0
\sqrt{x_0 F(x_0)}\bigr)$, confirming that the denominator factor in `\label{eq:E4}` is
algebraically exact. -/
theorem xF_second_deriv_at_extremum {F : ℝ → ℝ} {x0 : ℝ}
    (hx0 : 0 < x0) (hFx0 : 0 < F x0) (hTF : IsTFOn F (Set.Ioi 0))
    (hcrit : deriv (fun x => x * F x) x0 = 0) :
    HasDerivAt (deriv (fun x => x * F x))
      (-2 * (F x0 / x0) * (1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * F x0))) x0 := by
  have hprod_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (fun y => y * F y) x = F x + x * deriv F x := fun x hx => by
    have hd := (hasDerivAt_id x).mul (hTF.hasDerivAt_first hx)
    rw [one_mul] at hd
    exact hd.deriv
  have hdF0 : deriv F x0 = -(F x0 / x0) := by
    have h0 : F x0 + x0 * deriv F x0 = 0 := by rw [← hprod_deriv x0 hx0, hcrit]
    have hx0_ne : x0 ≠ 0 := hx0.ne'
    field_simp [hx0_ne]
    linarith
  have hev : deriv (fun y => y * F y) =ᶠ[nhds x0] fun x => F x + x * deriv F x := by
    filter_upwards [eventually_gt_nhds hx0] with x hx
    exact hprod_deriv x hx
  have hsum : HasDerivAt (fun x => F x + x * deriv F x)
      (2 * deriv F x0 + x0 * (x0 ^ (-(1 / 2 : ℝ)) * F x0 ^ ((3 / 2 : ℝ)))) x0 := by
    have h1 := hTF.hasDerivAt_first hx0
    have h2 := (hasDerivAt_id x0).mul (hTF.second_deriv_of_pos hx0 hFx0)
    rw [one_mul] at h2
    exact (h1.add h2).congr_deriv (by dsimp only [id_eq]; ring)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsqrt : F x0 * Real.sqrt (x0 * F x0) =
      x0 * (x0 ^ (-(1 / 2 : ℝ)) * F x0 ^ ((3 / 2 : ℝ))) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hx0.le hFx0.le]
    have hx_lhs : x0 * x0 ^ (-(1 / 2 : ℝ)) = x0 ^ ((1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one x0]
      rw [← Real.rpow_add hx0]; congr 1; norm_num
    have hF_lhs : F x0 * F x0 ^ ((1 / 2 : ℝ)) = F x0 ^ ((3 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (F x0)]
      rw [← Real.rpow_add hFx0]; congr 1; norm_num
    calc
      F x0 * (x0 ^ ((1 / 2 : ℝ)) * F x0 ^ ((1 / 2 : ℝ)))
        = x0 ^ ((1 / 2 : ℝ)) * (F x0 * F x0 ^ ((1 / 2 : ℝ))) := by ring
      _ = x0 ^ ((1 / 2 : ℝ)) * F x0 ^ ((3 / 2 : ℝ)) := by rw [hF_lhs]
      _ = (x0 * x0 ^ (-(1 / 2 : ℝ))) * F x0 ^ ((3 / 2 : ℝ)) := by rw [hx_lhs]
      _ = x0 * (x0 ^ (-(1 / 2 : ℝ)) * F x0 ^ ((3 / 2 : ℝ))) := by ring
  have hx0_ne : x0 ≠ 0 := hx0.ne'
  calc
    2 * deriv F x0 + x0 * (x0 ^ (-(1 / 2 : ℝ)) * F x0 ^ ((3 / 2 : ℝ)))
      = 2 * (-(F x0 / x0)) + F x0 * Real.sqrt (x0 * F x0) := by rw [hdF0, hsqrt]
    _ = -2 * (F x0 / x0) * (1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * F x0)) := by
        field_simp [hx0_ne]; ring

/-- Rigorous enclosure `0.3204 < energyC4Repaired x0 Fx0 < 0.3208` throughout the box
$2.10402 \le x_0 \le 2.10403$, $0.23115 \le F(x_0) \le 0.23116$ around `\label{eq:OA1}`, confirming
consistency with the printed numerical value $0.320\,593\,992$ in `\label{eq:E4}`. -/
theorem repaired_E4_c4_bounds {x0 Fx0 : ℝ}
    (hx0_lo : (2.10402 : ℝ) ≤ x0) (hx0_hi : x0 ≤ 2.10403)
    (hFx0_lo : (0.23115 : ℝ) ≤ Fx0) (hFx0_hi : Fx0 ≤ 0.23116) :
    (0.3204 : ℝ) < energyC4Repaired x0 Fx0 ∧ energyC4Repaired x0 Fx0 < (0.3208 : ℝ) := by
  have hx0_pos : (0 : ℝ) < x0 := by linarith
  have hprod_lo : (0.6973 : ℝ) ^ 2 < x0 * Fx0 := by nlinarith
  have hprod_hi : x0 * Fx0 < (0.6975 : ℝ) ^ 2 := by nlinarith
  have hsqrt_lo : (0.6973 : ℝ) < Real.sqrt (x0 * Fx0) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.6973)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hprod_lo
  have hsqrt_hi : Real.sqrt (x0 * Fx0) < (0.6975 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.6975)]
    exact Real.sqrt_lt_sqrt (by nlinarith) hprod_hi
  set u := 1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * Fx0)
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; nlinarith
  have hu_lo : (0.5159 : ℝ) ^ (2 : ℝ) < u := by dsimp only [u]; nlinarith
  have hu_hi : u < (0.5162 : ℝ) ^ (2 : ℝ) := by dsimp only [u]; nlinarith
  have h05159_pos : (0 : ℝ) < (0.5159 : ℝ) ^ (2 : ℝ) := by norm_num
  have hupow_lo := Real.rpow_lt_rpow_of_neg hu_pos hu_hi (by norm_num : -(1 / 2 : ℝ) < 0)
  have hupow_hi := Real.rpow_lt_rpow_of_neg h05159_pos hu_lo (by norm_num : -(1 / 2 : ℝ) < 0)
  have hurhs_lo : ((0.5162 : ℝ) ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = (5000 / 2581 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.5162)]
    have hexp : (2 : ℝ) * -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 0.5162), Real.rpow_one]
    norm_num
  have hurhs_hi : ((0.5159 : ℝ) ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = (10000 / 5159 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.5159)]
    have hexp : (2 : ℝ) * -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 0.5159), Real.rpow_one]
    norm_num
  rw [hurhs_lo] at hupow_lo
  rw [hurhs_hi] at hupow_hi
  have hratio_lo : (0.23115 / 2.10403 : ℝ) ≤ Fx0 / x0 := by
    rw [le_div_iff₀ hx0_pos]
    nlinarith
  have hratio_hi : Fx0 / x0 ≤ (0.23116 / 2.10402 : ℝ) := by
    rw [div_le_iff₀ hx0_pos]
    nlinarith
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_factor_bounds
  rw [energyC4Repaired_apply]
  change (0.3204 : ℝ) <
      (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) * u ^ (-(1 / 2 : ℝ)) ∧
    (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) * u ^ (-(1 / 2 : ℝ)) <
      (0.3208 : ℝ)
  have ha_lo : (8 / 3 : ℝ) * (10000 / 13307 : ℝ) ^ 2 <
      (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) := by linarith
  have ha_hi : (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) <
      (8 / 3 : ℝ) * (10000 / 13306 : ℝ) ^ 2 := by linarith
  have hb_lo : (8 / 3 : ℝ) * (10000 / 13307 : ℝ) ^ 2 * (0.23115 / 2.10403 : ℝ) <
      (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) := by nlinarith
  have hb_hi : (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) <
      (8 / 3 : ℝ) * (10000 / 13306 : ℝ) ^ 2 * (0.23116 / 2.10402 : ℝ) := by nlinarith
  constructor <;> nlinarith

end Papers.arxiv_2603_29482

end
