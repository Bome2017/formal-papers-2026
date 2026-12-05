module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30078.Defs
public import Papers.arxiv_2608_30078.BinomialPoly
public import Papers.arxiv_2608_30078.VanDerCorput
public import Papers.arxiv_2608_30078.FresnelPositivity
public import Papers.arxiv_2608_30078.QuadraticMajorArcs
public import Papers.arxiv_2608_30078.BracketPolyEquid
public import Papers.arxiv_2608_30078.BracketPolyMajorArcs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.4 Major-Arc Positivity, Theorem 1.2 (`polythm`), and Non-Vacuity Witnesses

Formalization of Section 7.4 (major-arc positivity for general bracket polynomials),
**Theorem 1.2** (`polythm`, both cases: $R, R^2 \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$ and
$R \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$ with $R^2 \in \mathbb{Q}[n]$ and $R$ not a
constant multiple of $Q$), and concrete intended-domain non-vacuity witnesses for
**Theorem 1.1** (`mainthm1`) and **Theorem 1.2** (`polythm`) from Khalid Younis,
*Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».bracketCharAvg_nonneg_and_re_ge` and
  `Papers.«arxiv-2608.30078».re_bracketOscInt_ge_of_small_t`: **Section 7.4** (`main.tex:917-923`),
  positivity and lower bounds for the modular character average and oscillatory integral when
  $P = -\ell Q$ and $Q(0) = 0$.
* `Papers.«arxiv-2608.30078».re_expSum_bracket_dichotomy_sq_not_rat`,
  `Papers.«arxiv-2608.30078».re_expSum_bracket_ge_neg_pow`, and
  `Papers.«arxiv-2608.30078».re_expSum_bracket_sq_rat_ge_neg_pow`: **Section 7.4**
  (`main.tex:924-926`), major/minor-arc positivity dichotomy and uniform lower bounds on
  $\Re \sum_{1 \le n \le X} e(-\theta Q(n) \lfloor R(n) + \ell \rfloor)$.
* `Papers.«arxiv-2608.30078».card_avoids_bracket_poly_le` and
  `Papers.«arxiv-2608.30078».card_avoids_bracket_poly_sq_rat_le`: **Theorem 1.2** (`polythm`,
  `main.tex:85-89`), both cases of $|A| \le 2 N^{1 - c}$ for sets avoiding
  $Q(n) \lfloor R(n) + \ell \rfloor$.
* `Papers.«arxiv-2608.30078».witness_sqrt_two_add_one_mainthm1`,
  `Papers.«arxiv-2608.30078».witness_polythm_case1`, and
  `Papers.«arxiv-2608.30078».witness_polythm_case2`: intended-domain non-vacuity witnesses on
  $\beta = \sqrt{2} + 1$, $(Q(n), R(n), \ell) = (n, (\sqrt{2}+1)n, 1)$, and
  $(Q(n), R(n), \ell) = (n^2, \sqrt{2} n, 0)$.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 7.4 (`\subsection{Positivity at major arcs, II}`, lines 915–926):
    `bracketCharAvg_nonneg_and_re_ge`, `re_bracketOscInt_ge_of_small_t`,
    `re_expSum_bracket_dichotomy_sq_not_rat`, `re_expSum_bracket_ge_neg_pow`,
    `re_expSum_bracket_sq_rat_ge_neg_pow`.
  - Section 1 (`\label{polythm}`, lines 85–89): `card_avoids_bracket_poly_le`,
    `card_avoids_bracket_poly_sq_rat_le`.
  - Section 1 (`main.tex:74`): `witness_sqrt_two_add_one_mainthm1`, `witness_polythm_case1`,
    `witness_polythm_case2`.
-/

public section

open Filter MeasureTheory Polynomial
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Private Power and Polynomial Asymptotic Helpers -/

private lemma exists_nat_rpow_gt {C α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1) ^ (1 / α))
  refine ⟨max N 1, le_max_right _ _, fun X hX ↦ ?_⟩
  have hXgt : (max C 1) ^ (1 / α) < (X : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
  have hrpow := Real.rpow_lt_rpow (by positivity) hXgt hα
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
  exact lt_of_le_of_lt (le_max_left _ _) hrpow

private lemma div_rpow_neg_div (B : ℝ) {X : ℕ} (hX : 1 ≤ X) (E : ℕ) (κ μ : ℝ) :
    (B / (X : ℝ) ^ (-κ / μ)) ^ E = B ^ E * (X : ℝ) ^ ((E : ℝ) * (κ / μ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [neg_div, div_eq_mul_inv, ← Real.rpow_neg hXpos.le, neg_neg, mul_pow,
    ← Real.rpow_natCast ((X : ℝ) ^ (κ / μ)) E, ← Real.rpow_mul hXpos.le, mul_comm (κ / μ) (E : ℝ)]

private lemma inv_le_rpow_neg_of_rpow_gt {C α : ℝ} {X : ℕ} (hX : 1 ≤ X)
    (hgt : C < (X : ℝ) ^ α) : C * (X : ℝ) ^ (-α) < 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rwa [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hXpos _)]

private lemma sqrt_rpow_neg_div {X : ℕ} (hX1 : 1 ≤ X) (κ μ : ℝ) :
    Real.sqrt ((X : ℝ) ^ (-κ / μ)) = (X : ℝ) ^ (-κ / (2 * μ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 1; ring

private lemma abs_poly_eval_le {A : Polynomial ℝ} {d : ℕ} {X : ℕ} (hd : A.natDegree ≤ d)
    (hX1 : 1 ≤ X) {v : ℝ} (hv0 : 0 ≤ v) (hvX : v ≤ (X : ℝ)) :
    |A.eval v| ≤ (∑ i ∈ Finset.range (d + 1), |A.coeff i|) * (X : ℝ) ^ d := by
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [abs_mul, abs_pow, abs_of_nonneg hv0]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hv0 hvX i).trans (pow_le_pow_right₀ hX1R hi_le)) (abs_nonneg _)

private lemma pow_succ_sub_ge {x : ℝ} (hx : 0 ≤ x) (W : ℕ) :
    (W : ℝ) * x ^ (W - 1) ≤ (x + 1) ^ W - x ^ W := by
  induction W with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have h1 : ((m + 1 : ℕ) : ℝ) * x ^ m ≤ (x + 1) ^ (m + 1) - x ^ (m + 1) := by
        simpa using ih
      have h2 : (x ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * x ^ m) * (x + 1) ≤
          (x + 1) ^ (m + 1) * (x + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [pow_succ (x + 1) (m + 1), pow_succ x (m + 1)]
      push_cast at h1 h2 ⊢
      have hm_nn : 0 ≤ ((m : ℝ) + 1) * x ^ m := by positivity
      ring_nf at h2 ⊢
      linarith

private lemma pow_succ_sub_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x + 1) ^ k - x ^ k ≤ (k : ℝ) * (x + 1) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have h1 : (x + 1) ^ (j + 1) - x ^ (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * (x + 1) ^ j := by
        simpa using ih
      have h2 : ((x + 1) ^ (j + 1) - x ^ (j + 1)) * (x + 1) ≤
          ((j + 1 : ℕ) : ℝ) * (x + 1) ^ j * (x + 1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h3 : x ^ (j + 1) ≤ (x + 1) ^ (j + 1) :=
        pow_le_pow_left₀ hx (by linarith) (j + 1)
      have hstep : (x + 1) ^ (j + 1) * (x + 1) - x ^ (j + 1) * x =
          ((x + 1) ^ (j + 1) - x ^ (j + 1)) * (x + 1) + x ^ (j + 1) := by ring
      have h4 : ((j + 1 : ℕ) : ℝ) * (x + 1) ^ j * (x + 1) + (x + 1) ^ (j + 1) =
          (((j + 1) + 1 : ℕ) : ℝ) * (x + 1) ^ ((j + 1 + 1) - 1) := by
        rw [pow_succ (x + 1) j]; push_cast; ring
      rw [pow_succ (x + 1) (j + 1), pow_succ x (j + 1)]
      linarith

private lemma exists_poly_eval_asymp_and_diff_sign {F : Polynomial ℝ} (hFdeg : 1 ≤ F.natDegree) :
    let W : ℕ := F.natDegree
    let cW : ℝ := F.coeff W
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ n : ℕ, Y < n →
      (|cW| / 2) * (n : ℝ) ^ W ≤ |F.eval (n : ℝ)| ∧
      |F.eval (n : ℝ)| ≤ 2 * |cW| * (n : ℝ) ^ W ∧
      (0 < cW → (|cW| / 2) * (n : ℝ) ^ W ≤ F.eval (n : ℝ) ∧
        0 < F.eval ((n + 1 : ℕ) : ℝ) - F.eval (n : ℝ)) ∧
      (cW < 0 → F.eval (n : ℝ) ≤ -((|cW| / 2) * (n : ℝ) ^ W) ∧
        F.eval ((n + 1 : ℕ) : ℝ) - F.eval (n : ℝ) < 0) := by
  intro W cW
  have hFne : F ≠ 0 := fun h0 ↦ by simp [h0] at hFdeg
  have hcW_ne : cW ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hFne
  have hcW_pos : 0 < |cW| := abs_pos.mpr hcW_ne
  set M_tail : ℝ := ∑ i ∈ Finset.range W, |F.coeff i|
  have hM_nn : 0 ≤ M_tail := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set M_diff : ℝ := ∑ i ∈ Finset.range W, (i : ℝ) * |F.coeff i| * (2 : ℝ) ^ (W - 2)
  have hMd_nn : 0 ≤ M_diff := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M_tail / |cW| + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * M_diff / |cW| + 1)
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have htail_bd : |F.eval (n : ℝ) - cW * (n : ℝ) ^ W| ≤ M_tail * (n : ℝ) ^ (W - 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_rfl : F.natDegree ≤ W)),
      Finset.sum_range_succ, add_sub_cancel_right, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi_le : i ≤ W - 1 := by
      have := Finset.mem_range.mp hi; omega
    rw [abs_mul, abs_pow, abs_of_nonneg hnpos.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1R hi_le) (abs_nonneg _)
  have htail_small : M_tail * (n : ℝ) ^ (W - 1) ≤ (|cW| / 2) * (n : ℝ) ^ W := by
    have hN₁n : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N₁ ≤ n)
    have hnN₁ : 2 * M_tail / |cW| < (n : ℝ) := by linarith
    have hM_le : M_tail ≤ (|cW| / 2) * (n : ℝ) := by
      have := (div_lt_iff₀ hcW_pos).mp hnN₁; linarith
    have hpowW : (n : ℝ) ^ W = (n : ℝ) * (n : ℝ) ^ (W - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hFdeg]
    rw [hpowW]
    calc M_tail * (n : ℝ) ^ (W - 1)
      _ ≤ ((|cW| / 2) * (n : ℝ)) * (n : ℝ) ^ (W - 1) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (|cW| / 2) * ((n : ℝ) * (n : ℝ) ^ (W - 1)) := by ring
  have hdiff_small :
      |(F.eval ((n + 1 : ℕ) : ℝ) - F.eval (n : ℝ)) -
        cW * (((n : ℝ) + 1) ^ W - (n : ℝ) ^ W)| <
        (|cW| * (W : ℝ)) * (n : ℝ) ^ (W - 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_rfl : F.natDegree ≤ W)),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_rfl : F.natDegree ≤ W)),
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hrewrite :
        ((∑ x ∈ Finset.range W, F.coeff x * ((n : ℝ) + 1) ^ x) + F.coeff W * ((n : ℝ) + 1) ^ W -
          ((∑ x ∈ Finset.range W, F.coeff x * (n : ℝ) ^ x) + F.coeff W * (n : ℝ) ^ W)) -
          cW * (((n : ℝ) + 1) ^ W - (n : ℝ) ^ W) =
        ∑ x ∈ Finset.range W, F.coeff x * (((n : ℝ) + 1) ^ x - (n : ℝ) ^ x) := by
      dsimp only [cW]
      have hsub : (∑ x ∈ Finset.range W, F.coeff x * ((n : ℝ) + 1) ^ x) -
          (∑ x ∈ Finset.range W, F.coeff x * (n : ℝ) ^ x) =
          ∑ x ∈ Finset.range W, F.coeff x * (((n : ℝ) + 1) ^ x - (n : ℝ) ^ x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [hsub]
    rw [hrewrite]
    rcases eq_or_lt_of_le hFdeg with hW1 | hW2
    · have hW1' : W = 1 := hW1.symm
      rw [hW1']
      simp [hcW_pos]
    · have hdiff_tail :
          |∑ x ∈ Finset.range W, F.coeff x * (((n : ℝ) + 1) ^ x - (n : ℝ) ^ x)| ≤
            M_diff * (n : ℝ) ^ (W - 2) := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hiW : i < W := Finset.mem_range.mp hi
        rw [abs_mul]
        have hnonneg_sub : 0 ≤ ((n : ℝ) + 1) ^ i - (n : ℝ) ^ i :=
          sub_nonneg.mpr (pow_le_pow_left₀ hnpos.le (by linarith) i)
        rw [abs_of_nonneg hnonneg_sub]
        have hi_le : i - 1 ≤ W - 2 := by omega
        have hpow_le : ((n : ℝ) + 1) ^ (i - 1) ≤ (2 : ℝ) ^ (W - 2) * (n : ℝ) ^ (W - 2) := by
          calc ((n : ℝ) + 1) ^ (i - 1)
            _ ≤ (2 * (n : ℝ)) ^ (i - 1) :=
                pow_le_pow_left₀ (by linarith) (by linarith) (i - 1)
            _ ≤ (2 * (n : ℝ)) ^ (W - 2) :=
                pow_le_pow_right₀ (by linarith) hi_le
            _ = (2 : ℝ) ^ (W - 2) * (n : ℝ) ^ (W - 2) := mul_pow 2 (n : ℝ) (W - 2)
        calc |F.coeff i| * (((n : ℝ) + 1) ^ i - (n : ℝ) ^ i)
          _ ≤ |F.coeff i| * ((i : ℝ) * ((n : ℝ) + 1) ^ (i - 1)) :=
              mul_le_mul_of_nonneg_left (pow_succ_sub_le hnpos.le i) (abs_nonneg _)
          _ ≤ |F.coeff i| * ((i : ℝ) * ((2 : ℝ) ^ (W - 2) * (n : ℝ) ^ (W - 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                (abs_nonneg _)
          _ = (i : ℝ) * |F.coeff i| * (2 : ℝ) ^ (W - 2) * (n : ℝ) ^ (W - 2) := by ring
      have hN₂n : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N₂ ≤ n)
      have hnN₂ : 2 * M_diff / |cW| < (n : ℝ) := by linarith
      have hMd_le : M_diff ≤ (|cW| / 2) * (n : ℝ) := by
        have := (div_lt_iff₀ hcW_pos).mp hnN₂; linarith
      have hpowW1 : (n : ℝ) ^ (W - 1) = (n : ℝ) * (n : ℝ) ^ (W - 2) := by
        rw [← pow_succ', show W - 2 + 1 = W - 1 by omega]
      have hW_gt1 : (1 : ℝ) < (W : ℝ) := by exact_mod_cast hW2
      refine hdiff_tail.trans_lt ?_
      rw [hpowW1]
      calc M_diff * (n : ℝ) ^ (W - 2)
        _ ≤ ((|cW| / 2) * (n : ℝ)) * (n : ℝ) ^ (W - 2) :=
            mul_le_mul_of_nonneg_right hMd_le (by positivity)
        _ < (|cW| * (W : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (W - 2)) := by
            have h1 : |cW| / 2 < |cW| * (W : ℝ) := by nlinarith
            have h2 : 0 < (n : ℝ) * (n : ℝ) ^ (W - 2) := by positivity
            calc ((|cW| / 2) * (n : ℝ)) * (n : ℝ) ^ (W - 2)
              _ = (|cW| / 2) * ((n : ℝ) * (n : ℝ) ^ (W - 2)) := by ring
              _ < (|cW| * (W : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (W - 2)) :=
                  mul_lt_mul_of_pos_right h1 h2
  have hlead_abs : |cW * (n : ℝ) ^ W| = |cW| * (n : ℝ) ^ W := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hnpos.le W)]
  have htri1 := abs_sub_abs_le_abs_sub (cW * (n : ℝ) ^ W) (F.eval (n : ℝ))
  rw [abs_sub_comm] at htri1
  have htri2 := abs_sub_abs_le_abs_sub (F.eval (n : ℝ)) (cW * (n : ℝ) ^ W)
  refine ⟨by linarith, by linarith, fun hcpos ↦ ?_, fun hcneg ↦ ?_⟩
  · rw [abs_of_pos hcpos] at htail_small hdiff_small ⊢
    have hmain : (cW / 2) * (n : ℝ) ^ W ≤ F.eval (n : ℝ) := by
      linarith [(abs_le.mp htail_bd).1]
    have hstep : cW * (W : ℝ) * (n : ℝ) ^ (W - 1) ≤
        cW * (((n : ℝ) + 1) ^ W - (n : ℝ) ^ W) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_succ_sub_ge hnpos.le W) hcpos.le
    refine ⟨hmain, by linarith [(abs_lt.mp hdiff_small).1]⟩
  · rw [abs_of_neg hcneg] at htail_small hdiff_small ⊢
    have hmain : F.eval (n : ℝ) ≤ -((-cW / 2) * (n : ℝ) ^ W) := by
      linarith [(abs_le.mp htail_bd).2]
    have hstep : cW * (((n : ℝ) + 1) ^ W - (n : ℝ) ^ W) ≤
        cW * (W : ℝ) * (n : ℝ) ^ (W - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonpos_left (pow_succ_sub_ge hnpos.le W) hcneg.le
    refine ⟨hmain, by linarith [(abs_lt.mp hdiff_small).2]⟩

/-! ### Section 2: Section 7.4 Major-Arc Positivity (`main.tex:915-926`) -/

/-- **Section 7.4 (`main.tex:917`)**: when $P = -\ell Q$, $Q(0) = 0$,
$Q : \mathbb{Z} \to \mathbb{Z}$, and $h \ge 1$ clears denominators of $P$ and $Q$, the double
character average `bracketCharAvg P Q a q h` is a nonnegative real with
$\mathrm{bracketCharAvg}(P, Q, a, q, h) \ge \frac{1}{hq}$. -/
theorem bracketCharAvg_nonneg_and_re_ge {ℓ : ℤ} {P Q : Polynomial ℚ} {a : ℤ} {q h : ℕ}
    (hP : P = Polynomial.C (-(ℓ : ℚ)) * Q) (hQ0 : Q.eval 0 = 0)
    (hQint : IsIntValuedPoly Q) (hhP : HasIntClearingDen h P) (_hhQ : HasIntClearingDen h Q)
    (hq : 1 ≤ q) :
    (bracketCharAvg P Q a q h).im = 0 ∧
      ((h : ℝ) * (q : ℝ))⁻¹ ≤ (bracketCharAvg P Q a q h).re := by
  have hh1 : 1 ≤ h := ((hasIntClearingDen_iff h P).mp hhP).1
  have hqR0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQj (j : ℕ) :
      (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) = (intValPoly Q hQint (j : ℤ) : ℝ) := by
    simp [intValPoly_cast_real hQint (j : ℤ)]
  have hPj (j : ℕ) :
      (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) =
        -((ℓ * intValPoly Q hQint (j : ℤ) : ℤ) : ℝ) := by
    rw [hP, Polynomial.map_mul, Polynomial.map_C, map_neg, map_intCast,
      Polynomial.eval_mul, Polynomial.eval_C, hQj]
    push_cast; ring
  have hinner (j : ℕ) :
      (q : ℂ)⁻¹ * ∑ m ∈ Finset.range q,
        e ((a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
          (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ))) =
      if (q : ℤ) ∣ a * intValPoly Q hQint (j : ℤ) then (1 : ℂ) else 0 := by
    set mQ : ℤ := intValPoly Q hQint (j : ℤ)
    have hterm (m : ℕ) :
        e ((a : ℝ) / (q : ℝ) * ((P.map (algebraMap ℚ ℝ)).eval (j : ℝ) -
          (Q.map (algebraMap ℚ ℝ)).eval (j : ℝ) * (m : ℝ))) =
        e ((a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ)) *
          e (((-(a * mQ) : ℤ) : ℝ) * (m : ℝ) / (q : ℝ)) := by
      rw [← e_add]
      congr 1
      rw [hQj]
      dsimp only [mQ]
      push_cast
      field_simp [hqR0]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, mul_left_comm, avg_e_mul_div_eq_ite hq (-(a * mQ))]
    by_cases hdvd : (q : ℤ) ∣ a * mQ
    · have hdvd' : (q : ℤ) ∣ -(a * mQ) := dvd_neg.mpr hdvd
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hdvd' h',
        ite_eq_left_iff.mpr fun h' ↦ absurd hdvd h']
      obtain ⟨k, hk⟩ := hdvd
      have harg : (a : ℝ) / (q : ℝ) * (P.map (algebraMap ℚ ℝ)).eval (j : ℝ) =
          ((-(ℓ * k) : ℤ) : ℝ) := by
        rw [hPj]
        have hkR : (a : ℝ) * (mQ : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        dsimp only [mQ] at hkR
        push_cast
        field_simp [hqR0]
        linear_combination -(ℓ : ℝ) * hkR
      rw [harg, e_int, mul_one]
    · have hdvd' : ¬ (q : ℤ) ∣ -(a * mQ) := fun h' ↦ hdvd (dvd_neg.mp h')
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hdvd',
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hdvd, mul_zero]
  rw [bracketCharAvg_def]
  simp_rw [hinner]
  let term : ℕ → ℂ := fun j ↦
    if (q : ℤ) ∣ a * intValPoly Q hQint (j : ℤ) then (1 : ℂ) else 0
  have hterm_im (j : ℕ) : (term j).im = 0 := by dsimp only [term]; split_ifs <;> simp
  have hterm_re_nn (j : ℕ) : 0 ≤ (term j).re := by dsimp only [term]; split_ifs <;> simp
  have h0_mem : 0 ∈ Finset.range (h * q) := Finset.mem_range.mpr (Nat.mul_pos hh1 hq)
  have h0_int : intValPoly Q hQint 0 = 0 := by
    have hq0 : (intValPoly Q hQint 0 : ℚ) = 0 := by
      rw [intValPoly_cast_rat]; simpa using hQ0
    exact_mod_cast hq0
  have hterm0 : (term 0).re = 1 := by
    dsimp only [term]; simp [h0_int]
  have hsum_re : 1 ≤ (∑ j ∈ Finset.range (h * q), term j).re := by
    rw [Complex.re_sum, ← hterm0]
    exact Finset.single_le_sum (fun j _ ↦ hterm_re_nn j) h0_mem
  have hsum_im : (∑ j ∈ Finset.range (h * q), term j).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ ↦ hterm_im j
  rw [show (((h * q : ℕ) : ℂ)⁻¹) = ((((h * q : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  refine ⟨by rw [hsum_im, mul_zero], ?_⟩
  have hhq_pos : (0 : ℝ) < ((h * q : ℕ) : ℝ) := by positivity
  calc ((h : ℝ) * (q : ℝ))⁻¹
    _ = (((h * q : ℕ) : ℝ)⁻¹) * 1 := by push_cast; ring
    _ ≤ (((h * q : ℕ) : ℝ)⁻¹) * (∑ j ∈ Finset.range (h * q), term j).re :=
        mul_le_mul_of_nonneg_left hsum_re (inv_nonneg.mpr hhq_pos.le)

/-- **Section 7.4 (`main.tex:920`)**: leading-term reduction for the major-arc oscillatory
integral `bracketOscInt P Q R t X` when $P = -\ell Q$, replacing $t P(v) - t Q(v) R(v)$ by
$s v^{U + V}$ with $s = -t q_U r_V$ up to $O(|t| X^{U + V - 1})$. -/
theorem norm_bracketOscInt_sub_lead_le {ℓ : ℤ} {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hP : P = Polynomial.C (-(ℓ : ℚ)) * Q) (_hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree) :
    let U : ℕ := Q.natDegree
    let V : ℕ := R.natDegree
    ∃ M_low : ℝ, 0 ≤ M_low ∧ ∀ X : ℕ, 1 ≤ X → ∀ t : ℝ,
      let s : ℝ := -t * ((Q.coeff U : ℚ) : ℝ) * R.coeff V
      ‖bracketOscInt P Q R t X -
          (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (s * v ^ (U + V))‖ ≤
        2 * Real.pi * |t| * M_low * (X : ℝ) ^ (U + V - 1) := by
  intro U V
  let PR : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  let QR : Polynomial ℝ := Q.map (algebraMap ℚ ℝ)
  have hPRdeg : PR.natDegree ≤ U := (Polynomial.natDegree_map_le).trans (by
    rw [hP]; exact (Polynomial.natDegree_C_mul_le _ _).trans le_rfl)
  have hQRdeg : QR.natDegree ≤ U := Polynomial.natDegree_map_le
  let G : Polynomial ℝ :=
    PR - QR * R + Polynomial.monomial (U + V) (((Q.coeff U : ℚ) : ℝ) * R.coeff V)
  have hGdeg : G.natDegree ≤ U + V - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hkUV : U + V ≤ k := by omega
    simp only [G, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_monomial]
    have hPRk : PR.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases eq_or_lt_of_le hkUV with rfl | hgt
    · rw [Polynomial.coeff_mul]
      have hsingle : ∑ p ∈ Finset.antidiagonal (U + V), QR.coeff p.1 * R.coeff p.2 =
          QR.coeff U * R.coeff V := by
        refine Finset.sum_eq_single_of_mem (U, V) (Finset.mem_antidiagonal.mpr rfl)
          fun ⟨a, b⟩ hp hne ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : U < a
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQRdeg hp1), zero_mul]
        · have hp2 : V < b := by
            have hne' : a ≠ U ∨ b ≠ V := by
              by_contra hboth
              push Not at hboth
              exact hne (Prod.ext hboth.1 hboth.2)
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (le_rfl : R.natDegree ≤ V) hp2), mul_zero]
      rw [hsingle]
      simp [hPRk, QR]
    · have hmul_deg : (QR * R).natDegree ≤ U + V :=
        (Polynomial.natDegree_mul_le).trans (by omega)
      have hmul_k : (QR * R).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hPRk, hmul_k, hgt.ne]
  set M_low : ℝ := ∑ i ∈ Finset.range (U + V), |G.coeff i|
  have hM_nn : 0 ≤ M_low := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M_low, hM_nn, fun X hX1 t ↦ ?_⟩
  intro s
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [bracketOscInt_def, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  have hint1 : IntervalIntegrable
      (fun v : ℝ ↦ e (t * PR.eval v - t * QR.eval v * R.eval v)) volume 0 (X : ℝ) :=
    (continuous_e.comp ((continuous_const.mul (Polynomial.continuous PR)).sub
      ((continuous_const.mul (Polynomial.continuous QR)).mul
        (Polynomial.continuous R)))).intervalIntegrable 0 (X : ℝ)
  have hint2 : IntervalIntegrable (fun v : ℝ ↦ e (s * v ^ (U + V))) volume 0 (X : ℝ) :=
    (continuous_e.comp (continuous_const.mul (continuous_pow (U + V)))).intervalIntegrable
      0 (X : ℝ)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hpt (v : ℝ) (hv : v ∈ Set.uIoc (0 : ℝ) (X : ℝ)) :
      ‖e (t * PR.eval v - t * QR.eval v * R.eval v) - e (s * v ^ (U + V))‖ ≤
        2 * Real.pi * |t| * M_low * (X : ℝ) ^ (U + V - 1) := by
    rw [Set.uIoc_of_le hXpos.le] at hv
    refine (norm_e_sub_e_le _ _).trans ?_
    have hdiff : (t * PR.eval v - t * QR.eval v * R.eval v) - s * v ^ (U + V) =
        t * G.eval v := by
      dsimp only [G, s]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_monomial]
      ring
    rw [hdiff, abs_mul]
    have hGbd : |G.eval v| ≤ M_low * (X : ℝ) ^ (U + V - 1) := by
      have h := abs_poly_eval_le hGdeg hX1 hv.1.le hv.2
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ U + V)] at h
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hGbd (abs_nonneg t)) (by positivity : 0 ≤ 2 * Real.pi)
    linarith only [hmul]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (X : ℝ))
    (C := 2 * Real.pi * |t| * M_low * (X : ℝ) ^ (U + V - 1)) hpt
  calc (X : ℝ)⁻¹ * ‖∫ v in (0 : ℝ)..(X : ℝ),
        (e (t * PR.eval v - t * QR.eval v * R.eval v) - e (s * v ^ (U + V)))‖
    _ ≤ (X : ℝ)⁻¹ * (2 * Real.pi * |t| * M_low * (X : ℝ) ^ (U + V - 1) * |(X : ℝ) - 0|) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hXpos.le)
    _ = 2 * Real.pi * |t| * M_low * (X : ℝ) ^ (U + V - 1) := by
        rw [sub_zero, abs_of_pos hXpos, mul_comm _ (X : ℝ), ← mul_assoc,
          inv_mul_cancel₀ hXpos.ne', one_mul]

/-- **Section 7.4 (`main.tex:920-923`)**: lower bound on $\Re(\mathrm{bracketOscInt}(P,Q,R,t,X))$
on major arcs $|t| \le C_t (2/\delta_2)^{\mathrm{bracketExp2}} X^{-(U+V)}$ when $P = -\ell Q$. -/
theorem re_bracketOscInt_ge_of_small_t {ℓ : ℤ} {P Q : Polynomial ℚ} {R : Polynomial ℝ}
    {μ' κ₁ κ₂ κ₃ C_t : ℝ}
    (hP : P = Polynomial.C (-(ℓ : ℚ)) * Q) (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree)
    (hμ'1 : 1 ≤ μ') (hκ : IsBracketKappa Q.natDegree R.natDegree κ₁ κ₂ κ₃) (hCt : 0 < C_t) :
    let U : ℕ := Q.natDegree
    let V : ℕ := R.natDegree
    ∃ C_s : ℝ, 0 < C_s ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ t : ℝ,
      let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
      |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) →
      (400 * C_s * (2 / δ₂) ^ bracketExp2 U V)⁻¹ ≤ (bracketOscInt P Q R t X).re := by
  intro U V
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨_, hκ₂, _, _, _, _, h12, _, _⟩
  obtain ⟨M_low, hM_nn, hM_bd⟩ := norm_bracketOscInt_sub_lead_le hP hQdeg hRdeg
  set K_lead : ℝ := |((Q.coeff U : ℚ) : ℝ) * R.coeff V|
  set C_s : ℝ := max 1 (C_t * K_lead)
  have hCs1 : 1 ≤ C_s := le_max_left _ _
  have hCs_pos : 0 < C_s := by positivity
  set E₂ : ℕ := bracketExp2 U V
  have hE₂1 : 1 ≤ E₂ := one_le_bracketExp2 U V
  set α_osc : ℝ := 1 - 2 * (E₂ : ℝ) * κ₂
  have hα_osc : 0 < α_osc := by
    have : 0 ≤ (bracketExp1 U V : ℝ) * κ₁ := by positivity
    dsimp only [α_osc]; linarith
  set C_osc : ℝ := 800 * Real.pi * M_low * C_t * C_s * (2 : ℝ) ^ (2 * E₂) + 1
  obtain ⟨X_osc, hX_osc1, hX_osc⟩ := exists_nat_rpow_gt (C := C_osc) hα_osc
  refine ⟨C_s, hCs_pos, X_osc, hX_osc1, fun X hX t ↦ ?_⟩
  intro δ₂ htB
  have hX1 : 1 ≤ X := le_trans hX_osc1 hX
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  set B₂ : ℝ := (2 / δ₂) ^ E₂
  have hB₂_eq : B₂ = (2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * (κ₂ / μ')) :=
    div_rpow_neg_div 2 hX1 E₂ κ₂ μ'
  have hB₂1 : 1 ≤ B₂ := by
    rw [hB₂_eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow hX1R (by positivity))
  have hB₂_pos : 0 < B₂ := by positivity
  set d : ℕ := U + V
  have hd2 : 2 ≤ d := by omega
  set s : ℝ := -t * ((Q.coeff U : ℚ) : ℝ) * R.coeff V
  have hs_abs : |s| = |t| * K_lead := by
    dsimp only [s, K_lead]; rw [mul_assoc, abs_mul, abs_neg]
  have hs_max_le : max 1 (|s| ^ (1 / (d : ℝ)) * (X : ℝ)) ≤ C_s * B₂ := by
    refine max_le (one_le_mul_of_one_le_of_one_le hCs1 hB₂1) ?_
    have hpow_le : (|s| ^ (1 / (d : ℝ)) * (X : ℝ)) ^ d ≤ (C_s * B₂) ^ d := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrp : (|s| ^ (1 / (d : ℝ))) ^ d = |s| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s), one_div_mul_cancel hd0,
          Real.rpow_one]
      rw [mul_pow, hrp, hs_abs]
      calc |t| * K_lead * (X : ℝ) ^ d
        _ ≤ (C_t * B₂ / (X : ℝ) ^ d) * K_lead * (X : ℝ) ^ d := by gcongr
        _ = (C_t * K_lead) * B₂ := by field_simp [pow_ne_zero d hXpos.ne']
        _ ≤ C_s * B₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB₂_pos.le
        _ ≤ (C_s * B₂) ^ d :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le hCs1 hB₂1) (by omega)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : d ≠ 0)).mp hpow_le
  have hlead_lb : (200 * C_s * B₂)⁻¹ ≤
      ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (s * v ^ d)).re := by
    rw [show ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
      ← Complex.re_ofReal_mul]
    calc (200 * C_s * B₂)⁻¹
      _ = (1 / 200 : ℝ) / (C_s * B₂) := by field_simp [hCs_pos.ne', hB₂_pos.ne']
      _ ≤ (1 / 200 : ℝ) / max 1 (|s| ^ (1 / (d : ℝ)) * (X : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_max_le
      _ ≤ (((X : ℝ)⁻¹ : ℝ) * ∫ v in (0 : ℝ)..(X : ℝ), e (s * v ^ d)).re :=
          re_avg_integral_e_pow_ge hd2 s hXpos
  have herr_bd :
      ‖bracketOscInt P Q R t X - (X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (s * v ^ d)‖ ≤
        (400 * C_s * B₂)⁻¹ := by
    have hM := hM_bd X hX1 t
    have hXd : (X : ℝ) ^ d = (X : ℝ) ^ (d - 1) * (X : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have ht_mul : |t| * (X : ℝ) ^ (d - 1) ≤ C_t * B₂ * (X : ℝ)⁻¹ := by
      have ht' : |t| * (X : ℝ) ^ d ≤ C_t * B₂ :=
        (le_div_iff₀ (pow_pos hXpos d)).mp htB
      rw [hXd] at ht'
      have h1 : (|t| * (X : ℝ) ^ (d - 1)) * (X : ℝ) ≤ C_t * B₂ := by linarith only [ht']
      exact (le_mul_inv_iff₀ hXpos).mpr h1
    have herr1 : 2 * Real.pi * |t| * M_low * (X : ℝ) ^ (d - 1) ≤
        2 * Real.pi * M_low * C_t * B₂ * (X : ℝ)⁻¹ := by
      calc 2 * Real.pi * |t| * M_low * (X : ℝ) ^ (d - 1)
        _ = 2 * Real.pi * M_low * (|t| * (X : ℝ) ^ (d - 1)) := by ring
        _ ≤ 2 * Real.pi * M_low * (C_t * B₂ * (X : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left ht_mul (by positivity)
        _ = 2 * Real.pi * M_low * C_t * B₂ * (X : ℝ)⁻¹ := by ring
    have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hX_osc X hX)
    have hprod : (400 * C_s * B₂) * (2 * Real.pi * M_low * C_t * B₂ * (X : ℝ)⁻¹) ≤ 1 := by
      have hexp_le : (X : ℝ) ^ (2 * ((E₂ : ℝ) * (κ₂ / μ')) - 1) ≤ (X : ℝ) ^ (-α_osc) := by
        apply Real.rpow_le_rpow_of_exponent_le hX1R
        have hdiv_le : κ₂ / μ' ≤ κ₂ := div_le_self hκ₂.le hμ'1
        dsimp only [α_osc]
        nlinarith [show (0 : ℝ) ≤ (E₂ : ℝ) by positivity]
      have hB₂_sq : B₂ ^ 2 * (X : ℝ)⁻¹ =
          (2 : ℝ) ^ (2 * E₂) * (X : ℝ) ^ (2 * ((E₂ : ℝ) * (κ₂ / μ')) - 1) := by
        rw [hB₂_eq, mul_pow, ← pow_mul, mul_comm E₂ 2,
          ← Real.rpow_natCast ((X : ℝ) ^ ((E₂ : ℝ) * (κ₂ / μ'))) 2,
          ← Real.rpow_mul hXpos.le, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hXpos]
        congr 2; push_cast; ring
      have heq : (400 * C_s * B₂) * (2 * Real.pi * M_low * C_t * B₂ * (X : ℝ)⁻¹) =
          800 * Real.pi * M_low * C_t * C_s * (B₂ ^ 2 * (X : ℝ)⁻¹) := by ring
      rw [heq, hB₂_sq]
      calc 800 * Real.pi * M_low * C_t * C_s *
            ((2 : ℝ) ^ (2 * E₂) * (X : ℝ) ^ (2 * ((E₂ : ℝ) * (κ₂ / μ')) - 1))
        _ = (800 * Real.pi * M_low * C_t * C_s * (2 : ℝ) ^ (2 * E₂)) *
              (X : ℝ) ^ (2 * ((E₂ : ℝ) * (κ₂ / μ')) - 1) := by ring
        _ ≤ C_osc * (X : ℝ) ^ (-α_osc) := by
            dsimp only [C_osc]
            have h1 : 800 * Real.pi * M_low * C_t * C_s * (2 : ℝ) ^ (2 * E₂) ≤
                800 * Real.pi * M_low * C_t * C_s * (2 : ℝ) ^ (2 * E₂) + 1 := by linarith
            exact mul_le_mul h1 hexp_le (by positivity) (by positivity)
        _ ≤ 1 := hlt.le
    have hstep : 2 * Real.pi * M_low * C_t * B₂ * (X : ℝ)⁻¹ ≤ (400 * C_s * B₂)⁻¹ :=
      (le_inv_mul_iff₀ (by positivity : 0 < 400 * C_s * B₂)).mpr hprod |>.trans_eq (mul_one _)
    exact hM.trans (herr1.trans hstep)
  have hre_sub := (Complex.abs_re_le_norm _).trans herr_bd
  rw [Complex.sub_re] at hre_sub
  have hhalf : (200 * C_s * B₂)⁻¹ = 2 * (400 * C_s * B₂)⁻¹ := by
    have : (400 : ℝ) = 2 * 200 := by norm_num
    rw [this]; field_simp [hCs_pos.ne', hB₂_pos.ne']
  linarith [neg_abs_le ((bracketOscInt P Q R t X).re -
    ((X : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(X : ℝ), e (s * v ^ d)).re)]

/-- Shared assembly deriving the Section 7.4 positivity dichotomy and lower bound from a
major/minor-arc dichotomy for $P = -\ell Q$. -/
private lemma re_expSum_bracket_dichotomy_of_major_minor
    {ℓ : ℤ} {P Q : Polynomial ℚ} {R : Polynomial ℝ} {μ' κ₁ κ₂ κ₃ : ℝ}
    (hP : P = Polynomial.C (-(ℓ : ℚ)) * Q) (hQ0 : Q.eval 0 = 0)
    (hQint : IsIntValuedPoly Q) (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree)
    (hμ'1 : 1 ≤ μ') (hκ : IsBracketKappa Q.natDegree R.natDegree κ₁ κ₂ κ₃)
    (hmm :
      let U : ℕ := Q.natDegree
      let V : ℕ := R.natDegree
      ∃ C₁ C₂ C_q C_t : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C_q ∧ 0 < C_t ∧
        ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
          let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
          let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
          let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
          ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))‖ ≤
            C₁ * Real.sqrt δ₁ ∨
            ∃ (a : ℤ) (q : ℕ) (t : ℝ),
              1 ≤ q ∧ (q : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
              |t| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
              θ = (a : ℝ) / (q : ℝ) + t ∧
              ∀ (h : ℕ), HasIntClearingDen h P → HasIntClearingDen h Q →
                ‖(X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
                    e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
                      (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) -
                  bracketCharAvg P Q a q h * bracketOscInt P Q R t X‖ ≤
                  C₂ * δ₂ ^ (-((bracketExp2 U V + 1 : ℕ) : ℝ)) * Real.sqrt δ₃) :
    let U : ℕ := Q.natDegree
    let V : ℕ := R.natDegree
    ∃ C_pos : ℝ, 0 < C_pos ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      let avg : ℂ := (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))
      ‖avg‖ ≤ (X : ℝ) ^ (-(κ₁ / 4) / μ') ∨
        (0 ≤ avg.re ∧
          C_pos * (X : ℝ) ^ (-(((bracketExp1 U V : ℝ) * κ₁ +
            (bracketExp2 U V : ℝ) * κ₂) / μ')) ≤ avg.re) := by
  intro U V
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, hκ₂, hκ₃, _, _, _, _, _, h123⟩
  have hμ0 : 0 < μ' := by linarith
  obtain ⟨C₁, C₂, C_q, C_t, _, hC₂, hCq, hCt, X_mm, hX_mm1, hXmm⟩ := hmm
  obtain ⟨hP_d, hhP_d⟩ := exists_hasIntClearingDen P
  obtain ⟨hQ_d, hhQ_d⟩ := exists_hasIntClearingDen Q
  set h₀ : ℕ := hP_d * hQ_d
  have hh₀1 : 1 ≤ h₀ := Nat.mul_pos ((hasIntClearingDen_iff _ _).mp hhP_d).1
    ((hasIntClearingDen_iff _ _).mp hhQ_d).1
  have hh₀P : HasIntClearingDen h₀ P := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhP_d).2 k
    exact ⟨m * (hQ_d : ℤ), by dsimp only [h₀]; push_cast; linear_combination (hQ_d : ℚ) * hm⟩⟩
  have hh₀Q : HasIntClearingDen h₀ Q := (hasIntClearingDen_iff _ _).mpr ⟨hh₀1, fun k ↦ by
    obtain ⟨m, hm⟩ := ((hasIntClearingDen_iff _ _).mp hhQ_d).2 k
    exact ⟨(hP_d : ℤ) * m, by dsimp only [h₀]; push_cast; linear_combination (hP_d : ℚ) * hm⟩⟩
  obtain ⟨C_s, hCs, X_osc, _, hXosc⟩ :=
    re_bracketOscInt_ge_of_small_t hP hQdeg hRdeg hμ'1 hκ hCt
  obtain ⟨X_min, _, hXmin⟩ := exists_nat_rpow_gt (C := C₁) (by positivity : 0 < κ₁ / (4 * μ'))
  set E₁ : ℕ := bracketExp1 U V
  set E₂ : ℕ := bracketExp2 U V
  set α_maj : ℝ := (κ₃ / 2 - (E₁ : ℝ) * κ₁ - (2 * (E₂ : ℝ) + 1) * κ₂) / μ'
  have hα_maj : 0 < α_maj := by
    have hE1 : (0 : ℝ) ≤ (bracketExp1 U V : ℝ) * κ₁ := by positivity
    have hE2 : (0 : ℝ) ≤ (bracketExp2 U V : ℝ) * κ₂ := by positivity
    have h123' : 4 * ((bracketExp1 U V : ℝ) * κ₁) + 4 * κ₁ +
        4 * ((bracketExp2 U V : ℝ) * κ₂) + 4 * κ₂ < κ₃ := by
      linarith only [h123, hκ₁, hκ₂, hE1, hE2, show (4 * (bracketExp1 U V : ℝ) + 4) * κ₁ +
          (4 * (bracketExp2 U V : ℝ) + 4) * κ₂ =
        4 * ((bracketExp1 U V : ℝ) * κ₁) + 4 * κ₁ +
          4 * ((bracketExp2 U V : ℝ) * κ₂) + 4 * κ₂ by ring]
    exact div_pos (by linarith only [h123', hE1, hE2, hκ₁, hκ₂,
      show κ₃ / 2 - (bracketExp1 U V : ℝ) * κ₁ - (2 * (bracketExp2 U V : ℝ) + 1) * κ₂ =
        κ₃ / 2 - ((bracketExp1 U V : ℝ) * κ₁) - 2 * ((bracketExp2 U V : ℝ) * κ₂) - κ₂ by ring]) hμ0
  set C_maj : ℝ := 800 * (h₀ : ℝ) * C_q * C_s * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ * C₂
  obtain ⟨X_maj, _, hXmaj⟩ := exists_nat_rpow_gt (C := C_maj) hα_maj
  set C_pos : ℝ := (800 * (h₀ : ℝ) * C_q * C_s * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂)⁻¹
  refine ⟨C_pos, by positivity, max X_mm (max X_osc (max X_min X_maj)), by omega, fun X hX θ ↦ ?_⟩
  intro avg
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have havg_eq : avg = (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
      e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
        (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ))) := by
    dsimp only [avg]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [intValPoly_cast_real hQint (n : ℤ), Int.floor_add_intCast, hP, Polynomial.map_mul,
      Polynomial.map_C, map_neg, map_intCast, Polynomial.eval_mul, Polynomial.eval_C]
    push_cast; ring
  rw [havg_eq]
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
  set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
  set δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
  rcases hXmm X (by omega) θ with hminor | ⟨a, q, t, hq1, hqB, htB, _, hasymp⟩
  · left
    have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hXmin X (by omega))
    have hbd : C₁ * Real.sqrt δ₁ ≤ (X : ℝ) ^ (-(κ₁ / 4) / μ') := by
      rw [show C₁ * Real.sqrt δ₁ =
          (C₁ * (X : ℝ) ^ (-(κ₁ / (4 * μ')))) * (X : ℝ) ^ (-(κ₁ / 4) / μ') by
        dsimp only [δ₁]; rw [sqrt_rpow_neg_div hX1 κ₁ μ', mul_assoc, ← Real.rpow_add hXpos]
        congr 2; ring]
      exact (mul_le_mul_of_nonneg_right hlt.le (by positivity)).trans_eq (one_mul _)
    exact hminor.trans hbd
  · right
    obtain ⟨hch_im, hch_re⟩ := bracketCharAvg_nonneg_and_re_ge hP hQ0 hQint hh₀P hh₀Q hq1
    have hosc_re := hXosc X (by omega) t htB
    have hprod_re :
        (bracketCharAvg P Q a q h₀ * bracketOscInt P Q R t X).re =
          (bracketCharAvg P Q a q h₀).re * (bracketOscInt P Q R t X).re := by
      rw [Complex.mul_re, hch_im, zero_mul, sub_zero]
    set B₁ : ℝ := (3 / δ₁) ^ E₁
    set B₂ : ℝ := (2 / δ₂) ^ E₂
    set A_inv : ℝ := 400 * (h₀ : ℝ) * C_q * C_s * B₁ * B₂
    have hApos : 0 < A_inv := by dsimp only [A_inv, B₁, B₂]; positivity
    have hch_lb : ((h₀ : ℝ) * C_q * B₁)⁻¹ ≤ (bracketCharAvg P Q a q h₀).re :=
      (inv_anti₀ (by positivity) (by
        calc (h₀ : ℝ) * (q : ℝ) ≤ (h₀ : ℝ) * (C_q * B₁) :=
              mul_le_mul_of_nonneg_left hqB (by positivity)
          _ = (h₀ : ℝ) * C_q * B₁ := by ring)).trans hch_re
    have hmain_lb : A_inv⁻¹ ≤ (bracketCharAvg P Q a q h₀ * bracketOscInt P Q R t X).re := by
      rw [hprod_re]
      have hhq0 : (h₀ : ℝ) * C_q * B₁ ≠ 0 := by positivity
      have hcs0 : 400 * C_s * B₂ ≠ 0 := by positivity
      calc A_inv⁻¹
        _ = ((h₀ : ℝ) * C_q * B₁)⁻¹ * (400 * C_s * B₂)⁻¹ := by
            dsimp only [A_inv]; field_simp [hhq0, hcs0]
        _ ≤ (bracketCharAvg P Q a q h₀).re * (bracketOscInt P Q R t X).re :=
            mul_le_mul hch_lb hosc_re (by positivity)
              ((by positivity : 0 ≤ ((h₀ : ℝ) * C_q * B₁)⁻¹).trans hch_lb)
    have herr_le : C₂ * δ₂ ^ (-((E₂ + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ ≤ A_inv⁻¹ / 2 := by
      have hlt := inv_le_rpow_neg_of_rpow_gt hX1 (hXmaj X (by omega))
      have hD : δ₂ ^ (-((E₂ + 1 : ℕ) : ℝ)) = (X : ℝ) ^ (((E₂ : ℝ) + 1) * (κ₂ / μ')) := by
        dsimp only [δ₂]; rw [← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
      have hprod : (2 * A_inv) * (C₂ * δ₂ ^ (-((E₂ + 1 : ℕ) : ℝ)) * Real.sqrt δ₃) ≤ 1 := by
        have hpow : (X : ℝ) ^ ((E₁ : ℝ) * (κ₁ / μ')) * (X : ℝ) ^ ((E₂ : ℝ) * (κ₂ / μ')) *
            (X : ℝ) ^ (((E₂ : ℝ) + 1) * (κ₂ / μ')) * (X : ℝ) ^ (-κ₃ / (2 * μ')) =
            (X : ℝ) ^ (-α_maj) := by
          dsimp only [α_maj]
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
        have heq : (2 * A_inv) * (C₂ * δ₂ ^ (-((E₂ + 1 : ℕ) : ℝ)) * Real.sqrt δ₃) =
            C_maj * (X : ℝ) ^ (-α_maj) := by
          dsimp only [A_inv, B₁, B₂, C_maj]
          rw [div_rpow_neg_div 3 hX1 E₁ κ₁ μ', div_rpow_neg_div 2 hX1 E₂ κ₂ μ',
            hD, sqrt_rpow_neg_div hX1 κ₃ μ', ← hpow]; ring
        linarith
      have hstep : C₂ * δ₂ ^ (-((E₂ + 1 : ℕ) : ℝ)) * Real.sqrt δ₃ ≤ (2 * A_inv)⁻¹ :=
        (le_inv_mul_iff₀ (by positivity : 0 < 2 * A_inv)).mpr hprod |>.trans_eq (mul_one _)
      linarith [show (2 * A_inv)⁻¹ = A_inv⁻¹ / 2 by ring]
    have hre_sub := (Complex.abs_re_le_norm _).trans (hasymp h₀ hh₀P hh₀Q)
    rw [Complex.sub_re] at hre_sub
    have hre_ge_half : A_inv⁻¹ / 2 ≤
        ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
            (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))).re := by
      linarith [neg_abs_le (((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (θ * ((P.map (algebraMap ℚ ℝ)).eval (n : ℝ) -
          (Q.map (algebraMap ℚ ℝ)).eval (n : ℝ) * (⌊R.eval (n : ℝ)⌋ : ℝ)))).re -
        (bracketCharAvg P Q a q h₀ * bracketOscInt P Q R t X).re)]
    have hhalf_eq : A_inv⁻¹ / 2 =
        C_pos * (X : ℝ) ^ (-(((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ')) := by
      dsimp only [A_inv, B₁, B₂, C_pos]
      rw [div_rpow_neg_div 3 hX1 E₁ κ₁ μ', div_rpow_neg_div 2 hX1 E₂ κ₂ μ',
        show (X : ℝ) ^ (-(((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ')) =
          ((X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ'))⁻¹ from Real.rpow_neg hXpos.le _]
      have hden0 : 800 * (h₀ : ℝ) * C_q * C_s * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ ≠ 0 := by positivity
      have hpow0 : (X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ') ≠ 0 := by positivity
      have hexp : (X : ℝ) ^ ((E₁ : ℝ) * (κ₁ / μ')) * (X : ℝ) ^ ((E₂ : ℝ) * (κ₂ / μ')) =
          (X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ') := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      rw [show (400 * (h₀ : ℝ) * C_q * C_s *
            ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * (κ₁ / μ'))) *
            ((2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * (κ₂ / μ'))))⁻¹ / 2 =
          (800 * (h₀ : ℝ) * C_q * C_s * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ *
            ((X : ℝ) ^ ((E₁ : ℝ) * (κ₁ / μ')) * (X : ℝ) ^ ((E₂ : ℝ) * (κ₂ / μ'))))⁻¹ by ring,
        hexp]
      field_simp [hden0, hpow0]
    refine ⟨(by positivity : 0 ≤ A_inv⁻¹ / 2).trans hre_ge_half, hhalf_eq ▸ hre_ge_half⟩

/-- **Section 7.4 (`main.tex:924-926`)**: major/minor-arc positivity dichotomy for
$\mathbb{E}_{n \in [X]} e(-\theta Q(n) \lfloor R(n) + \ell \rfloor)$ when
$R, R^2 \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$. -/
theorem re_expSum_bracket_dichotomy_sq_not_rat {ℓ : ℤ} {Q : Polynomial ℚ} {R : Polynomial ℝ}
    {μ' : ℝ}
    (hQint : IsIntValuedPoly Q) (hR_not_rat : NotRatPoly R) (hR2_not_rat : NotRatPoly (R ^ 2))
    (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hμ'R2 : ∀ k : ℕ, TauCeti.irrationalityExponent ((R ^ 2).coeff k) ≤ ENNReal.ofReal μ') :
    ∃ c_min c_maj C_pos : ℝ, 0 < c_min ∧ 0 < c_maj ∧ 0 < C_pos ∧
      ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
        let avg : ℂ := (X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
          e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))
        ‖avg‖ ≤ (X : ℝ) ^ (-c_min / μ') ∨
          (0 ≤ avg.re ∧ C_pos * (X : ℝ) ^ (-c_maj / μ') ≤ avg.re) := by
  let U : ℕ := Q.natDegree
  let V : ℕ := R.natDegree
  obtain ⟨κ₁, κ₂, κ₃, hκ⟩ := exists_isBracketKappa U V
  let P : Polynomial ℚ := Polynomial.C (-(ℓ : ℚ)) * Q
  have hP : P = Polynomial.C (-(ℓ : ℚ)) * Q := rfl
  have hPdeg : P.natDegree ≤ U := (Polynomial.natDegree_C_mul_le _ _).trans le_rfl
  have hP0 : P.eval 0 = 0 := by simp [P, hQ0]
  have hPint : IsIntValuedPoly P := (isIntValuedPoly_iff P).mpr fun n ↦ by
    obtain ⟨m, hm⟩ := (isIntValuedPoly_iff Q).mp hQint n
    exact ⟨-ℓ * m, by simp [P, hm]⟩
  obtain ⟨C_pos, hCpos, X₀, hX₀1, hX₀⟩ :=
    re_expSum_bracket_dichotomy_of_major_minor hP hQ0 hQint hQdeg hRdeg hμ'1 hκ
      (major_minor_arc_bracket rfl rfl hQdeg hRdeg hPdeg hP0 hQ0 hR0 hPint hQint
        hR_not_rat hR2_not_rat hμ'1 hμ'R hμ'R2 hκ)
  rcases (isBracketKappa_iff U V _ _ _).mp hκ with ⟨hκ₁, hκ₂, _, _, _, _, _, _, _⟩
  have hE1 : (1 : ℝ) ≤ (bracketExp1 U V : ℝ) := by exact_mod_cast one_le_bracketExp1 U V
  have hE2 : (1 : ℝ) ≤ (bracketExp2 U V : ℝ) := by exact_mod_cast one_le_bracketExp2 U V
  exact ⟨κ₁ / 4, (bracketExp1 U V : ℝ) * κ₁ + (bracketExp2 U V : ℝ) * κ₂, C_pos,
    by positivity, by positivity, hCpos, X₀, hX₀1, fun X hX θ ↦ by
      dsimp only [U, V]
      simpa only [neg_div] using hX₀ X hX θ⟩

/-- **Section 7.4 (`main.tex:924-926`, Case 1)**: uniform lower bound
$\Re \sum_{1 \le n \le X} e(-\theta Q(n) \lfloor R(n) + \ell \rfloor) \ge -X^{1 - c'}$
when $R, R^2 \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$. -/
theorem re_expSum_bracket_ge_neg_pow {ℓ : ℤ} {Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hQint : IsIntValuedPoly Q) (hR_nl : NonLiouvillePoly R) (hR_not_rat : NotRatPoly R)
    (hR2_nl : NonLiouvillePoly (R ^ 2)) (hR2_not_rat : NotRatPoly (R ^ 2))
    (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤
        (∑ n ∈ Finset.Icc 1 X,
          e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))).re := by
  obtain ⟨μ_R, hμR2, hμR⟩ := exists_poly_irrationalityExponent_bound hR_nl
  obtain ⟨μ_R2, hμR2_2, hμR2⟩ := exists_poly_irrationalityExponent_bound hR2_nl
  set μ' : ℝ := max μ_R μ_R2
  have hμ'1 : 1 ≤ μ' := by linarith [le_max_left μ_R μ_R2]
  have hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ' := fun k ↦
    (hμR k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hμ'R2 : ∀ k : ℕ, TauCeti.irrationalityExponent ((R ^ 2).coeff k) ≤ ENNReal.ofReal μ' :=
    fun k ↦ (hμR2 k).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨c₀, _, _, hc₀, _, _, X₀, hX₀1, hX₀⟩ := re_expSum_bracket_dichotomy_sq_not_rat
    hQint hR_not_rat hR2_not_rat hQdeg hRdeg hQ0 hR0 hμ'1 hμ'R hμ'R2
  refine ⟨c₀ / μ', by positivity, X₀, fun X hX θ ↦ ?_⟩
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have havg_bd : -(X : ℝ) ^ (-c₀ / μ') ≤
      ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))).re := by
    rcases hX₀ X hX θ with hmin | ⟨hre0, _⟩
    · have hre := (Complex.abs_re_le_norm _).trans hmin
      linarith [neg_abs_le ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))).re]
    · exact (neg_nonpos.mpr (by positivity)).trans hre0
  rw [show ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul] at havg_bd
  have hmul := mul_le_mul_of_nonneg_left havg_bd hXpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul] at hmul
  have hexp : (X : ℝ) * (X : ℝ) ^ (-c₀ / μ') = (X : ℝ) ^ (1 - c₀ / μ') := by
    nth_rw 1 [← Real.rpow_one (X : ℝ)]; rw [← Real.rpow_add hXpos]; congr 1; ring
  linarith

/-- **Section 7.4 (`main.tex:924-926`, Case 2)**: uniform lower bound
$\Re \sum_{1 \le n \le X} e(-\theta Q(n) \lfloor R(n) + \ell \rfloor) \ge -X^{1 - c'}$
when $R \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$, $R^2 \in \mathbb{Q}[n]$, and $R$ is not a
constant multiple of $Q$. -/
theorem re_expSum_bracket_sq_rat_ge_neg_pow {ℓ : ℤ} {Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hQint : IsIntValuedPoly Q) (hR_nl : NonLiouvillePoly R) (hR_not_rat : NotRatPoly R)
    (hR2_rat : IsRatPoly (R ^ 2))
    (hnonmult : ¬ ∃ β : ℝ, R = Polynomial.C β * Q.map (algebraMap ℚ ℝ))
    (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤
        (∑ n ∈ Finset.Icc 1 X,
          e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))).re := by
  obtain ⟨μ', hμ'2, hμ'R⟩ := exists_poly_irrationalityExponent_bound hR_nl
  have hμ'1 : 1 ≤ μ' := by linarith
  obtain ⟨κ₁, κ₂, κ₃, hκ⟩ := exists_isBracketKappa Q.natDegree R.natDegree
  rcases (isBracketKappa_iff Q.natDegree R.natDegree _ _ _).mp hκ with ⟨hκ₁, _, _, _, _, _, _, _, _⟩
  let P : Polynomial ℚ := Polynomial.C (-(ℓ : ℚ)) * Q
  have hP : P = Polynomial.C (-(ℓ : ℚ)) * Q := rfl
  have hPdeg : P.natDegree ≤ Q.natDegree := (Polynomial.natDegree_C_mul_le _ _).trans le_rfl
  have hP0 : P.eval 0 = 0 := by simp [P, hQ0]
  have hPint : IsIntValuedPoly P := (isIntValuedPoly_iff P).mpr fun n ↦ by
    obtain ⟨m, hm⟩ := (isIntValuedPoly_iff Q).mp hQint n
    exact ⟨-ℓ * m, by simp [P, hm]⟩
  obtain ⟨_, _, X₀, hX₀1, hX₀⟩ :=
    re_expSum_bracket_dichotomy_of_major_minor hP hQ0 hQint hQdeg hRdeg hμ'1 hκ
      (major_minor_arc_bracket_sq_rat_noncollinear rfl rfl hQdeg hRdeg hPdeg hP0 hQ0 hR0
        hPint hQint hR_not_rat hR2_rat (fun ⟨h1, _⟩ ↦ hnonmult h1) hμ'1 hμ'R hκ)
  refine ⟨(κ₁ / 4) / μ', by positivity, X₀, fun X hX θ ↦ ?_⟩
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have havg_bd : -(X : ℝ) ^ (-(κ₁ / 4) / μ') ≤
      ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))).re := by
    rcases hX₀ X hX θ with hmin | ⟨hre0, _⟩
    · have hre := (Complex.abs_re_le_norm _).trans hmin
      linarith [neg_abs_le ((X : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ))).re]
    · exact (neg_nonpos.mpr (by positivity)).trans hre0
  rw [show ((X : ℂ)⁻¹) = (((X : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul] at havg_bd
  have hmul := mul_le_mul_of_nonneg_left havg_bd hXpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul] at hmul
  have hexp : (X : ℝ) * (X : ℝ) ^ (-(κ₁ / 4) / μ') = (X : ℝ) ^ (1 - (κ₁ / 4) / μ') := by
    nth_rw 1 [← Real.rpow_one (X : ℝ)]; rw [← Real.rpow_add hXpos]; congr 1; ring
  linarith

/-! ### Section 3: Theorem 1.2 (`polythm`, `main.tex:85-89`) — Both Cases -/

/-- Shared polynomial-growth and eventual injectivity lemma for
$h(n) = Q(n) \lfloor R(n) + \ell \rfloor$ when $\deg Q, \deg R \ge 1$. -/
private lemma bracket_poly_growth_and_inj {ℓ : ℤ} {Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hQint : IsIntValuedPoly Q) (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree) :
    let h : ℕ → ℤ := fun n ↦ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋
    ∃ d : ℕ, 1 ≤ d ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ Y : ℕ,
      (∀ n > Y, h n ≠ 0 ∧ C₁ * (n : ℝ) ^ d ≤ |(h n : ℝ)| ∧ |(h n : ℝ)| ≤ C₂ * (n : ℝ) ^ d) ∧
      Set.InjOn h {n : ℕ | Y < n} := by
  intro h
  let QR : Polynomial ℝ := Q.map (algebraMap ℚ ℝ)
  have hQRdeg_eq : QR.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ)) Q
  have hQRdeg : 1 ≤ QR.natDegree := hQRdeg_eq ▸ hQdeg
  set U : ℕ := QR.natDegree
  set V : ℕ := R.natDegree
  set cU : ℝ := QR.coeff U
  set cV : ℝ := R.coeff V
  have hcU_ne : cU ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [U, h0] at hQRdeg)
  have hcV_ne : cV ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [V, h0] at hRdeg)
  have hcU_pos : 0 < |cU| := abs_pos.mpr hcU_ne
  have hcV_pos : 0 < |cV| := abs_pos.mpr hcV_ne
  obtain ⟨Y_Q, _, hYQ⟩ := exists_poly_eval_asymp_and_diff_sign hQRdeg
  obtain ⟨Y_R, _, hYR⟩ := exists_poly_eval_asymp_and_diff_sign hRdeg
  obtain ⟨Y_sz, hY_sz⟩ := exists_nat_gt (max (4 / |cU|) (4 * (|(ℓ : ℝ)| + 2) / |cV|))
  set Y : ℕ := max (max Y_Q Y_R) Y_sz
  have hstep_strict : ∀ n : ℕ, Y < n →
      (|cU| / 2) * (n : ℝ) ^ U ≤ |(intValPoly Q hQint (n : ℤ) : ℝ)| ∧
      |(intValPoly Q hQint (n : ℤ) : ℝ)| ≤ 2 * |cU| * (n : ℝ) ^ U ∧
      (|cV| / 4) * (n : ℝ) ^ V ≤ |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| ∧
      |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| ≤ 3 * |cV| * (n : ℝ) ^ V ∧
      1 ≤ |(intValPoly Q hQint (n : ℤ) : ℝ)| ∧
      1 ≤ |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| ∧
      |(intValPoly Q hQint (n : ℤ) : ℝ)| <
        |(intValPoly Q hQint ((n + 1 : ℕ) : ℤ) : ℝ)| ∧
      |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| ≤
        |(⌊R.eval ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnU : (n : ℝ) ≤ (n : ℝ) ^ U := le_self_pow₀ hn1R (by omega)
    have hnV : (n : ℝ) ≤ (n : ℝ) ^ V := le_self_pow₀ hn1R (by omega)
    have hQ_cast : (intValPoly Q hQint (n : ℤ) : ℝ) = QR.eval (n : ℝ) :=
      intValPoly_cast_real hQint (n : ℤ)
    have hQ1_cast : (intValPoly Q hQint ((n + 1 : ℕ) : ℤ) : ℝ) = QR.eval ((n + 1 : ℕ) : ℝ) :=
      intValPoly_cast_real hQint ((n + 1 : ℕ) : ℤ)
    obtain ⟨hQ_lo, hQ_hi, hQ_pos_br, hQ_neg_br⟩ := hYQ n (by omega)
    obtain ⟨hR_lo, hR_hi, hR_pos_br, hR_neg_br⟩ := hYR n (by omega)
    change (|cU| / 2) * (n : ℝ) ^ U ≤ |QR.eval (n : ℝ)| at hQ_lo
    change |QR.eval (n : ℝ)| ≤ 2 * |cU| * (n : ℝ) ^ U at hQ_hi
    change (|cV| / 2) * (n : ℝ) ^ V ≤ |R.eval (n : ℝ)| at hR_lo
    change |R.eval (n : ℝ)| ≤ 2 * |cV| * (n : ℝ) ^ V at hR_hi
    change 0 < cU → (|cU| / 2) * (n : ℝ) ^ U ≤ QR.eval (n : ℝ) ∧
      0 < QR.eval ((n + 1 : ℕ) : ℝ) - QR.eval (n : ℝ) at hQ_pos_br
    change cU < 0 → QR.eval (n : ℝ) ≤ -((|cU| / 2) * (n : ℝ) ^ U) ∧
      QR.eval ((n + 1 : ℕ) : ℝ) - QR.eval (n : ℝ) < 0 at hQ_neg_br
    change 0 < cV → (|cV| / 2) * (n : ℝ) ^ V ≤ R.eval (n : ℝ) ∧
      0 < R.eval ((n + 1 : ℕ) : ℝ) - R.eval (n : ℝ) at hR_pos_br
    change cV < 0 → R.eval (n : ℝ) ≤ -((|cV| / 2) * (n : ℝ) ^ V) ∧
      R.eval ((n + 1 : ℕ) : ℝ) - R.eval (n : ℝ) < 0 at hR_neg_br
    have hU_gt2 : 2 < (|cU| / 2) * (n : ℝ) ^ U := by
      have hgt : 4 / |cU| < (n : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hY_sz (by exact_mod_cast (by omega : Y_sz ≤
          n)))
      have h4 : 4 < |cU| * (n : ℝ) := by have := (div_lt_iff₀ hcU_pos).mp hgt; linarith
      nlinarith
    have hV_gt : 2 * (|(ℓ : ℝ)| + 2) < (|cV| / 2) * (n : ℝ) ^ V := by
      have hgt : 4 * (|(ℓ : ℝ)| + 2) / |cV| < (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hY_sz (by exact_mod_cast (by omega : Y_sz ≤ n)))
      have h4 : 4 * (|(ℓ : ℝ)| + 2) < |cV| * (n : ℝ) := by
        have := (div_lt_iff₀ hcV_pos).mp hgt; linarith
      nlinarith
    have hV_half_eq : (|cV| / 2) * (n : ℝ) ^ V = 2 * ((|cV| / 4) * (n : ℝ) ^ V) := by ring
    have hV_quarter : 1 ≤ (|cV| / 4) * (n : ℝ) ^ V := by
      have : 0 ≤ |(ℓ : ℝ)| := abs_nonneg _
      linarith
    have hfl_diff : |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ) - (R.eval (n : ℝ) + (ℓ : ℝ))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor (R.eval (n : ℝ) + (ℓ : ℝ))],
        by linarith [Int.floor_le (R.eval (n : ℝ) + (ℓ : ℝ))]⟩
    have hR_shift_lo : (|cV| / 2) * (n : ℝ) ^ V - |(ℓ : ℝ)| ≤ |R.eval (n : ℝ) + (ℓ : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub (R.eval (n : ℝ)) (-(ℓ : ℝ))
      rw [sub_neg_eq_add, abs_neg] at htri; linarith
    have hR_shift_hi : |R.eval (n : ℝ) + (ℓ : ℝ)| ≤ 2 * |cV| * (n : ℝ) ^ V + |(ℓ : ℝ)| :=
      (abs_add_le _ _).trans (by linarith)
    have hfl_lo : (|cV| / 4) * (n : ℝ) ^ V ≤ |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub (R.eval (n : ℝ) + (ℓ : ℝ)) (⌊R.eval (n : ℝ) +
        (ℓ : ℝ)⌋ : ℝ)
      rw [abs_sub_comm] at htri; linarith
    have hfl_hi : |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| ≤ 3 * |cV| * (n : ℝ) ^ V := by
      have htri := abs_sub_abs_le_abs_sub (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ) (R.eval (n : ℝ) +
        (ℓ : ℝ))
      linarith
    have hfl_ge1 : 1 ≤ |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by linarith
    have hQ_strict : |QR.eval (n : ℝ)| < |QR.eval ((n + 1 : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hcU_ne with hcneg | hcpos
      · obtain ⟨h_le, h_step⟩ := hQ_neg_br hcneg
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · obtain ⟨h_ge, h_step⟩ := hQ_pos_br hcpos
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    have hR_mono : |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| ≤
        |(⌊R.eval ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
      rcases lt_or_gt_of_ne hcV_ne with hcneg | hcpos
      · obtain ⟨h_le, h_step⟩ := hR_neg_br hcneg
        have hfl_n : (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ) ≤ 0 :=
          (Int.floor_le _).trans (by linarith [le_abs_self (ℓ : ℝ)])
        have hfl_n1_le : ⌊R.eval ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ ≤ ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ :=
          Int.floor_mono (by linarith)
        have hfl_n1_leR : (⌊R.eval ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ) ≤
            (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ) := by exact_mod_cast hfl_n1_le
        rw [abs_of_nonpos hfl_n, abs_of_nonpos (by linarith)]; linarith
      · obtain ⟨h_ge, h_step⟩ := hR_pos_br hcpos
        have hfl_n : 0 ≤ (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ) := by
          linarith [Int.sub_one_lt_floor (R.eval (n : ℝ) + (ℓ : ℝ)), neg_abs_le (ℓ : ℝ)]
        have hfl_n1_ge : ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ ≤ ⌊R.eval ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ :=
          Int.floor_mono (by linarith)
        have hfl_n1_geR : (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ) ≤
            (⌊R.eval ((n + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ) := by exact_mod_cast hfl_n1_ge
        rw [abs_of_nonneg hfl_n, abs_of_nonneg (by linarith)]; linarith
    refine ⟨hQ_cast ▸ hQ_lo, hQ_cast ▸ hQ_hi, hfl_lo, hfl_hi,
      hQ_cast ▸ (by linarith), hfl_ge1, hQ_cast ▸ hQ1_cast ▸ hQ_strict, hR_mono⟩
  refine ⟨U + V, by omega, (|cU| / 2) * (|cV| / 4), 2 * |cU| * (3 * |cV|),
    by positivity, by positivity, Y, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨hQ_lo, hQ_hi, hfl_lo, hfl_hi, hQ1, hfl1, _, _⟩ := hstep_strict n hn
    have hhn_eq : |(h n : ℝ)| =
        |(intValPoly Q hQint (n : ℤ) : ℝ)| * |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
      dsimp only [h]; push_cast; rw [abs_mul]
    have hlo : (|cU| / 2) * (|cV| / 4) * (n : ℝ) ^ (U + V) ≤ |(h n : ℝ)| := by
      rw [hhn_eq, pow_add]
      calc (|cU| / 2) * (|cV| / 4) * ((n : ℝ) ^ U * (n : ℝ) ^ V)
        _ = ((|cU| / 2) * (n : ℝ) ^ U) * ((|cV| / 4) * (n : ℝ) ^ V) := by ring
        _ ≤ |(intValPoly Q hQint (n : ℤ) : ℝ)| * |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)| :=
            mul_le_mul hQ_lo hfl_lo (by positivity) (by positivity)
    have hhi : |(h n : ℝ)| ≤ 2 * |cU| * (3 * |cV|) * (n : ℝ) ^ (U + V) := by
      rw [hhn_eq, pow_add]
      calc |(intValPoly Q hQint (n : ℤ) : ℝ)| * |(⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)|
        _ ≤ (2 * |cU| * (n : ℝ) ^ U) * (3 * |cV| * (n : ℝ) ^ V) :=
            mul_le_mul hQ_hi hfl_hi (by positivity) (by positivity)
        _ = 2 * |cU| * (3 * |cV|) * ((n : ℝ) ^ U * (n : ℝ) ^ V) := by ring
    refine ⟨fun h0 ↦ ?_, hlo, hhi⟩
    have : |(h n : ℝ)| = 0 := by simp [h0]
    have : (1 : ℝ) ≤ |(h n : ℝ)| := by
      rw [hhn_eq]; exact one_le_mul_of_one_le_of_one_le hQ1 hfl1
    linarith
  · have hmono_lt : ∀ a b : ℕ, Y < a → a < b → |(h a : ℝ)| < |(h b : ℝ)| := by
      intro a b ha hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
      induction k with
      | zero =>
        obtain ⟨_, _, _, _, _, hfl1, hQ_lt, hfl_le⟩ := hstep_strict a ha
        have hha : |(h a : ℝ)| =
            |(intValPoly Q hQint (a : ℤ) : ℝ)| * |(⌊R.eval (a : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
          dsimp only [h]; push_cast; rw [abs_mul]
        have hha1 : |(h (a + 1) : ℝ)| =
            |(intValPoly Q hQint ((a + 1 : ℕ) : ℤ) : ℝ)| *
              |(⌊R.eval ((a + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
          dsimp only [h]; push_cast; rw [abs_mul]
        rw [hha, hha1]
        calc |(intValPoly Q hQint (a : ℤ) : ℝ)| * |(⌊R.eval (a : ℝ) + (ℓ : ℝ)⌋ : ℝ)|
          _ ≤ |(intValPoly Q hQint (a : ℤ) : ℝ)| *
                |(⌊R.eval ((a + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| :=
              mul_le_mul_of_nonneg_left hfl_le (abs_nonneg _)
          _ < |(intValPoly Q hQint ((a + 1 : ℕ) : ℤ) : ℝ)| *
                |(⌊R.eval ((a + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| :=
              mul_lt_mul_of_pos_right hQ_lt (by linarith)
      | succ m ih =>
        have ih' := ih (by omega)
        obtain ⟨_, _, _, _, _, hfl1, hQ_lt, hfl_le⟩ := hstep_strict (a + m + 1) (by omega)
        have h1 : |(h (a + m + 1) : ℝ)| =
            |(intValPoly Q hQint ((a + m + 1 : ℕ) : ℤ) : ℝ)| *
              |(⌊R.eval ((a + m + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
          dsimp only [h]; push_cast; rw [abs_mul]
        have h2 : |(h (a + (m + 1) + 1) : ℝ)| =
            |(intValPoly Q hQint ((a + (m + 1) + 1 : ℕ) : ℤ) : ℝ)| *
              |(⌊R.eval ((a + (m + 1) + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| := by
          dsimp only [h]; push_cast; rw [abs_mul]
        have hstep_m : |(h (a + m + 1) : ℝ)| < |(h (a + (m + 1) + 1) : ℝ)| := by
          rw [h1, h2, show a + (m + 1) + 1 = (a + m + 1) + 1 by omega]
          calc |(intValPoly Q hQint ((a + m + 1 : ℕ) : ℤ) : ℝ)| *
                |(⌊R.eval ((a + m + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)|
            _ ≤ |(intValPoly Q hQint ((a + m + 1 : ℕ) : ℤ) : ℝ)| *
                  |(⌊R.eval (((a + m + 1) + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| :=
                mul_le_mul_of_nonneg_left hfl_le (abs_nonneg _)
            _ < |(intValPoly Q hQint (((a + m + 1) + 1 : ℕ) : ℤ) : ℝ)| *
                  |(⌊R.eval (((a + m + 1) + 1 : ℕ) : ℝ) + (ℓ : ℝ)⌋ : ℝ)| :=
                mul_lt_mul_of_pos_right hQ_lt (by linarith)
        exact ih'.trans hstep_m
    intro m hm n hn hmn
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact absurd (congrArg (fun z : ℤ ↦ |(z : ℝ)|) hmn) (ne_of_lt (hmono_lt m n hm hlt))
    · exact heq
    · exact absurd (congrArg (fun z : ℤ ↦ |(z : ℝ)|) hmn.symm) (ne_of_lt (hmono_lt n m hn hgt))

/-- **Theorem 1.2 (Case 1)** (`polythm`, `main.tex:85-87`): let $\ell \in \mathbb{Z}$ and
$Q \in \mathbb{Q}[n]$ with $Q : \mathbb{Z} \to \mathbb{Z}$ and $Q(0) = 0$, and let
$R, R^2 \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$ with $R(0) = 0$ and $\deg Q, \deg R \ge 1$.
Then there exists $c = c(Q, R, \ell) > 0$ such that every set $A \subseteq \{1, \dots, N\}$
with no solutions to $a - a' = Q(n) \lfloor R(n) + \ell \rfloor$ ($a, a' \in A$ distinct,
$n \ge 1$) satisfies $|A| \le 2 N^{1 - c}$. -/
theorem card_avoids_bracket_poly_le {ℓ : ℤ} {Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hQint : IsIntValuedPoly Q) (hR_nl : NonLiouvillePoly R) (hR_not_rat : NotRatPoly R)
    (hR2_nl : NonLiouvillePoly (R ^ 2)) (hR2_not_rat : NotRatPoly (R ^ 2))
    (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree)
    (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (N : ℤ) →
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, 1 ≤ n →
        a - a' ≠ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋) →
      (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  let h : ℕ → ℤ := fun n ↦ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋
  have hgrowth := bracket_poly_growth_and_inj (ℓ := ℓ) hQint hQdeg hRdeg
  have hexp : ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤ (∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ))).re := by
    obtain ⟨c', hc', X₀, hX₀⟩ := re_expSum_bracket_ge_neg_pow (ℓ := ℓ)
      hQint hR_nl hR_not_rat hR2_nl hR2_not_rat hQdeg hRdeg hQ0 hR0
    refine ⟨c', hc', X₀, fun X hX θ ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 X,
          e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ by dsimp only [h]; push_cast; congr 1; ring
    rw [hsum]; exact hX₀ X hX θ
  obtain ⟨c, hc, hbound⟩ := card_le_two_mul_pow_of_re_expSum_lower_bound hgrowth hexp
  refine ⟨c, hc, fun N hN A hA havoid ↦ hbound N hN A hA fun a ha a' ha' hne n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : intValPoly Q hQint 0 = 0 := by
      have hq0 : (intValPoly Q hQint 0 : ℚ) = 0 := by rw [intValPoly_cast_rat]; simpa using hQ0
      exact_mod_cast hq0
    simpa [h, h0] using sub_ne_zero.mpr hne
  · exact havoid a ha a' ha' hne n hn

/-- **Theorem 1.2 (Case 2)** (`polythm`, `main.tex:88-89`): let $\ell \in \mathbb{Z}$ and
$Q \in \mathbb{Q}[n]$ with $Q : \mathbb{Z} \to \mathbb{Z}$ and $Q(0) = 0$, and let
$R \in \mathbb{L}'[n] \setminus \mathbb{Q}[n]$ with $R(0) = 0$, $\deg Q, \deg R \ge 1$,
$R^2 \in \mathbb{Q}[n]$, and $R$ not a constant multiple of $Q$. Then there exists
$c = c(Q, R, \ell) > 0$ such that every set $A \subseteq \{1, \dots, N\}$ with no solutions to
$a - a' = Q(n) \lfloor R(n) + \ell \rfloor$ ($a, a' \in A$ distinct, $n \ge 1$) satisfies
$|A| \le 2 N^{1 - c}$. -/
theorem card_avoids_bracket_poly_sq_rat_le {ℓ : ℤ} {Q : Polynomial ℚ} {R : Polynomial ℝ}
    (hQint : IsIntValuedPoly Q) (hR_nl : NonLiouvillePoly R) (hR_not_rat : NotRatPoly R)
    (hR2_rat : IsRatPoly (R ^ 2))
    (hnonmult : ¬ ∃ β : ℝ, R = Polynomial.C β * Q.map (algebraMap ℚ ℝ))
    (hQdeg : 1 ≤ Q.natDegree) (hRdeg : 1 ≤ R.natDegree)
    (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (N : ℤ) →
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, 1 ≤ n →
        a - a' ≠ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋) →
      (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  let h : ℕ → ℤ := fun n ↦ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋
  have hgrowth := bracket_poly_growth_and_inj (ℓ := ℓ) hQint hQdeg hRdeg
  have hexp : ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ θ : ℝ,
      -(X : ℝ) ^ (1 - c') ≤ (∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ))).re := by
    obtain ⟨c', hc', X₀, hX₀⟩ := re_expSum_bracket_sq_rat_ge_neg_pow (ℓ := ℓ)
      hQint hR_nl hR_not_rat hR2_rat hnonmult hQdeg hRdeg hQ0 hR0
    refine ⟨c', hc', X₀, fun X hX θ ↦ ?_⟩
    have hsum : ∑ n ∈ Finset.Icc 1 X, e (-θ * (h n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 X,
          e (-θ * (intValPoly Q hQint (n : ℤ) : ℝ) * (⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋ : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ by dsimp only [h]; push_cast; congr 1; ring
    rw [hsum]; exact hX₀ X hX θ
  obtain ⟨c, hc, hbound⟩ := card_le_two_mul_pow_of_re_expSum_lower_bound hgrowth hexp
  refine ⟨c, hc, fun N hN A hA havoid ↦ hbound N hN A hA fun a ha a' ha' hne n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : intValPoly Q hQint 0 = 0 := by
      have hq0 : (intValPoly Q hQint 0 : ℚ) = 0 := by rw [intValPoly_cast_rat]; simpa using hQ0
      exact_mod_cast hq0
    simpa [h, h0] using sub_ne_zero.mpr hne
  · exact havoid a ha a' ha' hne n hn

/-! ### Section 4: Intended-Domain Non-Vacuity Witnesses (`main.tex:74`) -/

private lemma irrational_sqrt_two_add_one : Irrational (Real.sqrt 2 + 1) := by
  simpa using irrational_sqrt_two.add_ratCast 1

private lemma irrational_sqrt_two_add_one_sq : Irrational ((Real.sqrt 2 + 1) ^ 2) := by
  have heq : (Real.sqrt 2 + 1) ^ 2 = ((2 : ℚ) : ℝ) * Real.sqrt 2 + ((3 : ℚ) : ℝ) := by
    push_cast
    linear_combination Real.sq_sqrt zero_le_two
  rw [heq]
  exact (irrational_sqrt_two.ratCast_mul (by norm_num)).add_ratCast 3

private lemma isNonLiouville_sqrt_two_add_one : IsNonLiouville (Real.sqrt 2 + 1) := by
  refine isNonLiouville_of_isAlgebraic
    ⟨Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 1, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.eval 0) h0
    simp at hc
  · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have h2 : algebraMap ℚ ℝ 2 = 2 := by simp
    have h1 : algebraMap ℚ ℝ 1 = 1 := by simp
    rw [h2, h1]
    linear_combination Real.sq_sqrt zero_le_two

private lemma isNonLiouville_sqrt_two_add_one_sq : IsNonLiouville ((Real.sqrt 2 + 1) ^ 2) := by
  refine isNonLiouville_of_isAlgebraic
    ⟨Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X + Polynomial.C 1, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.eval 0) h0
    simp at hc
  · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have h6 : algebraMap ℚ ℝ 6 = 6 := by simp
    have h1 : algebraMap ℚ ℝ 1 = 1 := by simp
    rw [h6, h1]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linear_combination (Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 2) * hsq

/-- Non-vacuity witness for **Theorem 1.1** (`mainthm1`, `main.tex:74`): $\beta = \sqrt{2} + 1$
satisfies all hypotheses of `card_avoids_bracket_quad_le`, yielding $|A| \le 2 N^{1 - c}$ for sets
avoiding $n \lfloor (\sqrt{2} + 1) n \rfloor$. -/
theorem witness_sqrt_two_add_one_mainthm1 :
    let β : ℝ := Real.sqrt 2 + 1
    Irrational β ∧ IsNonLiouville β ∧ Irrational (β ^ 2) ∧ IsNonLiouville (β ^ 2) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
        A ⊆ Finset.Icc 1 (N : ℤ) →
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, 1 ≤ n → a - a' ≠ (n : ℤ) * ⌊β * (n : ℝ)⌋) →
        (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  refine ⟨irrational_sqrt_two_add_one, isNonLiouville_sqrt_two_add_one,
    irrational_sqrt_two_add_one_sq, isNonLiouville_sqrt_two_add_one_sq, ?_⟩
  exact card_avoids_bracket_quad_le irrational_sqrt_two_add_one isNonLiouville_sqrt_two_add_one
    irrational_sqrt_two_add_one_sq isNonLiouville_sqrt_two_add_one_sq

/-- Non-vacuity witness for **Theorem 1.2 (Case 1)** (`polythm`, `main.tex:85-87`):
$\ell = 1$, $Q(n) = n$, $R(n) = (\sqrt{2} + 1) n$ satisfy all hypotheses of
`card_avoids_bracket_poly_le`. -/
theorem witness_polythm_case1 :
    let ℓ : ℤ := 1
    let Q : Polynomial ℚ := Polynomial.X
    let R : Polynomial ℝ := Polynomial.C (Real.sqrt 2 + 1) * Polynomial.X
    ∃ (hQint : IsIntValuedPoly Q),
      NonLiouvillePoly R ∧ NotRatPoly R ∧
      NonLiouvillePoly (R ^ 2) ∧ NotRatPoly (R ^ 2) ∧
      1 ≤ Q.natDegree ∧ 1 ≤ R.natDegree ∧ Q.eval 0 = 0 ∧ R.eval 0 = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
        A ⊆ Finset.Icc 1 (N : ℤ) →
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, 1 ≤ n →
          a - a' ≠ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋) →
        (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  intro ℓ Q R
  have hQint : IsIntValuedPoly Q := (isIntValuedPoly_iff Q).mpr fun n ↦ ⟨n, by simp [Q]⟩
  have hnl0 : ¬ Liouville ((0 : ℚ) : ℝ) :=
    (isNonLiouville_iff_not_liouville _).mp (isNonLiouville_rat 0)
  have hnl0' : ¬ Liouville (0 : ℝ) := by simpa using hnl0
  have hR_nl : NonLiouvillePoly R := by
    rw [nonLiouvillePoly_iff]; intro k
    rcases eq_or_ne k 1 with rfl | hk
    · simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      exact (isNonLiouville_iff_not_liouville _).mp isNonLiouville_sqrt_two_add_one
    · simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm, mul_zero]
      exact hnl0'
  have hR_not_rat : NotRatPoly R := by
    rw [notRatPoly_iff_exists_irrational_coeff]
    refine ⟨1, ?_⟩
    simpa [R] using irrational_sqrt_two_add_one
  have hR2_eq : R ^ 2 = Polynomial.C ((Real.sqrt 2 + 1) ^ 2) * Polynomial.X ^ 2 := by
    dsimp only [R]; rw [mul_pow, ← Polynomial.C_pow]
  have hR2_nl : NonLiouvillePoly (R ^ 2) := by
    rw [nonLiouvillePoly_iff, hR2_eq]; intro k
    rcases eq_or_ne k 2 with rfl | hk
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      exact (isNonLiouville_iff_not_liouville _).mp isNonLiouville_sqrt_two_add_one_sq
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, mul_zero]
      exact hnl0'
  have hR2_not_rat : NotRatPoly (R ^ 2) := by
    rw [notRatPoly_iff_exists_irrational_coeff]
    have hc2 : (R ^ 2).coeff 2 = (Real.sqrt 2 + 1) ^ 2 := by
      rw [hR2_eq]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
    exact ⟨2, hc2.symm ▸ irrational_sqrt_two_add_one_sq⟩
  have hQdeg : 1 ≤ Q.natDegree := by simp [Q]
  have hRdeg : 1 ≤ R.natDegree := by
    rw [Polynomial.natDegree_C_mul irrational_sqrt_two_add_one.ne_zero]; simp
  have hQ0 : Q.eval 0 = 0 := by simp [Q]
  have hR0 : R.eval 0 = 0 := by simp [R]
  refine ⟨hQint, hR_nl, hR_not_rat, hR2_nl, hR2_not_rat, hQdeg, hRdeg, hQ0, hR0, ?_⟩
  exact card_avoids_bracket_poly_le (ℓ := ℓ) hQint hR_nl hR_not_rat hR2_nl hR2_not_rat
    hQdeg hRdeg hQ0 hR0

/-- Non-vacuity witness for **Theorem 1.2 (Case 2)** (`polythm`, `main.tex:88-89`):
$\ell = 0$, $Q(n) = n^2$, $R(n) = \sqrt{2} n$ satisfy all hypotheses of
`card_avoids_bracket_poly_sq_rat_le`. -/
theorem witness_polythm_case2 :
    let ℓ : ℤ := 0
    let Q : Polynomial ℚ := Polynomial.X ^ 2
    let R : Polynomial ℝ := Polynomial.C (Real.sqrt 2) * Polynomial.X
    ∃ (hQint : IsIntValuedPoly Q),
      NonLiouvillePoly R ∧ NotRatPoly R ∧ IsRatPoly (R ^ 2) ∧
      (¬ ∃ β : ℝ, R = Polynomial.C β * Q.map (algebraMap ℚ ℝ)) ∧
      1 ≤ Q.natDegree ∧ 1 ≤ R.natDegree ∧ Q.eval 0 = 0 ∧ R.eval 0 = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ,
        A ⊆ Finset.Icc 1 (N : ℤ) →
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ n : ℕ, 1 ≤ n →
          a - a' ≠ intValPoly Q hQint (n : ℤ) * ⌊R.eval (n : ℝ) + (ℓ : ℝ)⌋) →
        (A.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - c) := by
  intro ℓ Q R
  have hQint : IsIntValuedPoly Q := (isIntValuedPoly_iff Q).mpr fun n ↦ ⟨n ^ 2, by simp [Q]⟩
  have hnl0 : ¬ Liouville ((0 : ℚ) : ℝ) :=
    (isNonLiouville_iff_not_liouville _).mp (isNonLiouville_rat 0)
  have hnl0' : ¬ Liouville (0 : ℝ) := by simpa using hnl0
  have hnl_sqrt2 : IsNonLiouville (Real.sqrt 2) :=
    isNonLiouville_of_sq_rat ⟨2, by simp⟩
  have hR_nl : NonLiouvillePoly R := by
    rw [nonLiouvillePoly_iff]; intro k
    rcases eq_or_ne k 1 with rfl | hk
    · simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      exact (isNonLiouville_iff_not_liouville _).mp hnl_sqrt2
    · simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm, mul_zero]
      exact hnl0'
  have hR_not_rat : NotRatPoly R := by
    rw [notRatPoly_iff_exists_irrational_coeff]
    refine ⟨1, ?_⟩
    simpa [R] using irrational_sqrt_two
  have hR2_rat : IsRatPoly (R ^ 2) := by
    rw [isRatPoly_iff]
    refine ⟨Polynomial.C 2 * Polynomial.X ^ 2, ?_⟩
    have hR2_eq : R ^ 2 = Polynomial.C 2 * Polynomial.X ^ 2 := by
      dsimp only [R]; rw [mul_pow, ← Polynomial.C_pow, Real.sq_sqrt zero_le_two]
    rw [hR2_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    norm_num
  have hnonmult : ¬ ∃ β : ℝ, R = Polynomial.C β * Q.map (algebraMap ℚ ℝ) := by
    rintro ⟨β, hβ⟩
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hβ
    simp [R, Q] at hc
  have hQdeg : 1 ≤ Q.natDegree := by simp [Q]
  have hRdeg : 1 ≤ R.natDegree := by
    rw [Polynomial.natDegree_C_mul irrational_sqrt_two.ne_zero]; simp
  have hQ0 : Q.eval 0 = 0 := by simp [Q]
  have hR0 : R.eval 0 = 0 := by simp [R]
  refine ⟨hQint, hR_nl, hR_not_rat, hR2_rat, hnonmult, hQdeg, hRdeg, hQ0, hR0, ?_⟩
  exact card_avoids_bracket_poly_sq_rat_le (ℓ := ℓ) hQint hR_nl hR_not_rat hR2_rat hnonmult
    hQdeg hRdeg hQ0 hR0

end Papers.arxiv_2608_30078
