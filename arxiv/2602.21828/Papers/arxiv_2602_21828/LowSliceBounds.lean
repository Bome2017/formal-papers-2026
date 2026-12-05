module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Avital, Aryeh Kontorovich, George
   Salafatinos, "TV over Bernoulli products: the small parameter regime", arXiv:2602.21828 (v1),
   https://arxiv.org/abs/2602.21828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21828.TinyRegime

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Slice and $\ell_1$ Bounds for Bernoulli Products in the Small Parameter Regime

This module formalizes the threshold constants and low-slice discrepancy bounds in the small
parameter regime $p_i, q_i \le \lambda_n := \frac{1}{2n}$ ($n \ge 2$), in Lean with standard
axioms.

Along the straight-line homotopy $u(t) = q + t(p - q)$, applying the Fundamental Theorem of
Calculus to $P_\emptyset(u(t))$ and $P_{\{k\}}(u(t))$ yields the $0$-slice bound
$\Delta_0 \le (2 - 1 / n) \Delta_1$; rewriting singleton and doubleton discrepancies in odds
coordinates $o_i(y) = y_i / (1 - y_i)$ yields the $2$-slice bound
$\Delta_2 \le \frac{3(n - 1)}{2(2n - 1)} \Delta_1$; and applying the Mean Value Theorem to
$P_{\{j\}}(u(t))$ yields the $\ell_1$ control inequality
$\|p - q\|_1 \le K(n)\,\Delta_1$ and injectivity of the $1$-slice discrepancy on
$[0, \lambda_n]^n$.

## Main declarations

* `Papers.arxiv_2602_21828.smallThreshold`, `Papers.arxiv_2602_21828.smallOddsBound`,
  `Papers.arxiv_2602_21828.l1ControlFactor`:
  the small-regime threshold $\lambda_n = \frac{1}{2n}$, maximal odds bound
  $\beta_n = \frac{\lambda_n}{1 - \lambda_n} = \frac{1}{2n - 1}$, and $\ell_1$ control factor
  $K(n) = \frac{2n - 1}{n (1 - \lambda_n)^{n - 1}}$.
* `Papers.arxiv_2602_21828.sliceDiscrepancy_zero_le_div_mul_of_small`,
  `Papers.arxiv_2602_21828.sliceDiscrepancy_zero_le_of_small`:
  the $0$-slice bound $\Delta_0(p, q) \le \frac{2n - 1}{n} \Delta_1(p, q) =
  (2 - 1 / n) \Delta_1(p, q)$.
* `Papers.arxiv_2602_21828.sliceDiscrepancy_two_le_of_small`:
  the $2$-slice bound $\Delta_2(p, q) \le \frac{3(n - 1)}{2(2n - 1)} \Delta_1(p, q)$.
* `Papers.arxiv_2602_21828.sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one`,
  `Papers.arxiv_2602_21828.norm_toLp_one_sub_le_l1ControlFactor_mul_sliceDiscrepancy_one`,
  `Papers.arxiv_2602_21828.eq_of_sliceDiscrepancy_one_eq_zero`:
  control of $\ell_1$ parameter distance by $\Delta_1(p, q)$ and identifiability
  $\Delta_1(p, q) = 0 \implies p = q$ on $[0, \lambda_n]^n$.

## Source correspondence

In `arxiv.tex`, Section 4:
* `\eqref{eq:small_regime_domain}`, `\eqref{eq:beta_def}`:
  `smallThreshold`, `smallOddsBound`, and their algebraic identities and positivity lemmas.
* Theorem 4.1:
  `sliceDiscrepancy_zero_le_div_mul_of_small`, `sliceDiscrepancy_zero_le_of_small`.
* Theorem 4.2:
  `sliceDiscrepancy_two_le_of_small`.
* Lemma 4.3:
  `l1ControlFactor`, `sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one`,
  `norm_toLp_one_sub_le_l1ControlFactor_mul_sliceDiscrepancy_one`,
  `eq_of_sliceDiscrepancy_one_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21828

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators

/-! ### Small-regime threshold, odds bound, and $\ell_1$ control factor -/

/-- Small-regime coordinate threshold $\lambda_n := \frac{1}{2n}$. -/
noncomputable def smallThreshold (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ))

/-- Definitional expansion of `smallThreshold`. -/
theorem smallThreshold_def (n : ℕ) :
    smallThreshold n = 1 / (2 * (n : ℝ)) := by rfl

/-- Positivity $0 < \lambda_n$ for $n \ge 1$. -/
theorem smallThreshold_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < smallThreshold n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [smallThreshold_def]
  positivity

/-- Upper bound $\lambda_n < 1$ for $n \ge 1$. -/
theorem smallThreshold_lt_one {n : ℕ} (hn : 1 ≤ n) :
    smallThreshold n < 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [smallThreshold_def, div_lt_one (by linarith)]
  linarith

/-- Positivity $0 < 1 - \lambda_n$ for $n \ge 1$. -/
theorem one_sub_smallThreshold_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - smallThreshold n :=
  sub_pos.mpr (smallThreshold_lt_one hn)

/-- Closed form $1 - \lambda_n = \frac{2n - 1}{2n}$ for $n \ge 1$. -/
theorem one_sub_smallThreshold_eq {n : ℕ} (hn : 1 ≤ n) :
    1 - smallThreshold n = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [smallThreshold_def]
  field_simp

/-- Maximal small-regime odds bound
$\beta_n := \frac{1}{2n - 1} = \frac{\lambda_n}{1 - \lambda_n}$. -/
noncomputable def smallOddsBound (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ) - 1)

/-- Definitional expansion of `smallOddsBound`. -/
theorem smallOddsBound_def (n : ℕ) :
    smallOddsBound n = 1 / (2 * (n : ℝ) - 1) := by rfl

/-- Odds ratio identity $\beta_n = \frac{\lambda_n}{1 - \lambda_n}$ for $n \ge 1$. -/
theorem smallOddsBound_eq_div {n : ℕ} (hn : 1 ≤ n) :
    smallOddsBound n = smallThreshold n / (1 - smallThreshold n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hden2 : (2 * (n : ℝ)) ≠ 0 := by linarith
  rw [smallOddsBound_def, one_sub_smallThreshold_eq hn, smallThreshold_def]
  field_simp

/-- Positivity $0 < \beta_n$ for $n \ge 1$. -/
theorem smallOddsBound_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < smallOddsBound n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  rw [smallOddsBound_def]
  positivity

private lemma div_one_sub_le_smallOddsBound_of_le {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu : u ≤ smallThreshold n) (hv : v ≤ smallThreshold n) :
    u / (1 - v) ≤ smallOddsBound n := by
  have h1_lam : 0 < 1 - smallThreshold n := one_sub_smallThreshold_pos hn
  have h1v : 1 - smallThreshold n ≤ 1 - v := sub_le_sub_left hv 1
  have hv_pos : 0 < 1 - v := h1_lam.trans_le h1v
  calc u / (1 - v)
      ≤ smallThreshold n / (1 - v) := div_le_div_of_nonneg_right hu hv_pos.le
    _ ≤ smallThreshold n / (1 - smallThreshold n) :=
        div_le_div_of_nonneg_left (smallThreshold_pos hn).le h1_lam h1v
    _ = smallOddsBound n := (smallOddsBound_eq_div hn).symm

/-- Odds monotonicity bound $\frac{u}{1 - u} \le \beta_n$ for $u \in [0, 1]$ with $u \le \lambda_n$
($n \ge 1$). -/
theorem div_one_sub_le_smallOddsBound {n : ℕ} (hn : 1 ≤ n) {u : unitInterval}
    (hu : (u : ℝ) ≤ smallThreshold n) :
    (u : ℝ) / (1 - (u : ℝ)) ≤ smallOddsBound n :=
  div_one_sub_le_smallOddsBound_of_le hn hu hu

/-- Off-diagonal absorption product $\beta_n (n - 1) = \frac{n - 1}{2n - 1}$. -/
theorem smallOddsBound_mul_sub_one (n : ℕ) :
    smallOddsBound n * ((n : ℝ) - 1) = ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
  rw [smallOddsBound_def, one_div_mul_eq_div]

/-- Absorption remainder $1 - \beta_n (n - 1) = \frac{n}{2n - 1}$ for $n \ge 1$. -/
theorem one_sub_smallOddsBound_mul {n : ℕ} (hn : 1 ≤ n) :
    1 - smallOddsBound n * ((n : ℝ) - 1) = (n : ℝ) / (2 * (n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  rw [smallOddsBound_mul_sub_one, one_sub_div hden]
  congr 1
  ring

/-- $\ell_1$-versus-$\Delta_1$ control constant
$K(n) := \frac{2n - 1}{n (1 - \lambda_n)^{n - 1}}$. -/
noncomputable def l1ControlFactor (n : ℕ) : ℝ :=
  (2 * (n : ℝ) - 1) / ((n : ℝ) * (1 - smallThreshold n) ^ (n - 1))

/-- Definitional expansion of `l1ControlFactor`. -/
theorem l1ControlFactor_def (n : ℕ) :
    l1ControlFactor n = (2 * (n : ℝ) - 1) / ((n : ℝ) * (1 - smallThreshold n) ^ (n - 1)) := by
  rfl

/-- Positivity $0 < K(n)$ for $n \ge 1$. -/
theorem l1ControlFactor_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < l1ControlFactor n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hden1 : 0 < 1 - smallThreshold n := one_sub_smallThreshold_pos hn
  rw [l1ControlFactor_def]
  positivity

/-! ### Finite-sum, product, and segment calculus helpers -/

private lemma sum_sum_erase_left {n : ℕ} (f : Fin n → ℝ) :
    ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, f m = ((n : ℝ) - 1) * ∑ m : Fin n, f m := by
  have hinner (k : Fin n) :
      ∑ m ∈ Finset.univ.erase k, f m = (∑ m : Fin n, f m) - f k :=
    Finset.sum_erase_eq_sub (Finset.mem_univ k)
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_sum_erase_right {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ k : Fin n, ∑ _m ∈ Finset.univ.erase k, f k = ((n : ℝ) - 1) * ∑ k : Fin n, f k := by
  have hcard (k : Fin n) : ((Finset.univ : Finset (Fin n)).erase k).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  simp_rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [← Finset.mul_sum]

private lemma sum_filter_lt_add_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun x ↦ x.1 < x.2),
        (f x.1 + f x.2) =
      ((n : ℝ) - 1) * ∑ i : Fin n, f i := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit :
      (∑ a : Fin n, ∑ b : Fin n, if a < b then f a + f b else 0) =
        (∑ a : Fin n, ∑ b : Fin n, if a < b then f a else 0) +
          (∑ a : Fin n, ∑ b : Fin n, if a < b then f b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  have hswap :
      (∑ a : Fin n, ∑ b : Fin n, if a < b then f b else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if b < a then f a else 0 := by
    rw [Finset.sum_comm]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  have hne :
      (∑ a : Fin n,
        ((∑ b : Fin n, if a < b then f a else 0) +
          (∑ b : Fin n, if b < a then f a else 0))) =
        ∑ a : Fin n, ∑ _b ∈ Finset.univ.erase a, f a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hite :
        (∑ b : Fin n, ((if a < b then f a else 0) + (if b < a then f a else 0))) =
          ∑ b : Fin n, if b ∈ Finset.univ.erase a then f a else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases lt_trichotomy a b with hab | rfl | hba
      · simp [hab, hab.asymm, hab.ne']
      · simp
      · simp [hba, hba.asymm, hba.ne]
    rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hne]
  exact sum_sum_erase_right hn f

private lemma card_filter_lt_eq {n : ℕ} (hn : 1 ≤ n) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter (fun x ↦ x.1 < x.2)).card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hsum := sum_filter_lt_add_eq hn (fun _ : Fin n ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private lemma one_sub_smallThreshold_pow_le_prod_erase {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → ℝ} {j : Fin n} (hu : ∀ l ∈ Finset.univ.erase j, u l ≤ smallThreshold n) :
    (1 - smallThreshold n) ^ (n - 1) ≤ ∏ l ∈ Finset.univ.erase j, (1 - u l) := by
  have hcard : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (one_sub_smallThreshold_pos hn).le)
    fun l hl ↦ sub_le_sub_left (hu l hl) 1

private def seg {n : ℕ} (p q : Fin n → unitInterval) (t : ℝ) (j : Fin n) : ℝ :=
  (q j : ℝ) + t * ((p j : ℝ) - (q j : ℝ))

private lemma seg_zero {n : ℕ} (p q : Fin n → unitInterval) (j : Fin n) :
    seg p q 0 j = (q j : ℝ) := by
  simp [seg]

private lemma seg_one {n : ℕ} (p q : Fin n → unitInterval) (j : Fin n) :
    seg p q 1 j = (p j : ℝ) := by
  simp [seg]

private lemma seg_nonneg {n : ℕ} {p q : Fin n → unitInterval} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) :
    0 ≤ seg p q t j := by
  have hconv : seg p q t j = (1 - t) * (q j : ℝ) + t * (p j : ℝ) := by
    simp [seg]; ring
  rw [hconv]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (q j).2.1)
    (mul_nonneg ht.1 (p j).2.1)

private lemma seg_le_of_le {n : ℕ} {p q : Fin n → unitInterval} {c t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {j : Fin n} (hp : (p j : ℝ) ≤ c) (hq : (q j : ℝ) ≤ c) :
    seg p q t j ≤ c := by
  have hconv : seg p q t j = (1 - t) * (q j : ℝ) + t * (p j : ℝ) := by
    simp [seg]; ring
  rw [hconv]
  nlinarith [sub_nonneg.mpr ht.2, ht.1]

private lemma continuous_seg {n : ℕ} (p q : Fin n → unitInterval) (j : Fin n) :
    Continuous (fun t ↦ seg p q t j) := by
  unfold seg
  fun_prop

private lemma hasDerivAt_seg {n : ℕ} (p q : Fin n → unitInterval) (t : ℝ) (j : Fin n) :
    HasDerivAt (fun s ↦ seg p q s j) ((p j : ℝ) - (q j : ℝ)) t := by
  have h := (hasDerivAt_const t (q j : ℝ)).fun_add
    ((hasDerivAt_id t).mul_const ((p j : ℝ) - (q j : ℝ)))
  simpa [seg] using h

private lemma hasDerivAt_one_sub_seg {n : ℕ} (p q : Fin n → unitInterval) (t : ℝ) (j : Fin n) :
    HasDerivAt (fun s ↦ 1 - seg p q s j) (-((p j : ℝ) - (q j : ℝ))) t := by
  simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_seg p q t j)

private lemma hasDerivAt_empty_seg {n : ℕ} (p q : Fin n → unitInterval) (t : ℝ) :
    HasDerivAt (fun s ↦ ∏ j : Fin n, (1 - seg p q s j))
      (-(∑ k : Fin n,
        ((p k : ℝ) - (q k : ℝ)) * ∏ j ∈ Finset.univ.erase k, (1 - seg p q t j))) t := by
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    fun j _ ↦ hasDerivAt_one_sub_seg p q t j
  convert hprod using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_singleton_seg {n : ℕ} (p q : Fin n → unitInterval) (k : Fin n) (t : ℝ) :
    HasDerivAt
      (fun s ↦ seg p q s k * ∏ j ∈ Finset.univ.erase k, (1 - seg p q s j))
      (((p k : ℝ) - (q k : ℝ)) * (∏ j ∈ Finset.univ.erase k, (1 - seg p q t j)) -
        ∑ m ∈ Finset.univ.erase k,
          ((p m : ℝ) - (q m : ℝ)) *
            (seg p q t k * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j))) t := by
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)).erase k)
    fun j _ ↦ hasDerivAt_one_sub_seg p q t j
  have hmul := (hasDerivAt_seg p q t k).mul hprod
  convert hmul using 1
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [smul_eq_mul]
  ring

/-! ### Theorem 4.1: Bound on $\Delta_0$ via the Fundamental Theorem of Calculus -/

private noncomputable def segLeaveOneOutInt {n : ℕ} (p q : Fin n → unitInterval) (k : Fin n) :
    ℝ :=
  ((p k : ℝ) - (q k : ℝ)) * ∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.univ.erase k, (1 - seg p q t j)

private lemma continuous_prod_one_sub_seg {n : ℕ} (p q : Fin n → unitInterval)
    (s : Finset (Fin n)) :
    Continuous (fun t ↦ ∏ j ∈ s, (1 - seg p q t j)) := by
  refine continuous_finsetProd s fun j _ ↦ ?_
  exact continuous_const.sub (continuous_seg p q j)

private lemma atomDiscrepancy_empty_eq_neg_sum {n : ℕ} (p q : Fin n → unitInterval) :
    atomDiscrepancy p q ∅ = -∑ k : Fin n, segLeaveOneOutInt p q k := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∏ j : Fin n, (1 - seg p q s j))
        (-(∑ k : Fin n,
          ((p k : ℝ) - (q k : ℝ)) * ∏ j ∈ Finset.univ.erase k, (1 - seg p q t j))) t :=
    fun t _ ↦ hasDerivAt_empty_seg p q t
  have hcont : Continuous (fun t ↦ -(∑ k : Fin n,
      ((p k : ℝ) - (q k : ℝ)) * ∏ j ∈ Finset.univ.erase k, (1 - seg p q t j))) := by
    refine Continuous.neg (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    exact continuous_const.mul (continuous_prod_one_sub_seg p q (Finset.univ.erase k))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hsub : (∏ j : Fin n, (1 - seg p q 1 j)) - ∏ j : Fin n, (1 - seg p q 0 j) =
      atomDiscrepancy p q ∅ := by
    simp only [seg_one, seg_zero, atomDiscrepancy_def, atomMass_empty]
  rw [hsub] at hftc
  have hint :
      (∫ t in (0 : ℝ)..1, -(∑ k : Fin n,
        ((p k : ℝ) - (q k : ℝ)) * ∏ j ∈ Finset.univ.erase k, (1 - seg p q t j))) =
        -∑ k : Fin n, segLeaveOneOutInt p q k := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, segLeaveOneOutInt]
    · intro k _
      exact (continuous_const.mul
        (continuous_prod_one_sub_seg p q (Finset.univ.erase k))).intervalIntegrable 0 1
  exact hftc.symm.trans hint

private lemma segLeaveOneOutInt_eq_atomDiscrepancy_add {n : ℕ} (p q : Fin n → unitInterval)
    (k : Fin n) :
    segLeaveOneOutInt p q k =
      atomDiscrepancy p q {k} +
        ∑ m ∈ Finset.univ.erase k,
          ((p m : ℝ) - (q m : ℝ)) *
            ∫ t in (0 : ℝ)..1,
              seg p q t k * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j) := by
  let f1 : ℝ → ℝ := fun t ↦
    ((p k : ℝ) - (q k : ℝ)) * ∏ j ∈ Finset.univ.erase k, (1 - seg p q t j)
  let f2 : Fin n → ℝ → ℝ := fun m t ↦
    ((p m : ℝ) - (q m : ℝ)) *
      (seg p q t k * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j))
  have hf1_cont : Continuous f1 :=
    continuous_const.mul (continuous_prod_one_sub_seg p q (Finset.univ.erase k))
  have hf2_cont (m : Fin n) : Continuous (f2 m) :=
    continuous_const.mul ((continuous_seg p q k).mul
      (continuous_prod_one_sub_seg p q ((Finset.univ.erase k).erase m)))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ seg p q s k * ∏ j ∈ Finset.univ.erase k, (1 - seg p q s j))
        (f1 t - ∑ m ∈ Finset.univ.erase k, f2 m t) t :=
    fun t _ ↦ hasDerivAt_singleton_seg p q k t
  have hcont : Continuous (fun t ↦ f1 t - ∑ m ∈ Finset.univ.erase k, f2 m t) :=
    hf1_cont.sub (continuous_finsetSum _ fun m _ ↦ hf2_cont m)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hsub :
      (seg p q 1 k * ∏ j ∈ Finset.univ.erase k, (1 - seg p q 1 j)) -
        (seg p q 0 k * ∏ j ∈ Finset.univ.erase k, (1 - seg p q 0 j)) =
      atomDiscrepancy p q {k} := by
    simp only [seg_one, seg_zero, atomDiscrepancy_def, atomMass_singleton, leaveOneOutZeroMass_def]
  rw [hsub] at hftc
  have hint_sub :
      (∫ t in (0 : ℝ)..1, (f1 t - ∑ m ∈ Finset.univ.erase k, f2 m t)) =
        segLeaveOneOutInt p q k -
          ∑ m ∈ Finset.univ.erase k,
            ((p m : ℝ) - (q m : ℝ)) *
              ∫ t in (0 : ℝ)..1,
                seg p q t k * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j) := by
    rw [intervalIntegral.integral_sub (hf1_cont.intervalIntegrable 0 1)
      ((continuous_finsetSum _ fun m _ ↦ hf2_cont m).intervalIntegrable 0 1)]
    congr 1
    · rw [intervalIntegral.integral_const_mul, segLeaveOneOutInt]
    · rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · intro m _
        exact (hf2_cont m).intervalIntegrable 0 1
  linarith

private lemma abs_cross_integral_le {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    {k m : Fin n} (hm : m ∈ Finset.univ.erase k) :
    |((p m : ℝ) - (q m : ℝ)) *
        ∫ t in (0 : ℝ)..1,
          seg p q t k * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j)| ≤
      smallOddsBound n * |segLeaveOneOutInt p q m| := by
  have hkm : k ≠ m := (Finset.mem_erase.mp hm).1.symm
  have hk_mem : k ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩
  let fCross : ℝ → ℝ := fun t ↦
    seg p q t k * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j)
  let fMain : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.univ.erase m, (1 - seg p q t j)
  have hfCross_cont : Continuous fCross :=
    (continuous_seg p q k).mul (continuous_prod_one_sub_seg p q ((Finset.univ.erase k).erase m))
  have hfMain_cont : Continuous fMain := continuous_prod_one_sub_seg p q (Finset.univ.erase m)
  have hfCross_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fCross t := by
    intro t ht
    refine mul_nonneg (seg_nonneg ht k) (Finset.prod_nonneg fun j _ ↦ ?_)
    exact sub_nonneg.mpr (seg_le_of_le ht (p j).2.2 (q j).2.2)
  have hfMain_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fMain t := by
    intro t ht
    refine Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (seg_le_of_le ht (p j).2.2 (q j).2.2)
  have hI_cross_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, fCross t :=
    intervalIntegral.integral_nonneg zero_le_one hfCross_nonneg
  have hI_main_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, fMain t :=
    intervalIntegral.integral_nonneg zero_le_one hfMain_nonneg
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, fCross t ≤ smallOddsBound n * fMain t := by
    intro t ht
    have huk0 : 0 ≤ seg p q t k := seg_nonneg ht k
    have huk_le : seg p q t k ≤ smallThreshold n := seg_le_of_le ht (hp k) (hq k)
    have h1uk_pos : 0 < 1 - seg p q t k :=
      (one_sub_smallThreshold_pos hn).trans_le (sub_le_sub_left huk_le 1)
    have hodds : seg p q t k ≤ smallOddsBound n * (1 - seg p q t k) := by
      have hdiv := div_one_sub_le_smallOddsBound_of_le hn huk_le huk_le
      exact (div_le_iff₀ h1uk_pos).mp hdiv
    have hprod_nonneg : 0 ≤ ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j) :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (seg_le_of_le ht (p j).2.2 (q j).2.2)
    have herase_prod :
        (1 - seg p q t k) * ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j) = fMain t := by
      have hcomm : (Finset.univ.erase k).erase m = (Finset.univ.erase m).erase k := by
        ext j
        simp [and_comm]
      rw [hcomm]
      exact Finset.mul_prod_erase (Finset.univ.erase m) (fun j ↦ 1 - seg p q t j) hk_mem
    calc fCross t
        ≤ (smallOddsBound n * (1 - seg p q t k)) *
            ∏ j ∈ (Finset.univ.erase k).erase m, (1 - seg p q t j) :=
          mul_le_mul_of_nonneg_right hodds hprod_nonneg
      _ = smallOddsBound n * fMain t := by
          rw [mul_assoc, herase_prod]
  have hmono : (∫ t in (0 : ℝ)..1, fCross t) ≤ smallOddsBound n * ∫ t in (0 : ℝ)..1, fMain t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hfCross_cont.intervalIntegrable 0 1)
      ((continuous_const.mul hfMain_cont).intervalIntegrable 0 1) hpt
  rw [abs_mul, abs_of_nonneg hI_cross_nonneg, segLeaveOneOutInt, abs_mul,
    abs_of_nonneg hI_main_nonneg]
  calc |(p m : ℝ) - (q m : ℝ)| * ∫ t in (0 : ℝ)..1, fCross t
      ≤ |(p m : ℝ) - (q m : ℝ)| * (smallOddsBound n * ∫ t in (0 : ℝ)..1, fMain t) :=
        mul_le_mul_of_nonneg_left hmono (abs_nonneg _)
    _ = smallOddsBound n * (|(p m : ℝ) - (q m : ℝ)| * ∫ t in (0 : ℝ)..1, fMain t) := by
        ring

/-- **Theorem 4.1**, fractional form: in the small regime
$p_i, q_i \le \frac{1}{2n}$ ($n \ge 2$), $\Delta_0(p, q) \le \frac{2n - 1}{n} \Delta_1(p, q)$. -/
theorem sliceDiscrepancy_zero_le_div_mul_of_small {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    sliceDiscrepancy p q 0 ≤ ((2 * (n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 := by
  have hn1 : 1 ≤ n := by omega
  have hB_le (k : Fin n) :
      |segLeaveOneOutInt p q k| ≤
        |atomDiscrepancy p q {k}| +
          ∑ m ∈ Finset.univ.erase k, smallOddsBound n * |segLeaveOneOutInt p q m| := by
    rw [segLeaveOneOutInt_eq_atomDiscrepancy_add p q k]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m hm ↦ abs_cross_integral_le hn1 hp hq hm)))
  have hsum_B := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun k _ ↦ hB_le k
  rw [Finset.sum_add_distrib, ← sliceDiscrepancy_one] at hsum_B
  have hswap :
      (∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, smallOddsBound n * |segLeaveOneOutInt p q m|) =
        smallOddsBound n * ((n : ℝ) - 1) * ∑ m : Fin n, |segLeaveOneOutInt p q m| := by
    rw [sum_sum_erase_left (fun m ↦ smallOddsBound n * |segLeaveOneOutInt p q m|),
      ← Finset.mul_sum]
    ring
  rw [hswap] at hsum_B
  have hrem :
      ((n : ℝ) / (2 * (n : ℝ) - 1)) * ∑ k : Fin n, |segLeaveOneOutInt p q k| ≤
        sliceDiscrepancy p q 1 := by
    rw [← one_sub_smallOddsBound_mul hn1]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac_pos : 0 < (2 * (n : ℝ) - 1) / (n : ℝ) := div_pos h2n1_pos hn_pos
  have hsum_bound :
      ∑ k : Fin n, |segLeaveOneOutInt p q k| ≤
        ((2 * (n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 := by
    have hmul := mul_le_mul_of_nonneg_left hrem hfac_pos.le
    have hcancel :
        ((2 * (n : ℝ) - 1) / (n : ℝ)) *
            (((n : ℝ) / (2 * (n : ℝ) - 1)) * ∑ k : Fin n, |segLeaveOneOutInt p q k|) =
          ∑ k : Fin n, |segLeaveOneOutInt p q k| := by
      field_simp [hn_pos.ne', h2n1_pos.ne']
    linarith
  calc sliceDiscrepancy p q 0
      = |atomDiscrepancy p q ∅| := sliceDiscrepancy_zero p q
    _ = |-∑ k : Fin n, segLeaveOneOutInt p q k| := by rw [atomDiscrepancy_empty_eq_neg_sum]
    _ = |∑ k : Fin n, segLeaveOneOutInt p q k| := abs_neg _
    _ ≤ ∑ k : Fin n, |segLeaveOneOutInt p q k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((2 * (n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1 := hsum_bound

/-- **Theorem 4.1**: in the small regime
$p_i, q_i \le \frac{1}{2n}$ ($n \ge 2$), $\Delta_0(p, q) \le (2 - 1 / n) \Delta_1(p, q)$. -/
theorem sliceDiscrepancy_zero_le_of_small {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    sliceDiscrepancy p q 0 ≤ (2 - 1 / (n : ℝ)) * sliceDiscrepancy p q 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (2 * (n : ℝ) - 1) / (n : ℝ) = 2 - 1 / (n : ℝ) := by
    field_simp
  simpa only [hcoeff] using sliceDiscrepancy_zero_le_div_mul_of_small hn hp hq

/-! ### Theorem 4.2: Bound on $\Delta_2$ in odds coordinates -/

private noncomputable def oddsCoord {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) : ℝ :=
  (y i : ℝ) / (1 - (y i : ℝ))

private lemma oddsCoord_nonneg {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    0 ≤ oddsCoord y i :=
  div_nonneg (y i).2.1 (sub_nonneg.mpr (y i).2.2)

private lemma oddsCoord_le_smallOddsBound {n : ℕ} (hn : 1 ≤ n) {y : Fin n → unitInterval}
    (hy : ∀ i : Fin n, (y i : ℝ) ≤ smallThreshold n) (i : Fin n) :
    oddsCoord y i ≤ smallOddsBound n :=
  div_one_sub_le_smallOddsBound hn (hy i)

private lemma atomMass_singleton_eq_empty_mul_odds {n : ℕ} {y : Fin n → unitInterval} {a : Fin n}
    (hy : (y a : ℝ) < 1) :
    atomMass y {a} = atomMass y ∅ * oddsCoord y a := by
  have h := atomMass_eq_empty_mul_prod_odds (y := y) (S := {a}) fun i hi ↦ by
    rwa [Finset.mem_singleton.mp hi]
  simpa only [Finset.prod_singleton, oddsCoord] using h

private lemma atomMass_pair_eq_empty_mul_odds {n : ℕ} {y : Fin n → unitInterval} {a b : Fin n}
    (hab : a ≠ b) (hya : (y a : ℝ) < 1) (hyb : (y b : ℝ) < 1) :
    atomMass y {a, b} = atomMass y ∅ * (oddsCoord y a * oddsCoord y b) := by
  have h := atomMass_eq_empty_mul_prod_odds (y := y) (S := {a, b}) fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact hya
    · rwa [Finset.mem_singleton.mp hmem]
  simpa only [Finset.prod_pair hab, oddsCoord] using h

private noncomputable def pairAux {n : ℕ} (y : Fin n → unitInterval) (a b : Fin n) : ℝ :=
  smallOddsBound n * (atomMass y {a} + atomMass y {b}) - 2 * atomMass y {a, b}

private lemma pairAux_sub_eq_bilinear {n : ℕ} {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) < 1) (hq : ∀ i : Fin n, (q i : ℝ) < 1)
    {a b : Fin n} (hab : a ≠ b) :
    pairAux p a b - pairAux q a b =
      (smallOddsBound n - 2 * oddsCoord q b) * atomDiscrepancy p q {a} +
        (smallOddsBound n - 2 * oddsCoord p a) * atomDiscrepancy p q {b} +
        2 * oddsCoord p a * oddsCoord q b * atomDiscrepancy p q ∅ := by
  simp only [pairAux, atomDiscrepancy_def]
  rw [atomMass_singleton_eq_empty_mul_odds (hp a), atomMass_singleton_eq_empty_mul_odds (hp b),
    atomMass_singleton_eq_empty_mul_odds (hq a), atomMass_singleton_eq_empty_mul_odds (hq b),
    atomMass_pair_eq_empty_mul_odds hab (hp a) (hp b),
    atomMass_pair_eq_empty_mul_odds hab (hq a) (hq b)]
  ring

private lemma abs_smallOddsBound_sub_two_mul_le {n : ℕ} {o : ℝ} (ho0 : 0 ≤ o)
    (ho1 : o ≤ smallOddsBound n) :
    |smallOddsBound n - 2 * o| ≤ smallOddsBound n :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_pairAux_sub_le {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    {a b : Fin n} (hab : a ≠ b) :
    |pairAux p a b - pairAux q a b| ≤
      smallOddsBound n * |atomDiscrepancy p q {a}| +
        smallOddsBound n * |atomDiscrepancy p q {b}| +
        2 * smallOddsBound n ^ 2 * |atomDiscrepancy p q ∅| := by
  have hp_lt (i : Fin n) : (p i : ℝ) < 1 := (hp i).trans_lt (smallThreshold_lt_one hn)
  have hq_lt (i : Fin n) : (q i : ℝ) < 1 := (hq i).trans_lt (smallThreshold_lt_one hn)
  rw [pairAux_sub_eq_bilinear hp_lt hq_lt hab]
  have htri :
      |(smallOddsBound n - 2 * oddsCoord q b) * atomDiscrepancy p q {a} +
          (smallOddsBound n - 2 * oddsCoord p a) * atomDiscrepancy p q {b} +
          2 * oddsCoord p a * oddsCoord q b * atomDiscrepancy p q ∅| ≤
        |(smallOddsBound n - 2 * oddsCoord q b) * atomDiscrepancy p q {a}| +
          |(smallOddsBound n - 2 * oddsCoord p a) * atomDiscrepancy p q {b}| +
          |2 * oddsCoord p a * oddsCoord q b * atomDiscrepancy p q ∅| := by
    calc |((smallOddsBound n - 2 * oddsCoord q b) * atomDiscrepancy p q {a} +
            (smallOddsBound n - 2 * oddsCoord p a) * atomDiscrepancy p q {b}) +
            2 * oddsCoord p a * oddsCoord q b * atomDiscrepancy p q ∅|
        ≤ |(smallOddsBound n - 2 * oddsCoord q b) * atomDiscrepancy p q {a} +
            (smallOddsBound n - 2 * oddsCoord p a) * atomDiscrepancy p q {b}| +
            |2 * oddsCoord p a * oddsCoord q b * atomDiscrepancy p q ∅| := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  have hc1 : |smallOddsBound n - 2 * oddsCoord q b| ≤ smallOddsBound n :=
    abs_smallOddsBound_sub_two_mul_le (oddsCoord_nonneg q b) (oddsCoord_le_smallOddsBound hn hq b)
  have hc2 : |smallOddsBound n - 2 * oddsCoord p a| ≤ smallOddsBound n :=
    abs_smallOddsBound_sub_two_mul_le (oddsCoord_nonneg p a) (oddsCoord_le_smallOddsBound hn hp a)
  have hpa0 : 0 ≤ oddsCoord p a := oddsCoord_nonneg p a
  have hqb0 : 0 ≤ oddsCoord q b := oddsCoord_nonneg q b
  have hpa1 : oddsCoord p a ≤ smallOddsBound n := oddsCoord_le_smallOddsBound hn hp a
  have hqb1 : oddsCoord q b ≤ smallOddsBound n := oddsCoord_le_smallOddsBound hn hq b
  have hc3 : |2 * oddsCoord p a * oddsCoord q b| ≤ 2 * smallOddsBound n ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul hpa1 hqb1 hqb0 (smallOddsBound_pos hn).le]
  refine htri.trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right hc3 (abs_nonneg _))

private lemma abs_atomDiscrepancy_pair_le {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    {a b : Fin n} (hab : a ≠ b) :
    |atomDiscrepancy p q {a, b}| ≤
      (smallOddsBound n / 2) * (|atomDiscrepancy p q {a}| + |atomDiscrepancy p q {b}|) +
        (1 / 2 : ℝ) *
          (smallOddsBound n * |atomDiscrepancy p q {a}| +
            smallOddsBound n * |atomDiscrepancy p q {b}| +
            2 * smallOddsBound n ^ 2 * |atomDiscrepancy p q ∅|) := by
  have hid :
      atomDiscrepancy p q {a, b} =
        (smallOddsBound n / 2) * (atomDiscrepancy p q {a} + atomDiscrepancy p q {b}) -
          (1 / 2 : ℝ) * (pairAux p a b - pairAux q a b) := by
    simp only [pairAux, atomDiscrepancy_def]
    ring
  have hc_nonneg : 0 ≤ smallOddsBound n / 2 := div_nonneg (smallOddsBound_pos hn).le (by norm_num)
  have htri :
      |atomDiscrepancy p q {a, b}| ≤
        (smallOddsBound n / 2) * (|atomDiscrepancy p q {a}| + |atomDiscrepancy p q {b}|) +
          (1 / 2 : ℝ) * |pairAux p a b - pairAux q a b| := by
    rw [hid]
    calc |(smallOddsBound n / 2) * (atomDiscrepancy p q {a} + atomDiscrepancy p q {b}) -
            (1 / 2 : ℝ) * (pairAux p a b - pairAux q a b)|
        ≤ |(smallOddsBound n / 2) * (atomDiscrepancy p q {a} + atomDiscrepancy p q {b})| +
            |(1 / 2 : ℝ) * (pairAux p a b - pairAux q a b)| := abs_sub _ _
      _ = (smallOddsBound n / 2) * |atomDiscrepancy p q {a} + atomDiscrepancy p q {b}| +
            (1 / 2 : ℝ) * |pairAux p a b - pairAux q a b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc_nonneg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc_nonneg) le_rfl
  exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (abs_pairAux_sub_le hn hp hq hab) (by norm_num)))

/-- **Theorem 4.2**: in the small regime
$p_i, q_i \le \frac{1}{2n}$ ($n \ge 2$),
$\Delta_2(p, q) \le \frac{3(n - 1)}{2(2n - 1)} \Delta_1(p, q)$. -/
theorem sliceDiscrepancy_two_le_of_small {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    sliceDiscrepancy p q 2 ≤
      (3 * ((n : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1))) * sliceDiscrepancy p q 1 := by
  have hn1 : 1 ≤ n := by omega
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun x ↦ x.1 < x.2)
  have hpt : ∀ x ∈ pairs,
      |atomDiscrepancy p q {x.1, x.2}| ≤
        smallOddsBound n * (|atomDiscrepancy p q {x.1}| + |atomDiscrepancy p q {x.2}|) +
          smallOddsBound n ^ 2 * |atomDiscrepancy p q ∅| := by
    intro x hx
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    refine (abs_atomDiscrepancy_pair_le hn1 hp hq hlt.ne).trans_eq ?_
    ring
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_filter_lt_add_eq hn1 (fun i ↦ |atomDiscrepancy p q {i}|),
    ← sliceDiscrepancy_one, Finset.sum_const, nsmul_eq_mul, card_filter_lt_eq hn1,
    ← sliceDiscrepancy_zero] at hsum
  have hΔ0 := sliceDiscrepancy_zero_le_div_mul_of_small hn hp hq
  have hn1_sub : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hconst_nonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * smallOddsBound n ^ 2 := by
    positivity
  have hstep :
      sliceDiscrepancy p q 2 ≤
        smallOddsBound n * (((n : ℝ) - 1) * sliceDiscrepancy p q 1) +
          ((n : ℝ) * ((n : ℝ) - 1) / 2 * smallOddsBound n ^ 2) *
            (((2 * (n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1) := by
    rw [sliceDiscrepancy_two_eq_sum_lt]
    have hmul := mul_le_mul_of_nonneg_left hΔ0 hconst_nonneg
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n1_ne : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoeff :
      smallOddsBound n * (((n : ℝ) - 1) * sliceDiscrepancy p q 1) +
          ((n : ℝ) * ((n : ℝ) - 1) / 2 * smallOddsBound n ^ 2) *
            (((2 * (n : ℝ) - 1) / (n : ℝ)) * sliceDiscrepancy p q 1) =
        (3 * ((n : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1))) * sliceDiscrepancy p q 1 := by
    rw [smallOddsBound_def]
    field_simp [hn_ne, h2n1_ne]
    ring
  exact hstep.trans_eq hcoeff

/-! ### Lemma 4.3: $\ell_1$ control by $\Delta_1$ via the Mean Value Theorem -/

private lemma abs_coord_sub_le_of_small {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    (j : Fin n) :
    |(p j : ℝ) - (q j : ℝ)| ≤
      |atomDiscrepancy p q {j}| / (1 - smallThreshold n) ^ (n - 1) +
        smallOddsBound n * ∑ m ∈ Finset.univ.erase j, |(p m : ℝ) - (q m : ℝ)| := by
  let F : ℝ → ℝ := fun s ↦ seg p q s j * ∏ l ∈ Finset.univ.erase j, (1 - seg p q s l)
  let F' : ℝ → ℝ := fun s ↦
    ((p j : ℝ) - (q j : ℝ)) * (∏ l ∈ Finset.univ.erase j, (1 - seg p q s l)) -
      ∑ m ∈ Finset.univ.erase j,
        ((p m : ℝ) - (q m : ℝ)) *
          (seg p q s j * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q s l))
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    ((continuous_seg p q j).mul
      (continuous_prod_one_sub_seg p q (Finset.univ.erase j))).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t :=
    fun t _ ↦ hasDerivAt_singleton_seg p q j t
  obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hF_cont hF_deriv
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_mem.1.le, ht_mem.2.le⟩
  have hF_diff : (F 1 - F 0) / (1 - 0) = atomDiscrepancy p q {j} := by
    simp only [F, sub_zero, div_one, seg_one, seg_zero, atomDiscrepancy_def, atomMass_singleton,
      leaveOneOutZeroMass_def]
  rw [hF_diff] at ht_eq
  let P : ℝ := ∏ l ∈ Finset.univ.erase j, (1 - seg p q t l)
  have hu_le (i : Fin n) : seg p q t i ≤ smallThreshold n :=
    seg_le_of_le ht_icc (hp i) (hq i)
  have hu_nonneg (i : Fin n) : 0 ≤ seg p q t i := seg_nonneg ht_icc i
  have h1u_pos (i : Fin n) : 0 < 1 - seg p q t i :=
    (one_sub_smallThreshold_pos hn).trans_le (sub_le_sub_left (hu_le i) 1)
  have hP_lb : (1 - smallThreshold n) ^ (n - 1) ≤ P :=
    one_sub_smallThreshold_pow_le_prod_erase hn fun l _ ↦ hu_le l
  have hpow_pos : 0 < (1 - smallThreshold n) ^ (n - 1) := pow_pos (one_sub_smallThreshold_pos hn) _
  have hP_pos : 0 < P := hpow_pos.trans_le hP_lb
  have hrearr :
      ((p j : ℝ) - (q j : ℝ)) * P =
        atomDiscrepancy p q {j} +
          ∑ m ∈ Finset.univ.erase j,
            ((p m : ℝ) - (q m : ℝ)) *
              (seg p q t j * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l)) := by
    dsimp only [F', P] at ht_eq
    linarith
  have habs_mul :
      |(p j : ℝ) - (q j : ℝ)| * P ≤
        |atomDiscrepancy p q {j}| +
          ∑ m ∈ Finset.univ.erase j,
            |(p m : ℝ) - (q m : ℝ)| *
              (seg p q t j * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l)) := by
    rw [← abs_of_pos hP_pos, ← abs_mul, hrearr]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hprod_nonneg : 0 ≤ ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l) :=
      Finset.prod_nonneg fun l _ ↦ (h1u_pos l).le
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hu_nonneg j) hprod_nonneg)]
  have hdiv :
      |(p j : ℝ) - (q j : ℝ)| ≤
        |atomDiscrepancy p q {j}| / P +
          ∑ m ∈ Finset.univ.erase j,
            |(p m : ℝ) - (q m : ℝ)| *
              (seg p q t j * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l)) / P := by
    have := div_le_div_of_nonneg_right habs_mul hP_pos.le
    rwa [mul_div_cancel_right₀ _ hP_pos.ne', add_div, Finset.sum_div] at this
  have hterm1 : |atomDiscrepancy p q {j}| / P ≤
      |atomDiscrepancy p q {j}| / (1 - smallThreshold n) ^ (n - 1) :=
    div_le_div_of_nonneg_left (abs_nonneg _) hpow_pos hP_lb
  have hterm2 :
      (∑ m ∈ Finset.univ.erase j,
          |(p m : ℝ) - (q m : ℝ)| *
            (seg p q t j * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l)) / P) ≤
        smallOddsBound n * ∑ m ∈ Finset.univ.erase j, |(p m : ℝ) - (q m : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hP_split :
        P = (1 - seg p q t m) * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l) :=
      (Finset.mul_prod_erase (Finset.univ.erase j) (fun l ↦ 1 - seg p q t l) hm).symm
    have hrem_ne : (∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ (h1u_pos l).ne'
    have hcancel :
        |(p m : ℝ) - (q m : ℝ)| *
            (seg p q t j * ∏ l ∈ (Finset.univ.erase j).erase m, (1 - seg p q t l)) / P =
          (seg p q t j / (1 - seg p q t m)) * |(p m : ℝ) - (q m : ℝ)| := by
      rw [hP_split]
      field_simp [(h1u_pos m).ne', hrem_ne]
    rw [hcancel]
    exact mul_le_mul_of_nonneg_right
      (div_one_sub_le_smallOddsBound_of_le hn (hu_le j) (hu_le m)) (abs_nonneg _)
  exact hdiv.trans (add_le_add hterm1 hterm2)

/-- **Lemma 4.3**, coordinate-sum form: in the small regime
$p_i, q_i \le \frac{1}{2n}$ ($n \ge 2$),
$\sum_{i = 1}^n |p_i - q_i| \le K(n)\,\Delta_1(p, q)$. -/
theorem sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| ≤ l1ControlFactor n * sliceDiscrepancy p q 1 := by
  have hn1 : 1 ≤ n := by omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    fun j _ ↦ abs_coord_sub_le_of_small hn1 hp hq j
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← sliceDiscrepancy_one, ← Finset.mul_sum,
    sum_sum_erase_left (fun m ↦ |(p m : ℝ) - (q m : ℝ)|)] at hsum
  have hrem :
      ((n : ℝ) / (2 * (n : ℝ) - 1)) * ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| ≤
        sliceDiscrepancy p q 1 / (1 - smallThreshold n) ^ (n - 1) := by
    rw [← one_sub_smallOddsBound_mul hn1]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_ne : ((1 - smallThreshold n) ^ (n - 1)) ≠ 0 :=
    (pow_pos (one_sub_smallThreshold_pos hn1) _).ne'
  have hmul := mul_le_mul_of_nonneg_left hrem (div_pos h2n1_pos hn_pos).le
  have hlhs :
      ((2 * (n : ℝ) - 1) / (n : ℝ)) *
          (((n : ℝ) / (2 * (n : ℝ) - 1)) * ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)|) =
        ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by
    field_simp [hn_pos.ne', h2n1_pos.ne']
  have hrhs :
      ((2 * (n : ℝ) - 1) / (n : ℝ)) *
          (sliceDiscrepancy p q 1 / (1 - smallThreshold n) ^ (n - 1)) =
        l1ControlFactor n * sliceDiscrepancy p q 1 := by
    rw [l1ControlFactor_def]
    field_simp [hn_pos.ne', hpow_ne]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Lemma 4.3**, canonical $\ell_1$-norm form: in the small
regime $p, q \in [0, \frac{1}{2n}]^n$ ($n \ge 2$),
$\|p - q\|_1 \le K(n)\,\Delta_1(p, q)$. -/
theorem norm_toLp_one_sub_le_l1ControlFactor_mul_sliceDiscrepancy_one {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n) :
    ‖WithLp.toLp 1 (fun i : Fin n ↦ (p i : ℝ)) -
        WithLp.toLp 1 (fun i : Fin n ↦ (q i : ℝ))‖ ≤
      l1ControlFactor n * sliceDiscrepancy p q 1 := by
  rw [norm_toLp_one_sub_eq_sum_abs]
  exact sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one hn hp hq

/-- Identifiability from the singleton slice in the small regime ($n \ge 2$): if
$p, q \in [0, \frac{1}{2n}]^n$ and $\Delta_1(p, q) = 0$, then $p = q$. -/
theorem eq_of_sliceDiscrepancy_one_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → unitInterval}
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ smallThreshold n)
    (hq : ∀ i : Fin n, (q i : ℝ) ≤ smallThreshold n)
    (h0 : sliceDiscrepancy p q 1 = 0) :
    p = q := by
  have hle : ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| ≤ 0 := by
    have h := sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one hn hp hq
    rwa [h0, mul_zero] at h
  have hzero : ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)), |(p i : ℝ) - (q i : ℝ)| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hzero
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (hcoord i (Finset.mem_univ i)))

end Papers.arxiv_2602_21828
