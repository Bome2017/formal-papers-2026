module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07145.FormalIdentities

import Mathlib.Data.ZMod.Basic

/-!
# Formal Series Splits and Modulo-$2$ Identities for $T_o(q)$

Formalization of the Section 2 $q$-series identities `(2.1)`–`(2.3)` and `(2.5)`–`(2.11)` of
Liu and Xia, *A proof of Andrews-El Bachraoui's conjecture on the parity of coefficients of a
$q$-series* (`arXiv:2607.07145v2`, under standard Lean axioms).

## Main declarations

* `seriesEvenP`, `seriesOddP`, `triSeries`, `oddTriSeries`
* `pentagonalSeries_eq_seriesEvenP_sub_seriesOddP`
* `seriesP_eq_seriesEvenP_add_seriesOddP`
* `seriesP_eq_two_mul_seriesEvenP_sub_pentagonalSeries`
* `analytic_eq_1_5`, `analytic_eq_1_6`, `seriesP2_sq_add_pentagonal_mul_altTri`,
  `pentagonalSeries_sq_mul_X_mul_seriesTo`, `analytic_eq_1_7`
* `pentagonalSeries_sq_modTwo`, `seriesTo_modTwo`, `coeff_P2_mul_seriesEvenP_modTwo`,
  `coeff_oddTriSeries_eq_chi`, `toCoeff_modTwo_eq_sum`, `chi_eq_one_iff_eight_add_nine_sq`

## Source correspondence

* Section 2, Eq. `(2.1)`: `pentagonalSeries_eq_seriesEvenP_sub_seriesOddP`.
* Section 2, Eq. `(2.2)`: `seriesP_eq_seriesEvenP_add_seriesOddP`.
* Section 2, Eq. `(2.3)`: `seriesP_eq_two_mul_seriesEvenP_sub_pentagonalSeries`.
* Section 2, Eq. `(2.5)`: `analytic_eq_1_5`.
* Section 2, Eq. `(2.6)`: `analytic_eq_1_6`, `seriesP2_sq_add_pentagonal_mul_altTri`.
* Section 2, Eq. `(2.7)`: `pentagonalSeries_sq_mul_X_mul_seriesTo`, `analytic_eq_1_7`.
* Section 2, Eq. `(2.8)`: `pentagonalSeries_sq_modTwo`.
* Section 2, Eq. `(2.9)`: `seriesTo_modTwo`, `coeff_P2_mul_seriesEvenP_modTwo`.
* Section 2, Eq. `(2.10)`: `toCoeff_modTwo_eq_sum`.
* Section 2, Eq. `(2.11)`: `coeff_oddTriSeries_eq_chi`, `chi_eq_one_iff_eight_add_nine_sq`.
-/

public section

namespace Papers.arxiv_2607_07145

open PowerSeries TauCeti QCalculus QAnalogue
open scoped PowerSeries.WithPiTopology

section SeriesIdentities

private noncomputable def cℤ' (n : ℕ) (f : ℤ⟦X⟧) : ℤ := PowerSeries.coeff n f

private lemma cℤ'_def (n : ℕ) (f : ℤ⟦X⟧) : cℤ' n f = PowerSeries.coeff n f := rfl

private lemma norm_intCast_ℂ' (k : ℤ) : ‖(k : ℂ)‖ = |(k : ℝ)| := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private lemma two_mul_pentagonal_nat' (k : ℕ) :
    2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
  have hev : Even (k * (3 * k + 1)) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)

private lemma two_mul_tri' (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma pentagonal_neg_nat (k : ℕ) :
    pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
  have h1 := two_mul_natCast_pentagonal_neg (k : ℤ)
  have h2 := two_mul_pentagonal_nat' k
  zify at h2 ⊢
  linarith

private lemma pentagonal_succ_nat (k : ℕ) :
    pentagonal ((k : ℤ) + 1) = k * (3 * k + 1) / 2 + (2 * k + 1) := by
  have h1 := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have h2 := two_mul_pentagonal_nat' k
  zify at h2 ⊢
  linarith

/-- Even-index part of $P(X)$ and $(X; X)_\infty$:
$\sum_{m=0}^\infty X^{m(6m+1)} (1 - X^{4m+1})$. -/
noncomputable def seriesEvenP : ℤ⟦X⟧ :=
  ∑' m : ℕ, (X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1))

/-- Defining formula for `seriesEvenP`. -/
theorem seriesEvenP_def :
    seriesEvenP = ∑' m : ℕ, (X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1)) := by
  rfl

/-- Odd-index part of $P(X)$ and $(X; X)_\infty$:
$\sum_{m=0}^\infty X^{(2m+1)(3m+2)} (1 - X^{4m+3})$. -/
noncomputable def seriesOddP : ℤ⟦X⟧ :=
  ∑' m : ℕ, (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (3 * m + 2)) * (1 - X ^ (4 * m + 3))

/-- Defining formula for `seriesOddP`. -/
theorem seriesOddP_def :
    seriesOddP = ∑' m : ℕ, (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (3 * m + 2)) * (1 - X ^ (4 * m + 3)) := by
  rfl

/-- Unsigned triangular generating series $\psi(X) = \sum_{n=0}^\infty X^{n(n+1)/2}$. -/
noncomputable def triSeries : ℤ⟦X⟧ :=
  ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (n + 1) / 2)

/-- Defining formula for `triSeries`. -/
theorem triSeries_def : triSeries = ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (n + 1) / 2) := by
  rfl

/-- Odd-multiple triangular series $\sum_{n=0}^\infty X^{n(2n+1)}$. -/
noncomputable def oddTriSeries : ℤ⟦X⟧ :=
  ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (2 * n + 1))

/-- Defining formula for `oddTriSeries`. -/
theorem oddTriSeries_def : oddTriSeries = ∑' n : ℕ, (X : ℤ⟦X⟧) ^ (n * (2 * n + 1)) := by
  rfl

private lemma summable_evenP_terms :
    Summable fun m : ℕ ↦ (X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1)) := by
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun m hm ↦ ?_⟩
  have hle : N + 1 ≤ m * (6 * m + 1) := by
    rcases m with _ | _
    · omega
    · nlinarith
  have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣
      (X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
    (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))

private lemma summable_oddP_terms :
    Summable fun m : ℕ ↦ (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (3 * m + 2)) * (1 - X ^ (4 * m + 3)) := by
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun m hm ↦ ?_⟩
  have hle : N + 1 ≤ (2 * m + 1) * (3 * m + 2) := by nlinarith
  have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣
      (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (3 * m + 2)) * (1 - X ^ (4 * m + 3)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
    (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))

private lemma summable_seriesP_terms :
    Summable fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (n * (3 * n + 1) / 2) * (1 - X ^ (2 * n + 1)) := by
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hle : N + 1 ≤ k * (3 * k + 1) / 2 := by
    have h2 := two_mul_pentagonal_nat' k
    rcases k with _ | _
    · omega
    · nlinarith
  have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣
      (X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2) * (1 - X ^ (2 * k + 1)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
    (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))

private lemma summable_oddTri_terms :
    Summable fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (n * (2 * n + 1)) := by
  refine WithPiTopology.summable_of_tendsto_order_atTop_nhds_top ℤ ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro N; rw [Filter.eventually_atTop]; refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hle : N + 1 ≤ n * (2 * n + 1) := by
    rcases n with _ | _
    · omega
    · nlinarith
  have hd : (X : ℤ⟦X⟧) ^ (N + 1) ∣ (X : ℤ⟦X⟧) ^ (n * (2 * n + 1)) := pow_dvd_pow _ hle
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self N))
    (PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp hd))

/-- Decomposition of Euler's pentagonal series into even-index and odd-index sums:
$(X; X)_\infty = \sum_{m=0}^\infty X^{m(6m+1)}(1 - X^{4m+1}) -
\sum_{m=0}^\infty X^{(2m+1)(3m+2)}(1 - X^{4m+3})$. -/
theorem pentagonalSeries_eq_seriesEvenP_sub_seriesOddP :
    pentagonalSeries ℤ = seriesEvenP - seriesOddP := by
  let F : ℕ → ℤ⟦X⟧ := fun k ↦
    (-1 : ℤ⟦X⟧) ^ k * ((X : ℤ⟦X⟧) ^ pentagonal (-(k : ℤ)) - X ^ pentagonal ((k : ℤ) + 1))
  have hP : HasSum F (pentagonalSeries ℤ) :=
    WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries (R := ℤ)
  have hev : HasSum (fun m : ℕ ↦ F (2 * m)) seriesEvenP := by
    rw [seriesEvenP_def]
    refine summable_evenP_terms.hasSum.congr_fun fun m ↦ ?_
    dsimp only [F]
    have hpow : (-1 : ℤ⟦X⟧) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
    rw [hpow, one_mul, pentagonal_neg_nat, pentagonal_succ_nat]
    have h1 : (2 * m) * (3 * (2 * m) + 1) / 2 = m * (6 * m + 1) := by
      rw [show 2 * m * (3 * (2 * m) + 1) = 2 * (m * (6 * m + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    have h2 : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
    rw [h1, h2, mul_sub, mul_one, pow_add]
  have hod : HasSum (fun m : ℕ ↦ F (2 * m + 1)) (-seriesOddP) := by
    rw [seriesOddP_def]
    refine summable_oddP_terms.hasSum.neg.congr_fun fun m ↦ ?_
    dsimp only [F]
    have hpow : (-1 : ℤ⟦X⟧) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hpow, neg_one_mul, pentagonal_neg_nat, pentagonal_succ_nat]
    have h1 : (2 * m + 1) * (3 * (2 * m + 1) + 1) / 2 = (2 * m + 1) * (3 * m + 2) := by
      rw [show (2 * m + 1) * (3 * (2 * m + 1) + 1) = 2 * ((2 * m + 1) * (3 * m + 2)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    have h2 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by ring
    rw [h1, h2, mul_sub, mul_one, pow_add]
  rw [sub_eq_add_neg]
  exact hP.unique (hev.even_add_odd hod)

/-- Decomposition of the false theta series $P(X)$ into even-index and odd-index sums:
$P(X) = \sum_{m=0}^\infty X^{m(6m+1)}(1 - X^{4m+1}) +
\sum_{m=0}^\infty X^{(2m+1)(3m+2)}(1 - X^{4m+3})$. -/
theorem seriesP_eq_seriesEvenP_add_seriesOddP :
    seriesP = seriesEvenP + seriesOddP := by
  have hev : HasSum (fun m : ℕ ↦
      (X : ℤ⟦X⟧) ^ ((2 * m) * (3 * (2 * m) + 1) / 2) * (1 - X ^ (2 * (2 * m) + 1)))
      seriesEvenP := by
    rw [seriesEvenP_def]
    refine summable_evenP_terms.hasSum.congr_fun fun m ↦ ?_
    rw [show 2 * m * (3 * (2 * m) + 1) = 2 * (m * (6 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos, show 2 * (2 * m) + 1 = 4 * m + 1 by ring]
  have hod : HasSum (fun m : ℕ ↦
      (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (3 * (2 * m + 1) + 1) / 2) *
        (1 - X ^ (2 * (2 * m + 1) + 1)))
      seriesOddP := by
    rw [seriesOddP_def]
    refine summable_oddP_terms.hasSum.congr_fun fun m ↦ ?_
    rw [show (2 * m + 1) * (3 * (2 * m + 1) + 1) = 2 * ((2 * m + 1) * (3 * m + 2)) by ring,
      Nat.mul_div_cancel_left _ two_pos, show 2 * (2 * m + 1) + 1 = 4 * m + 3 by ring]
  have hP : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2) * (1 - X ^ (2 * k + 1)))
      seriesP := summable_seriesP_terms.hasSum
  exact hP.unique (hev.even_add_odd hod)

/-- Expression of $P(X)$ in terms of its even-index part and $(X; X)_\infty$:
$P(X) = 2 \sum_{m=0}^\infty X^{m(6m+1)}(1 - X^{4m+1}) - (X; X)_\infty$. -/
theorem seriesP_eq_two_mul_seriesEvenP_sub_pentagonalSeries :
    seriesP = 2 * seriesEvenP - pentagonalSeries ℤ := by
  rw [seriesP_eq_seriesEvenP_add_seriesOddP, pentagonalSeries_eq_seriesEvenP_sub_seriesOddP]
  ring

private lemma eq_of_tsum_pow_eq' {f g : ℤ⟦X⟧}
    (hf : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(cℤ' n f : ℂ) * q ^ n‖)
    (hg : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(cℤ' n g : ℂ) * q ^ n‖)
    (heq : ∀ q : ℂ, ‖q‖ < 1 →
      (∑' n : ℕ, (cℤ' n f : ℂ) * q ^ n) = ∑' n : ℕ, (cℤ' n g : ℂ) * q ^ n) :
    f = g := by
  ext n
  let a : ℕ → ℤ := fun m ↦ cℤ' m f - cℤ' m g
  have ha_sum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun m : ℕ ↦ ‖(a m : ℂ) * q ^ m‖ := fun q hq ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((hf q hq).add (hg q hq))
    rw [show (a m : ℂ) * q ^ m = (cℤ' m f : ℂ) * q ^ m - (cℤ' m g : ℂ) * q ^ m by
      dsimp only [a]; push_cast; ring]
    exact norm_sub_le _ _
  have ha_zero : ∀ q : ℂ, ‖q‖ < 1 → (∑' m : ℕ, (a m : ℂ) * q ^ m) = 0 := fun q hq ↦ by
    have hsf := (hf q hq).of_norm
    have hsg := (hg q hq).of_norm
    have hsub := hsf.tsum_sub hsg
    rw [heq q hq, sub_self] at hsub
    refine (tsum_congr fun m ↦ ?_).trans hsub
    dsimp only [a]; push_cast; ring
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    have hvan : ∀ r : ℂ, ‖r‖ < 1 → r ≠ 0 →
        (∑' m : ℕ, (a (N + m) : ℂ) * r ^ m) = 0 := fun r hr hr0 ↦ by
      have hz := ha_zero r hr
      rw [← (ha_sum r hr).of_norm.sum_add_tsum_nat_add N] at hz
      have hhead : (∑ i ∈ Finset.range N, (a i : ℂ) * r ^ i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiN : i < N := Finset.mem_range.mp hi
          have hai : a i = 0 := sub_eq_zero.mpr (ih i hiN)
          rw [hai, Int.cast_zero, zero_mul]
      rw [hhead, zero_add] at hz
      have hshift : (∑' m : ℕ, (a (m + N) : ℂ) * r ^ (m + N)) =
          r ^ N * ∑' m : ℕ, (a (N + m) : ℂ) * r ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [add_comm m N, pow_add]; ring
      rw [hshift] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero N hr0)
    have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have hs_tail : Summable fun m : ℕ ↦ ‖(a (N + m + 1) : ℂ) * (1 / 2 : ℂ) ^ m‖ := by
      have h1 : Summable fun m : ℕ ↦ ‖(a (m + (N + 1)) : ℂ) * (1 / 2 : ℂ) ^ (m + (N + 1))‖ :=
        (ha_sum (1 / 2) hhalf).comp_injective (add_left_injective (N + 1))
      refine (h1.mul_left ((2 : ℝ) ^ (N + 1))).congr fun m ↦ ?_
      rw [show m + (N + 1) = (N + 1) + m by omega, norm_mul, norm_mul, norm_pow, norm_pow,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_add (1 / 2 : ℝ) (N + 1) m]
      have hcancel : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (N + 1) * (‖(a ((N + 1) + m) : ℂ)‖ *
            ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m))
          = ((2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1)) *
              (‖(a ((N + 1) + m) : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by ring
        _ = ‖(a ((N + 1) + m) : ℂ)‖ * (1 / 2 : ℝ) ^ m := by rw [hcancel, one_mul]
        _ = ‖(a (N + m + 1) : ℂ)‖ * (1 / 2 : ℝ) ^ m := by
            rw [show (N + 1) + m = N + m + 1 by omega]
    let C : ℝ := ∑' m : ℕ, ‖(a (N + m + 1) : ℂ) * (1 / 2 : ℂ) ^ m‖
    have hbound : ∀ k : ℕ, ‖(a N : ℂ)‖ ≤ (1 / ((k : ℝ) + 2)) * C := fun k ↦ by
      let r : ℂ := ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
      have hr0 : 0 < (1 / ((k : ℝ) + 2) : ℝ) := by positivity
      have hr_half : (1 / ((k : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hr1 : ‖r‖ < 1 := by
        dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
      have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hv := hvan r hr1 hr_ne
      have hs_r : Summable fun m : ℕ ↦ (a (N + m) : ℂ) * r ^ m := by
        have h1 : Summable fun m : ℕ ↦ (a (m + N) : ℂ) * r ^ (m + N) :=
          (ha_sum r hr1).of_norm.comp_injective (add_left_injective N)
        refine (h1.mul_left (r ^ N)⁻¹).congr fun m ↦ ?_
        rw [add_comm m N, pow_add]
        field_simp [pow_ne_zero N hr_ne]
      rw [hs_r.tsum_eq_zero_add, add_zero, pow_zero, mul_one] at hv
      have haN : (a N : ℂ) = -∑' m : ℕ, (a (N + (m + 1)) : ℂ) * r ^ (m + 1) :=
        eq_neg_of_add_eq_zero_left hv
      have hs_r_tail : Summable fun m : ℕ ↦ ‖(a (N + m + 1) : ℂ) * r ^ (m + 1)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hs_tail.mul_left (1 / ((k : ℝ) + 2)))
        rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ',
          show ‖r‖ = (1 / ((k : ℝ) + 2) : ℝ) by
            dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le],
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have h12 : (1 / ((k : ℝ) + 2) : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_left₀ hr0.le hr_half m
        calc ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ m)
            ≤ ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / 2 : ℝ) ^ m) := by gcongr
          _ = (1 / ((k : ℝ) + 2)) * (‖(a (N + m + 1) : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by ring
      calc ‖(a N : ℂ)‖
          = ‖∑' m : ℕ, (a (N + m + 1) : ℂ) * r ^ (m + 1)‖ := by
            rw [haN, norm_neg]; rfl
        _ ≤ ∑' m : ℕ, ‖(a (N + m + 1) : ℂ) * r ^ (m + 1)‖ := norm_tsum_le_tsum_norm hs_r_tail
        _ ≤ ∑' m : ℕ, (1 / ((k : ℝ) + 2)) * ‖(a (N + m + 1) : ℂ) * (1 / 2 : ℂ) ^ m‖ := by
            refine hs_r_tail.tsum_le_tsum (fun m ↦ ?_) (hs_tail.mul_left _)
            rw [norm_mul, norm_mul, norm_pow, norm_pow,
              show ‖r‖ = (1 / ((k : ℝ) + 2) : ℝ) by
                dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le],
              show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ']
            have h12 : (1 / ((k : ℝ) + 2) : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m :=
              pow_le_pow_left₀ hr0.le hr_half m
            calc ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 2)) ^ m)
                ≤ ‖(a (N + m + 1) : ℂ)‖ * ((1 / ((k : ℝ) + 2)) * (1 / 2 : ℝ) ^ m) := by gcongr
              _ = (1 / ((k : ℝ) + 2)) * (‖(a (N + m + 1) : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by ring
        _ = (1 / ((k : ℝ) + 2)) * C := tsum_mul_left
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * C) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).mul_const C
    have haN0 : (a N : ℂ) = 0 :=
      norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.Eventually.of_forall hbound)) (norm_nonneg _))
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp haN0)

private lemma eval_mul_of_summable_norm' {f g : ℤ⟦X⟧} {q : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖(cℤ' n f : ℂ) * q ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖(cℤ' n g : ℂ) * q ^ n‖) :
    Summable (fun n : ℕ ↦ ‖(cℤ' n (f * g) : ℂ) * q ^ n‖) ∧
      (∑' n : ℕ, (cℤ' n (f * g) : ℂ) * q ^ n) =
        (∑' n : ℕ, (cℤ' n f : ℂ) * q ^ n) * (∑' n : ℕ, (cℤ' n g : ℂ) * q ^ n) := by
  have heq : ∀ n : ℕ, (cℤ' n (f * g) : ℂ) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        ((cℤ' kl.1 f : ℂ) * q ^ kl.1) * ((cℤ' kl.2 g : ℂ) * q ^ kl.2) := fun n ↦ by
    rw [cℤ'_def, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [cℤ'_def, cℤ'_def, Int.cast_mul, ← hkl, pow_add]; ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr
    fun n ↦ by rw [heq], ?_⟩
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact tsum_congr fun n ↦ heq n

private lemma summable_even_and_odd' {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (he : Summable fun m ↦ f (2 * m)) (ho : Summable fun m ↦ f (2 * m + 1)) :
    Summable f := by
  refine summable_of_sum_range_le hf (c := (∑' m, f (2 * m)) + ∑' m, f (2 * m + 1)) fun N ↦ ?_
  let s₀ := (Finset.range N).image (2 * ·)
  let s₁ := (Finset.range N).image (2 * · + 1)
  have hsub : Finset.range N ⊆ s₀ ∪ s₁ := fun n hn ↦ by
    rw [Finset.mem_range] at hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega),
        by ring⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega),
        rfl⟩)
  calc ∑ n ∈ Finset.range N, f n
      ≤ ∑ n ∈ s₀ ∪ s₁, f n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ ≤ (∑ n ∈ s₀, f n) + ∑ n ∈ s₁, f n := by
        linarith [Finset.sum_union_inter (s₁ := s₀) (s₂ := s₁) (f := f),
          Finset.sum_nonneg (s := s₀ ∩ s₁) fun x _ ↦ hf x]
    _ = (∑ m ∈ Finset.range N, f (2 * m)) + ∑ m ∈ Finset.range N, f (2 * m + 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ ≤ (∑' m, f (2 * m)) + ∑' m, f (2 * m + 1) :=
        add_le_add (he.sum_le_tsum _ fun _ _ ↦ hf _) (ho.sum_le_tsum _ fun _ _ ↦ hf _)

private lemma eval_seriesP2' {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(cℤ' n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) : ℂ) *
      q ^ n‖) ∧
      (∑' n : ℕ, (cℤ' n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  let P2 := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have he2 := eval_pentagonalSeries hq2
  have hcoeff_even : ∀ m : ℕ, cℤ' (2 * m) P2 = cℤ' m (pentagonalSeries ℤ) := fun m ↦ by
    rw [cℤ'_def, cℤ'_def]; exact PowerSeries.coeff_expand_mul 2 (NeZero.ne 2) _ m
  have hcoeff_odd : ∀ m : ℕ, cℤ' (2 * m + 1) P2 = 0 := fun m ↦ by
    rw [cℤ'_def]; dsimp only [P2]
    exact PowerSeries.coeff_expand_of_not_dvd (R := ℤ) (p := 2) (hp := NeZero.ne 2)
      (φ := pentagonalSeries ℤ) (by omega)
  have hsum_split : Summable fun n : ℕ ↦ ‖(cℤ' n P2 : ℂ) * q ^ n‖ := by
    have heven : Summable fun m : ℕ ↦ ‖(cℤ' (2 * m) P2 : ℂ) * q ^ (2 * m)‖ :=
      he2.1.congr fun m ↦ by rw [hcoeff_even m, cℤ'_def, pow_mul]
    have hodd : Summable fun m : ℕ ↦ ‖(cℤ' (2 * m + 1) P2 : ℂ) * q ^ (2 * m + 1)‖ :=
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr fun m ↦ by
        rw [hcoeff_odd m, Int.cast_zero, zero_mul, norm_zero]
    exact summable_even_and_odd' (fun _ ↦ norm_nonneg _) heven hodd
  refine ⟨hsum_split, ?_⟩
  have heven_c : Summable fun m : ℕ ↦ (cℤ' (2 * m) P2 : ℂ) * q ^ (2 * m) :=
    (he2.1.of_norm).congr fun m ↦ by rw [hcoeff_even m, cℤ'_def, pow_mul]
  have hodd_c : Summable fun m : ℕ ↦ (cℤ' (2 * m + 1) P2 : ℂ) * q ^ (2 * m + 1) :=
    (summable_zero : Summable fun _ : ℕ ↦ (0 : ℂ)).congr fun m ↦ by
      rw [hcoeff_odd m, Int.cast_zero, zero_mul]
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ (cℤ' n P2 : ℂ) * q ^ n) heven_c hodd_c
  rw [← hsplit]
  have hev_s : (∑' m : ℕ, (cℤ' (2 * m) P2 : ℂ) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    rw [← he2.2]
    exact tsum_congr fun m ↦ by rw [hcoeff_even m, cℤ'_def, pow_mul]
  have hodd_s : (∑' m : ℕ, (cℤ' (2 * m + 1) P2 : ℂ) * q ^ (2 * m + 1)) = 0 := by
    simp_rw [hcoeff_odd, Int.cast_zero, zero_mul, tsum_zero]
  rw [hev_s, hodd_s, add_zero]

/-- Analytic decomposition of $2 q T_o(q)$ on $\lVert q \rVert < 1$:
$2 q T_o(q) = 2 \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty^2}
\sum_{n=0}^\infty q^{n(6n+1)}(1 - q^{4n+1}) -
\frac{(q^2; q^2)_\infty^2}{(q; q)_\infty} - \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$. -/
theorem analytic_eq_1_5 {q : ℂ} (hq : ‖q‖ < 1) :
    2 * q * analyticTo q =
      2 * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q ^ 2) *
          (∑' n : ℕ, q ^ (n * (6 * n + 1)) * (1 - q ^ (4 * n + 1))) -
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q -
        analyticAltTri q := by
  have hP_sum : Summable fun n : ℕ ↦ ‖(cℤ' n seriesP : ℂ) * q ^ n‖ := (eval_seriesP hq).1
  have hP_eval : (∑' n : ℕ, (cℤ' n seriesP : ℂ) * q ^ n) = analyticP q := (eval_seriesP hq).2
  have hPent_sum : Summable fun n : ℕ ↦ ‖(cℤ' n (pentagonalSeries ℤ) : ℂ) * q ^ n‖ :=
    (eval_pentagonalSeries hq).1
  have hPent_eval : (∑' n : ℕ, (cℤ' n (pentagonalSeries ℤ) : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf q q := (eval_pentagonalSeries hq).2
  have hP_split : analyticP q =
      2 * (∑' n : ℕ, q ^ (n * (6 * n + 1)) * (1 - q ^ (4 * n + 1))) -
        TauCeti.qPochhammerInf q q := by
    have hformal := seriesP_eq_two_mul_seriesEvenP_sub_pentagonalSeries
    have hsub : ∀ n : ℕ,
        (cℤ' n seriesP : ℂ) = 2 * (cℤ' n seriesEvenP : ℂ) - (cℤ' n (pentagonalSeries ℤ) : ℂ) :=
      fun n ↦ by
        have hc := congrArg (PowerSeries.coeff n) hformal
        rw [map_sub, show (2 : ℤ⟦X⟧) = C 2 by simp, PowerSeries.coeff_C_mul] at hc
        simp only [cℤ'_def, hc]; push_cast; ring
    have hev_norm : Summable fun n : ℕ ↦ ‖(cℤ' n seriesEvenP : ℂ) * q ^ n‖ := by
      have hsum : (2 : ℤ⟦X⟧) * seriesEvenP = seriesP + pentagonalSeries ℤ := by
        rw [hformal]; ring
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hP_sum.add hPent_sum)
      have hc : 2 * cℤ' n seriesEvenP = cℤ' n seriesP + cℤ' n (pentagonalSeries ℤ) := by
        have h := congrArg (PowerSeries.coeff n) hsum
        rwa [show (2 : ℤ⟦X⟧) = C 2 by simp, PowerSeries.coeff_C_mul, map_add] at h
      have hle : ‖(cℤ' n seriesEvenP : ℂ)‖ ≤
          ‖(cℤ' n seriesP : ℂ) + (cℤ' n (pentagonalSeries ℤ) : ℂ)‖ := by
        have hcR : (2 : ℝ) * (cℤ' n seriesEvenP : ℝ) =
            ((cℤ' n seriesP + cℤ' n (pentagonalSeries ℤ) : ℤ) : ℝ) := by exact_mod_cast hc
        rw [← Int.cast_add, norm_intCast_ℂ', norm_intCast_ℂ', ← hcR, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg (cℤ' n seriesEvenP : ℝ)]
      calc ‖(cℤ' n seriesEvenP : ℂ) * q ^ n‖
          = ‖(cℤ' n seriesEvenP : ℂ)‖ * ‖q ^ n‖ := norm_mul _ _
        _ ≤ ‖(cℤ' n seriesP : ℂ) + (cℤ' n (pentagonalSeries ℤ) : ℂ)‖ * ‖q ^ n‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖((cℤ' n seriesP : ℂ) + (cℤ' n (pentagonalSeries ℤ) : ℂ)) * q ^ n‖ :=
            (norm_mul _ _).symm
        _ ≤ ‖(cℤ' n seriesP : ℂ) * q ^ n‖ + ‖(cℤ' n (pentagonalSeries ℤ) : ℂ) * q ^ n‖ := by
            rw [add_mul]; exact norm_add_le _ _
    have hs_even_val : (∑' n : ℕ, (cℤ' n seriesEvenP : ℂ) * q ^ n) =
        ∑' m : ℕ, q ^ (m * (6 * m + 1)) * (1 - q ^ (4 * m + 1)) := by
      have hterm_val : ∀ m : ℕ,
          (∑' n : ℕ, (cℤ' n ((X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1))) : ℂ) *
            q ^ n) = q ^ (m * (6 * m + 1)) * (1 - q ^ (4 * m + 1)) := fun m ↦ by
        let a := m * (6 * m + 1); let b := a + (4 * m + 1)
        have h0 : ∀ n : ℕ, n ∉ ({a, b} : Finset ℕ) →
            (cℤ' n ((X : ℤ⟦X⟧) ^ a * (1 - X ^ (4 * m + 1))) : ℂ) * q ^ n = 0 := fun n hn ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          rw [cℤ'_def, mul_sub, mul_one, ← pow_add, map_sub, PowerSeries.coeff_X_pow,
            PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hn.1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn.2]
          simp
        have hne1 : a ≠ b := by dsimp only [b]; omega
        have hne2 : b ≠ a := hne1.symm
        rw [tsum_eq_sum h0, Finset.sum_pair hne1]
        have hcoeff_ab : ∀ x : ℕ,
            cℤ' x ((X : ℤ⟦X⟧) ^ a * (1 - X ^ (4 * m + 1))) =
              (if x = a then (1 : ℤ) else 0) - (if x = b then 1 else 0) := fun x ↦ by
          rw [cℤ'_def, mul_sub, mul_one, ← pow_add, map_sub, PowerSeries.coeff_X_pow,
            PowerSeries.coeff_X_pow]
        rw [hcoeff_ab a, hcoeff_ab b,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        simp only [sub_zero, zero_sub, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        rw [show b = a + (4 * m + 1) from rfl, pow_add]; ring
      let M : ℕ → ℕ → ℂ := fun n m ↦
        (cℤ' n ((X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1))) : ℂ) * q ^ n
      have hM_norm : Summable fun p : ℕ × ℕ ↦ ‖M p.1 p.2‖ := by
        refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
          (c := 2 * ∑' m : ℕ, ‖q‖ ^ m) fun S ↦ ?_
        let N := S.sup Prod.fst + 1; let K := S.sup Prod.snd + 1
        have hsub : S ⊆ Finset.range N ×ˢ Finset.range K := fun p hp ↦
          Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)),
             Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
        calc ∑ p ∈ S, ‖M p.1 p.2‖
            ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range K, ‖M p.1 p.2‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
          _ = ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range N, ‖M n m‖ := by
              rw [Finset.sum_product, Finset.sum_comm]
          _ ≤ ∑ m ∈ Finset.range K, (2 * ‖q‖ ^ m) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              let a := m * (6 * m + 1); let b := a + (4 * m + 1)
              have hab : a ≠ b := by dsimp only [b]; omega
              have hle : ∀ n : ℕ, ‖M n m‖ ≤
                  (if n = a then ‖q‖ ^ a else 0) + (if n = b then ‖q‖ ^ b else 0) := fun n ↦ by
                dsimp only [M]
                rw [cℤ'_def, mul_sub, mul_one, ← pow_add, map_sub,
                  PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
                change ‖(((if n = a then (1 : ℤ) else 0) -
                  (if n = b then 1 else 0) : ℤ) : ℂ) * q ^ n‖ ≤ _
                by_cases h1 : n = a
                · have h2 : n ≠ b := h1 ▸ hab
                  subst h1; simp [h2]
                · by_cases h2 : n = b
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              calc ∑ n ∈ Finset.range N, ‖M n m‖
                  ≤ ∑ n ∈ Finset.range N,
                      ((if n = a then ‖q‖ ^ a else 0) + (if n = b then ‖q‖ ^ b else 0)) :=
                    Finset.sum_le_sum fun n _ ↦ hle n
                _ = (if a ∈ Finset.range N then ‖q‖ ^ a else 0) +
                      (if b ∈ Finset.range N then ‖q‖ ^ b else 0) := by
                    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
                _ ≤ ‖q‖ ^ m + ‖q‖ ^ m := by
                    have hma : m ≤ a := by
                      dsimp only [a]; rcases m with _ | _ <;> [simp; nlinarith]
                    have hmb : m ≤ b := by dsimp only [b]; omega
                    refine add_le_add ?_ ?_
                    · split_ifs
                      · exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hma
                      · positivity
                    · split_ifs
                      · exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hmb
                      · positivity
                _ = 2 * ‖q‖ ^ m := by ring
          _ = 2 * ∑ m ∈ Finset.range K, ‖q‖ ^ m := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ∑' m : ℕ, ‖q‖ ^ m := by
              gcongr
              exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
                fun _ _ ↦ by positivity
      have hcoeff_ev : ∀ n : ℕ,
          cℤ' n seriesEvenP = ∑ m ∈ Finset.range (n + 1),
            cℤ' n ((X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1))) := fun n ↦ by
        rw [cℤ'_def, seriesEvenP_def,
          (summable_evenP_terms.hasSum.map _ (WithPiTopology.continuous_coeff ℤ n)).tsum_eq.symm]
        refine tsum_eq_sum fun m hm ↦ ?_
        dsimp only [Function.comp_apply]
        have hnm : n + 1 ≤ m := by rw [Finset.mem_range] at hm; omega
        have hlt : n < m * (6 * m + 1) := by nlinarith
        rw [mul_comm _ (1 - (X : ℤ⟦X⟧) ^ (4 * m + 1)),
          PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hrow : (∑' n : ℕ, (cℤ' n seriesEvenP : ℂ) * q ^ n) =
          ∑' n : ℕ, ∑' m : ℕ, M n m := by
        refine tsum_congr fun n ↦ ?_
        rw [hcoeff_ev n, Int.cast_sum, Finset.sum_mul]
        refine (tsum_eq_sum fun m hm ↦ ?_).symm
        have hnm : n + 1 ≤ m := by rw [Finset.mem_range] at hm; omega
        have hlt : n < m * (6 * m + 1) := by nlinarith
        change (cℤ' n ((X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1))) : ℂ) * q ^ n = 0
        rw [cℤ'_def, mul_comm _ (1 - (X : ℤ⟦X⟧) ^ (4 * m + 1)),
          PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          Int.cast_zero, zero_mul]
      rw [hrow, ← hM_norm.of_norm.tsum_comm]
      exact tsum_congr fun m ↦ hterm_val m
    have hcomb : (∑' n : ℕ, (cℤ' n seriesP : ℂ) * q ^ n) =
        2 * (∑' n : ℕ, (cℤ' n seriesEvenP : ℂ) * q ^ n) -
          ∑' n : ℕ, (cℤ' n (pentagonalSeries ℤ) : ℂ) * q ^ n := by
      have hs := (hev_norm.of_norm.mul_left 2).tsum_sub hPent_sum.of_norm
      rw [tsum_mul_left] at hs
      rw [← hs]
      refine tsum_congr fun n ↦ ?_
      rw [hsub n]; ring
    rw [hP_eval, hPent_eval, hs_even_val] at hcomb
    exact hcomb
  have h14 := two_mul_q_mul_analyticTo_eq hq
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [h14, hP_split]
  field_simp [hinf]

/-- Sum of Gauss's triangular quotient and the alternating triangular series on
$\lVert q \rVert < 1$:
$\frac{(q^2; q^2)_\infty^2}{(q; q)_\infty} + \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} =
2 \sum_{n=0}^\infty q^{n(2n+1)}$. -/
theorem analytic_eq_1_6 {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q +
      analyticAltTri q = 2 * ∑' n : ℕ, q ^ (n * (2 * n + 1)) := by
  have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hpsi := QSeries.tsum_pow_tri_eq_qPochhammerInf hq
  have hsq := QSeries.qPochhammerInf_sq_eq_mul_neg hq
  have hfrac : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q =
      ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
    rw [hpsi, hsq]
    field_simp [hinf]
  have hs1 : Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq))
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (by have := two_mul_tri' n; rcases n with _ | _ <;> [simp; nlinarith])
  have hs2 : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq))
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (by have := two_mul_tri' n; rcases n with _ | _ <;> [simp; nlinarith])
  rw [hfrac, analyticAltTri_def, ← hs1.tsum_add hs2]
  let F : ℕ → ℂ := fun n ↦ q ^ (n * (n + 1) / 2) + (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)
  have hsF : Summable F := hs1.add hs2
  have hev : Summable fun m : ℕ ↦ F (2 * m) :=
    hsF.comp_injective (mul_right_injective₀ two_ne_zero)
  have hod : Summable fun m : ℕ ↦ F (2 * m + 1) :=
    hsF.comp_injective (fun a b h ↦ by omega)
  change (∑' n : ℕ, F n) = _
  rw [← tsum_even_add_odd hev hod]
  have h0 : (∑' m : ℕ, F (2 * m + 1)) = 0 := by
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    dsimp only [F]
    rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, add_neg_cancel]
  have h2 : (∑' m : ℕ, F (2 * m)) = 2 * ∑' m : ℕ, q ^ (m * (2 * m + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul,
      show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]; ring
  rw [h2, h0, add_zero]

/-- The $n$-th Taylor coefficient of $\sum_{m=0}^\infty X^{m(2m+1)}$ equals $\chi(n - 1)$
(with integer subtraction $(n : \mathbb{Z}) - 1$). -/
theorem coeff_oddTriSeries_eq_chi (n : ℕ) :
    PowerSeries.coeff n oddTriSeries = chi ((n : ℤ) - 1) := by
  rw [oddTriSeries_def,
    (summable_oddTri_terms.hasSum.map _ (WithPiTopology.continuous_coeff ℤ n)).tsum_eq.symm]
  have hfin : ∀ m : ℕ, m ∉ Finset.range (n + 1) →
      PowerSeries.coeff n ((X : ℤ⟦X⟧) ^ (m * (2 * m + 1))) = 0 := fun m hm ↦ by
    have hnm : n + 1 ≤ m := by rw [Finset.mem_range] at hm; omega
    have hlt : n < m * (2 * m + 1) := by nlinarith
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  change (∑' m : ℕ, PowerSeries.coeff n ((X : ℤ⟦X⟧) ^ (m * (2 * m + 1)))) = _
  rw [tsum_eq_sum hfin]
  simp_rw [PowerSeries.coeff_X_pow]
  by_cases h : ∃ m : ℕ, m * (2 * m + 1) = n
  · obtain ⟨m₀, hm₀⟩ := h
    have hm₀_le : m₀ ≤ n := by rcases m₀ with _ | _ <;> [omega; nlinarith]
    have hsum : (∑ m ∈ Finset.range (n + 1), if n = m * (2 * m + 1) then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single m₀]
      · exact ite_eq_left_iff.mpr fun h' ↦ absurd hm₀.symm h'
      · intro m _ hne
        refine ite_eq_right_iff.mpr fun heq ↦ ?_
        have hinj : m * (2 * m + 1) = m₀ * (2 * m₀ + 1) := heq.symm.trans hm₀.symm
        rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [hsum]
    exact ((chi_eq_one_iff ((n : ℤ) - 1)).mpr ⟨m₀, by zify at hm₀; linarith⟩).symm
  · have hsum : (∑ m ∈ Finset.range (n + 1), if n = m * (2 * m + 1) then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨m, heq.symm⟩ h
    rw [hsum]
    refine ((chi_eq_zero_iff ((n : ℤ) - 1)).mpr fun ⟨m, hm⟩ ↦ h ⟨m, ?_⟩).symm
    zify; linarith

/-- Cleared-denominator formal power series identity in `ℤ⟦X⟧` relating $(X^2; X^2)_\infty^2$,
the alternating triangular series, and `oddTriSeries`:
$(X^2; X^2)_\infty^2 + (X; X)_\infty \sum_{n=0}^\infty (-1)^n X^{n(n+1)/2} =
2 (X; X)_\infty \sum_{n=0}^\infty X^{n(2n+1)}$. -/
theorem seriesP2_sq_add_pentagonal_mul_altTri :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 + pentagonalSeries ℤ * altTriSeries =
      2 * pentagonalSeries ℤ * oddTriSeries := by
  have hodd_eval : ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ' n oddTriSeries : ℂ) * q ^ n‖) ∧
        (∑' n : ℕ, (cℤ' n oddTriSeries : ℂ) * q ^ n) = ∑' n : ℕ, q ^ (n * (2 * n + 1)) := by
    intro q hq
    have hbd : ∀ n : ℕ, ‖(cℤ' n oddTriSeries : ℂ) * q ^ n‖ ≤ ‖q‖ ^ n := fun n ↦ by
      rw [cℤ'_def, coeff_oddTriSeries_eq_chi n, norm_mul, Complex.norm_pow]
      by_cases h : ∃ m : ℕ, ((n : ℤ) - 1) + 1 = 2 * (m : ℤ) ^ 2 + m
      · rw [(chi_eq_one_iff ((n : ℤ) - 1)).mpr h]; simp
      · rw [(chi_eq_zero_iff ((n : ℤ) - 1)).mpr h]; simp
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
      (summable_geometric_of_lt_one (norm_nonneg q) hq), ?_⟩
    have hinj : Function.Injective fun m : ℕ ↦ m * (2 * m + 1) := fun a b h ↦ by
      rcases lt_trichotomy a b with hab | rfl | hab
      · exfalso; nlinarith
      · rfl
      · exfalso; nlinarith
    have h0 : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ m * (2 * m + 1)) →
        (cℤ' n oddTriSeries : ℂ) * q ^ n = 0 := fun n hn ↦ by
      have hno : ¬ ∃ m : ℕ, ((n : ℤ) - 1) + 1 = 2 * (m : ℤ) ^ 2 + m := fun ⟨m, hm⟩ ↦
        hn ⟨m, by zify; linarith⟩
      rw [cℤ'_def, coeff_oddTriSeries_eq_chi n, (chi_eq_zero_iff _).mpr hno, Int.cast_zero,
        zero_mul]
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr h0)]
    refine tsum_congr fun m ↦ ?_
    have hyes : ∃ k : ℕ, (((m * (2 * m + 1) : ℕ) : ℤ) - 1) + 1 = 2 * (k : ℤ) ^ 2 + k :=
      ⟨m, by push_cast; ring⟩
    rw [cℤ'_def, coeff_oddTriSeries_eq_chi, (chi_eq_one_iff _).mpr hyes, Int.cast_one, one_mul]
  have hpe_c : ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ' n (pentagonalSeries ℤ) : ℂ) * q ^ n‖) ∧
        (∑' n : ℕ, (cℤ' n (pentagonalSeries ℤ) : ℂ) * q ^ n) = TauCeti.qPochhammerInf q q :=
    fun _ hq ↦ eval_pentagonalSeries hq
  have hae_c : ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun n : ℕ ↦ ‖(cℤ' n altTriSeries : ℂ) * q ^ n‖) ∧
        (∑' n : ℕ, (cℤ' n altTriSeries : ℂ) * q ^ n) = analyticAltTri q := fun _ hq ↦ by
    simpa only [cℤ'_def, coeff_altTriSeries] using eval_altTriSeries hq
  refine eq_of_tsum_pow_eq' (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ ?_
  · have hp2 := eval_seriesP2' hq
    have hsq := eval_mul_of_summable_norm' hp2.1 hp2.1
    have hpa := eval_mul_of_summable_norm' (hpe_c q hq).1 (hae_c q hq).1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsq.1.add hpa.1)
    rw [cℤ'_def, sq, map_add, Int.cast_add, add_mul, ← cℤ'_def, ← cℤ'_def]
    exact norm_add_le _ _
  · have hmul := eval_mul_of_summable_norm' (hpe_c q hq).1 (hodd_eval q hq).1
    refine (hmul.1.mul_left 2).congr fun n ↦ ?_
    simp only [mul_assoc, show (2 : ℤ⟦X⟧) = C 2 by simp, cℤ'_def, PowerSeries.coeff_C_mul,
      Int.cast_mul, Int.cast_ofNat, norm_mul, Complex.norm_ofNat]
  · have hp2 := eval_seriesP2' hq
    have hsq := eval_mul_of_summable_norm' hp2.1 hp2.1
    have hpe := hpe_c q hq
    have hae := hae_c q hq
    have hpa := eval_mul_of_summable_norm' hpe.1 hae.1
    have hL : (∑' n : ℕ, (cℤ' n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 +
        pentagonalSeries ℤ * altTriSeries) : ℂ) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 +
          TauCeti.qPochhammerInf q q * analyticAltTri q := by
      have hadd := hsq.1.of_norm.tsum_add hpa.1.of_norm
      have hL1 : (∑' n : ℕ, (cℤ' n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 +
          pentagonalSeries ℤ * altTriSeries) : ℂ) * q ^ n) =
          (∑' n : ℕ, (cℤ' n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) : ℂ) * q ^ n) +
            ∑' n : ℕ, (cℤ' n (pentagonalSeries ℤ * altTriSeries) : ℂ) * q ^ n := by
        rw [sq, ← hadd]
        refine tsum_congr fun n ↦ ?_
        rw [cℤ'_def, map_add, Int.cast_add, add_mul, ← cℤ'_def, ← cℤ'_def]
      rw [hL1, sq, hsq.2, hp2.2, ← sq, hpa.2, hpe.2, hae.2]
    have hmul := eval_mul_of_summable_norm' hpe.1 (hodd_eval q hq).1
    have hR : (∑' n : ℕ, (cℤ' n (2 * pentagonalSeries ℤ * oddTriSeries) : ℂ) * q ^ n) =
        2 * TauCeti.qPochhammerInf q q * ∑' n : ℕ, q ^ (n * (2 * n + 1)) := by
      have hmul2 : (∑' n : ℕ, (cℤ' n (2 * pentagonalSeries ℤ * oddTriSeries) : ℂ) * q ^ n) =
          2 * ∑' n : ℕ, (cℤ' n (pentagonalSeries ℤ * oddTriSeries) : ℂ) * q ^ n := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [mul_assoc, show (2 : ℤ⟦X⟧) = C 2 by simp, cℤ'_def, PowerSeries.coeff_C_mul, ← cℤ'_def]
        push_cast; ring
      rw [hmul2, hmul.2, hpe.2, (hodd_eval q hq).2]; ring
    rw [hL, hR]
    have h16 := analytic_eq_1_6 hq
    have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hm16 := congrArg (TauCeti.qPochhammerInf q q * ·) h16
    field_simp [hinf] at hm16
    linear_combination hm16

/-- Cleared-denominator formal power series identity for $X T_o(X)$ in `ℤ⟦X⟧`:
$(X; X)_\infty^2 X T_o(X) = (X^2; X^2)_\infty^2 \sum_{n=0}^\infty X^{n(6n+1)}(1 - X^{4n+1}) -
(X; X)_\infty^2 \sum_{n=0}^\infty X^{n(2n+1)}$. -/
theorem pentagonalSeries_sq_mul_X_mul_seriesTo :
    pentagonalSeries ℤ ^ 2 * (X * seriesTo) =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesEvenP -
        pentagonalSeries ℤ ^ 2 * oddTriSeries := by
  have h2 : (2 : ℤ⟦X⟧) * (pentagonalSeries ℤ ^ 2 * (X * seriesTo)) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesEvenP -
        pentagonalSeries ℤ ^ 2 * oddTriSeries) := by
    calc (2 : ℤ⟦X⟧) * (pentagonalSeries ℤ ^ 2 * (X * seriesTo))
        = pentagonalSeries ℤ ^ 2 * ((2 : ℤ⟦X⟧) * X * seriesTo) := by ring
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesP -
            pentagonalSeries ℤ ^ 2 * altTriSeries :=
          pentagonalSeries_sq_mul_two_mul_X_mul_seriesTo
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
            (2 * seriesEvenP - pentagonalSeries ℤ) -
            pentagonalSeries ℤ ^ 2 * altTriSeries := by
          rw [seriesP_eq_two_mul_seriesEvenP_sub_pentagonalSeries]
      _ = 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesEvenP) -
            pentagonalSeries ℤ *
              (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 +
                pentagonalSeries ℤ * altTriSeries) := by ring
      _ = 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesEvenP) -
            pentagonalSeries ℤ * (2 * pentagonalSeries ℤ * oddTriSeries) := by
          rw [seriesP2_sq_add_pentagonal_mul_altTri]
      _ = 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 * seriesEvenP -
            pentagonalSeries ℤ ^ 2 * oddTriSeries) := by ring
  ext n
  have hc := congrArg (PowerSeries.coeff n) h2
  rw [show (2 : ℤ⟦X⟧) = C 2 by simp, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
  omega

/-- Analytic identity for $q T_o(q)$ on $\lVert q \rVert < 1$:
$q T_o(q) = \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty^2}
\sum_{n=0}^\infty q^{n(6n+1)}(1 - q^{4n+1}) - \sum_{n=0}^\infty q^{n(2n+1)}$. -/
theorem analytic_eq_1_7 {q : ℂ} (hq : ‖q‖ < 1) :
    q * analyticTo q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q ^ 2 *
          (∑' n : ℕ, q ^ (n * (6 * n + 1)) * (1 - q ^ (4 * n + 1))) -
        ∑' n : ℕ, q ^ (n * (2 * n + 1)) := by
  have h15 := analytic_eq_1_5 hq
  have h16 := analytic_eq_1_6 hq
  linear_combination (h15 - h16) / 2

private noncomputable def mod2Map : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

private lemma mod2Map_eq_iff (f g : ℤ⟦X⟧) :
    mod2Map f = mod2Map g ↔
      ∀ n : ℕ, PowerSeries.coeff n f ≡ PowerSeries.coeff n g [ZMOD 2] := by
  simp only [PowerSeries.ext_iff, mod2Map, PowerSeries.coeff_map, eq_intCast,
    ZMod.intCast_eq_intCast_iff, Nat.cast_ofNat]

private lemma zmod2_sq_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_two_mul (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma sq_eq_expand_two_zmod2 (φ : (ZMod 2)⟦X⟧) :
    φ ^ 2 = expand 2 (NeZero.ne 2) φ := by
  ext n
  rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_expand]
  let f : ℕ × ℕ → ZMod 2 := fun xy ↦ PowerSeries.coeff xy.1 φ * PowerSeries.coeff xy.2 φ
  let s := Finset.antidiagonal n
  let s_lt := s.filter fun xy ↦ xy.1 < xy.2
  let s_gt := s.filter fun xy ↦ xy.2 < xy.1
  let s_eq := s.filter fun xy ↦ xy.1 = xy.2
  have hpart : s = s_lt ∪ s_gt ∪ s_eq := by
    ext ⟨a, b⟩
    dsimp only [s, s_lt, s_gt, s_eq]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
    omega
  have hdisj1 : Disjoint s_lt s_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj2 : Disjoint (s_lt ∪ s_gt) s_eq :=
    Finset.disjoint_left.mpr fun xy h1 h2 ↦ by
      dsimp only [s_lt, s_gt, s_eq, s] at h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal] at h1 h2
      rcases h1 with h1 | h1 <;> omega
  have hsum_gt : ∑ xy ∈ s_gt, f xy = ∑ xy ∈ s_lt, f (xy.2, xy.1) := by
    refine Finset.sum_bij (fun xy _ ↦ (xy.2, xy.1)) ?_ ?_ ?_ ?_
    · intro xy hxy
      dsimp only [s, s_gt, s_lt] at hxy ⊢
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hxy ⊢
      exact ⟨by omega, hxy.2⟩
    · intro a _ b _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro xy hxy
      refine ⟨(xy.2, xy.1), ?_, rfl⟩
      dsimp only [s, s_gt, s_lt] at hxy ⊢
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hxy ⊢
      exact ⟨by omega, hxy.2⟩
    · intro _ _; rfl
  have hcancel : ∑ xy ∈ s_lt, f xy + ∑ xy ∈ s_gt, f xy = 0 := by
    rw [hsum_gt, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun xy _ ↦ ?_
    dsimp only [f]; rw [mul_comm (PowerSeries.coeff xy.2 φ), zmod2_two_mul]
  rw [show ∑ xy ∈ Finset.antidiagonal n, PowerSeries.coeff xy.1 φ * PowerSeries.coeff xy.2 φ =
      ∑ xy ∈ s, f xy from rfl, hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    hcancel, zero_add]
  split_ifs with h2n
  · obtain ⟨k, rfl⟩ := h2n
    have hseq : s_eq = {(k, k)} := by
      ext ⟨a, b⟩
      dsimp only [s, s_eq]
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hseq, Finset.sum_singleton, Nat.mul_div_cancel_left _ two_pos]
    exact zmod2_sq_self _
  · have hseq : s_eq = ∅ := by
      ext ⟨a, b⟩
      dsimp only [s, s_eq]
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty, iff_false]
      intro ⟨hab, he⟩
      exact h2n ⟨a, by omega⟩
    rw [hseq, Finset.sum_empty]

/-- Coefficient-wise congruence $(X; X)_\infty^2 \equiv (X^2; X^2)_\infty \pmod 2$ in `ℤ⟦X⟧`. -/
theorem pentagonalSeries_sq_modTwo (n : ℕ) :
    PowerSeries.coeff n (pentagonalSeries ℤ ^ 2) ≡
      PowerSeries.coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) [ZMOD 2] := by
  revert n
  rw [← mod2Map_eq_iff, map_pow, sq_eq_expand_two_zmod2]
  ext k
  simp only [mod2Map, PowerSeries.coeff_expand, PowerSeries.coeff_map]
  split_ifs <;> simp

/-- Coefficient-wise modulo-$2$ congruence for $X T_o(X)$:
$X T_o(X) \equiv (X^2; X^2)_\infty \sum_{m=0}^\infty X^{m(6m+1)} (1 - X^{4m+1}) +
\sum_{m=0}^\infty X^{m(2m+1)} \pmod 2$. -/
theorem seriesTo_modTwo (n : ℕ) :
    PowerSeries.coeff n (X * seriesTo) ≡
      PowerSeries.coeff n
        (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) * seriesEvenP + oddTriSeries) [ZMOD 2] := by
  revert n
  rw [← mod2Map_eq_iff]
  have h17 := congrArg mod2Map pentagonalSeries_sq_mul_X_mul_seriesTo
  have hP2_mod : mod2Map (pentagonalSeries ℤ ^ 2) =
      mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) :=
    (mod2Map_eq_iff _ _).mpr pentagonalSeries_sq_modTwo
  simp only [map_mul, map_sub] at h17
  rw [hP2_mod, map_pow] at h17
  have hneg : ∀ A : (ZMod 2)⟦X⟧, -A = A := fun A ↦ by
    ext m; rw [map_neg]; have := zmod2_two_mul (PowerSeries.coeff m A); linear_combination -this
  have hsub : ∀ A B : (ZMod 2)⟦X⟧, A - B = A + B := fun A B ↦ by rw [sub_eq_add_neg, hneg]
  rw [hsub, sq, mul_assoc] at h17
  have hfactor :
      mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        (mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) * mod2Map seriesEvenP +
          mod2Map oddTriSeries) =
      mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
        (mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) * mod2Map seriesEvenP) +
      mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) * mod2Map oddTriSeries := by
    rw [mul_add]
  rw [← hfactor] at h17
  have hu : IsUnit (mod2Map (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))) := by
    have hp0 : pentagonal 0 = 0 := by simpa using pentagonal_neg_nat 0
    rw [PowerSeries.isUnit_iff_constantCoeff, mod2Map, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, show (0 : ℕ) = 2 * 0 by rfl, PowerSeries.coeff_expand_mul _ _ _ 0,
      ← hp0, coeff_pentagonalSeries_pentagonal]
    simp
  have hfin := hu.mul_left_cancel h17
  simpa [map_add, map_mul] using hfin

private lemma coeff_expand_two_pentagonal_modTwo_of_exists {a : ℕ}
    (h : ∃ k : ℤ, k * (3 * k + 1) = a) :
    PowerSeries.coeff a (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) ≡ 1 [ZMOD 2] := by
  obtain ⟨k, hk⟩ := h
  have h2p := two_mul_natCast_pentagonal_neg k
  have ha : a = 2 * pentagonal (-k) := by omega
  rw [ha, PowerSeries.coeff_expand_mul 2 (NeZero.ne 2) _ (pentagonal (-k)),
    coeff_pentagonalSeries_pentagonal]
  rcases Int.units_eq_one_or (Int.negOnePow (-k)) with hu | hu <;> rw [hu] <;> decide

private lemma coeff_expand_two_pentagonal_eq_zero_of_not_exists {a : ℕ}
    (h : ¬ ∃ k : ℤ, k * (3 * k + 1) = a) :
    PowerSeries.coeff a (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) = 0 := by
  rw [PowerSeries.coeff_expand]
  split_ifs with h2
  · obtain ⟨m, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left m two_pos]
    refine coeff_pentagonalSeries_eq_zero ℤ fun ⟨k, hk⟩ ↦ h ⟨-k, ?_⟩
    have h2p := two_mul_natCast_pentagonal k
    rw [show (-k) * (3 * (-k) + 1) = k * (3 * k - 1) by ring, ← h2p, hk]
    push_cast; ring
  · rfl

private lemma coeff_seriesEvenP_eq_sum (n : ℕ) :
    PowerSeries.coeff n seriesEvenP =
      (∑ m ∈ Finset.range (n + 1), if n = 6 * m ^ 2 + m then (1 : ℤ) else 0) -
        ∑ m ∈ Finset.range (n + 1), if n = 6 * m ^ 2 + 5 * m + 1 then 1 else 0 := by
  rw [seriesEvenP_def,
    (summable_evenP_terms.hasSum.map _ (WithPiTopology.continuous_coeff ℤ n)).tsum_eq.symm]
  have hfin : ∀ m : ℕ, m ∉ Finset.range (n + 1) →
      PowerSeries.coeff n ((X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) * (1 - X ^ (4 * m + 1))) = 0 := by
    intro m hm
    have hnm : n + 1 ≤ m := by rw [Finset.mem_range] at hm; omega
    have hlt : n < m * (6 * m + 1) := by nlinarith
    rw [mul_comm _ (1 - (X : ℤ⟦X⟧) ^ (4 * m + 1)),
      PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  change (∑' m : ℕ, PowerSeries.coeff n ((X : ℤ⟦X⟧) ^ (m * (6 * m + 1)) *
      (1 - X ^ (4 * m + 1)))) = _
  rw [tsum_eq_sum hfin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_sub, mul_one, ← pow_add, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    show m * (6 * m + 1) = 6 * m ^ 2 + m by ring,
    show 6 * m ^ 2 + m + (4 * m + 1) = 6 * m ^ 2 + 5 * m + 1 by ring]

private lemma int_modEq_sum {α : Type*} (s : Finset α) {f g : α → ℤ} {d : ℤ}
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD d]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD d] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- Coefficient-wise modulo-$2$ congruence identifying the $n$-th Taylor coefficient of
$(X^2; X^2)_\infty \sum_{m=0}^\infty X^{m(6m+1)}(1 - X^{4m+1})$ with
$u_1(n) + u_2(n) \pmod 2$. -/
theorem coeff_P2_mul_seriesEvenP_modTwo (n : ℕ) :
    PowerSeries.coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) * seriesEvenP) ≡
      (uCount1 n : ℤ) + (uCount2 n : ℤ) [ZMOD 2] := by
  classical
  rw [PowerSeries.coeff_mul, uCount1_eq_sum, uCount2_eq_sum]
  let S (km : ℤ × ℕ) : Prop := km.1 * (3 * km.1 + 1) + 6 * (km.2 : ℤ) ^ 2 + km.2 = n
  let T (km : ℤ × ℕ) : Prop := km.1 * (3 * km.1 + 1) + 6 * (km.2 : ℤ) ^ 2 + 5 * km.2 + 1 = n
  have h1 : ∀ a : ℕ, (if ∃ k : ℤ, k * (3 * k + 1) = a then (1 : ℤ) else 0) ≡
      PowerSeries.coeff a (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) [ZMOD 2] := fun a ↦ by
    split_ifs with ha
    · exact (coeff_expand_two_pentagonal_modTwo_of_exists ha).symm
    · rw [coeff_expand_two_pentagonal_eq_zero_of_not_exists ha]
  have h2 : ∀ b : ℕ,
      (if ∃ m : ℕ, 6 * m ^ 2 + m = b then (1 : ℤ) else 0) +
        (if ∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = b then 1 else 0) ≡
      PowerSeries.coeff b seriesEvenP [ZMOD 2] := fun b ↦ by
    have hs1 : (∑ m ∈ Finset.range (b + 1), if b = 6 * m ^ 2 + m then (1 : ℤ) else 0) =
        if ∃ m : ℕ, 6 * m ^ 2 + m = b then 1 else 0 := by
      split_ifs with hb
      · obtain ⟨m₀, hm₀⟩ := hb
        have hm₀_le : m₀ ≤ b := by rcases m₀ with _ | _ <;> [omega; nlinarith]
        rw [Finset.sum_eq_single m₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hm₀.symm h
        · intro m _ hne
          refine ite_eq_right_iff.mpr fun heq ↦ ?_
          have hinj : 6 * m ^ 2 + m = 6 * m₀ ^ 2 + m₀ := heq.symm.trans hm₀.symm
          rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨m, heq.symm⟩ hb
    have hs2 : (∑ m ∈ Finset.range (b + 1), if b = 6 * m ^ 2 + 5 * m + 1 then (1 : ℤ) else 0) =
        if ∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = b then 1 else 0 := by
      split_ifs with hb
      · obtain ⟨m₀, hm₀⟩ := hb
        have hm₀_le : m₀ ≤ b := by rcases m₀ with _ | _ <;> [omega; nlinarith]
        rw [Finset.sum_eq_single m₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hm₀.symm h
        · intro m _ hne
          refine ite_eq_right_iff.mpr fun heq ↦ ?_
          have hinj : 6 * m ^ 2 + 5 * m + 1 = 6 * m₀ ^ 2 + 5 * m₀ + 1 := heq.symm.trans hm₀.symm
          rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨m, heq.symm⟩ hb
    rw [coeff_seriesEvenP_eq_sum b, hs1, hs2, Int.modEq_iff_dvd]
    split_ifs <;> decide
  have hsum_mod :
      ∑ xy ∈ Finset.antidiagonal n,
        PowerSeries.coeff xy.1 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) *
          PowerSeries.coeff xy.2 seriesEvenP ≡
      ∑ xy ∈ Finset.antidiagonal n,
        (if ∃ k : ℤ, k * (3 * k + 1) = xy.1 then (1 : ℤ) else 0) *
          ((if ∃ m : ℕ, 6 * m ^ 2 + m = xy.2 then 1 else 0) +
            (if ∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = xy.2 then 1 else 0)) [ZMOD 2] :=
    int_modEq_sum _ fun xy _ ↦ ((h1 xy.1).symm.mul (h2 xy.2).symm)
  refine hsum_mod.trans ?_
  have hexpand :
      (∑ xy ∈ Finset.antidiagonal n,
        (if ∃ k : ℤ, k * (3 * k + 1) = xy.1 then (1 : ℤ) else 0) *
          ((if ∃ m : ℕ, 6 * m ^ 2 + m = xy.2 then 1 else 0) +
            (if ∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = xy.2 then 1 else 0))) =
      ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ Finset.range (24 * n + 4)).filter
          S).card +
        ((Finset.Icc (-(24 * n + 3 : ℤ)) (24 * n + 3) ×ˢ Finset.range (24 * n + 4)).filter
          T).card := by
    rw [Finset.sum_congr rfl fun xy _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
    congr 1
    · have hc : ∀ xy ∈ Finset.antidiagonal n,
          (if ∃ k : ℤ, k * (3 * k + 1) = xy.1 then (1 : ℤ) else 0) *
            (if ∃ m : ℕ, 6 * m ^ 2 + m = xy.2 then 1 else 0) =
          if (∃ k : ℤ, k * (3 * k + 1) = xy.1) ∧ (∃ m : ℕ, 6 * m ^ 2 + m = xy.2) then 1 else 0 :=
        fun xy _ ↦ by
          by_cases hA : ∃ k : ℤ, k * (3 * k + 1) = xy.1 <;>
            by_cases hB : ∃ m : ℕ, 6 * m ^ 2 + m = xy.2 <;>
            simp [hA, hB]
      rw [Finset.sum_congr rfl hc, Finset.sum_boole]
      norm_cast
      refine Finset.card_bij
        (fun xy hxy ↦
          (((Finset.mem_filter.mp hxy).2.1).choose, ((Finset.mem_filter.mp hxy).2.2).choose))
        ?_ ?_ ?_
      · intro xy hxy
        have hmem := Finset.mem_filter.mp hxy
        have hadd := Finset.mem_antidiagonal.mp hmem.1
        set k := hmem.2.1.choose
        set m := hmem.2.2.choose
        have hk : k * (3 * k + 1) = (xy.1 : ℤ) := hmem.2.1.choose_spec
        have hm : 6 * m ^ 2 + m = xy.2 := hmem.2.2.choose_spec
        have hk_bd : -(24 * n + 3 : ℤ) ≤ k ∧ k ≤ 24 * n + 3 := by
          have hk_le : k * (3 * k + 1) ≤ n := by linarith
          constructor <;> nlinarith
        have hm_lt : m < 24 * n + 4 := by nlinarith
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, S]
        exact ⟨⟨hk_bd, hm_lt⟩, by zify at hm hadd; linarith⟩
      · intro xy₁ hxy₁ xy₂ hxy₂ heq
        have h1 := Finset.mem_filter.mp hxy₁; have h2 := Finset.mem_filter.mp hxy₂
        have hk₁ := h1.2.1.choose_spec; have hm₁ := h1.2.2.choose_spec
        have hk₂ := h2.2.1.choose_spec; have hm₂ := h2.2.2.choose_spec
        have hk_eq : h1.2.1.choose = h2.2.1.choose := congrArg Prod.fst heq
        have hm_eq : h1.2.2.choose = h2.2.2.choose := congrArg Prod.snd heq
        ext
        · exact Nat.cast_injective (by rw [← hk₁, hk_eq, hk₂])
        · exact by rw [← hm₁, hm_eq, hm₂]
      · intro km hkm
        simp only [Finset.mem_filter, Finset.mem_product, S] at hkm
        have hk_nn : 0 ≤ km.1 * (3 * km.1 + 1) := by
          rcases le_or_gt 0 km.1 with h | h
          · exact mul_nonneg h (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
        have hto : ((km.1 * (3 * km.1 + 1)).toNat : ℤ) = km.1 * (3 * km.1 + 1) :=
          Int.toNat_of_nonneg hk_nn
        let xy : ℕ × ℕ := ((km.1 * (3 * km.1 + 1)).toNat, 6 * km.2 ^ 2 + km.2)
        refine ⟨xy, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_antidiagonal, xy]
          refine ⟨by zify; rw [hto]; linarith [hkm.2], ⟨km.1, hto.symm⟩, ⟨km.2, rfl⟩⟩
        · have hmem : (∃ k : ℤ, k * (3 * k + 1) = xy.1) ∧
              (∃ m : ℕ, 6 * m ^ 2 + m = xy.2) := ⟨⟨km.1, hto.symm⟩, ⟨km.2, rfl⟩⟩
          have hk_inj : ∀ k₁ k₂ : ℤ, k₁ * (3 * k₁ + 1) = k₂ * (3 * k₂ + 1) → k₁ = k₂ := by
            intro k₁ k₂ heq
            rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
            · exfalso
              have hf : (k₂ - k₁) * (3 * (k₁ + k₂) + 1) = 0 := by linarith
              rcases mul_eq_zero.mp hf with h0 | h0 <;> omega
            · rfl
            · exfalso
              have hf : (k₁ - k₂) * (3 * (k₁ + k₂) + 1) = 0 := by linarith
              rcases mul_eq_zero.mp hf with h0 | h0 <;> omega
          have hm_inj : ∀ m₁ m₂ : ℕ, 6 * m₁ ^ 2 + m₁ = 6 * m₂ ^ 2 + m₂ → m₁ = m₂ := by
            intro m₁ m₂ heq
            rcases lt_trichotomy m₁ m₂ with hlt | rfl | hlt
            · exfalso; nlinarith
            · rfl
            · exfalso; nlinarith
          ext
          · exact hk_inj _ _ (by rw [hmem.1.choose_spec]; dsimp [xy]; exact hto)
          · exact hm_inj _ _ (by rw [hmem.2.choose_spec])
    · have hc : ∀ xy ∈ Finset.antidiagonal n,
          (if ∃ k : ℤ, k * (3 * k + 1) = xy.1 then (1 : ℤ) else 0) *
            (if ∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = xy.2 then 1 else 0) =
          if (∃ k : ℤ, k * (3 * k + 1) = xy.1) ∧
              (∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = xy.2) then 1 else 0 :=
        fun xy _ ↦ by
          by_cases hA : ∃ k : ℤ, k * (3 * k + 1) = xy.1 <;>
            by_cases hB : ∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = xy.2 <;>
            simp [hA, hB]
      rw [Finset.sum_congr rfl hc, Finset.sum_boole]
      norm_cast
      refine Finset.card_bij
        (fun xy hxy ↦
          (((Finset.mem_filter.mp hxy).2.1).choose, ((Finset.mem_filter.mp hxy).2.2).choose))
        ?_ ?_ ?_
      · intro xy hxy
        have hmem := Finset.mem_filter.mp hxy
        have hadd := Finset.mem_antidiagonal.mp hmem.1
        set k := hmem.2.1.choose
        set m := hmem.2.2.choose
        have hk : k * (3 * k + 1) = (xy.1 : ℤ) := hmem.2.1.choose_spec
        have hm : 6 * m ^ 2 + 5 * m + 1 = xy.2 := hmem.2.2.choose_spec
        have hk_bd : -(24 * n + 3 : ℤ) ≤ k ∧ k ≤ 24 * n + 3 := by
          have hk_le : k * (3 * k + 1) ≤ n := by linarith
          constructor <;> nlinarith
        have hm_lt : m < 24 * n + 4 := by nlinarith
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, T]
        exact ⟨⟨hk_bd, hm_lt⟩, by zify at hm hadd; linarith⟩
      · intro xy₁ hxy₁ xy₂ hxy₂ heq
        have h1 := Finset.mem_filter.mp hxy₁; have h2 := Finset.mem_filter.mp hxy₂
        have hk₁ := h1.2.1.choose_spec; have hm₁ := h1.2.2.choose_spec
        have hk₂ := h2.2.1.choose_spec; have hm₂ := h2.2.2.choose_spec
        have hk_eq : h1.2.1.choose = h2.2.1.choose := congrArg Prod.fst heq
        have hm_eq : h1.2.2.choose = h2.2.2.choose := congrArg Prod.snd heq
        ext
        · exact Nat.cast_injective (by rw [← hk₁, hk_eq, hk₂])
        · exact by rw [← hm₁, hm_eq, hm₂]
      · intro km hkm
        simp only [Finset.mem_filter, Finset.mem_product, T] at hkm
        have hk_nn : 0 ≤ km.1 * (3 * km.1 + 1) := by
          rcases le_or_gt 0 km.1 with h | h
          · exact mul_nonneg h (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
        have hto : ((km.1 * (3 * km.1 + 1)).toNat : ℤ) = km.1 * (3 * km.1 + 1) :=
          Int.toNat_of_nonneg hk_nn
        let xy : ℕ × ℕ := ((km.1 * (3 * km.1 + 1)).toNat, 6 * km.2 ^ 2 + 5 * km.2 + 1)
        refine ⟨xy, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_antidiagonal, xy]
          refine ⟨by zify; rw [hto]; linarith [hkm.2], ⟨km.1, hto.symm⟩, ⟨km.2, rfl⟩⟩
        · have hmem : (∃ k : ℤ, k * (3 * k + 1) = xy.1) ∧
              (∃ m : ℕ, 6 * m ^ 2 + 5 * m + 1 = xy.2) := ⟨⟨km.1, hto.symm⟩, ⟨km.2, rfl⟩⟩
          have hk_inj : ∀ k₁ k₂ : ℤ, k₁ * (3 * k₁ + 1) = k₂ * (3 * k₂ + 1) → k₁ = k₂ := by
            intro k₁ k₂ heq
            rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
            · exfalso
              have hf : (k₂ - k₁) * (3 * (k₁ + k₂) + 1) = 0 := by linarith
              rcases mul_eq_zero.mp hf with h0 | h0 <;> omega
            · rfl
            · exfalso
              have hf : (k₁ - k₂) * (3 * (k₁ + k₂) + 1) = 0 := by linarith
              rcases mul_eq_zero.mp hf with h0 | h0 <;> omega
          have hm_inj : ∀ m₁ m₂ : ℕ,
              6 * m₁ ^ 2 + 5 * m₁ + 1 = 6 * m₂ ^ 2 + 5 * m₂ + 1 → m₁ = m₂ := by
            intro m₁ m₂ heq
            rcases lt_trichotomy m₁ m₂ with hlt | rfl | hlt
            · exfalso; nlinarith
            · rfl
            · exfalso; nlinarith
          ext
          · exact hk_inj _ _ (by rw [hmem.1.choose_spec]; dsimp [xy]; exact hto)
          · exact hm_inj _ _ (by rw [hmem.2.choose_spec])
  rw [hexpand]

/-- Modulo-$2$ congruence expressing $t_o(n)$ as $u(n + 1) + \chi(n) \pmod 2$ for every
$n \in \mathbb{N}$. -/
theorem toCoeff_modTwo_eq_sum (n : ℕ) :
    toCoeff n ≡ (uCount (n + 1) : ℤ) + chi n [ZMOD 2] := by
  have h1 := seriesTo_modTwo (n + 1)
  have hL : PowerSeries.coeff (n + 1) (X * seriesTo) = toCoeff n := by
    rw [← pow_one (X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
      Nat.add_sub_cancel, toCoeff_def]
  rw [hL, map_add] at h1
  have hM := coeff_P2_mul_seriesEvenP_modTwo (n + 1)
  have hC : PowerSeries.coeff (n + 1) oddTriSeries = chi n := by
    simpa using coeff_oddTriSeries_eq_chi (n + 1)
  rw [← Nat.cast_add, ← uCount_def] at hM
  exact h1.trans (hM.add (by rw [hC]))

/-- Equivalent odd-square criterion for `chi (n : ℤ)`:
$\chi(n) = 1 \iff \exists m \in \mathbb{N},\; 8n + 9 = (4m + 1)^2$. -/
theorem chi_eq_one_iff_eight_add_nine_sq (n : ℕ) :
    chi (n : ℤ) = 1 ↔ ∃ m : ℕ, 8 * n + 9 = (4 * m + 1) ^ 2 := by
  rw [chi_eq_one_iff]
  constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
  · zify; linarith
  · zify at hm; linarith

end SeriesIdentities

end Papers.arxiv_2607_07145
