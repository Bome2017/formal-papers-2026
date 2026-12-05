module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SectorCauchy
public import Papers.arxiv_2611_12688.Wronskian

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Exact Resummation, $q$-Borel Series, and Error Bounds

This module formalizes the coefficient identity `\eqref{cndn}` between $c_n$, $d_m$, and
$\alpha_\ell$, the $q$-Borel bound `\eqref{qborel2}` and power-series coincidence
`\eqref{normalqBorel}`, the finite-sum remainder identity `\eqref{RNresummation}`, and the
error-bound reduction for Theorem 6.1 (`\eqref{RNbound0}` / `\eqref{RNboundC}`) of
`arXiv:2611.12688v1` (§6–§7).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped BigOperators

section Resummation

/-! ### Euler $q$-exponential sums and $q$-Borel majorant `\eqref{qborel2}` -/

private lemma qPochhammer_self_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ]
    have hqpow_le : q * q ^ n ≤ 1 := by
      calc q * q ^ n ≤ 1 * 1 :=
            mul_le_mul hq1.le (pow_le_one₀ hq0 hq1.le) (pow_nonneg hq0 n) zero_le_one
        _ = 1 := one_mul 1
    calc TauCeti.qPochhammer q q n * (1 - q * q ^ n)
        ≤ 1 * (1 - q * q ^ n) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hqpow_le)
      _ ≤ 1 := by linarith [mul_nonneg hq0 (pow_nonneg hq0 n)]

private lemma summable_euler_majorant {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c r : ℝ}
    (hr : 0 ≤ r) :
    Summable fun l : ℕ ↦ c * (q ^ (l.choose 2) * r ^ l / TauCeti.qPochhammer q q l) := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  refine (QCalculus.summable_norm_euler_qPochhammerInf (q := q) hqnorm (-r)).mul_left c
    |>.congr fun l ↦ ?_
  have hqp : 0 ≤ TauCeti.qPochhammer q q l := (qPochhammer_self_pos hq0.le hq1 l).le
  have hnn : 0 ≤ q ^ (l.choose 2) * r ^ l / TauCeti.qPochhammer q q l := by positivity
  rw [show (-1 : ℝ) ^ l * q ^ (l.choose 2) * (-r) ^ l = q ^ (l.choose 2) * r ^ l by
      rw [← mul_rotate, ← mul_pow]; ring_nf,
    Real.norm_of_nonneg hnn]

private lemma int_choose_two_eq (n : ℕ) :
    ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (m : ℤ)
    have h1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = k := by omega
    have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (k + m) := by
      rw [mul_add 2 k, two_mul k, ← hk]; push_cast; ring
    rw [h1, h2]
    omega

/-- Euler's second $q$-exponential sum in the shifted form
$\sum_{\ell=0}^\infty \frac{q^{\frac{1}{2}\ell(\ell - 3)} w^\ell}{(q; q)_\ell}
= (-w / q; q)_\infty$. -/
theorem tsum_qpow_half_sub_three_div_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (w : ℂ) :
    (∑' l : ℕ, q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * w ^ l / TauCeti.qPochhammer q q l) =
      TauCeti.qPochhammerInf (-w / q) q := by
  have h := QCalculus.tsum_euler_qPochhammerInf hq (-w / q)
  rw [← h]
  refine tsum_congr fun l ↦ ?_
  have hexp : ((l : ℤ) * ((l : ℤ) - 3)) / 2 = ((l.choose 2 : ℕ) : ℤ) - (l : ℤ) := by
    rw [int_choose_two_eq l]
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self (l : ℤ)
    have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = m := by omega
    have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (m - l) := by linarith
    omega
  rw [hexp, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  have hneg : (-1 : ℂ) ^ l * (-w / q) ^ l = w ^ l / q ^ l := by
    rw [div_pow, ← mul_div_assoc, ← mul_pow]; ring_nf
  calc q ^ (l.choose 2) / q ^ l * w ^ l / TauCeti.qPochhammer q q l
      = q ^ (l.choose 2) * ((-1 : ℂ) ^ l * (-w / q) ^ l) /
          TauCeti.qPochhammer q q l := by rw [hneg]; ring
    _ = (-1 : ℂ) ^ l * q ^ (l.choose 2) * (-w / q) ^ l / TauCeti.qPochhammer q q l := by ring

/-- Shifted Euler $q$-exponential sum appearing in `\eqref{RNbound0}`:
$\sum_{\ell=0}^\infty \frac{q^{\frac{1}{2}\ell(\ell - 5)} D^\ell}{(q; q)_\ell}
= (-D q^{-2}; q)_\infty$. -/
theorem tsum_qpow_half_sub_five_div_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (D : ℂ) :
    (∑' l : ℕ, q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * D ^ l / TauCeti.qPochhammer q q l) =
      TauCeti.qPochhammerInf (-D / q ^ 2) q := by
  have h := QCalculus.tsum_euler_qPochhammerInf hq (-D / q ^ 2)
  rw [← h]
  refine tsum_congr fun l ↦ ?_
  have hexp : ((l : ℤ) * ((l : ℤ) - 5)) / 2 = ((l.choose 2 : ℕ) : ℤ) - 2 * (l : ℤ) := by
    rw [int_choose_two_eq l]
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self (l : ℤ)
    have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = m := by omega
    have h2 : (l : ℤ) * ((l : ℤ) - 5) = 2 * (m - 2 * l) := by linarith
    omega
  rw [hexp, zpow_sub₀ hq0, zpow_natCast, zpow_mul, zpow_ofNat, zpow_natCast]
  have hneg : (-1 : ℂ) ^ l * (-D / q ^ 2) ^ l = D ^ l / (q ^ 2) ^ l := by
    rw [div_pow, ← mul_div_assoc, ← mul_pow]; ring_nf
  calc q ^ (l.choose 2) / (q ^ 2) ^ l * D ^ l / TauCeti.qPochhammer q q l
      = q ^ (l.choose 2) * ((-1 : ℂ) ^ l * (-D / q ^ 2) ^ l) /
          TauCeti.qPochhammer q q l := by rw [hneg]; ring
    _ = (-1 : ℂ) ^ l * q ^ (l.choose 2) * (-D / q ^ 2) ^ l /
          TauCeti.qPochhammer q q l := by ring

/-- Summability and absolute bound `\eqref{qborel2}` for `qBorelMerom` away from its poles:
if $\sum_{m=0}^\ell |d_m \alpha_{\ell-m}| \le M D^\ell$ and $|t + q^{-m-1}| \ge \delta > 0$
for all $m \in \mathbb{N}$, then the series defining `qBorelMerom` converges absolutely and
$|B_q(t)| \le \frac{M}{q\delta} (-D|t|/q; q)_\infty$. -/
theorem summable_norm_qBorelMerom {q M D delta : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hdelta : 0 < delta) {a b : ℕ → ℂ} {t : ℂ}
    (hsum : ∀ l : ℕ, (∑ m ∈ Finset.range (l + 1), ‖dCoeff (q : ℂ) a b m *
      alphaCoeff (q : ℂ) a b (l - m)‖) ≤ M * D ^ l)
    (hpole : ∀ m : ℕ, delta ≤ ‖t + (q : ℂ) ^ (-(m + 1 : ℤ))‖) :
    Summable fun l : ℕ ↦ ‖t ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hmaj : Summable fun l : ℕ ↦ (M / (q * delta)) *
      (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) :=
    summable_euler_majorant hq0 hq1 (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hmaj
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqp_pos : 0 < TauCeti.qPochhammer q q l := qPochhammer_self_pos hq0.le hq1 l
  have hqp_le : TauCeti.qPochhammer q q l ≤ 1 := qPochhammer_self_le_one hq0.le hq1 l
  have hinner : ‖∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
        (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤ (M * D ^ l) / delta := by
    calc ‖∑ m ∈ Finset.range (l + 1), _‖
        ≤ ∑ m ∈ Finset.range (l + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
              (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (l + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ / delta := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hdelta (hpole m)
      _ = (∑ m ∈ Finset.range (l + 1),
            ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) / delta :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (M * D ^ l) / delta := div_le_div_of_nonneg_right (hsum l) hdelta.le
  have hqexp : (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) =
      ((l.choose 2 : ℕ) : ℤ) - ((l : ℤ) + 1) := by
    rw [int_choose_two_eq l]
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self (l : ℤ)
    have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = m := by omega
    have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (m - l) := by linarith
    omega
  have hqnorm_pow : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
      q ^ (l.choose 2) / (q ^ l * q) := by
    rw [hqexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
      zpow_sub₀ hq0.ne', zpow_natCast, zpow_add₀ hq0.ne', zpow_natCast, zpow_one]
  rw [norm_mul, norm_mul, norm_pow, hqnorm_pow]
  calc ‖t‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) *
        ‖∑ m ∈ Finset.range (l + 1), _‖
      ≤ ‖t‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ((M * D ^ l) / delta) := by
          gcongr
    _ = (M / (q * delta)) * (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l) := by
          rw [div_pow, mul_pow]; field_simp [hq0.ne', hdelta.ne']
    _ ≤ (M / (q * delta)) *
          (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) := by
          gcongr
          exact le_div_self (by positivity) hqp_pos hqp_le

/-- Proof of `\eqref{qborel2}`: under the conditions of `summable_norm_qBorelMerom`,
$\|B_q(t)\| \le \frac{M}{q\delta} (-D \|t\| / q; q)_\infty$. -/
theorem norm_qBorelMerom_le {q M D delta : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hdelta : 0 < delta) {a b : ℕ → ℂ} {t : ℂ}
    (hsum : ∀ l : ℕ, (∑ m ∈ Finset.range (l + 1), ‖dCoeff (q : ℂ) a b m *
      alphaCoeff (q : ℂ) a b (l - m)‖) ≤ M * D ^ l)
    (hpole : ∀ m : ℕ, delta ≤ ‖t + (q : ℂ) ^ (-(m + 1 : ℤ))‖) :
    ‖qBorelMerom (q : ℂ) a b t‖ ≤
      (M / (q * delta)) * TauCeti.qPochhammerInf (-(D * ‖t‖ / q)) q := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hs := summable_norm_qBorelMerom hq0 hq1 hM hD hdelta hsum hpole
  have hs_maj : Summable fun l : ℕ ↦ (M / (q * delta)) *
      (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) :=
    summable_euler_majorant hq0 hq1 (by positivity)
  have hle_each : ∀ l : ℕ,
      ‖t ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
        ∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤
      (M / (q * delta)) * (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) := by
    intro l
    have hqp_pos : 0 < TauCeti.qPochhammer q q l := qPochhammer_self_pos hq0.le hq1 l
    have hqp_le : TauCeti.qPochhammer q q l ≤ 1 := qPochhammer_self_le_one hq0.le hq1 l
    have hinner : ‖∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤ (M * D ^ l) / delta := by
      calc ‖∑ m ∈ Finset.range (l + 1), _‖
          ≤ ∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
                (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ / delta := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_div]
            exact div_le_div_of_nonneg_left (norm_nonneg _) hdelta (hpole m)
        _ = (∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) / delta :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (M * D ^ l) / delta := div_le_div_of_nonneg_right (hsum l) hdelta.le
    have hqexp : (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) =
        ((l.choose 2 : ℕ) : ℤ) - ((l : ℤ) + 1) := by
      rw [int_choose_two_eq l]
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self (l : ℤ)
      have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = m := by omega
      have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (m - l) := by linarith
      omega
    have hqnorm_pow : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
        q ^ (l.choose 2) / (q ^ l * q) := by
      rw [hqexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        zpow_sub₀ hq0.ne', zpow_natCast, zpow_add₀ hq0.ne', zpow_natCast, zpow_one]
    rw [norm_mul, norm_mul, norm_pow, hqnorm_pow]
    calc ‖t‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ‖∑ m ∈ Finset.range (l + 1), _‖
        ≤ ‖t‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ((M * D ^ l) / delta) := by gcongr
      _ = (M / (q * delta)) * (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l) := by
            rw [div_pow, mul_pow]; field_simp [hq0.ne', hdelta.ne']
      _ ≤ (M / (q * delta)) *
            (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) := by
            gcongr
            exact le_div_self (by positivity) hqp_pos hqp_le
  have heuler : (∑' l : ℕ, (-1 : ℝ) ^ l * q ^ (l.choose 2) * (-(D * ‖t‖ / q)) ^ l /
      TauCeti.qPochhammer q q l) = TauCeti.qPochhammerInf (-(D * ‖t‖ / q)) q :=
    QCalculus.tsum_euler_qPochhammerInf hqnorm (-(D * ‖t‖ / q))
  have heuler' : (∑' l : ℕ, q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) =
      TauCeti.qPochhammerInf (-(D * ‖t‖ / q)) q := by
    rw [← heuler]
    refine tsum_congr fun l ↦ ?_
    rw [← mul_rotate, ← mul_pow]; ring_nf
  rw [qBorelMerom_def]
  calc ‖∑' l : ℕ, _‖
      ≤ ∑' l : ℕ, ‖t ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          ∑ m ∈ Finset.range (l + 1),
            dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
              (t + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' l : ℕ, (M / (q * delta)) *
          (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) :=
        hs.tsum_le_tsum hle_each hs_maj
    _ = (M / (q * delta)) * TauCeti.qPochhammerInf (-(D * ‖t‖ / q)) q := by
        rw [tsum_mul_left, heuler']

/-! ### Exact coefficient identity `\eqref{cndn}` and Borel power series `\eqref{normalqBorel}` -/

private noncomputable def wHatSeq (q : ℂ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k *
    ∑ l ∈ Finset.range (k + 1),
      alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l

private lemma wHatSeq_rec {q : ℂ} (hq0 : q ≠ 0) (a b : ℕ → ℂ) :
    (wHatSeq q a b 0 = alphaCoeff q a b 0) ∧
      ∀ k : ℕ, wHatSeq q a b (k + 1) * q ^ (k + 1) + q ^ 2 * wHatSeq q a b k =
        alphaCoeff q a b (k + 1) := by
  refine ⟨by simp [wHatSeq], fun k ↦ ?_⟩
  have hcho : (((k + 1).choose 2 : ℕ) : ℤ) = ((k.choose 2 : ℕ) : ℤ) + (k : ℤ) := by
    rw [int_choose_two_eq (k + 1), int_choose_two_eq k]
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self (k : ℤ)
    have h1 : (k : ℤ) * ((k : ℤ) - 1) / 2 = m := by omega
    have h2 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) = 2 * (m + k) := by
      push_cast; linarith
    omega
  have hfac : q ^ (2 : ℤ) * q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k =
      -(q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) * q ^ (k + 1)) := by
    rw [hcho, neg_add, zpow_add₀ hq0]
    have hqk : q ^ (-(k : ℤ)) * q ^ (k : ℤ) = 1 := by
      rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
    rw [pow_succ (-q) k, pow_succ q k, zpow_ofNat]
    calc q ^ 2 * q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k
        = q ^ (-((k.choose 2 : ℕ) : ℤ)) * (q ^ (-(k : ℤ)) * q ^ (k : ℤ)) * q ^ 2 * (-q) ^ k := by
            rw [hqk]; ring
      _ = -(q ^ (-((k.choose 2 : ℕ) : ℤ)) * q ^ (-(k : ℤ)) * ((-q) ^ k * -q) * (q ^ k * q)) := by
            rw [zpow_natCast]; ring
  have hlast : q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) * q ^ (k + 1) *
      (alphaCoeff q a b (k + 1) * q ^ ((((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2) *
        (-1 : ℂ) ^ (k + 1)) = alphaCoeff q a b (k + 1) := by
    have hq_exp : -(((k + 1).choose 2 : ℕ) : ℤ) +
          (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2 +
        (k + 1 : ℤ) + (k + 1 : ℤ) = 0 := by
      rw [int_choose_two_eq (k + 1)]
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self ((k + 1 : ℕ) : ℤ)
      have h1 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2 = m := by omega
      have h2 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5) = 2 * (m - 2 * (k + 1)) := by
        rw [mul_sub 2 m, two_mul m, ← hm]; push_cast; ring
      omega
    have hpow_neg : (-q) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = q ^ (k + 1) := by
      rw [← mul_pow]; simp
    calc q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) * q ^ (k + 1) *
          (alphaCoeff q a b (k + 1) * q ^ ((((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2) *
            (-1 : ℂ) ^ (k + 1))
        = alphaCoeff q a b (k + 1) *
            (q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) *
              q ^ ((((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2) *
              (((-q) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) * q ^ (k + 1))) := by ring
      _ = alphaCoeff q a b (k + 1) *
            (q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) *
              q ^ ((((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2) *
              q ^ (k + 1 : ℤ) * q ^ (k + 1 : ℤ)) := by
            rw [hpow_neg, ← Nat.cast_add_one k, zpow_natCast]; ring
      _ = alphaCoeff q a b (k + 1) := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, hq_exp, zpow_zero, mul_one]
  have hcancel : q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) *
        (∑ l ∈ Finset.range (k + 1),
          alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l) *
        q ^ (k + 1) +
      q ^ 2 * (q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k *
        ∑ l ∈ Finset.range (k + 1),
          alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l) = 0 := by
    have hfac' : q ^ 2 * (q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k) =
        -(q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) * q ^ (k + 1)) := by
      rw [← mul_assoc]; simpa using hfac
    calc _ = (q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) * q ^ (k + 1) +
              q ^ 2 * (q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k)) *
            ∑ l ∈ Finset.range (k + 1),
              alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l := by ring
      _ = 0 := by rw [hfac', add_neg_cancel, zero_mul]
  dsimp only [wHatSeq]
  rw [Finset.sum_range_succ]
  calc (q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) *
          ((∑ x ∈ Finset.range (k + 1),
              alphaCoeff q a b x * q ^ (((x : ℤ) * ((x : ℤ) - 5)) / 2) * (-1 : ℂ) ^ x) +
            alphaCoeff q a b (k + 1) *
              q ^ ((((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2) *
              (-1 : ℂ) ^ (k + 1))) * q ^ (k + 1) +
        q ^ 2 * (q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k *
          ∑ l ∈ Finset.range (k + 1),
            alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l)
      = (q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) *
            (∑ l ∈ Finset.range (k + 1),
              alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l) *
            q ^ (k + 1) +
          q ^ 2 * (q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k *
            ∑ l ∈ Finset.range (k + 1),
              alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l)) +
        q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) * (-q) ^ (k + 1) * q ^ (k + 1) *
          (alphaCoeff q a b (k + 1) *
            q ^ ((((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 5)) / 2) * (-1 : ℂ) ^ (k + 1)) := by
          ring
    _ = alphaCoeff q a b (k + 1) := by rw [hcancel, zero_add, hlast]

private lemma powerSeries_dCoeff_eq {q : ℂ} (hq0 : q ≠ 0) (hq_ne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (a b : ℕ → ℂ) (ha0 : a 0 = 1) :
    PowerSeries.rescale (q⁻¹ ^ 2) (PowerSeries.mk (dCoeff q a b)) -
        PowerSeries.mk a * PowerSeries.rescale q⁻¹ (PowerSeries.mk (dCoeff q a b)) -
        PowerSeries.C q * PowerSeries.X * PowerSeries.mk b * PowerSeries.mk (dCoeff q a b) =
      0 := by
  set A : PowerSeries ℂ := PowerSeries.mk a
  set B : PowerSeries ℂ := PowerSeries.mk b
  set U : PowerSeries ℂ := PowerSeries.mk (dCoeff q a b)
  ext n
  simp only [map_sub, map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp [A, B, U, ha0, PowerSeries.coeff_rescale, mul_assoc (PowerSeries.C q) PowerSeries.X B,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_mul (n + 1) A,
      PowerSeries.coeff_mul (n + 1) (PowerSeries.C q * PowerSeries.X * B),
      PowerSeries.coeff_rescale]
    have hconv : (∑ p ∈ Finset.antidiagonal (n + 1),
        PowerSeries.coeff p.1 (PowerSeries.C q * PowerSeries.X * B) * PowerSeries.coeff p.2 U) =
        q * ∑ k ∈ Finset.range (n + 1), b (n - k) * dCoeff q a b k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (PowerSeries.C q * PowerSeries.X * B) * PowerSeries.coeff j U)]
      rw [Finset.sum_range_succ']
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, zero_mul, add_zero]
      rw [Finset.mul_sum,
        ← Finset.sum_range_reflect (fun k ↦ q * (b (n - k) * dCoeff q a b k)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - (k + 1) = n - k by omega, show n + 1 - 1 - k = n - k by omega,
        show n - (n - k) = k by omega, mul_assoc (PowerSeries.C q) PowerSeries.X B,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [B, U, PowerSeries.coeff_mk]; ring
    rw [hconv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i A * PowerSeries.coeff j (PowerSeries.rescale q⁻¹ U)),
      Finset.sum_range_succ']
    simp only [A, U, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.sub_zero, ha0,
      one_mul]
    have hsum_A : (∑ k ∈ Finset.range (n + 1),
        a (n + 1 - k) * (q⁻¹ ^ k * dCoeff q a b k)) =
        ∑ k ∈ Finset.range (n + 1),
          q ^ (-(k : ℤ)) * dCoeff q a b k * a (n + 1 - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zpow_neg, zpow_natCast, inv_pow]; ring
    have hsum_B : q * ∑ k ∈ Finset.range (n + 1), b (n - k) * dCoeff q a b k =
        ∑ k ∈ Finset.range (n + 1),
          q ^ (-(k : ℤ)) * dCoeff q a b k * (q ^ (k + 1) * b (n - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zpow_neg, zpow_natCast, pow_succ]
      field_simp [hq0]
    have hlead : (q⁻¹ ^ 2) ^ (n + 1) * dCoeff q a b (n + 1) -
        q⁻¹ ^ (n + 1) * dCoeff q a b (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          q ^ (-(k : ℤ)) * dCoeff q a b k * (a (n + 1 - k) + q ^ (k + 1) * b (n - k)) := by
      have hfac : (q⁻¹ ^ 2) ^ (n + 1) - q⁻¹ ^ (n + 1) =
          (1 - q ^ (n + 1)) / q ^ (2 * (n + 1)) := by
        rw [inv_pow, inv_pow, ← pow_mul, mul_comm 2 (n + 1), pow_mul, sq]
        field_simp [pow_ne_zero (n + 1) hq0]
        rw [one_div_pow, sq]
        field_simp [pow_ne_zero (n + 1) hq0]
      calc (q⁻¹ ^ 2) ^ (n + 1) * dCoeff q a b (n + 1) -
            q⁻¹ ^ (n + 1) * dCoeff q a b (n + 1)
          = ((q⁻¹ ^ 2) ^ (n + 1) - q⁻¹ ^ (n + 1)) * dCoeff q a b (n + 1) := by ring
        _ = ((1 - q ^ (n + 1)) / q ^ (2 * (n + 1))) *
              ((q ^ (2 * (n + 1)) / (1 - q ^ (n + 1))) *
                ∑ k ∈ Finset.range (n + 1),
                  q ^ (-(k : ℤ)) * dCoeff q a b k *
                    (a (n + 1 - k) + q ^ (k + 1) * b (n - k))) := by
              rw [hfac, dCoeff_succ]
        _ = _ := by
              have hq2 : q ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hq0
              have h1q : 1 - q ^ (n + 1) ≠ 0 := hq_ne n
              field_simp [hq2, h1q]
    have hrefl : (∑ x ∈ Finset.range (n + 1),
        a (x + 1) * (q⁻¹ ^ (n + 1 - (x + 1)) * dCoeff q a b (n + 1 - (x + 1)))) =
        ∑ k ∈ Finset.range (n + 1), a (n + 1 - k) * (q⁻¹ ^ k * dCoeff q a b k) := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ a (n + 1 - k) * (q⁻¹ ^ k * dCoeff q a b k)) (n + 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [show n + 1 - 1 - x = n - x by omega, show n + 1 - (n - x) = x + 1 by omega,
        show n + 1 - (x + 1) = n - x by omega]
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        q ^ (-(k : ℤ)) * dCoeff q a b k * (a (n + 1 - k) + q ^ (k + 1) * b (n - k))) =
        (∑ k ∈ Finset.range (n + 1), q ^ (-(k : ℤ)) * dCoeff q a b k * a (n + 1 - k)) +
        ∑ k ∈ Finset.range (n + 1),
          q ^ (-(k : ℤ)) * dCoeff q a b k * (q ^ (k + 1) * b (n - k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrefl, hsum_A, hsum_B]
    calc (q⁻¹ ^ 2) ^ (n + 1) * dCoeff q a b (n + 1) -
          (∑ k ∈ Finset.range (n + 1), q ^ (-(k : ℤ)) * dCoeff q a b k * a (n + 1 - k) +
            q⁻¹ ^ (n + 1) * dCoeff q a b (n + 1)) -
          ∑ k ∈ Finset.range (n + 1),
            q ^ (-(k : ℤ)) * dCoeff q a b k * (q ^ (k + 1) * b (n - k))
        = ((q⁻¹ ^ 2) ^ (n + 1) * dCoeff q a b (n + 1) -
            q⁻¹ ^ (n + 1) * dCoeff q a b (n + 1)) -
          ((∑ k ∈ Finset.range (n + 1), q ^ (-(k : ℤ)) * dCoeff q a b k * a (n + 1 - k)) +
            ∑ k ∈ Finset.range (n + 1),
              q ^ (-(k : ℤ)) * dCoeff q a b k * (q ^ (k + 1) * b (n - k))) := by ring
      _ = 0 := by rw [hlead, hsplit, sub_self]

private lemma powerSeries_betaCoeff_eq {q : ℂ} (hq0 : q ≠ 0) (hq_ne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (b : ℕ → ℂ) (hb0 : b 0 = 1) :
    PowerSeries.rescale q⁻¹ (PowerSeries.mk (betaCoeff q b)) =
      PowerSeries.mk b * PowerSeries.mk (betaCoeff q b) := by
  set B : PowerSeries ℂ := PowerSeries.mk b
  set Beta : PowerSeries ℂ := PowerSeries.mk (betaCoeff q b)
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mul]
  cases n with
  | zero => simp [B, Beta, hb0]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i B * PowerSeries.coeff j Beta), Finset.sum_range_succ']
    simp only [B, Beta, PowerSeries.coeff_mk, hb0, one_mul]
    have hfac : q⁻¹ ^ (n + 1) - 1 = (1 - q ^ (n + 1)) / q ^ (n + 1) := by
      rw [inv_pow]; field_simp [hq0]
    have hlead : q⁻¹ ^ (n + 1) * betaCoeff q b (n + 1) - betaCoeff q b (n + 1) =
        ∑ k ∈ Finset.range (n + 1), betaCoeff q b k * b (n + 1 - k) := by
      calc q⁻¹ ^ (n + 1) * betaCoeff q b (n + 1) - betaCoeff q b (n + 1)
          = (q⁻¹ ^ (n + 1) - 1) * betaCoeff q b (n + 1) := by ring
        _ = ((1 - q ^ (n + 1)) / q ^ (n + 1)) *
              ((q ^ (n + 1) / (1 - q ^ (n + 1))) *
                ∑ k ∈ Finset.range (n + 1), betaCoeff q b k * b (n + 1 - k)) := by
              rw [hfac, betaCoeff_succ]
        _ = _ := by
              have hq1 : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
              have h1q : 1 - q ^ (n + 1) ≠ 0 := hq_ne n
              field_simp [hq1, h1q]
    have hcomm : (∑ x ∈ Finset.range (n + 1), b (x + 1) * betaCoeff q b (n + 1 - (x + 1))) =
        ∑ k ∈ Finset.range (n + 1), betaCoeff q b k * b (n + 1 - k) := by
      rw [← Finset.sum_range_reflect (fun k ↦ betaCoeff q b k * b (n + 1 - k)) (n + 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [show n + 1 - 1 - x = n - x by omega, show n + 1 - (n - x) = x + 1 by omega,
        show n + 1 - (x + 1) = n - x by omega, mul_comm]
    rw [hcomm]
    linear_combination hlead

private lemma powerSeries_alphaCoeff_eq (q : ℂ) (a b : ℕ → ℂ) :
    PowerSeries.mk (alphaCoeff q a b) *
        (PowerSeries.rescale q (PowerSeries.mk (dCoeff q a b)) *
          PowerSeries.mk (dCoeff q a b)) =
      PowerSeries.rescale q (PowerSeries.mk (betaCoeff q b)) := by
  set U : PowerSeries ℂ := PowerSeries.mk (dCoeff q a b)
  set Beta : PowerSeries ℂ := PowerSeries.mk (betaCoeff q b)
  set Alpha : PowerSeries ℂ := PowerSeries.mk (alphaCoeff q a b)
  ext n
  simp only [PowerSeries.coeff_rescale]
  have hU_prod : ∀ r' : ℕ, PowerSeries.coeff r' (PowerSeries.rescale q U * U) =
      ∑ k ∈ Finset.range (r' + 1), dCoeff q a b k * dCoeff q a b (r' - k) * q ^ k := by
    intro r'
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.rescale q U) * PowerSeries.coeff j U)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [U, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]; ring
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i Alpha * PowerSeries.coeff j (PowerSeries.rescale q U * U))]
  simp only [Alpha, Beta, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [hU_prod 0, alphaCoeff_zero, betaCoeff_zero]
  | succ n =>
    rw [Finset.sum_range_succ, Nat.sub_self, hU_prod 0]
    have hp0 : (∑ k ∈ Finset.range (0 + 1), dCoeff q a b k * dCoeff q a b (0 - k) * q ^ k) = 1 :=
      by simp
    rw [hp0, mul_one, alphaCoeff_succ]
    have hsum : (∑ m ∈ Finset.range (n + 1),
        alphaCoeff q a b m * PowerSeries.coeff (n + 1 - m) (PowerSeries.rescale q U * U)) =
        ∑ m ∈ Finset.range (n + 1), alphaCoeff q a b m *
          ∑ k ∈ Finset.range (n + 2 - m),
            dCoeff q a b k * dCoeff q a b (n + 1 - m - k) * q ^ k := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt := Finset.mem_range.mp hm
      rw [hU_prod (n + 1 - m), show n + 1 - m + 1 = n + 2 - m by omega]
    rw [hsum]; ring

private lemma powerSeries_wHatSeq_eq {q : ℂ} (hq0 : q ≠ 0) (a b : ℕ → ℂ) :
    PowerSeries.rescale q (PowerSeries.mk (wHatSeq q a b)) +
        PowerSeries.C (q ^ 2) * PowerSeries.X * PowerSeries.mk (wHatSeq q a b) =
      PowerSeries.mk (alphaCoeff q a b) := by
  set W : PowerSeries ℂ := PowerSeries.mk (wHatSeq q a b)
  set Alpha : PowerSeries ℂ := PowerSeries.mk (alphaCoeff q a b)
  ext n
  have hrec := wHatSeq_rec hq0 a b
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_rescale, mul_assoc (PowerSeries.C (q ^ 2)) PowerSeries.X W,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
    simp [W, Alpha, hrec.1]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, W, Alpha]
    rw [mul_assoc (PowerSeries.C (q ^ 2)) PowerSeries.X W, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      mul_comm (q ^ (n + 1)) (wHatSeq q a b (n + 1))]
    exact hrec.2 n

private lemma powerSeries_cCoeff_eq {q : ℂ} (hq0 : q ≠ 0) (hq_ne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (a b : ℕ → ℂ) (ha0 : a 0 = 1) (hb0 : b 0 = 1) :
    PowerSeries.X *
        PowerSeries.rescale (q⁻¹ ^ 2)
          (PowerSeries.mk fun n ↦ cCoeff q a b n * q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n) +
      PowerSeries.mk a *
        PowerSeries.rescale q⁻¹
          (PowerSeries.mk fun n ↦ cCoeff q a b n * q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n) -
      PowerSeries.mk b *
        (PowerSeries.mk fun n ↦ cCoeff q a b n * q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n) =
      0 := by
  set A : PowerSeries ℂ := PowerSeries.mk a
  set B : PowerSeries ℂ := PowerSeries.mk b
  set cT : ℕ → ℂ := fun n ↦ cCoeff q a b n * q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n
  set Cps : PowerSeries ℂ := PowerSeries.mk cT
  ext n
  simp only [map_sub, map_zero]
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_zero_X_mul, zero_add, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    simp [A, B, Cps, cT, ha0, hb0, PowerSeries.coeff_rescale]
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_mul (n + 1) A, PowerSeries.coeff_mul (n + 1) B]
    simp only [PowerSeries.coeff_rescale]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i A * (q⁻¹ ^ j * PowerSeries.coeff j Cps)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i B * PowerSeries.coeff j Cps),
      Finset.sum_range_succ' (fun k ↦ PowerSeries.coeff k A * (q⁻¹ ^ (n + 1 - k) *
        PowerSeries.coeff (n + 1 - k) Cps)),
      Finset.sum_range_succ' (fun k ↦ PowerSeries.coeff k B * PowerSeries.coeff (n + 1 - k) Cps)]
    simp only [A, B, Cps, PowerSeries.coeff_mk, Nat.sub_zero, ha0, hb0, one_mul]
    have hreflA : (∑ x ∈ Finset.range (n + 1), a (x + 1) * (q⁻¹ ^ (n + 1 - (x + 1)) *
        cT (n + 1 - (x + 1)))) =
        ∑ k ∈ Finset.range (n + 1), a (n + 1 - k) * (q⁻¹ ^ k * cT k) := by
      rw [← Finset.sum_range_reflect (fun k ↦ a (n + 1 - k) * (q⁻¹ ^ k * cT k)) (n + 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [show n + 1 - 1 - x = n - x by omega, show n + 1 - (n - x) = x + 1 by omega,
        show n + 1 - (x + 1) = n - x by omega]
    have hreflB : (∑ x ∈ Finset.range (n + 1), b (x + 1) * cT (n + 1 - (x + 1))) =
        ∑ k ∈ Finset.range (n + 1), b (n + 1 - k) * cT k := by
      rw [← Finset.sum_range_reflect (fun k ↦ b (n + 1 - k) * cT k) (n + 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [show n + 1 - 1 - x = n - x by omega, show n + 1 - (n - x) = x + 1 by omega,
        show n + 1 - (x + 1) = n - x by omega]
    rw [hreflA, hreflB]
    have hc_rec : (1 - q ^ (n + 1)) * cCoeff q a b (n + 1) =
        cCoeff q a b n - ∑ m ∈ Finset.range (n + 1), cCoeff q a b m * (-1 : ℂ) ^ (n + 1 - m) *
          q ^ ((n + 1).choose 2 - m.choose 2) * (a (n + 1 - m) - b (n + 1 - m) * q ^ m) := by
      rw [cCoeff_succ, mul_inv_cancel_left₀ (hq_ne n)]
    have hlead : (q⁻¹ ^ (n + 1) * cT (n + 1)) - cT (n + 1) =
        q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (n + 1) *
          (cCoeff q a b n - ∑ m ∈ Finset.range (n + 1), cCoeff q a b m * (-1 : ℂ) ^ (n + 1 - m) *
            q ^ ((n + 1).choose 2 - m.choose 2) * (a (n + 1 - m) - b (n + 1 - m) * q ^ m)) := by
      rw [← hc_rec]; dsimp only [cT]
      have h1 : (q⁻¹ ^ (n + 1) - 1) * (-q) ^ (n + 1) = (1 - q ^ (n + 1)) * (-1 : ℂ) ^ (n + 1) := by
        rw [inv_pow, neg_eq_neg_one_mul q, mul_pow]; field_simp [pow_ne_zero (n + 1) hq0]
      linear_combination (q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * cCoeff q a b (n + 1)) * h1
    have hcho_step : ((q⁻¹ ^ 2) ^ n * cT n) +
        q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (n + 1) * cCoeff q a b n = 0 := by
      dsimp only [cT]
      have hcho : (((n + 1).choose 2 : ℕ) : ℤ) = ((n.choose 2 : ℕ) : ℤ) + (n : ℤ) := by
        have hch : (n + 1).choose 2 = n.choose 2 + n := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        rw [hch, Nat.cast_add]
      have hq_fac : (q⁻¹ ^ 2) ^ n * q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n =
          q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ n := by
        rw [hcho, neg_add, zpow_add₀ hq0, inv_pow, inv_pow, ← pow_mul, mul_comm 2 n, pow_mul, sq,
          neg_eq_neg_one_mul q, mul_pow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        field_simp [pow_ne_zero n hq0]
      rw [pow_succ (-1 : ℂ) n]
      linear_combination cCoeff q a b n * hq_fac
    have hsum_cancel :
        (∑ k ∈ Finset.range (n + 1), a (n + 1 - k) * (q⁻¹ ^ k * cT k)) -
          (∑ k ∈ Finset.range (n + 1), b (n + 1 - k) * cT k) =
        q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ (n + 1) *
          ∑ m ∈ Finset.range (n + 1), cCoeff q a b m * (-1 : ℂ) ^ (n + 1 - m) *
            q ^ ((n + 1).choose 2 - m.choose 2) * (a (n + 1 - m) - b (n + 1 - m) * q ^ m) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_cho : m.choose 2 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have hq_exp : q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) *
            q ^ (((n + 1).choose 2 - m.choose 2 : ℕ) : ℤ) = q ^ (-((m.choose 2 : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hm_cho, ← zpow_add₀ hq0]; congr 1; omega
      have hneg_exp : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1 - m) = (-1 : ℂ) ^ m := by
        rw [← pow_add, show n + 1 + (n + 1 - m) = 2 * (n + 1 - m) + m by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      dsimp only [cT]
      calc a (n + 1 - m) * (q⁻¹ ^ m * (cCoeff q a b m * q ^ (-((m.choose 2 : ℕ) : ℤ)) *
              (-q) ^ m)) -
            b (n + 1 - m) * (cCoeff q a b m * q ^ (-((m.choose 2 : ℕ) : ℤ)) * (-q) ^ m)
          = cCoeff q a b m * q ^ (-((m.choose 2 : ℕ) : ℤ)) * (-1 : ℂ) ^ m *
              (a (n + 1 - m) - b (n + 1 - m) * q ^ m) := by
              rw [neg_eq_neg_one_mul q, mul_pow, inv_pow]
              field_simp [pow_ne_zero m hq0]
        _ = _ := by rw [← hq_exp, ← hneg_exp, zpow_natCast]; ring
    linear_combination hlead + hcho_step + hsum_cancel

private lemma powerSeries_qdiff_eq_zero {q : ℂ} (hq0 : q ≠ 0)
    (hq_ne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1) {F : PowerSeries ℂ}
    (hF0 : PowerSeries.coeff 0 F = 0)
    (hFeq : PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) F +
      PowerSeries.mk a * PowerSeries.rescale q⁻¹ F - PowerSeries.mk b * F = 0) :
    F = 0 := by
  have hzero : ∀ n : ℕ, PowerSeries.coeff n F = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact hF0
      | succ n =>
        have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hFeq
        rw [map_sub, map_add, map_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
          PowerSeries.coeff_mul (n + 1) (PowerSeries.mk a),
          PowerSeries.coeff_mul (n + 1) (PowerSeries.mk b)] at hcoeff
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            PowerSeries.coeff i (PowerSeries.mk a) *
              PowerSeries.coeff j (PowerSeries.rescale q⁻¹ F)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            PowerSeries.coeff i (PowerSeries.mk b) * PowerSeries.coeff j F),
          Finset.sum_range_succ' (fun k ↦ PowerSeries.coeff k (PowerSeries.mk a) *
            PowerSeries.coeff (n + 1 - k) (PowerSeries.rescale q⁻¹ F)),
          Finset.sum_range_succ' (fun k ↦ PowerSeries.coeff k (PowerSeries.mk b) *
            PowerSeries.coeff (n + 1 - k) F)] at hcoeff
        have hFn : PowerSeries.coeff n F = 0 := ih n (Nat.lt_succ_self n)
        have hsumA : (∑ x ∈ Finset.range (n + 1),
            PowerSeries.coeff (x + 1) (PowerSeries.mk a) *
              PowerSeries.coeff (n + 1 - (x + 1)) (PowerSeries.rescale q⁻¹ F)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [PowerSeries.coeff_rescale, ih (n + 1 - (x + 1)) (by omega), mul_zero, mul_zero]
        have hsumB : (∑ x ∈ Finset.range (n + 1),
            PowerSeries.coeff (x + 1) (PowerSeries.mk b) *
              PowerSeries.coeff (n + 1 - (x + 1)) F) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [ih (n + 1 - (x + 1)) (by omega), mul_zero]
        rw [hsumA, hsumB, zero_add, zero_add, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, ha0, hb0, one_mul, one_mul, Nat.sub_zero, hFn, mul_zero,
          zero_add] at hcoeff
        have h1q : q⁻¹ ^ (n + 1) - 1 ≠ 0 := by
          rw [inv_pow]
          intro h0
          have hq : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
          apply hq_ne n
          have : (q ^ (n + 1))⁻¹ = 1 := sub_eq_zero.mp h0
          have : q ^ (n + 1) = 1 := by simpa using congrArg Inv.inv this
          rw [this, sub_self]
        have hmul : (q⁻¹ ^ (n + 1) - 1) * PowerSeries.coeff (n + 1) F = 0 := by
          linear_combination hcoeff
        exact (mul_eq_zero.mp hmul).resolve_left h1q
  ext n; exact hzero n

/-- Exact coefficient identity `\eqref{cndn}`: for $q \ne 0$ with $1 - q^{n+1} \ne 0$ for all
$n \in \mathbb{N}$ and $a_0 = b_0 = 1$,
$c_n = \sum_{m=0}^n d_m q^{-\binom{m}{2} + (n-2)m} \sum_{\ell=0}^{n-m} \alpha_\ell
q^{\frac{1}{2}\ell(\ell-5)} (-1)^{\ell+m}$. -/
theorem cCoeff_eq_sum_dCoeff_alphaCoeff {q : ℂ} (hq0 : q ≠ 0)
    (hq_ne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (n : ℕ) :
    cCoeff q a b n =
      ∑ m ∈ Finset.range (n + 1),
        dCoeff q a b m * q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ (l + m) := by
  set A : PowerSeries ℂ := PowerSeries.mk a
  set B : PowerSeries ℂ := PowerSeries.mk b
  set U : PowerSeries ℂ := PowerSeries.mk (dCoeff q a b)
  set Beta : PowerSeries ℂ := PowerSeries.mk (betaCoeff q b)
  set Alpha : PowerSeries ℂ := PowerSeries.mk (alphaCoeff q a b)
  set W : PowerSeries ℂ := PowerSeries.mk (wHatSeq q a b)
  set Y : PowerSeries ℂ := U * W
  set cT : ℕ → ℂ := fun k ↦ cCoeff q a b k * q ^ (-((k.choose 2 : ℕ) : ℤ)) * (-q) ^ k
  set Cps : PowerSeries ℂ := PowerSeries.mk cT
  have hU_eq := powerSeries_dCoeff_eq hq0 hq_ne a b ha0
  have hB_eq := powerSeries_betaCoeff_eq hq0 hq_ne b hb0
  have hA_eq := powerSeries_alphaCoeff_eq q a b
  have hW_eq := powerSeries_wHatSeq_eq hq0 a b
  have hC_eq := powerSeries_cCoeff_eq hq0 hq_ne a b ha0 hb0
  have hW1_q : PowerSeries.rescale q Y * U +
      PowerSeries.C (q ^ 2) * PowerSeries.X * Y * PowerSeries.rescale q U =
      PowerSeries.rescale q Beta := by
    dsimp only [Y]
    rw [map_mul]
    calc PowerSeries.rescale q U * PowerSeries.rescale q W * U +
          PowerSeries.C (q ^ 2) * PowerSeries.X * (U * W) * PowerSeries.rescale q U
        = (PowerSeries.rescale q W + PowerSeries.C (q ^ 2) * PowerSeries.X * W) *
            (PowerSeries.rescale q U * U) := by ring
      _ = Alpha * (PowerSeries.rescale q U * U) := by rw [hW_eq]
      _ = PowerSeries.rescale q Beta := hA_eq
  have hres_inv : ∀ F : PowerSeries ℂ, PowerSeries.rescale q⁻¹ (PowerSeries.rescale q F) = F :=
    fun F ↦ by rw [PowerSeries.rescale_rescale, mul_inv_cancel₀ hq0, PowerSeries.rescale_one]; rfl
  have hres_C : ∀ c : ℂ, PowerSeries.rescale q⁻¹ (PowerSeries.C c) = PowerSeries.C c := by
    intro c; ext k; cases k <;> simp
  have hW1 : Y * PowerSeries.rescale q⁻¹ U +
      PowerSeries.C q * PowerSeries.X * PowerSeries.rescale q⁻¹ Y * U = Beta := by
    have h := congrArg (PowerSeries.rescale q⁻¹) hW1_q
    simp only [map_add, map_mul, hres_C, PowerSeries.rescale_X, hres_inv] at h
    have hq_simp : PowerSeries.C (q ^ 2) * (PowerSeries.C q⁻¹ * PowerSeries.X) =
        PowerSeries.C q * PowerSeries.X := by
      rw [← mul_assoc, ← map_mul, sq, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    rw [hq_simp] at h
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have hW2 : PowerSeries.rescale q⁻¹ Y * PowerSeries.rescale (q⁻¹ ^ 2) U +
      PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Y * PowerSeries.rescale q⁻¹ U =
      PowerSeries.rescale q⁻¹ Beta := by
    have h := congrArg (PowerSeries.rescale q⁻¹) hW1
    simp only [map_add, map_mul, hres_C, PowerSeries.rescale_X,
      PowerSeries.rescale_rescale, ← sq] at h
    have hq_simp : PowerSeries.C q * (PowerSeries.C q⁻¹ * PowerSeries.X) = PowerSeries.X := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0, map_one, one_mul]
    rw [hq_simp] at h
    exact h
  have hprod : PowerSeries.rescale q⁻¹ U *
      (PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Y +
        A * PowerSeries.rescale q⁻¹ Y - B * Y) = 0 := by
    calc PowerSeries.rescale q⁻¹ U *
          (PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Y +
            A * PowerSeries.rescale q⁻¹ Y - B * Y)
        = (PowerSeries.rescale q⁻¹ Y * PowerSeries.rescale (q⁻¹ ^ 2) U +
            PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Y * PowerSeries.rescale q⁻¹ U) -
          B * (Y * PowerSeries.rescale q⁻¹ U +
            PowerSeries.C q * PowerSeries.X * PowerSeries.rescale q⁻¹ Y * U) +
          (PowerSeries.rescale q⁻¹ Beta - B * Beta) -
          PowerSeries.rescale q⁻¹ Y *
            (PowerSeries.rescale (q⁻¹ ^ 2) U - A * PowerSeries.rescale q⁻¹ U -
              PowerSeries.C q * PowerSeries.X * B * U) := by
          dsimp only [A, B, U, Beta] at *
          rw [hB_eq, sub_self, add_zero]
          ring
      _ = 0 := by
          dsimp only [A, B, U, Beta] at *
          rw [hW2, hW1, hB_eq, hU_eq]
          ring
  have hU_unit : IsUnit (PowerSeries.rescale q⁻¹ U) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_rescale]
    simp [U]
  have hY_eq : PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Y +
      A * PowerSeries.rescale q⁻¹ Y - B * Y = 0 :=
    hU_unit.mul_right_eq_zero.mp hprod
  have hYC : Y - Cps = 0 := by
    refine powerSeries_qdiff_eq_zero hq0 hq_ne ha0 hb0 ?_ ?_
    · simp [Y, U, W, Cps, cT, wHatSeq]
    · calc PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) (Y - Cps) +
            A * PowerSeries.rescale q⁻¹ (Y - Cps) - B * (Y - Cps)
          = (PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Y +
              A * PowerSeries.rescale q⁻¹ Y - B * Y) -
            (PowerSeries.X * PowerSeries.rescale (q⁻¹ ^ 2) Cps +
              A * PowerSeries.rescale q⁻¹ Cps - B * Cps) := by
            simp only [map_sub]; ring
        _ = 0 := by rw [hY_eq, hC_eq, sub_zero]
  have hcoeff := congrArg (PowerSeries.coeff n) (sub_eq_zero.mp hYC)
  have hY_coeff : PowerSeries.coeff n Y =
      ∑ m ∈ Finset.range (n + 1), dCoeff q a b m * wHatSeq q a b (n - m) := by
    dsimp only [Y]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i U * PowerSeries.coeff j W)]
    simp [U, W]
  rw [hY_coeff] at hcoeff
  simp only [Cps, PowerSeries.coeff_mk, cT] at hcoeff
  have hfac_ne : q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq0) (pow_ne_zero n (neg_ne_zero.mpr hq0))
  refine mul_right_cancel₀ hfac_ne ?_
  rw [← mul_assoc, ← hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  dsimp only [wHatSeq]
  have hexp : -(((n - m).choose 2 : ℕ) : ℤ) =
      -((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ) - ((n.choose 2 : ℕ) : ℤ) + (m : ℤ) := by
    rw [int_choose_two_eq (n - m), int_choose_two_eq m, int_choose_two_eq n]
    obtain ⟨a1, ha1⟩ := Int.even_mul_pred_self ((n - m : ℕ) : ℤ)
    obtain ⟨a2, ha2⟩ := Int.even_mul_pred_self (m : ℤ)
    obtain ⟨a3, ha3⟩ := Int.even_mul_pred_self (n : ℤ)
    have h1 : ((n - m : ℕ) : ℤ) * (((n - m : ℕ) : ℤ) - 1) / 2 = a1 := by omega
    have h2 : (m : ℤ) * ((m : ℤ) - 1) / 2 = a2 := by omega
    have h3 : (n : ℤ) * ((n : ℤ) - 1) / 2 = a3 := by omega
    have hsub : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Int.ofNat_sub hm_le
    have hid : 2 * a1 = 2 * a2 - 2 * (((n : ℤ) - 2) * (m : ℤ)) + 2 * a3 - 2 * (m : ℤ) := by
      rw [two_mul a1, two_mul a2, two_mul a3, ← ha1, ← ha2, ← ha3, hsub]; ring
    omega
  have hqpow : q ^ (-(((n - m).choose 2 : ℕ) : ℤ)) * (-q) ^ (n - m) =
      q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
        (q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n) * (-1 : ℂ) ^ m := by
    rw [hexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_sub₀ hq0, zpow_natCast]
    have hneg_pow : (-q) ^ (n - m) * (-q) ^ m = (-q) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    have hneg_m : (-1 : ℂ) ^ m * (-q) ^ m = q ^ m := by
      rw [← mul_pow]; simp
    calc q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) /
            q ^ ((n.choose 2 : ℕ) : ℤ) * q ^ (m : ℤ) * (-q) ^ (n - m)
        = q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) *
            q ^ (-((n.choose 2 : ℕ) : ℤ)) * q ^ (m : ℤ) * (-q) ^ (n - m) := by
            rw [zpow_neg, div_eq_mul_inv]
      _ = q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) *
            q ^ (-((n.choose 2 : ℕ) : ℤ)) * ((-1 : ℂ) ^ m * (-q) ^ m) * (-q) ^ (n - m) := by
            rw [zpow_natCast, hneg_m]
      _ = _ := by
            calc q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) *
                  q ^ (-((n.choose 2 : ℕ) : ℤ)) * ((-1 : ℂ) ^ m * (-q) ^ m) * (-q) ^ (n - m)
                = q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ)) *
                    q ^ (-((n.choose 2 : ℕ) : ℤ)) * ((-q) ^ (n - m) * (-q) ^ m) *
                      (-1 : ℂ) ^ m := by
                    ring
              _ = _ := by rw [hneg_pow, zpow_add₀ hq0]; ring
  calc dCoeff q a b m * (q ^ (-(((n - m).choose 2 : ℕ) : ℤ)) * (-q) ^ (n - m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l)
      = dCoeff q a b m * (q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          (q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n) * (-1 : ℂ) ^ m) *
          ∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ l := by
          rw [hqpow]; ring
    _ = dCoeff q a b m * q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
          (∑ l ∈ Finset.range (n - m + 1),
            alphaCoeff q a b l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) * (-1 : ℂ) ^ (l + m)) *
          (q ^ (-((n.choose 2 : ℕ) : ℤ)) * (-q) ^ n) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [pow_add]
          ring

/-- Coincidence `\eqref{normalqBorel}` on the disk $|t q| < 1$: the meromorphic $q$-Borel
transform `qBorelMerom` agrees with the convergent power series `qBorelSeries`. -/
theorem qBorelMerom_eq_qBorelSeries {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 ≤ D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ, (∑ m ∈ Finset.range (l + 1), ‖dCoeff (q : ℂ) a b m *
      alphaCoeff (q : ℂ) a b (l - m)‖) ≤ M * D ^ l)
    {t : ℂ} (ht : ‖t * (q : ℂ)‖ < 1) :
    qBorelMerom (q : ℂ) a b t = qBorelSeries (q : ℂ) a b t := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_ne_all : ∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have hpow : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hpow
    exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne hpow
  have hqt : ‖t‖ * q < 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le] using ht
  have hgeom : ∀ m : ℕ, HasSum (fun k : ℕ ↦
      (-1 : ℂ) ^ k * (q : ℂ) ^ ((m + 1) * (k + 1)) * t ^ k)
      ((t + (q : ℂ) ^ (-(m + 1 : ℤ)))⁻¹) := fun m ↦ by
    have hqm : ‖-(q : ℂ) ^ (m + 1) * t‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc q ^ (m + 1) * ‖t‖ ≤ q * ‖t‖ :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero m))
              (norm_nonneg t)
        _ < 1 := by linarith
    have hs := hasSum_geometric_of_norm_lt_one hqm
    have hs_mul := hs.mul_left ((q : ℂ) ^ (m + 1))
    have hinv_eq : (q : ℂ) ^ (m + 1) * (1 - (-(q : ℂ) ^ (m + 1) * t))⁻¹ =
        (t + (q : ℂ) ^ (-(m + 1 : ℤ)))⁻¹ := by
      have hqm_ne : (q : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hq_ne
      rw [zpow_neg, ← Nat.cast_add_one m, zpow_natCast]
      field_simp [hqm_ne]; ring
    rw [hinv_eq] at hs_mul
    refine hs_mul.congr_fun fun k ↦ ?_
    have hexp : (m + 1) * (k + 1) = (m + 1) + (m + 1) * k := by ring
    rw [mul_pow, neg_eq_neg_one_mul ((q : ℂ) ^ (m + 1)), mul_pow, hexp, pow_add, ← pow_mul]; ring
  let term : ℕ × ℕ → ℂ := fun lk ↦
    t ^ (lk.1 + lk.2) * (q : ℂ) ^ (((lk.1 : ℤ) * ((lk.1 : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (lk.1 + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (lk.1 - m) *
          (-1 : ℂ) ^ lk.2 * (q : ℂ) ^ ((m + 1) * (lk.2 + 1))
  have hnorm_sum : Summable fun lk : ℕ × ℕ ↦ ‖term lk‖ := by
    have hmaj1 : Summable fun l : ℕ ↦
        M * (q ^ (l.choose 2) * (D * ‖t‖ / q) ^ l / TauCeti.qPochhammer q q l) :=
      summable_euler_majorant hq0 hq1 (by positivity)
    have hmaj : Summable fun lk : ℕ × ℕ ↦
        (M * (q ^ (lk.1.choose 2) * (D * ‖t‖ / q) ^ lk.1 / TauCeti.qPochhammer q q lk.1)) *
          (q * ‖t‖) ^ lk.2 :=
      hmaj1.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) (by linarith))
        (fun l ↦ mul_nonneg hM
          (div_nonneg (by positivity) (qPochhammer_self_pos hq0.le hq1 l).le))
        (fun k ↦ by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun lk ↦ ?_) hmaj
    dsimp only [term]
    have hqp_pos : 0 < TauCeti.qPochhammer q q lk.1 := qPochhammer_self_pos hq0.le hq1 lk.1
    have hqp_le : TauCeti.qPochhammer q q lk.1 ≤ 1 := qPochhammer_self_le_one hq0.le hq1 lk.1
    have hinner : ‖∑ m ∈ Finset.range (lk.1 + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (lk.1 - m) *
          (-1 : ℂ) ^ lk.2 * (q : ℂ) ^ ((m + 1) * (lk.2 + 1))‖ ≤
        M * D ^ lk.1 * q ^ (lk.2 + 1) := by
      calc ‖∑ m ∈ Finset.range (lk.1 + 1), _‖
          ≤ ∑ m ∈ Finset.range (lk.1 + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (lk.1 - m) *
                (-1 : ℂ) ^ lk.2 * (q : ℂ) ^ ((m + 1) * (lk.2 + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (lk.1 + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (lk.1 - m)‖ * q ^ (lk.2 + 1) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
              norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hle : lk.2 + 1 ≤ (m + 1) * (lk.2 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
            exact pow_le_pow_of_le_one hq0.le hq1.le hle
        _ = (∑ m ∈ Finset.range (lk.1 + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (lk.1 - m)‖) * q ^ (lk.2 + 1) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (M * D ^ lk.1) * q ^ (lk.2 + 1) :=
            mul_le_mul_of_nonneg_right (hsum lk.1) (pow_nonneg hq0.le _)
    have hqexp : (((lk.1 : ℤ) * ((lk.1 : ℤ) - 3)) / 2 - 1 : ℤ) =
        ((lk.1.choose 2 : ℕ) : ℤ) - ((lk.1 : ℤ) + 1) := by
      rw [int_choose_two_eq lk.1]
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self (lk.1 : ℤ)
      have h1 : (lk.1 : ℤ) * ((lk.1 : ℤ) - 1) / 2 = m := by omega
      have h2 : (lk.1 : ℤ) * ((lk.1 : ℤ) - 3) = 2 * (m - lk.1) := by linarith
      omega
    have hqnorm_pow : ‖(q : ℂ) ^ (((lk.1 : ℤ) * ((lk.1 : ℤ) - 3)) / 2 - 1)‖ =
        q ^ (lk.1.choose 2) / (q ^ lk.1 * q) := by
      rw [hqexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        zpow_sub₀ hq0.ne', zpow_natCast, zpow_add₀ hq0.ne', zpow_natCast, zpow_one]
    rw [norm_mul, norm_mul, norm_pow, hqnorm_pow]
    calc ‖t‖ ^ (lk.1 + lk.2) * (q ^ (lk.1.choose 2) / (q ^ lk.1 * q)) * ‖∑ m ∈ Finset.range _, _‖
        ≤ ‖t‖ ^ (lk.1 + lk.2) * (q ^ (lk.1.choose 2) / (q ^ lk.1 * q)) *
            (M * D ^ lk.1 * q ^ (lk.2 + 1)) := by gcongr
      _ = (M * (q ^ (lk.1.choose 2) * (D * ‖t‖ / q) ^ lk.1)) * (q * ‖t‖) ^ lk.2 := by
            rw [pow_add, pow_succ, div_pow, mul_pow, mul_pow]
            field_simp [hq0.ne']
      _ ≤ (M * (q ^ (lk.1.choose 2) * (D * ‖t‖ / q) ^ lk.1 / TauCeti.qPochhammer q q lk.1)) *
            (q * ‖t‖) ^ lk.2 := by
            gcongr
            exact le_div_self (by positivity) hqp_pos hqp_le
  have hsum_term : Summable term := hnorm_sum.of_norm
  have hmerom_eq : qBorelMerom (q : ℂ) a b t = ∑' l : ℕ, ∑' k : ℕ, term (l, k) := by
    rw [qBorelMerom_def]
    refine tsum_congr fun l ↦ ?_
    have hinner_hasSum : HasSum (fun k : ℕ ↦
        ∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            ((-1 : ℂ) ^ k * (q : ℂ) ^ ((m + 1) * (k + 1)) * t ^ k))
        (∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (t + (q : ℂ) ^ (-(m + 1 : ℤ)))) :=
      hasSum_sum fun m _ ↦ by
        simpa [div_eq_mul_inv] using
          (hgeom m).mul_left (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m))
    have hfull_hasSum :=
      (hinner_hasSum.mul_left (t ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)))
    rw [← hfull_hasSum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hsum_k : (∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
          ((-1 : ℂ) ^ k * (q : ℂ) ^ ((m + 1) * (k + 1)) * t ^ k)) =
        t ^ k * ∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            (-1 : ℂ) ^ k * (q : ℂ) ^ ((m + 1) * (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_k]; dsimp only [term]; rw [pow_add]; ring
  let eDiag : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.2.1, p.1 - p.2.1)
      invFun := fun lk ↦ ⟨lk.1 + lk.2, ⟨lk.1, Nat.lt_succ_of_le (Nat.le_add_right lk.1 lk.2)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦
        Sigma.ext (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk))
          ((Fin.heq_ext_iff (congrArg (· + 1) (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk)))).mpr
            rfl)
      right_inv := fun ⟨l, k⟩ ↦ by simp }
  have hdiag : (∑' lk : ℕ × ℕ, term lk) =
      ∑' n : ℕ, ∑ l ∈ Finset.range (n + 1), term (l, n - l) := by
    have hsig : Summable fun p : Σ n : ℕ, Fin (n + 1) ↦ term (eDiag p) :=
      hsum_term.comp_injective eDiag.injective
    rw [← eDiag.tsum_eq term, hsig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    exact Fin.sum_univ_eq_sum_range (fun l ↦ term (l, n - l)) (n + 1)
  have hprod_sum : ∀ l : ℕ, Summable fun k : ℕ ↦ term (l, k) :=
    fun l ↦ hsum_term.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  rw [hmerom_eq, ← hsum_term.tsum_prod' hprod_sum, hdiag, qBorelSeries_def]
  refine tsum_congr fun n ↦ ?_
  have hc_n := cCoeff_eq_sum_dCoeff_alphaCoeff hq_ne hq_ne_all ha0 hb0 n
  have hterm_simp : (∑ l ∈ Finset.range (n + 1), term (l, n - l)) =
      cCoeff q a b n * (-(q : ℂ) * t) ^ n := by
    have hsplit : (∑ l ∈ Finset.range (n + 1), term (l, n - l)) =
        (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 + ((m + 1) * (n - l + 1) : ℤ)) *
            (-1 : ℂ) ^ (n - l) * t ^ n) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      dsimp only [term]
      rw [Nat.add_sub_of_le hl_le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hnl : ((n - l : ℕ) : ℤ) = (n : ℤ) - (l : ℤ) := by omega
      rw [← zpow_natCast (q : ℂ) ((m + 1) * (n - l + 1)), zpow_add₀ hq_ne]
      push_cast [hnl]; ring
    rw [hsplit]
    have hswap : (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
          (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 + ((m + 1) * (n - l + 1) : ℤ)) *
          (-1 : ℂ) ^ (n - l) * t ^ n) =
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - m + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b r *
            (q : ℂ) ^ ((((m + r : ℕ) : ℤ) * (((m + r : ℕ) : ℤ) - 3)) / 2 - 1 +
              ((m + 1) * (n - (m + r) + 1) : ℤ)) *
            (-1 : ℂ) ^ (n - (m + r)) * t ^ n := by
      let F : ℕ → ℕ → ℂ := fun m l ↦
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
          (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 + ((m + 1) * (n - l + 1) : ℤ)) *
          (-1 : ℂ) ^ (n - l) * t ^ n
      have hlhs : (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1), F m l) =
          ∑ l ∈ Finset.range (n + 1),
            ∑ m ∈ Finset.range (n + 1), if m ≤ l then F m l else 0 := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun m _ ↦ rfl
        ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
      have hrhs : (∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - m + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b r *
            (q : ℂ) ^ ((((m + r : ℕ) : ℤ) * (((m + r : ℕ) : ℤ) - 3)) / 2 - 1 +
              ((m + 1) * (n - (m + r) + 1) : ℤ)) *
            (-1 : ℂ) ^ (n - (m + r)) * t ^ n) =
          ∑ m ∈ Finset.range (n + 1),
            ∑ l ∈ Finset.range (n + 1), if m ≤ l then F m l else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ m + r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; omega
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
          exact ⟨l - m, by omega, by omega⟩
        · intro r _
          dsimp only [F]
          rw [Nat.add_sub_cancel_left]
          push_cast
          rfl
      rw [hlhs, Finset.sum_comm, ← hrhs]
    rw [hswap, hc_n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : m + r ≤ n := by
      have := Finset.mem_range.mp hr; omega
    have hexp_q : (((m + r : ℕ) : ℤ) * (((m + r : ℕ) : ℤ) - 3)) / 2 - 1 +
          ((m + 1) * (n - (m + r) + 1) : ℤ) =
        -((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * (m : ℤ) +
          ((r : ℤ) * ((r : ℤ) - 5)) / 2 + (n : ℤ) := by
      rw [int_choose_two_eq m]
      obtain ⟨a1, ha1⟩ := Int.even_mul_pred_self ((m + r : ℕ) : ℤ)
      obtain ⟨a2, ha2⟩ := Int.even_mul_pred_self (m : ℤ)
      obtain ⟨a3, ha3⟩ := Int.even_mul_pred_self (r : ℤ)
      have h1 : ((m + r : ℕ) : ℤ) * (((m + r : ℕ) : ℤ) - 1) / 2 = a1 := by omega
      have h2 : (m : ℤ) * ((m : ℤ) - 1) / 2 = a2 := by omega
      have h3 : (r : ℤ) * ((r : ℤ) - 1) / 2 = a3 := by omega
      have h1' : (((m + r : ℕ) : ℤ) * (((m + r : ℕ) : ℤ) - 3)) / 2 = a1 - (m + r) := by
        have : ((m + r : ℕ) : ℤ) * (((m + r : ℕ) : ℤ) - 3) = 2 * (a1 - (m + r)) := by
          rw [mul_sub 2 a1, two_mul a1, ← ha1]; push_cast; ring
        omega
      have h3' : ((r : ℤ) * ((r : ℤ) - 5)) / 2 = a3 - 2 * r := by
        have : (r : ℤ) * ((r : ℤ) - 5) = 2 * (a3 - 2 * r) := by
          rw [mul_sub 2 a3, two_mul a3, ← ha3]; ring
        omega
      have hsub : ((n - (m + r) : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) - (r : ℤ) := by omega
      have ha_rel : 2 * a1 = 2 * a2 + 2 * (m : ℤ) * (r : ℤ) + 2 * a3 := by
        rw [two_mul a1, two_mul a2, two_mul a3, ← ha1, ← ha2, ← ha3]; push_cast; ring
      have hsub_cast : ((m + 1) * (n - (m + r) + 1) : ℤ) =
          ((m : ℤ) + 1) * ((n : ℤ) - (m : ℤ) - (r : ℤ) + 1) := by
        ring
      rw [h1', h3', hsub_cast]
      linarith
    have hneg_pow : (-1 : ℂ) ^ (n - (m + r)) = (-1 : ℂ) ^ (r + m) * (-1 : ℂ) ^ n := by
      have heven : n - (m + r) + (r + m) = n := by omega
      calc (-1 : ℂ) ^ (n - (m + r))
          = (-1 : ℂ) ^ (n - (m + r)) * ((-1 : ℂ) ^ (r + m) * (-1 : ℂ) ^ (r + m)) := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        _ = (-1 : ℂ) ^ (r + m) * ((-1 : ℂ) ^ (n - (m + r)) * (-1 : ℂ) ^ (r + m)) := by ring
        _ = _ := by rw [← pow_add, heven]
    rw [hexp_q, zpow_add₀ hq_ne, zpow_add₀ hq_ne, zpow_natCast, hneg_pow,
      neg_eq_neg_one_mul (q : ℂ), mul_pow, mul_pow]; ring
  exact hterm_simp

/-! ### Finite-sum remainder expansion `\eqref{RNresummation}` and Theorem 6.1 reduction -/

private lemma vn_step_iter {q z : ℂ} (hq0 : q ≠ 0) (v : ℕ → ℂ)
    (hv : ∀ n : ℕ, v (n + 1) = q ^ (-2 : ℤ) * z ^ n - q ^ ((n : ℤ) - 2) * v n)
    (l m : ℕ) (hlm : m ≤ l) :
    ∀ N : ℕ, l ≤ N →
      z ^ m * v (l - m) =
        (∑ k ∈ Finset.Ico l N,
          (-1 : ℂ) ^ (k - l) *
            q ^ (-(((k - l : ℕ) : ℤ) * ((k : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
              ((k : ℤ) - m)) * z ^ k) +
        (-1 : ℂ) ^ (N - l) *
          q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          z ^ m * v (N - m) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ N hN ih =>
    rw [ih, Finset.sum_Ico_succ_top hN]
    have hvN :
        v (N + 1 - m) = q ^ (-2 : ℤ) * z ^ (N - m) - q ^ (((N - m : ℕ) : ℤ) - 2) * v (N - m) := by
      have hsub : N + 1 - m = (N - m) + 1 := by omega
      rw [hsub, hv (N - m)]
    have hrem : (-1 : ℂ) ^ (N - l) *
          q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          z ^ m * v (N - m) =
        (-1 : ℂ) ^ (N - l) *
          q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 - ((N : ℤ) - m)) *
          z ^ N +
        (-1 : ℂ) ^ (N + 1 - l) *
          q ^ (-(((N + 1 - l : ℕ) : ℤ) * ((N + 1 : ℕ) + (l : ℤ) - 2 * m - 5)) / 2) *
          z ^ m * v (N + 1 - m) := by
      have hvN' : v (N - m) =
          q ^ (2 - ((N - m : ℕ) : ℤ)) *
            (q ^ (-2 : ℤ) * z ^ (N - m) - v (N + 1 - m)) := by
        rw [hvN]
        have hq_inv : q ^ (2 - ((N - m : ℕ) : ℤ)) * q ^ (((N - m : ℕ) : ℤ) - 2) = 1 := by
          rw [← zpow_add₀ hq0]
          have : (2 - ((N - m : ℕ) : ℤ)) + (((N - m : ℕ) : ℤ) - 2) = 0 := by omega
          rw [this, zpow_zero]
        calc v (N - m)
            = (q ^ (2 - ((N - m : ℕ) : ℤ)) * q ^ (((N - m : ℕ) : ℤ) - 2)) * v (N - m) := by
                rw [hq_inv, one_mul]
          _ = q ^ (2 - ((N - m : ℕ) : ℤ)) *
                (q ^ (-2 : ℤ) * z ^ (N - m) -
                  (q ^ (-2 : ℤ) * z ^ (N - m) - q ^ (((N - m : ℕ) : ℤ) - 2) * v (N - m))) := by
                ring
      rw [hvN']
      have hexp1 : -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 +
            (2 - ((N - m : ℕ) : ℤ)) + (-2 : ℤ) =
          -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 - ((N : ℤ) - m) := by
        have hNm : ((N - m : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) := by omega
        rw [hNm]; ring
      have hexp2 : -(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 +
            (2 - ((N - m : ℕ) : ℤ)) =
          -(((N + 1 - l : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 := by
        have hNm : ((N - m : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) := by omega
        have hNl : ((N - l : ℕ) : ℤ) = (N : ℤ) - (l : ℤ) := by omega
        have hNl1 : ((N + 1 - l : ℕ) : ℤ) = (N : ℤ) + 1 - (l : ℤ) := by omega
        rw [hNm, hNl, hNl1]
        have heven1 : Even (((N : ℤ) - l) * (N + l - 2 * m - 5)) := by
          have : ((N : ℤ) - l) * (N + l - 2 * m - 5) =
              ((N : ℤ) - l) * ((N : ℤ) - l - 1) + 2 * (((N : ℤ) - l) * (l - m - 2)) := by ring
          rw [this]
          exact (Int.even_mul_pred_self _).add (even_two_mul _)
        have heven2 : Even (((N : ℤ) + 1 - l) * (((N + 1 : ℕ) : ℤ) + l - 2 * m - 5)) := by
          have : ((N : ℤ) + 1 - l) * (((N + 1 : ℕ) : ℤ) + l - 2 * m - 5) =
              ((N : ℤ) + 1 - l) * ((N : ℤ) + 1 - l - 1) +
                2 * (((N : ℤ) + 1 - l) * (l - m - 2)) := by
            push_cast; ring
          rw [this]
          exact (Int.even_mul_pred_self _).add (even_two_mul _)
        obtain ⟨a1, ha1⟩ := heven1
        obtain ⟨a2, ha2⟩ := heven2
        have hdiv1 : -(((N : ℤ) - l) * (N + l - 2 * m - 5)) / 2 = -a1 := by omega
        have hdiv2 : -(((N : ℤ) + 1 - l) * (((N + 1 : ℕ) : ℤ) + l - 2 * m - 5)) / 2 = -a2 := by
          omega
        have ha_rel : 2 * a2 = 2 * a1 + 2 * ((N : ℤ) - m - 2) := by
          rw [two_mul a2, two_mul a1, ← ha1, ← ha2]; push_cast; ring
        rw [hdiv1, hdiv2]
        omega
      have hzN : z ^ m * z ^ (N - m) = z ^ N := by
        rw [← pow_add, Nat.add_sub_of_le (le_trans hlm hN)]
      have hsign : (-1 : ℂ) ^ (N + 1 - l) = -((-1 : ℂ) ^ (N - l)) := by
        have hsub : N + 1 - l = (N - l) + 1 := by omega
        rw [hsub, pow_succ]; ring
      calc (-1 : ℂ) ^ (N - l) *
            q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
            z ^ m * (q ^ (2 - ((N - m : ℕ) : ℤ)) * (q ^ (-2 : ℤ) * z ^ (N - m) - v (N + 1 - m)))
          = (-1 : ℂ) ^ (N - l) *
              (q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                q ^ (2 - ((N - m : ℕ) : ℤ)) * q ^ (-2 : ℤ)) * (z ^ m * z ^ (N - m)) -
            (-1 : ℂ) ^ (N - l) *
              (q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                q ^ (2 - ((N - m : ℕ) : ℤ))) * z ^ m * v (N + 1 - m) := by ring
        _ = (-1 : ℂ) ^ (N - l) *
              q ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 - ((N : ℤ) - m)) *
              z ^ N -
            (-1 : ℂ) ^ (N - l) *
              q ^ (-(((N + 1 - l : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
              z ^ m * v (N + 1 - m) := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hexp1, hzN, hexp2]
        _ = _ := by rw [hsign]; ring
    rw [hrem]; ring

/-- Remainder identity `\eqref{RNresummation}` derived purely from an exact expansion
$y(z) = \sum_{\ell=0}^\infty \sum_{m=0}^\ell d_m \alpha_{\ell-m} z^m v_{\ell-m}(z)$
and the recurrence $v_{n+1}(z) = q^{-2} z^n - q^{n-2} v_n(z)$. -/
theorem remainder_eq_of_exact_and_recurrence {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1) {z y : ℂ} (v : ℕ → ℂ)
    (hy : HasSum (fun l : ℕ ↦ ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m)) y)
    (hv : ∀ n : ℕ, v (n + 1) =
      (q : ℂ) ^ (-2 : ℤ) * z ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * v n)
    (N : ℕ) :
    y - ∑ k ∈ Finset.range N,
        cCoeff (q : ℂ) a b k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ k =
      (∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m)) +
      ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_ne_all : ∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have hpow : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hpow
    exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne hpow
  have hy_split := (hasSum_nat_add_iff' N).mpr hy
  have htail : y - ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) =
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + N + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l + N - m) * z ^ m * v (l + N - m) :=
    hy_split.tsum_eq.symm
  have hhead :
      ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) =
      (∑ k ∈ Finset.range N,
        cCoeff (q : ℂ) a b k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ k) +
      ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m) := by
    have hiter : ∀ l ∈ Finset.range N, ∀ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) =
        (∑ k ∈ Finset.Ico l N,
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            ((-1 : ℂ) ^ (k - l) *
              (q : ℂ) ^ (-(((k - l : ℕ) : ℤ) * ((k : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
                ((k : ℤ) - m)) * z ^ k)) +
        (-1 : ℂ) ^ (N - l) *
          (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m) := by
      intro l hl m hm
      have hl_le : l ≤ N := Nat.le_of_lt (Finset.mem_range.mp hl)
      have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hit := vn_step_iter hq_ne v hv l m hm_le N hl_le
      calc dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m)
          = dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * (z ^ m * v (l - m)) := by ring
        _ = dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
              ((∑ k ∈ Finset.Ico l N,
                (-1 : ℂ) ^ (k - l) *
                  (q : ℂ) ^ (-(((k - l : ℕ) : ℤ) * ((k : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
                    ((k : ℤ) - m)) * z ^ k) +
              (-1 : ℂ) ^ (N - l) *
                (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
                z ^ m * v (N - m)) := by rw [hit]
        _ = _ := by rw [mul_add, Finset.mul_sum]; ring
    have hsplit_head : (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m)) =
        (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1), ∑ k ∈ Finset.Ico l N,
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            ((-1 : ℂ) ^ (k - l) *
              (q : ℂ) ^ (-(((k - l : ℕ) : ℤ) * ((k : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
                ((k : ℤ) - m)) * z ^ k)) +
        ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1),
          (-1 : ℂ) ^ (N - l) *
            (q : ℂ) ^ (-(((N - l : ℕ) : ℤ) * ((N : ℤ) + (l : ℤ) - 2 * m - 5)) / 2) *
            dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (N - m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m hm ↦ hiter l hl m hm
    rw [hsplit_head]
    congr 1
    let G : ℕ → ℕ → ℕ → ℂ := fun l m k ↦
      dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
        ((-1 : ℂ) ^ (k - l) *
          (q : ℂ) ^ (-(((k - l : ℕ) : ℤ) * ((k : ℤ) + (l : ℤ) - 2 * m - 5)) / 2 -
            ((k : ℤ) - m)) * z ^ k)
    have hswap1 :
        (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1), ∑ k ∈ Finset.Ico l N, G l m k) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (l + 1), G l m k := by
      let H : ℕ → ℕ → ℂ := fun l k ↦ ∑ m ∈ Finset.range (l + 1), G l m k
      have hsub_sum : ∀ l ∈ Finset.range N,
          (∑ m ∈ Finset.range (l + 1), ∑ k ∈ Finset.Ico l N, G l m k) =
            ∑ k ∈ Finset.range N, if l ≤ k then H l k else 0 := fun l _ ↦ by
        rw [Finset.sum_comm]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun k _ ↦ rfl
        ext k
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        tauto
      have hrhs_sum : ∀ k ∈ Finset.range N,
          (∑ l ∈ Finset.range (k + 1), H l k) =
            ∑ l ∈ Finset.range N, if l ≤ k then H l k else 0 := fun k hk ↦ by
        have hkN : k < N := Finset.mem_range.mp hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun l _ ↦ rfl
        ext l
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      calc (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (l + 1), ∑ k ∈ Finset.Ico l N, G l m k)
          = ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range N, if l ≤ k then H l k else 0 :=
              Finset.sum_congr rfl hsub_sum
        _ = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, if l ≤ k then H l k else 0 :=
              Finset.sum_comm
        _ = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1), H l k :=
              Finset.sum_congr rfl fun k hk ↦ (hrhs_sum k hk).symm
    rw [hswap1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hswap2 : (∑ l ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (l + 1), G l m k) =
        ∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k - m + 1), G (m + r) m k := by
      have hlhs : (∑ l ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (l + 1), G l m k) =
          ∑ l ∈ Finset.range (k + 1),
            ∑ m ∈ Finset.range (k + 1), if m ≤ l then G l m k else 0 := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun m _ ↦ rfl
        ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
      have hrhs : (∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k - m + 1), G (m + r) m k) =
          ∑ m ∈ Finset.range (k + 1),
            ∑ l ∈ Finset.range (k + 1), if m ≤ l then G l m k else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ m + r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; omega
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
          exact ⟨l - m, by omega, by omega⟩
        · intro r _; rfl
      rw [hlhs, Finset.sum_comm, ← hrhs]
    rw [hswap2, cCoeff_eq_sum_dCoeff_alphaCoeff hq_ne hq_ne_all ha0 hb0 k, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmr_le : m + r ≤ k := by
      have := Finset.mem_range.mp hr; omega
    dsimp only [G]
    rw [Nat.add_sub_cancel_left]
    have hexp_q : -(((k - (m + r) : ℕ) : ℤ) * ((k : ℤ) + ((m + r : ℕ) : ℤ) - 2 * m - 5)) / 2 -
          ((k : ℤ) - m) =
        -((m.choose 2 : ℕ) : ℤ) + ((k : ℤ) - 2) * (m : ℤ) +
          ((r : ℤ) * ((r : ℤ) - 5)) / 2 - ((k.choose 2 : ℕ) : ℤ) + (k : ℤ) := by
      rw [int_choose_two_eq m, int_choose_two_eq k]
      obtain ⟨a1, ha1⟩ := Int.even_mul_pred_self (m : ℤ)
      obtain ⟨a2, ha2⟩ := Int.even_mul_pred_self (k : ℤ)
      obtain ⟨a3, ha3⟩ := Int.even_mul_pred_self (r : ℤ)
      have h1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = a1 := by omega
      have h2 : (k : ℤ) * ((k : ℤ) - 1) / 2 = a2 := by omega
      have h3 : (r : ℤ) * ((r : ℤ) - 1) / 2 = a3 := by omega
      have h3' : ((r : ℤ) * ((r : ℤ) - 5)) / 2 = a3 - 2 * r := by
        have : (r : ℤ) * ((r : ℤ) - 5) = 2 * (a3 - 2 * r) := by
          rw [mul_sub 2 a3, two_mul a3, ← ha3]; ring
        omega
      have hsub : ((k - (m + r) : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) - (r : ℤ) := by omega
      have heven_lhs : Even (((k - (m + r) : ℕ) : ℤ) *
          ((k : ℤ) + ((m + r : ℕ) : ℤ) - 2 * m - 5)) := by
        rw [hsub, show ((k : ℤ) - m - r) * (k + ((m + r : ℕ) : ℤ) - 2 * m - 5) =
            ((k : ℤ) - m - r) * (((k : ℤ) - m - r) - 1) + 2 * (((k : ℤ) - m - r) * (r - 2))
            from by push_cast; ring]
        exact (Int.even_mul_pred_self _).add (even_two_mul _)
      obtain ⟨a0, ha0'⟩ := heven_lhs
      have h0 : -(((k - (m + r) : ℕ) : ℤ) *
          ((k : ℤ) + ((m + r : ℕ) : ℤ) - 2 * m - 5)) / 2 = -a0 := by omega
      have ha_rel : 2 * a0 =
          2 * a2 - 2 * (k : ℤ) * m + 2 * a1 + 6 * m - 4 * k + 4 * r - 2 * a3 := by
        rw [two_mul a0, two_mul a1, two_mul a2, two_mul a3, ← ha0', ← ha1, ← ha2, ← ha3, hsub]
        push_cast; ring
      rw [h0, h1, h2, h3']; linarith
    have hneg_pow : (-1 : ℂ) ^ (k - (m + r)) = (-1 : ℂ) ^ (r + m) * (-1 : ℂ) ^ k := by
      have heven : k - (m + r) + (r + m) = k := by omega
      calc (-1 : ℂ) ^ (k - (m + r))
          = (-1 : ℂ) ^ (k - (m + r)) * ((-1 : ℂ) ^ (r + m) * (-1 : ℂ) ^ (r + m)) := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        _ = (-1 : ℂ) ^ (r + m) * ((-1 : ℂ) ^ (k - (m + r)) * (-1 : ℂ) ^ (r + m)) := by ring
        _ = _ := by rw [← pow_add, heven]
    rw [hexp_q, zpow_add₀ hq_ne, zpow_sub₀ hq_ne, zpow_add₀ hq_ne, zpow_add₀ hq_ne,
      zpow_natCast, hneg_pow, neg_eq_neg_one_mul (q : ℂ), mul_pow, mul_pow]
    rw [zpow_neg ((q : ℂ)) (k.choose 2 : ℤ)]; simp only [zpow_natCast]
    field_simp [pow_ne_zero k hq_ne]
  rw [hhead] at htail; linear_combination htail

/-- Auxiliary denominator bound on the closed right half-plane $\mathrm{Re}(z) \ge 0$:
for $r \ge 0$, $\|1 + r z\|^{-1} \le 1$. -/
theorem norm_one_add_mul_inv_le_of_re_nonneg {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 + (r : ℂ) * z‖⁻¹ ≤ 1 := by
  have hre : 1 ≤ (1 + (r : ℂ) * z).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_nonneg hr hz]
  exact inv_le_one_of_one_le₀ (hre.trans (Complex.re_le_norm _))

/-- Auxiliary denominator bound away from the negative real axis:
for $r \ge 0$, $z \ne 0$, and $\sin(\arg z) \ne 0$, $\|1 + r z\|^{-1} \le |\sin(\arg z)|^{-1}$. -/
theorem norm_one_add_mul_inv_le_of_sin_arg {r : ℝ} (_hr : 0 ≤ r) {z : ℂ} (hz : z ≠ 0)
    (hsin : Real.sin z.arg ≠ 0) :
    ‖1 + (r : ℂ) * z‖⁻¹ ≤ |Real.sin z.arg|⁻¹ := by
  have hnorm_sq : (Real.sin z.arg) ^ 2 ≤ ‖1 + (r : ℂ) * z‖ ^ 2 := by
    have hre_im : ‖1 + (r : ℂ) * z‖ ^ 2 =
        (1 + r * ‖z‖ * Real.cos z.arg) ^ 2 + (r * ‖z‖ * Real.sin z.arg) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (1 + (r : ℂ) * z).re = 1 + r * ‖z‖ * Real.cos z.arg := by
        rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.cos_arg hz]
        field_simp [norm_ne_zero_iff.mpr hz]
      have him : (1 + (r : ℂ) * z).im = r * ‖z‖ * Real.sin z.arg := by
        rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.sin_arg]
        field_simp [norm_ne_zero_iff.mpr hz]
      rw [hre, him, sq, sq]
    rw [hre_im]
    have hsc : Real.sin z.arg ^ 2 + Real.cos z.arg ^ 2 = 1 := Real.sin_sq_add_cos_sq z.arg
    nlinarith [sq_nonneg (r * ‖z‖ + Real.cos z.arg)]
  refine inv_anti₀ (abs_pos.mpr hsin) ?_
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hnorm_sq

end Resummation

end Papers.arxiv_2611_12688

