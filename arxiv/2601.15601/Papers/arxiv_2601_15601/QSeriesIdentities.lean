module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15601.Defs
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.Summation

/-!
# Analytic $q$-Series Identities for Repeated Smallest Non-Overlined Part Overpartitions

This module proves the five analytic $q$-series summation identities over any complete normed field
`𝕜` with `‖q‖ < 1` and `k ≥ 1`, following Section 3 of Malik and Sarma's paper
*"Overpartitions with repeated smallest non-overlined part"* (`arXiv:2601.15601v2`):

- `summable_ab_qseries`, `tsum_ab_qseries`: the Andrews--Bachraoui $q$-series identity for
  Theorem 1.1.
- `summable_sptk_qseries`, `tsum_sptk_qseries`: Section 3.1 (for Theorem 2.1).
- `summable_sptk'_qseries`, `tsum_sptk'_qseries`: Section 3.3 (for Theorem 2.3).
- `summable_sptko_qseries`, `tsum_sptko_qseries`: Section 3.4 (for Theorem 2.4).
- `summable_sptko'_qseries`, `tsum_sptko'_qseries`: Section 3.6 (for Theorem 2.6).

All proofs hold under standard Lean axioms without restriction on the characteristic of `𝕜`.
-/

public section

namespace Papers.arxiv_2601_15601

/-! ### Auxiliary Norm, Shift, Non-Vanishing, and Summability Lemmas -/

section Aux

variable {𝕜 : Type*} [NormedField 𝕜]

private theorem norm_pow_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

private theorem one_sub_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    1 - q ^ m ≠ 0 := by
  intro h
  have h1 : q ^ m = 1 := (sub_eq_zero.mp h).symm
  have hlt := norm_pow_lt_one hq hm
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem one_add_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    1 + q ^ m ≠ 0 := by
  intro h
  have h1 : q ^ m = -1 := eq_neg_of_add_eq_zero_right h
  have hlt := norm_pow_lt_one hq hm
  rw [h1, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem tendsto_pow_add_nhds_zero {q : 𝕜} (hq : ‖q‖ < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ q ^ (n + d)) Filter.atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat d)

private theorem qPochhammer_sq_neg_succ (q : 𝕜) (m : ℕ) :
    TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (m + 2) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (m + 1) * (1 + q ^ (2 * (m + 2))) := by
  rw [TauCeti.qPochhammer_succ]
  congr 1
  have hp : q ^ 2 * (q ^ 2) ^ (m + 1) = q ^ (2 * (m + 2)) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [neg_mul, sub_neg_eq_add, hp]

private theorem qPochhammer_sq_pos_succ (q : 𝕜) (m : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * (m + 1))) := by
  rw [TauCeti.qPochhammer_succ]
  congr 1
  have hp : q ^ 2 * (q ^ 2) ^ m = q ^ (2 * (m + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [hp]

private theorem tendsto_qPochhammerInf_pow {q : 𝕜} (hq : ‖q‖ < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (q ^ (n + d)) q)
      Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (tendsto_pow_add_nhds_zero hq d)

private theorem tendsto_qPochhammerInf_neg_pow {q : 𝕜} (hq : ‖q‖ < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (-(q ^ (n + d))) q)
      Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq <| by
    simpa only [neg_zero] using (tendsto_pow_add_nhds_zero hq d).neg

private theorem tendsto_qPochhammerInf_pow_sq {q : 𝕜} (hq : ‖q‖ < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (q ^ (n + d)) (q ^ 2))
      Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_pow_lt_one hq two_ne_zero)
    (tendsto_pow_add_nhds_zero hq d)

private theorem tendsto_qPochhammerInf_neg_pow_sq {q : 𝕜} (hq : ‖q‖ < 1) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf (-(q ^ (n + d))) (q ^ 2))
      Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_pow_lt_one hq two_ne_zero) <| by
    simpa only [neg_zero] using (tendsto_pow_add_nhds_zero hq d).neg

private theorem tsum_zero_pow_mul (g : ℕ → 𝕜) :
    (∑' n : ℕ, (0 : 𝕜) ^ (n + 1) * g n) = 0 := by
  have h : (fun n : ℕ ↦ (0 : 𝕜) ^ (n + 1) * g n) = fun _ ↦ 0 := by
    ext n; rw [zero_pow (Nat.succ_ne_zero n), zero_mul]
  rw [h, tsum_zero]

private theorem tsum_shift_pow_two {q : 𝕜} {k : ℕ} {f h : ℕ → 𝕜}
    (hh : Summable fun n : ℕ ↦ q ^ (k * (n + 2)) * h n) (hfh : ∀ n, h (n + 1) = f n) :
    (∑' n : ℕ, q ^ (k * (n + 2)) * h n) =
      q ^ (2 * k) * h 0 + q ^ (2 * k) * ∑' n : ℕ, q ^ (k * (n + 1)) * f n := by
  rw [hh.tsum_eq_zero_add, ← tsum_mul_left]
  have h0p : k * (0 + 2) = 2 * k := by ring
  rw [h0p]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [hfh n, ← mul_assoc, ← pow_add]
  congr 2; ring

variable [CompleteSpace 𝕜]

private theorem qPochhammer_ne_zero_of_norm_lt_one {a r : 𝕜} (hr : ‖r‖ < 1) (ha : ‖a‖ < 1)
    (m : ℕ) : TauCeti.qPochhammer a r m ≠ 0 := by
  have hinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr ha
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hr a m] at hinf
  exact left_ne_zero_of_mul hinf

private theorem qPochhammerInf_ratio_eq {a b r : 𝕜} (hr : ‖r‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (m : ℕ) :
    TauCeti.qPochhammerInf (a * r ^ m) r / TauCeti.qPochhammerInf (b * r ^ m) r =
      (TauCeti.qPochhammerInf a r / TauCeti.qPochhammerInf b r) *
        (TauCeti.qPochhammer b r m / TauCeti.qPochhammer a r m) := by
  have ha_fin := qPochhammer_ne_zero_of_norm_lt_one hr ha m
  have hb_fin := qPochhammer_ne_zero_of_norm_lt_one hr hb m
  have hbm : TauCeti.qPochhammerInf (b * r ^ m) r ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr (by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg b)
        (pow_le_one₀ (norm_nonneg r) hr.le)).trans_lt hb)
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hr a m,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hr b m]
  field_simp [ha_fin, hb_fin, hbm]

private theorem qPochhammerInf_neg_pow_shift {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf (-(q ^ m)) q =
      (1 + q ^ m) * TauCeti.qPochhammerInf (-(q ^ (m + 1))) q := by
  have h := TauCeti.qPochhammerInf_eq_mul_shift hq (-(q ^ m))
  have harg : -(q ^ m) * q = -(q ^ (m + 1)) := by ring
  rw [sub_neg_eq_add, harg] at h
  exact h

private theorem qPochhammerInf_pow_shift {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf (q ^ m) q =
      (1 - q ^ m) * TauCeti.qPochhammerInf (q ^ (m + 1)) q := by
  have h := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ m)
  rw [← pow_succ] at h
  exact h

private theorem qPochhammerInf_neg_pow_sq_shift {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf (-(q ^ m)) (q ^ 2) =
      (1 + q ^ m) * TauCeti.qPochhammerInf (-(q ^ (m + 2))) (q ^ 2) := by
  have h := TauCeti.qPochhammerInf_eq_mul_shift (norm_pow_lt_one hq two_ne_zero) (-(q ^ m))
  have harg : -(q ^ m) * q ^ 2 = -(q ^ (m + 2)) := by ring
  rw [sub_neg_eq_add, harg] at h
  exact h

private theorem qPochhammerInf_pow_sq_shift {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf (q ^ m) (q ^ 2) =
      (1 - q ^ m) * TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ 2) := by
  have h := TauCeti.qPochhammerInf_eq_mul_shift (norm_pow_lt_one hq two_ne_zero) (q ^ m)
  have harg : q ^ m * q ^ 2 = q ^ (m + 2) := by ring
  rw [harg] at h
  exact h

private theorem summable_pow_mul_of_tendsto {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k)
    {f : ℕ → 𝕜} {c : 𝕜} (hf : Filter.Tendsto f Filter.atTop (nhds c)) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) * f n := by
  have hqk : ‖q ^ k‖ < 1 := norm_pow_lt_one hq (by omega)
  have hgeom : Summable fun n : ℕ ↦ (‖c‖ + 1) * ‖q ^ k‖ ^ (n + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hqk).mul_left ‖q ^ k‖).mul_left (‖c‖ + 1)
      |>.congr fun n ↦ by rw [pow_succ']
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hf.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with n hn
  rw [norm_mul, pow_mul, norm_pow, mul_comm (‖c‖ + 1)]
  exact mul_le_mul_of_nonneg_left hn.le (pow_nonneg (norm_nonneg _) _)

private theorem summable_pow_mul_div_of_tendsto {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k)
    {f g : ℕ → 𝕜} (hf : Filter.Tendsto f Filter.atTop (nhds 1))
    (hg : Filter.Tendsto g Filter.atTop (nhds 1)) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) * (f n / g n) :=
  summable_pow_mul_of_tendsto hq hk <| by
    have h := (hf.div hg one_ne_zero).congr fun n ↦ Pi.div_apply f g n
    rwa [div_one] at h

private theorem tsum_even_add_odd_nat {f : ℕ → 𝕜} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1) := by
  have he : Summable fun m : ℕ ↦ f (2 * m) := hf.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun m : ℕ ↦ f (2 * m + 1) := hf.comp_injective (fun _ _ h ↦ by omega)
  exact (he.hasSum.even_add_odd ho.hasSum).tsum_eq

private theorem tsum_tail_andrewsSubbaraoVidyasagar {a b r : 𝕜} (hr : ‖r‖ < 1) (hb0 : b ≠ 0)
    (hab : a * r ≠ b) (hb : TauCeti.qPochhammerInf b r ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer a r (n + 1) / TauCeti.qPochhammer b r (n + 1) * r ^ (n + 1)) =
      r * TauCeti.qPochhammerInf a r / (b * TauCeti.qPochhammerInf b r * (1 - a * r / b)) +
        (1 - r / b) / (1 - a * r / b) - 1 := by
  have hasv := QCalculus.hasSum_andrewsSubbaraoVidyasagar hr hb0 hab hb
  have h0 := hasv.summable.tsum_eq_zero_add
  rw [hasv.tsum_eq] at h0
  simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one] at h0
  linear_combination -h0

end Aux

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-! ### 1. Andrews--Bachraoui $q$-Series Identity (Theorem 1.1) -/

section AndrewsBachraoui

/-- Summability of the Andrews--Bachraoui $q$-series for `‖q‖ < 1` and `k ≥ 1`. -/
theorem summable_ab_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q :=
  summable_pow_mul_of_tendsto hq hk (tendsto_qPochhammerInf_neg_pow hq 2)

/-- Analytic $q$-series identity underlying Andrews--Bachraoui's Theorem 1.1: for `‖q‖ < 1` and
`k ≥ 1`,
$$\sum_{n=1}^{\infty} q^{kn} (-q^{n+1}; q)_{\infty} =
  P_k(q)(-q; q)_{\infty} + (-1)^k (q; q)_{k-1}.$$ -/
theorem tsum_ab_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, q ^ (k * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q) =
      abPoly k q * TauCeti.qPochhammerInf (-q) q +
        (-1 : 𝕜) ^ k * TauCeti.qPochhammer q q (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, one_mul, abPoly_one, pow_one, Nat.sub_self, TauCeti.qPochhammer_zero,
      mul_one]
    have htel : ∀ n : ℕ,
        q ^ (n + 1) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q =
          TauCeti.qPochhammerInf (-(q ^ (n + 1))) q -
            TauCeti.qPochhammerInf (-(q ^ (n + 2))) q := fun n ↦ by
      linear_combination -(qPochhammerInf_neg_pow_shift hq (n + 1))
    have hsum := summable_ab_qseries hq (le_refl 1)
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          q ^ (1 * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (-q) q - 1)) := by
      refine (tendsto_const_nhds.sub (tendsto_qPochhammerInf_neg_pow hq 1)).congr fun N ↦ ?_
      have hcongr : (∑ n ∈ Finset.range N,
          q ^ (1 * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q) =
          ∑ n ∈ Finset.range N,
            (TauCeti.qPochhammerInf (-(q ^ (n + 1))) q -
              TauCeti.qPochhammerInf (-(q ^ (n + 2))) q) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [one_mul]; exact htel n
      rw [hcongr, Finset.sum_range_sub' (fun n ↦ TauCeti.qPochhammerInf (-(q ^ (n + 1))) q) N,
        zero_add, pow_one]
    have hval := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
    simpa only [one_mul] using hval.trans (by ring)
  | succ m ih =>
    have hsum1 : Summable fun n : ℕ ↦
        q ^ ((m + 1) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 1))) q :=
      summable_pow_mul_of_tendsto hq (Nat.succ_le_succ (Nat.zero_le m))
        (tendsto_qPochhammerInf_neg_pow hq 1)
    have hsum2 : Summable fun n : ℕ ↦
        q ^ ((m + 1) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q :=
      summable_ab_qseries hq (Nat.succ_le_succ (Nat.zero_le m))
    have hstep : ∀ n : ℕ,
        q ^ ((m + 2) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q =
          q ^ ((m + 1) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 1))) q -
            q ^ ((m + 1) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q := fun n ↦ by
      have hpow : q ^ ((m + 2) * (n + 1)) = q ^ ((m + 1) * (n + 1)) * q ^ (n + 1) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      linear_combination -(q ^ ((m + 1) * (n + 1))) * (qPochhammerInf_neg_pow_shift hq (n + 1))
    have hshift : (∑' n : ℕ,
        q ^ ((m + 1) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 1))) q) =
        q ^ (m + 1) * TauCeti.qPochhammerInf (-q) q +
          q ^ (m + 1) * ∑' n : ℕ,
            q ^ ((m + 1) * (n + 1)) * TauCeti.qPochhammerInf (-(q ^ (n + 2))) q := by
      rw [hsum1.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [zero_add, mul_one, pow_one]
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [← mul_assoc, ← pow_add]; congr 2; ring
    rw [tsum_congr hstep, hsum1.tsum_sub hsum2, hshift, ih, abPoly_succ_succ]
    simp only [Nat.add_sub_cancel, TauCeti.qPochhammer_succ]
    rw [show q * q ^ m = q ^ (m + 1) by ring, pow_succ]
    ring

end AndrewsBachraoui

/-! ### 2. Section 3.1: Generating Series for `\overline{\mathrm{spt}}k(n)` (Theorem 2.1) -/

section Section31

/-- Summability of the `\overline{\mathrm{spt}}k(n)` $q$-series for `‖q‖ < 1` and `k ≥ 1`. -/
theorem summable_sptk_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) *
      (TauCeti.qPochhammerInf (-(q ^ (n + 2))) q / TauCeti.qPochhammerInf (q ^ (n + 2)) q) :=
  summable_pow_mul_div_of_tendsto hq hk
    (tendsto_qPochhammerInf_neg_pow hq 2) (tendsto_qPochhammerInf_pow hq 2)

/-- Analytic $q$-series identity of Section 3.1 (Theorem 2.1): for `‖q‖ < 1` and `k ≥ 1`,
$$\sum_{n=1}^{\infty} q^{kn} \frac{(-q^{n+1}; q)_{\infty}}{(q^{n+1}; q)_{\infty}} =
  \overline{P}_k(q) \frac{(-q^2; q)_{\infty}}{(q^2; q)_{\infty}} +
  (-1)^k \frac{(q; q)_{k-1}}{(-q; q)_k}.$$ -/
theorem tsum_sptk_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, q ^ (k * (n + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (n + 2))) q / TauCeti.qPochhammerInf (q ^ (n + 2)) q)) =
      pBar k q * (TauCeti.qPochhammerInf (-(q ^ 2)) q / TauCeti.qPochhammerInf (q ^ 2) q) +
        (-1 : 𝕜) ^ k * (TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-q) q k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, one_mul, pBar_one, pow_one, Nat.sub_self, TauCeti.qPochhammer_zero,
      TauCeti.qPochhammer_one, sub_neg_eq_add]
    by_cases hq0 : q = 0
    · subst hq0; rw [tsum_zero_pow_mul]; simp
    · have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
      have h1p : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq one_ne_zero
      have h1m : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
      have hab : q * q ≠ -q := fun h ↦
        (mul_ne_zero hq0 h1p) (by linear_combination h)
      have hneg_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hnq
      have hpos_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
      have hpos2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
        (norm_pow_lt_one hq two_ne_zero)
      have htail := tsum_tail_andrewsSubbaraoVidyasagar hq (neg_ne_zero.mpr hq0) hab hneg_inf
      have hrew : (∑' n : ℕ, q ^ (n + 1) *
          (TauCeti.qPochhammerInf (-(q ^ (n + 2))) q / TauCeti.qPochhammerInf (q ^ (n + 2)) q)) =
          (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) *
            ∑' n : ℕ, TauCeti.qPochhammer q q (n + 1) /
              TauCeti.qPochhammer (-q) q (n + 1) * q ^ (n + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        have hrat := qPochhammerInf_ratio_eq hq hnq hq (n + 1)
        rw [show -q * q ^ (n + 1) = -(q ^ (n + 2)) by ring,
          show q * q ^ (n + 1) = q ^ (n + 2) by ring] at hrat
        rw [hrat]; ring
      rw [hrew, htail,
        show 1 - q * q / (-q) = 1 + q by field_simp [hq0]; ring,
        show 1 - q / (-q) = 2 by field_simp [hq0]; ring]
      have hsh_neg := qPochhammerInf_neg_pow_shift hq 1
      have hsh_pos := qPochhammerInf_pow_shift hq 1
      rw [pow_one] at hsh_neg hsh_pos
      field_simp [hq0, h1p, h1m, hneg_inf, hpos_inf, hpos2_inf]
      rw [hsh_neg, hsh_pos]; ring
  | succ m ih =>
    let f : ℕ → 𝕜 := fun n ↦
      TauCeti.qPochhammerInf (-(q ^ (n + 2))) q / TauCeti.qPochhammerInf (q ^ (n + 2)) q
    let g : ℕ → 𝕜 := fun n ↦
      TauCeti.qPochhammerInf (-(q ^ (n + 1))) q / TauCeti.qPochhammerInf (q ^ (n + 1)) q
    have hsum_f1 : Summable fun n : ℕ ↦ q ^ ((m + 1) * (n + 1)) * f n :=
      summable_sptk_qseries hq (Nat.succ_le_succ (Nat.zero_le m))
    have hsum_g1 : Summable fun n : ℕ ↦ q ^ ((m + 1) * (n + 1)) * g n :=
      summable_pow_mul_div_of_tendsto hq (Nat.succ_le_succ (Nat.zero_le m))
        (tendsto_qPochhammerInf_neg_pow hq 1) (tendsto_qPochhammerInf_pow hq 1)
    have hsum_g2 : Summable fun n : ℕ ↦ q ^ ((m + 2) * (n + 1)) * g n :=
      summable_pow_mul_div_of_tendsto hq (Nat.succ_le_succ (Nat.zero_le (m + 1)))
        (tendsto_qPochhammerInf_neg_pow hq 1) (tendsto_qPochhammerInf_pow hq 1)
    have hpt : ∀ n : ℕ, q ^ (n + 1) * f n = g n - q ^ (n + 1) * g n - f n := fun n ↦ by
      have hd1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
        (norm_pow_lt_one hq (Nat.succ_ne_zero n))
      have hd2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
        (norm_pow_lt_one hq (Nat.succ_ne_zero (n + 1)))
      dsimp only [f, g]
      field_simp [hd1, hd2]
      rw [qPochhammerInf_neg_pow_shift hq (n + 1), qPochhammerInf_pow_shift hq (n + 1)]
      ring
    have hstep : ∀ n : ℕ,
        q ^ ((m + 2) * (n + 1)) * f n =
          (-(q ^ ((m + 1) * (n + 1)) * f n) + q ^ ((m + 1) * (n + 1)) * g n) -
            q ^ ((m + 2) * (n + 1)) * g n := fun n ↦ by
      have hpow : q ^ ((m + 2) * (n + 1)) = q ^ ((m + 1) * (n + 1)) * q ^ (n + 1) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow, mul_assoc, hpt n]; ring
    have htsum_eq : (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) =
        (-(∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) +
          ∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * g n) -
          ∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * g n := by
      rw [tsum_congr hstep, (hsum_f1.neg.add hsum_g1).tsum_sub hsum_g2,
        hsum_f1.neg.tsum_add hsum_g1, tsum_neg]
    have hshift : ∀ r : ℕ, (Summable fun n : ℕ ↦ q ^ (r * (n + 1)) * g n) →
        (∑' n : ℕ, q ^ (r * (n + 1)) * g n) =
          q ^ r * g 0 + q ^ r * ∑' n : ℕ, q ^ (r * (n + 1)) * f n := fun r hs ↦ by
      rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
      simp only [zero_add, mul_one]
      congr 1
      refine tsum_congr fun n ↦ ?_
      change q ^ (r * (n + 2)) * f n = q ^ r * (q ^ (r * (n + 1)) * f n)
      rw [← mul_assoc, ← pow_add]; congr 2; ring
    rw [hshift (m + 1) hsum_g1, hshift (m + 2) hsum_g2] at htsum_eq
    have hg0 : (q ^ (m + 1) - q ^ (m + 2)) * g 0 =
        q ^ (m + 1) * (1 + q) *
          (TauCeti.qPochhammerInf (-(q ^ 2)) q / TauCeti.qPochhammerInf (q ^ 2) q) := by
      have hd1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
      have hd2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
        (norm_pow_lt_one hq two_ne_zero)
      have hsh_neg := qPochhammerInf_neg_pow_shift hq 1
      have hsh_pos := qPochhammerInf_pow_shift hq 1
      rw [pow_one] at hsh_neg hsh_pos
      dsimp only [g]; rw [zero_add, pow_one]
      field_simp [hd1, hd2]
      rw [hsh_neg, hsh_pos, pow_succ]; ring
    have h1pq : 1 + q ^ (m + 2) ≠ 0 := one_add_pow_ne_zero hq (Nat.succ_ne_zero (m + 1))
    have hpoch_neg : TauCeti.qPochhammer (-q) q (m + 2) =
        TauCeti.qPochhammer (-q) q (m + 1) * (1 + q ^ (m + 2)) := by
      rw [TauCeti.qPochhammer_succ]; congr 1; ring
    have hpoch_pos : TauCeti.qPochhammer q q (m + 1) =
        TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ]; congr 1; ring
    have hden : TauCeti.qPochhammer (-q) q (m + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hq (by rwa [norm_neg]) (m + 1)
    have hpos2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (norm_pow_lt_one hq two_ne_zero)
    have hlin : (1 + q ^ (m + 2)) * (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) =
        (q ^ (m + 1) - 1) * (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) +
          (q ^ (m + 1) - q ^ (m + 2)) * g 0 := by
      linear_combination htsum_eq
    change (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) = _
    rw [pBar_succ_succ]
    simp only [Nat.add_sub_cancel]
    refine mul_left_cancel₀ h1pq ?_
    rw [hlin, hg0]
    change (q ^ (m + 1) - 1) * (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (n + 2))) q / TauCeti.qPochhammerInf (q ^ (n + 2)) q)) +
        _ = _
    rw [ih]
    simp only [Nat.add_sub_cancel]
    rw [hpoch_neg, hpoch_pos, pow_succ]
    field_simp [h1pq, hden, hpos2_inf]
    ring

end Section31

/-! ### 3. Section 3.3: Signed Generating Series `\overline{\mathrm{spt}}k'(n)` (Theorem 2.3) -/

section Section33

/-- Summability of the `\overline{\mathrm{spt}}k'(n)` $q$-series for `‖q‖ < 1` and `k ≥ 1`. -/
theorem summable_sptk'_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) *
      (TauCeti.qPochhammerInf (q ^ (n + 2)) q / TauCeti.qPochhammerInf (-(q ^ (n + 2))) q) :=
  summable_pow_mul_div_of_tendsto hq hk
    (tendsto_qPochhammerInf_pow hq 2) (tendsto_qPochhammerInf_neg_pow hq 2)

/-- Analytic $q$-series identity of Section 3.3 (Theorem 2.3): for `‖q‖ < 1` and `k ≥ 1`,
$$\sum_{n=1}^{\infty} q^{kn} \frac{(q^{n+1}; q)_{\infty}}{(-q^{n+1}; q)_{\infty}} =
  \frac{(q; q)_{k-1}}{(-q; q)_k} - \frac{(q; q)_{\infty}}{(-q; q)_{\infty}}.$$ -/
theorem tsum_sptk'_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, q ^ (k * (n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (n + 2)) q / TauCeti.qPochhammerInf (-(q ^ (n + 2))) q)) =
      TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-q) q k -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q := by
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hqk : ‖q ^ k‖ < 1 := norm_pow_lt_one hq (by omega)
  have hqb := QCalculus.hasSum_qBinomial (-q) hq hqk
  have htail : (∑' n : ℕ, TauCeti.qPochhammer (-q) q (n + 1) /
      TauCeti.qPochhammer q q (n + 1) * (q ^ k) ^ (n + 1)) =
      TauCeti.qPochhammerInf (-q * q ^ k) q / TauCeti.qPochhammerInf (q ^ k) q - 1 := by
    have h0 := hqb.summable.tsum_eq_zero_add
    rw [hqb.tsum_eq] at h0
    simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one] at h0
    linear_combination -h0
  have hrew : (∑' n : ℕ, q ^ (k * (n + 1)) *
      (TauCeti.qPochhammerInf (q ^ (n + 2)) q / TauCeti.qPochhammerInf (-(q ^ (n + 2))) q)) =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) *
        ∑' n : ℕ, TauCeti.qPochhammer (-q) q (n + 1) /
          TauCeti.qPochhammer q q (n + 1) * (q ^ k) ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hrat := qPochhammerInf_ratio_eq hq hq hnq (n + 1)
    rw [show q * q ^ (n + 1) = q ^ (n + 2) by ring,
      show -q * q ^ (n + 1) = -(q ^ (n + 2)) by ring] at hrat
    rw [hrat, pow_mul]; ring
  rw [hrew, htail]
  have hf_pos : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammer q q (k - 1) * TauCeti.qPochhammerInf (q ^ k) q := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (k - 1)
    rwa [show q * q ^ (k - 1) = q ^ k by rw [← pow_succ', Nat.sub_add_cancel hk]] at h
  have hf_neg := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) k
  have hneg_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hnq
  have hqk_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqk
  have hneg_fin := qPochhammer_ne_zero_of_norm_lt_one hq hnq k
  field_simp [hneg_inf, hqk_inf, hneg_fin]
  rw [hf_pos, hf_neg]; ring

end Section33

/-! ### 4. Section 3.4: Generating Series for `\overline{\mathrm{spt}}k_o(n)` (Theorem 2.4) -/

section Section34

/-- Summability of the `\overline{\mathrm{spt}}k_o(n)` $q$-series for `‖q‖ < 1` and `k ≥ 1`. -/
theorem summable_sptko_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) *
      (TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2)) :=
  summable_pow_mul_div_of_tendsto hq hk
    (tendsto_qPochhammerInf_neg_pow_sq hq 2) (tendsto_qPochhammerInf_pow_sq hq 2)

/-- Analytic $q$-series identity of Section 3.4 (Theorem 2.4): for `‖q‖ < 1` and `k ≥ 1`,
$$\sum_{n=1}^{\infty} q^{kn} \frac{(-q^{n+1}; q^2)_{\infty}}{(q^{n+1}; q^2)_{\infty}} =
  \overline{V}_k(q) \frac{(-q^4; q^2)_{\infty}}{(q^2; q^2)_{\infty}} +
  \overline{W}_k(q) \frac{(-q; q^2)_{\infty}}{(q^3; q^2)_{\infty}} +
  2(-q)^k \frac{(q^2; q^2)_{k-1}}{(-q^2; q^2)_k}.$$ -/
theorem tsum_sptko_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, q ^ (k * (n + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2))) =
      vBar k q *
          (TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) +
        wBar k q *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) +
        2 * (-q) ^ k *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (Nat.succ_ne_zero 2)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, one_mul, vBar_one, wBar_one, pow_one, Nat.sub_self,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, sub_neg_eq_add]
    by_cases hq0 : q = 0
    · subst hq0; rw [tsum_zero_pow_mul]; simp
    · have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
      have hnq2 : ‖-(q ^ 2)‖ < 1 := by rwa [norm_neg]
      have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
      have h1pq2 : 1 + q ^ 2 ≠ 0 := one_add_pow_ne_zero hq two_ne_zero
      have h1mq : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
      have hab1 : q * q ^ 2 ≠ -q := fun h ↦
        (mul_ne_zero hq0 h1pq2) (by linear_combination h)
      have hab2 : q ^ 2 * q ^ 2 ≠ -(q ^ 2) := fun h ↦
        (mul_ne_zero hq20 h1pq2) (by linear_combination h)
      have hpos1_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
      have hneg1_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq
      have hpos2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
      have hneg2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq2
      have hpos3_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq3
      have hsplit := tsum_even_add_odd_nat (summable_sptko_qseries hq (le_refl 1))
      simp only [one_mul] at hsplit
      rw [hsplit]
      have heven : (∑' j : ℕ, q ^ (2 * j + 1) *
          (TauCeti.qPochhammerInf (-(q ^ (2 * j + 2))) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2))) =
          q * (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
            (q ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
              (-(q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) *
                (1 - q ^ 2 * q ^ 2 / -(q ^ 2))) +
              (1 - q ^ 2 / -(q ^ 2)) / (1 - q ^ 2 * q ^ 2 / -(q ^ 2))) := by
        rw [← QCalculus.tsum_andrewsSubbaraoVidyasagar hq2 (neg_ne_zero.mpr hq20) hab2 hneg2_inf,
          ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hrat := qPochhammerInf_ratio_eq hq2 hnq2 hq2 j
        rw [show -(q ^ 2) * (q ^ 2) ^ j = -(q ^ (2 * j + 2)) by
            rw [← pow_mul, neg_mul, ← pow_add]; congr 2; ring,
          show q ^ 2 * (q ^ 2) ^ j = q ^ (2 * j + 2) by
            rw [← pow_mul, ← pow_add]; congr 1; ring] at hrat
        rw [hrat, show q ^ (2 * j + 1) = q * (q ^ 2) ^ j by
          rw [← pow_mul, pow_succ']]
        ring
      have hodd : (∑' j : ℕ, q ^ (2 * j + 1 + 1) *
          (TauCeti.qPochhammerInf (-(q ^ (2 * j + 1 + 2))) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ (2 * j + 1 + 2)) (q ^ 2))) =
          (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
            (q ^ 2 * TauCeti.qPochhammerInf q (q ^ 2) /
              (-q * TauCeti.qPochhammerInf (-q) (q ^ 2) * (1 - q * q ^ 2 / (-q))) +
              (1 - q ^ 2 / (-q)) / (1 - q * q ^ 2 / (-q)) - 1) := by
        rw [← tsum_tail_andrewsSubbaraoVidyasagar hq2 (neg_ne_zero.mpr hq0) hab1 hneg1_inf,
          ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hrat := qPochhammerInf_ratio_eq hq2 hnq hq (j + 1)
        rw [show -q * (q ^ 2) ^ (j + 1) = -(q ^ (2 * j + 1 + 2)) by
            rw [← pow_mul, neg_mul, ← pow_succ']; congr 2,
          show q * (q ^ 2) ^ (j + 1) = q ^ (2 * j + 1 + 2) by
            rw [← pow_mul, ← pow_succ']; congr 1] at hrat
        rw [hrat, show q ^ (2 * j + 1 + 1) = (q ^ 2) ^ (j + 1) by
          rw [← pow_mul]; congr 1]
        ring
      rw [heven, hodd,
        show 1 - q ^ 2 * q ^ 2 / -(q ^ 2) = 1 + q ^ 2 by field_simp [hq20]; ring,
        show 1 - q ^ 2 / -(q ^ 2) = 2 by field_simp [hq20]; ring,
        show 1 - q * q ^ 2 / (-q) = 1 + q ^ 2 by field_simp [hq0]; ring,
        show 1 - q ^ 2 / (-q) = 1 + q by field_simp [hq0]; ring]
      have hsh_neg2 := qPochhammerInf_neg_pow_sq_shift hq 2
      have hsh_pos1 := qPochhammerInf_pow_sq_shift hq 1
      rw [pow_one] at hsh_pos1
      field_simp [hq0, hq20, h1pq2, h1mq, hpos1_inf, hneg1_inf, hpos2_inf, hneg2_inf, hpos3_inf]
      rw [hsh_neg2, hsh_pos1]; ring
  | succ m ih =>
    let f : ℕ → 𝕜 := fun n ↦
      TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2)
    let h : ℕ → 𝕜 := fun n ↦
      TauCeti.qPochhammerInf (-(q ^ (n + 1))) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (n + 1)) (q ^ 2)
    have hsum_f1 : Summable fun n : ℕ ↦ q ^ ((m + 1) * (n + 1)) * f n :=
      summable_sptko_qseries hq (Nat.succ_le_succ (Nat.zero_le m))
    have hsum_f2 : Summable fun n : ℕ ↦ q ^ ((m + 2) * (n + 1)) * f n :=
      summable_sptko_qseries hq (Nat.succ_le_succ (Nat.zero_le (m + 1)))
    have hsum_f1_shift : Summable fun n : ℕ ↦ q ^ ((m + 1) * (n + 2)) * f (n + 1) :=
      (summable_nat_add_iff 1).mpr hsum_f1
    have hsum_h : ∀ r : ℕ, 1 ≤ r → Summable fun n : ℕ ↦ q ^ (r * (n + 2)) * h n := fun r hr ↦ by
      have hs := summable_pow_mul_div_of_tendsto hq hr
        (tendsto_qPochhammerInf_neg_pow_sq hq 1) (tendsto_qPochhammerInf_pow_sq hq 1)
      exact (hs.mul_left (q ^ r)).congr fun n ↦ by rw [← mul_assoc, ← pow_add]; congr 2; ring
    have hsum_h1 := hsum_h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hsum_h2 := hsum_h (m + 2) (Nat.succ_le_succ (Nat.zero_le (m + 1)))
    have hpt : ∀ n : ℕ,
        q ^ (n + 2) * f (n + 1) = -q * f (n + 1) + q * h n - q ^ (n + 2) * h n := fun n ↦ by
      have hd1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (norm_pow_lt_one hq (Nat.succ_ne_zero n))
      have hd3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (norm_pow_lt_one hq (Nat.succ_ne_zero (n + 2)))
      dsimp only [f, h]
      field_simp [hd1, hd3]
      rw [qPochhammerInf_neg_pow_sq_shift hq (n + 1), qPochhammerInf_pow_sq_shift hq (n + 1),
        pow_succ]
      ring
    have hstep : ∀ n : ℕ,
        q ^ ((m + 2) * (n + 2)) * f (n + 1) =
          (-q * (q ^ ((m + 1) * (n + 2)) * f (n + 1)) +
            q * (q ^ ((m + 1) * (n + 2)) * h n)) -
            q ^ ((m + 2) * (n + 2)) * h n := fun n ↦ by
      have hpow : q ^ ((m + 2) * (n + 2)) = q ^ ((m + 1) * (n + 2)) * q ^ (n + 2) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow, mul_assoc, hpt n]; ring
    have hpeel2 : (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) =
        q ^ (m + 2) * f 0 + ∑' n : ℕ, q ^ ((m + 2) * (n + 2)) * f (n + 1) := by
      rw [hsum_f2.tsum_eq_zero_add]; simp only [zero_add, mul_one]
    have hpeel1 : (∑' n : ℕ, q ^ ((m + 1) * (n + 2)) * f (n + 1)) =
        (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) - q ^ (m + 1) * f 0 := by
      have h0 := hsum_f1.tsum_eq_zero_add
      simp only [zero_add, mul_one] at h0
      linear_combination -h0
    have htail_eq : (∑' n : ℕ, q ^ ((m + 2) * (n + 2)) * f (n + 1)) =
        (-q * (∑' n : ℕ, q ^ ((m + 1) * (n + 2)) * f (n + 1)) +
          q * (∑' n : ℕ, q ^ ((m + 1) * (n + 2)) * h n)) -
          ∑' n : ℕ, q ^ ((m + 2) * (n + 2)) * h n := by
      rw [tsum_congr hstep,
        ((hsum_f1_shift.mul_left (-q)).add (hsum_h1.mul_left q)).tsum_sub hsum_h2,
        (hsum_f1_shift.mul_left (-q)).tsum_add (hsum_h1.mul_left q),
        tsum_mul_left, tsum_mul_left]
    rw [htail_eq, hpeel1, tsum_shift_pow_two hsum_h1 (fun _ ↦ rfl),
      tsum_shift_pow_two hsum_h2 (fun _ ↦ rfl)] at hpeel2
    have hlin : (1 + q ^ (2 * (m + 2))) * (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) =
        2 * q ^ (m + 2) * f 0 +
          (q ^ (2 * m + 3) - q) * (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) +
          (q ^ (2 * m + 3) - q ^ (2 * (m + 2))) * h 0 := by
      have hq1 : q * q ^ (m + 1) = q ^ (m + 2) := by ring
      have hq2' : q * q ^ (2 * (m + 1)) = q ^ (2 * m + 3) := by ring
      linear_combination hpeel2 - f 0 * hq1 -
        (h 0 + ∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) * hq2'
    have hf0 : f 0 = (1 + q ^ 2) *
        (TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
      dsimp only [f]
      rw [qPochhammerInf_neg_pow_sq_shift hq 2, mul_div_assoc]
    have hh0 : (q ^ (2 * m + 3) - q ^ (2 * (m + 2))) * h 0 =
        q ^ (2 * m + 3) *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) := by
      have hd1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
      have hd3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq3
      have hsh := qPochhammerInf_pow_sq_shift hq 1
      rw [pow_one] at hsh
      dsimp only [h]; rw [zero_add, pow_one]
      field_simp [hd1, hd3]
      rw [hsh, show q ^ (2 * (m + 2)) = q ^ (2 * m + 3) * q by ring]; ring
    have h1pq : 1 + q ^ (2 * (m + 2)) ≠ 0 := one_add_pow_ne_zero hq (by omega)
    have hden : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (m + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg]) (m + 1)
    have hd2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hd3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq3
    change (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) = _
    rw [vBar_succ_succ, wBar_succ_succ]
    simp only [Nat.add_sub_cancel]
    refine mul_left_cancel₀ h1pq ?_
    rw [hlin, hf0, hh0]
    change _ + (q ^ (2 * m + 3) - q) * (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2))) + _ = _
    rw [ih]
    simp only [Nat.add_sub_cancel]
    rw [qPochhammer_sq_neg_succ q m, qPochhammer_sq_pos_succ q m, pow_succ (-q)]
    field_simp [h1pq, hden, hd2, hd3]
    rw [show q ^ (2 * m + 3) = q * q ^ (2 * (m + 1)) by ring]
    ring

end Section34

/-! ### 5. Section 3.6: Signed Generating Series `\overline{\mathrm{spt}}k_o'(n)` (Theorem 2.6) -/

section Section36

/-- Summability of the `\overline{\mathrm{spt}}k_o'(n)` $q$-series for `‖q‖ < 1` and `k ≥ 1`. -/
theorem summable_sptko'_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ q ^ (k * (n + 1)) *
      (TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) /
        TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2)) :=
  summable_pow_mul_div_of_tendsto hq hk
    (tendsto_qPochhammerInf_pow_sq hq 2) (tendsto_qPochhammerInf_neg_pow_sq hq 2)

/-- Analytic $q$-series identity of Section 3.6 (Theorem 2.6): for `‖q‖ < 1` and `k ≥ 1`,
$$\sum_{n=1}^{\infty} q^{kn} \frac{(q^{n+1}; q^2)_{\infty}}{(-q^{n+1}; q^2)_{\infty}} =
  \overline{T}_k(q) \frac{(q; q^2)_{\infty}}{(-q; q^2)_{\infty}} +
  2 q^k \frac{(q^2; q^2)_{k-1}}{(-q^2; q^2)_k}.$$ -/
theorem tsum_sptko'_qseries {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, q ^ (k * (n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2))) =
      tBar k q *
          (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2)) +
        2 * q ^ k *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [zero_add, one_mul, tBar_one, pow_one, Nat.sub_self,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, sub_neg_eq_add]
    by_cases hq0 : q = 0
    · subst hq0; rw [tsum_zero_pow_mul]; simp
    · have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
      have hnq2 : ‖-(q ^ 2)‖ < 1 := by rwa [norm_neg]
      have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
      have h1pq2 : 1 + q ^ 2 ≠ 0 := one_add_pow_ne_zero hq two_ne_zero
      have hab1 : -q * q ^ 2 ≠ q := fun h ↦
        (mul_ne_zero hq0 h1pq2) (by linear_combination -h)
      have hab2 : -(q ^ 2) * q ^ 2 ≠ q ^ 2 := fun h ↦
        (mul_ne_zero hq20 h1pq2) (by linear_combination -h)
      have hpos1_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
      have hneg1_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq
      have hpos2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
      have hneg2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hnq2
      have hsplit := tsum_even_add_odd_nat (summable_sptko'_qseries hq (le_refl 1))
      simp only [one_mul] at hsplit
      rw [hsplit]
      have heven : (∑' j : ℕ, q ^ (2 * j + 1) *
          (TauCeti.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) /
            TauCeti.qPochhammerInf (-(q ^ (2 * j + 2))) (q ^ 2))) =
          q * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
            TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2)) *
            (q ^ 2 * TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) /
              (q ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
                (1 - -(q ^ 2) * q ^ 2 / q ^ 2)) +
              (1 - q ^ 2 / q ^ 2) / (1 - -(q ^ 2) * q ^ 2 / q ^ 2)) := by
        rw [← QCalculus.tsum_andrewsSubbaraoVidyasagar hq2 hq20 hab2 hpos2_inf, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hrat := qPochhammerInf_ratio_eq hq2 hq2 hnq2 j
        rw [show q ^ 2 * (q ^ 2) ^ j = q ^ (2 * j + 2) by
            rw [← pow_mul, ← pow_add]; congr 1; ring,
          show -(q ^ 2) * (q ^ 2) ^ j = -(q ^ (2 * j + 2)) by
            rw [← pow_mul, neg_mul, ← pow_add]; congr 2; ring] at hrat
        rw [hrat, show q ^ (2 * j + 1) = q * (q ^ 2) ^ j by
          rw [← pow_mul, pow_succ']]
        ring
      have hodd : (∑' j : ℕ, q ^ (2 * j + 1 + 1) *
          (TauCeti.qPochhammerInf (q ^ (2 * j + 1 + 2)) (q ^ 2) /
            TauCeti.qPochhammerInf (-(q ^ (2 * j + 1 + 2))) (q ^ 2))) =
          (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2)) *
            (q ^ 2 * TauCeti.qPochhammerInf (-q) (q ^ 2) /
              (q * TauCeti.qPochhammerInf q (q ^ 2) * (1 - -q * q ^ 2 / q)) +
              (1 - q ^ 2 / q) / (1 - -q * q ^ 2 / q) - 1) := by
        rw [← tsum_tail_andrewsSubbaraoVidyasagar hq2 hq0 hab1 hpos1_inf, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hrat := qPochhammerInf_ratio_eq hq2 hq hnq (j + 1)
        rw [show q * (q ^ 2) ^ (j + 1) = q ^ (2 * j + 1 + 2) by
            rw [← pow_mul, ← pow_succ']; congr 1,
          show -q * (q ^ 2) ^ (j + 1) = -(q ^ (2 * j + 1 + 2)) by
            rw [← pow_mul, neg_mul, ← pow_succ']; congr 2] at hrat
        rw [hrat, show q ^ (2 * j + 1 + 1) = (q ^ 2) ^ (j + 1) by
          rw [← pow_mul]; congr 1]
        ring
      rw [heven, hodd,
        show 1 - -(q ^ 2) * q ^ 2 / q ^ 2 = 1 + q ^ 2 by field_simp [hq20]; ring,
        show 1 - q ^ 2 / q ^ 2 = 0 by field_simp [hq20]; ring,
        show 1 - -q * q ^ 2 / q = 1 + q ^ 2 by field_simp [hq0]; ring,
        show 1 - q ^ 2 / q = 1 - q by field_simp [hq0]]
      field_simp [hq0, hq20, h1pq2, hpos1_inf, hneg1_inf, hpos2_inf, hneg2_inf]
      ring
  | succ m ih =>
    let f : ℕ → 𝕜 := fun n ↦
      TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) /
        TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2)
    let h : ℕ → 𝕜 := fun n ↦
      TauCeti.qPochhammerInf (q ^ (n + 1)) (q ^ 2) /
        TauCeti.qPochhammerInf (-(q ^ (n + 1))) (q ^ 2)
    have hsum_f1 : Summable fun n : ℕ ↦ q ^ ((m + 1) * (n + 1)) * f n :=
      summable_sptko'_qseries hq (Nat.succ_le_succ (Nat.zero_le m))
    have hsum_f2 : Summable fun n : ℕ ↦ q ^ ((m + 2) * (n + 1)) * f n :=
      summable_sptko'_qseries hq (Nat.succ_le_succ (Nat.zero_le (m + 1)))
    have hsum_f1_shift : Summable fun n : ℕ ↦ q ^ ((m + 1) * (n + 2)) * f (n + 1) :=
      (summable_nat_add_iff 1).mpr hsum_f1
    have hsum_h : ∀ r : ℕ, 1 ≤ r → Summable fun n : ℕ ↦ q ^ (r * (n + 2)) * h n := fun r hr ↦ by
      have hs := summable_pow_mul_div_of_tendsto hq hr
        (tendsto_qPochhammerInf_pow_sq hq 1) (tendsto_qPochhammerInf_neg_pow_sq hq 1)
      exact (hs.mul_left (q ^ r)).congr fun n ↦ by rw [← mul_assoc, ← pow_add]; congr 2; ring
    have hsum_h1 := hsum_h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hsum_h2 := hsum_h (m + 2) (Nat.succ_le_succ (Nat.zero_le (m + 1)))
    have hpt : ∀ n : ℕ,
        q ^ (n + 2) * f (n + 1) = q * f (n + 1) - q * h n - q ^ (n + 2) * h n := fun n ↦ by
      have hd1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_neg]; exact norm_pow_lt_one hq (Nat.succ_ne_zero n))
      have hd3 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_neg]; exact norm_pow_lt_one hq (Nat.succ_ne_zero (n + 2)))
      dsimp only [f, h]
      field_simp [hd1, hd3]
      rw [qPochhammerInf_pow_sq_shift hq (n + 1), qPochhammerInf_neg_pow_sq_shift hq (n + 1),
        pow_succ]
      ring
    have hstep : ∀ n : ℕ,
        q ^ ((m + 2) * (n + 2)) * f (n + 1) =
          (q * (q ^ ((m + 1) * (n + 2)) * f (n + 1)) -
            q * (q ^ ((m + 1) * (n + 2)) * h n)) -
            q ^ ((m + 2) * (n + 2)) * h n := fun n ↦ by
      have hpow : q ^ ((m + 2) * (n + 2)) = q ^ ((m + 1) * (n + 2)) * q ^ (n + 2) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow, mul_assoc, hpt n]; ring
    have hpeel2 : (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) =
        q ^ (m + 2) * f 0 + ∑' n : ℕ, q ^ ((m + 2) * (n + 2)) * f (n + 1) := by
      rw [hsum_f2.tsum_eq_zero_add]; simp only [zero_add, mul_one]
    have hpeel1 : (∑' n : ℕ, q ^ ((m + 1) * (n + 2)) * f (n + 1)) =
        (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) - q ^ (m + 1) * f 0 := by
      have h0 := hsum_f1.tsum_eq_zero_add
      simp only [zero_add, mul_one] at h0
      linear_combination -h0
    have htail_eq : (∑' n : ℕ, q ^ ((m + 2) * (n + 2)) * f (n + 1)) =
        (q * (∑' n : ℕ, q ^ ((m + 1) * (n + 2)) * f (n + 1)) -
          q * (∑' n : ℕ, q ^ ((m + 1) * (n + 2)) * h n)) -
          ∑' n : ℕ, q ^ ((m + 2) * (n + 2)) * h n := by
      rw [tsum_congr hstep,
        ((hsum_f1_shift.mul_left q).sub (hsum_h1.mul_left q)).tsum_sub hsum_h2,
        (hsum_f1_shift.mul_left q).tsum_sub (hsum_h1.mul_left q),
        tsum_mul_left, tsum_mul_left]
    rw [htail_eq, hpeel1, tsum_shift_pow_two hsum_h1 (fun _ ↦ rfl),
      tsum_shift_pow_two hsum_h2 (fun _ ↦ rfl)] at hpeel2
    have hlin : (1 + q ^ (2 * (m + 2))) * (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) =
        (q - q ^ (2 * m + 3)) * (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) -
          (q ^ (2 * m + 3) + q ^ (2 * (m + 2))) * h 0 := by
      have hq1 : q * q ^ (m + 1) = q ^ (m + 2) := by ring
      have hq2' : q * q ^ (2 * (m + 1)) = q ^ (2 * m + 3) := by ring
      linear_combination hpeel2 + f 0 * hq1 +
        (h 0 + ∑' n : ℕ, q ^ ((m + 1) * (n + 1)) * f n) * hq2'
    have h1pq : 1 + q ^ (2 * (m + 2)) ≠ 0 := one_add_pow_ne_zero hq (by omega)
    have hden : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (m + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg]) (m + 1)
    have hd_neg1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rw [norm_neg]; exact hq)
    have hh0 : h 0 = TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-q) (q ^ 2) := by
      dsimp only [h]; rw [zero_add, pow_one]
    change (∑' n : ℕ, q ^ ((m + 2) * (n + 1)) * f n) = _
    rw [tBar_succ_succ]
    simp only [Nat.add_sub_cancel]
    refine mul_left_cancel₀ h1pq ?_
    rw [hlin, hh0]
    change (q - q ^ (2 * m + 3)) * (∑' n : ℕ, q ^ ((m + 1) * (n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (n + 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ (n + 2))) (q ^ 2))) - _ = _
    rw [ih]
    simp only [Nat.add_sub_cancel]
    rw [qPochhammer_sq_neg_succ q m, qPochhammer_sq_pos_succ q m]
    field_simp [h1pq, hden, hd_neg1]
    rw [show q ^ (2 * (m + 2)) = q ^ (2 * m + 3) * q by ring,
      show q ^ (2 * m + 3) = q * q ^ (2 * (m + 1)) by ring,
      show q ^ (m + 2) = q * q ^ (m + 1) by ring]
    ring

end Section36

end Papers.arxiv_2601_15601
