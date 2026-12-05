module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11070.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Daboussi–Delange Prime Reciprocal Density Lower Bound

Complete formalization under standard Lean axioms of the Daboussi–Delange prime reciprocal
density lower bound for multiplicative functions in the Montgomery–Vaughan class $\mathcal{F}_A$,
for Nicolas Robles, *Effective estimates for exponential sums with multiplicative coefficients*
(`arXiv:2609.11070`):

- For every $f \in \mathcal{F}_A$ and every $M > 1$, the logarithmic reciprocal density of primes
  $p$ satisfying $|f(p)|^2 < M$ has lower limit at least $1 - 1 / M$
  (`daboussi_delange_prime_reciprocal_liminf_ge`).

## Main declarations

- `Papers.«arxiv-2609.11070».daboussi_delange_prime_reciprocal_liminf_ge`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{sec:intro}` (Daboussi–Delange prime reciprocal lower bound):
  `daboussi_delange_prime_reciprocal_liminf_ge`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

private lemma abel_sum_Icc_real (a w : ℕ → ℝ) :
    ∀ K : ℕ, 1 ≤ K → ∑ n ∈ Finset.Icc 1 K, a n * w n =
      (∑ j ∈ Finset.Icc 1 K, a j) * w K +
        ∑ n ∈ Finset.Ico 1 K, (∑ j ∈ Finset.Icc 1 n, a j) * (w n - w (n + 1)) := by
  refine Nat.le_induction (by simp) fun K _ ih ↦ ?_
  have h1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by ext; simp; omega
  have h2 : Finset.Ico 1 (K + 1) = insert K (Finset.Ico 1 K) := by ext; simp; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h2,
    Finset.sum_insert (by simp), ih]
  ring

private lemma rpow_neg_le_sub_rpow {σ : ℝ} (hσ : 1 < σ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-σ) ≤
      (1 / (σ - 1)) * (((n - 1 : ℕ) : ℝ) ^ (1 - σ) - (n : ℝ) ^ (1 - σ)) := by
  set a : ℝ := ((n - 1 : ℕ) : ℝ)
  set b : ℝ := (n : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (by omega : 0 < n - 1)
  have hab : a < b := by dsimp [a, b]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hba : b - a = 1 := by dsimp [a, b]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - σ)) (Set.Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t (1 - σ) (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun u : ℝ ↦ u ^ (1 - σ)) ((1 - σ) * t ^ (-σ)) t := fun t ht ↦ by
    simpa [show 1 - σ - 1 = -σ by ring] using
      Real.hasDerivAt_rpow_const (x := t) (p := 1 - σ) (Or.inl (ha.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hderiv
  rw [hba, div_one] at hslope
  have hc_le : b ^ (-σ) ≤ c ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith)
  have hσ_pos : 0 < σ - 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ_pos]
  nlinarith only [hslope, hc_le, hσ_pos]

private lemma sum_Icc_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∀ K : ℕ, 1 ≤ K → ∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  suffices h : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Icc 1 K, (n : ℝ) ^ (-σ) ≤
        1 + (1 / (σ - 1)) * (1 - (K : ℝ) ^ (1 - σ)) from
    fun K hK ↦ by
      have : 0 ≤ (1 / (σ - 1)) * (K : ℝ) ^ (1 - σ) :=
        mul_nonneg (by linarith [one_div_pos.mpr (sub_pos.mpr hσ)]) (by positivity)
      linarith [h K hK]
  refine Nat.le_induction (by simp) fun K _ ih ↦ ?_
  have h1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by ext; simp; omega
  rw [h1, Finset.sum_insert (by simp)]
  have hstep := rpow_neg_le_sub_rpow hσ (n := K + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep
  linarith

private lemma sum_Icc_norm_sq_rpow_neg_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {σ : ℝ} (hσ : 1 < σ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc 1 K, ‖f n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ A ^ 2 * (1 + 1 / (σ - 1)) := by
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-σ)
  have hw_anti : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n - w (n + 1) := fun n hn ↦ sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)
      (by linarith))
  have hM2 : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Icc 1 n, ‖f j‖ ^ 2 ≤ A ^ 2 * (n : ℝ) :=
    fun n hn ↦ by simpa using hf.sum_norm_sq_le (x := (n : ℝ)) (by exact_mod_cast hn)
  have hconst : ∀ m : ℕ, ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) = (m : ℝ) :=
    fun m ↦ by simp [Nat.card_Icc]
  calc ∑ n ∈ Finset.Icc 1 K, ‖f n‖ ^ 2 * w n
      = (∑ j ∈ Finset.Icc 1 K, ‖f j‖ ^ 2) * w K +
          ∑ n ∈ Finset.Ico 1 K, (∑ j ∈ Finset.Icc 1 n, ‖f j‖ ^ 2) * (w n - w (n + 1)) :=
        abel_sum_Icc_real (fun n ↦ ‖f n‖ ^ 2) w K hK
    _ ≤ (A ^ 2 * (K : ℝ)) * w K +
          ∑ n ∈ Finset.Ico 1 K, (A ^ 2 * (n : ℝ)) * (w n - w (n + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_right (hM2 K hK) (by dsimp [w]; positivity))
          (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
            (hM2 n (Finset.mem_Ico.mp hn).1) (hw_anti n (Finset.mem_Ico.mp hn).1))
    _ = A ^ 2 * ((∑ _j ∈ Finset.Icc 1 K, (1 : ℝ)) * w K +
          ∑ n ∈ Finset.Ico 1 K, (∑ _j ∈ Finset.Icc 1 n, (1 : ℝ)) * (w n - w (n + 1))) := by
        simp_rw [hconst]
        rw [mul_add, ← mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = A ^ 2 * ∑ n ∈ Finset.Icc 1 K, w n := by
        rw [← abel_sum_Icc_real (fun _ ↦ (1 : ℝ)) w K hK]
        simp [one_mul]
    _ ≤ A ^ 2 * (1 + 1 / (σ - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hσ K hK) (sq_nonneg A)

private lemma map_prod_primes {f : ℕ → ℂ} (hf : IsMultiplicativeOnPos f)
    {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : f (∏ p ∈ T, p) = ∏ p ∈ T, f p := by
  classical
  induction T using Finset.induction with
  | empty => simp [hf.map_one]
  | insert q U hqU ih =>
    have hq := hT q (Finset.mem_insert_self q U)
    have hU : ∀ p ∈ U, p.Prime := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ U, p) := Nat.Coprime.prod_right fun p hp ↦
      hq.coprime_iff_not_dvd.mpr fun hd ↦
        hqU ((((hU p hp).dvd_iff_eq hq.ne_one).mp hd).symm ▸ hp)
    have hU1 : 1 ≤ ∏ p ∈ U, p := Finset.one_le_prod fun p hp ↦ (hU p hp).one_le
    rw [Finset.prod_insert hqU, Finset.prod_insert hqU,
      hf.map_mul_of_coprime hq.one_le hU1 hcop, ih hU]

private lemma prod_one_add_norm_sq_div_rpow_le {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {σ : ℝ} (hσ : 1 < σ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 + ‖f p‖ ^ 2 * (p : ℝ) ^ (-σ)) ≤ A ^ 2 * (1 + 1 / (σ - 1)) := by
  classical
  let K : ℕ := ∏ p ∈ S, p
  have hK1 : 1 ≤ K := Finset.one_le_prod fun p hp ↦ (hS p hp).one_le
  let g : ℕ → ℝ := fun n ↦ ‖f n‖ ^ 2 * (n : ℝ) ^ (-σ)
  rw [Finset.prod_one_add]
  have hterm : ∀ T ∈ S.powerset,
      (∏ p ∈ T, (‖f p‖ ^ 2 * (p : ℝ) ^ (-σ))) = g (∏ p ∈ T, p) := by
    intro T hT
    dsimp [g]
    have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_powerset.mp hT hp)
    clear hT
    rw [Finset.prod_mul_distrib, map_prod_primes hf.multiplicative hTp]
    congr 1
    · induction T using Finset.induction with
      | empty => simp
      | insert q U hqU ih =>
        rw [Finset.prod_insert hqU, Finset.prod_insert hqU, norm_mul, mul_pow,
          ih (fun p hp ↦ hTp p (Finset.mem_insert_of_mem hp))]
    · rw [Nat.cast_prod]
      induction T using Finset.induction with
      | empty => simp
      | insert q U hqU ih =>
        rw [Finset.prod_insert hqU, Finset.prod_insert hqU,
          Real.mul_rpow (Nat.cast_nonneg q) (Finset.prod_nonneg fun x _ ↦ Nat.cast_nonneg x),
          ih (fun p hp ↦ hTp p (Finset.mem_insert_of_mem hp))]
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) S.powerset :=
    fun T₁ hT₁ T₂ hT₂ heq ↦ by
      dsimp only at heq
      have h₁ : ∀ p ∈ T₁, p.Prime := fun p hp ↦ hS p (Finset.mem_powerset.mp hT₁ hp)
      have h₂ : ∀ p ∈ T₂, p.Prime := fun p hp ↦ hS p (Finset.mem_powerset.mp hT₂ hp)
      ext q
      refine ⟨fun hq₁ ↦ ?_, fun hq₂ ↦ ?_⟩
      · obtain ⟨r, hr₂, hqr⟩ := ((h₁ q hq₁).prime.dvd_finsetProd_iff id).mp
          (heq ▸ Finset.dvd_prod_of_mem (fun p ↦ p) hq₁)
        exact (((h₂ r hr₂).dvd_iff_eq (h₁ q hq₁).ne_one).mp hqr).symm ▸ hr₂
      · obtain ⟨r, hr₁, hqr⟩ := ((h₂ q hq₂).prime.dvd_finsetProd_iff id).mp
          (heq.symm ▸ Finset.dvd_prod_of_mem (fun p ↦ p) hq₂)
        exact (((h₁ r hr₁).dvd_iff_eq (h₂ q hq₂).ne_one).mp hqr).symm ▸ hr₁
  calc ∑ T ∈ S.powerset, ∏ p ∈ T, (‖f p‖ ^ 2 * (p : ℝ) ^ (-σ))
      = ∑ n ∈ S.powerset.image (fun T : Finset ℕ ↦ ∏ p ∈ T, p), g n :=
        (Finset.sum_congr rfl hterm).trans (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 K, g n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun _ _ _ ↦ by positivity)
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hn
        have hTS := Finset.mem_powerset.mp hT
        exact Finset.mem_Icc.mpr ⟨Finset.one_le_prod fun p hp ↦ (hS p (hTS hp)).one_le,
          Finset.prod_le_prod_of_subset_of_one_le hTS fun p hp _ ↦ (hS p hp).one_le⟩
    _ ≤ A ^ 2 * (1 + 1 / (σ - 1)) := sum_Icc_norm_sq_rpow_neg_le hf hσ hK1

private lemma sub_sq_le_log_one_add {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  rw [Real.log_inv] at hlog
  have hrat : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le',
      show 1 - (t - t ^ 2) = 1 - t + t ^ 2 by ring, inv_eq_one_div, div_le_iff₀ h1t]
    nlinarith [pow_nonneg ht 3]
  linarith

private lemma daboussi_delange_eventually_le_two (f : ℕ → ℂ) (M : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (1 / Real.log (Real.log x)) *
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ‖f p‖ ^ 2 < M),
          (p : ℝ)⁻¹) ≤ 2 := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 30))] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp 30) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (30 : ℝ)])
    linarith only [h1, h2, hx]
  have hlogx_ge : Real.exp 30 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hllx_ge : 30 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlogx_ge)).mpr hlogx_ge
  have hsub_mert : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ‖f p‖ ^ 2 < M),
      (p : ℝ)⁻¹ ≤ EulerProduct.mertensSecondSum x := by
    rw [EulerProduct.mertensSecondSum_eq]
    simp_rw [one_div]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2,
      (Finset.mem_filter.mp hp).2.1⟩
  have hmert_le := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2)).2
  have hlogx_ge30 : (30 : ℝ) ≤ Real.log x :=
    by linarith [Real.add_one_le_exp (30 : ℝ), hlogx_ge]
  have h15 : 15 / Real.log x ≤ 1 :=
    (div_le_one (by linarith only [hlogx_ge30])).mpr (by linarith only [hlogx_ge30])
  have hm16 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (x := 16) (by norm_num))).1
  have hm16_sum : EulerProduct.mertensSecondSum 16 ≤ 16 := by
    rw [EulerProduct.mertensSecondSum_eq]
    calc ∑ p ∈ Nat.primesLE ⌊(16 : ℝ)⌋₊, 1 / (p : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE ⌊(16 : ℝ)⌋₊, (1 : ℝ) := Finset.sum_le_sum fun p hp ↦
          div_le_one_of_le₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
            (Nat.cast_nonneg p)
      _ ≤ ∑ _p ∈ Finset.Icc 1 16, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ by
            have hp' := Nat.mem_primesLE.mp hp
            have hfl : ⌊(16 : ℝ)⌋₊ = 16 := by norm_num
            exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, hfl ▸ hp'.1⟩)
          (fun _ _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      _ = 16 := by simp
  have hlog16_gt : (2 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hll16_nn : 0 ≤ Real.log (Real.log 16) := Real.log_nonneg (by linarith only [hlog16_gt])
  have h15_16 : 15 / Real.log 16 ≤ 8 :=
    (div_le_iff₀ (by linarith only [hlog16_gt])).mpr (by linarith only [hlog16_gt])
  rw [one_div, inv_mul_le_iff₀ (by linarith only [hllx_ge])]
  linarith only [hsub_mert, hmert_le, h15, hm16, hm16_sum, hll16_nn, h15_16, hllx_ge]

private lemma daboussi_delange_eventually_ge {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {M : ℝ} (hM : 1 < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      1 - 1 / M - ε ≤
        (1 / Real.log (Real.log x)) *
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ‖f p‖ ^ 2 < M),
            (p : ℝ)⁻¹ := by
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hA1 : 1 ≤ A := hf.one_le
  have hlog2A : 0 ≤ Real.log (2 * A ^ 2) := Real.log_nonneg (by nlinarith only [hA1])
  have hMM_abs := abs_nonneg EulerProduct.meisselMertensConstant
  have hMM_neg := neg_abs_le EulerProduct.meisselMertensConstant
  have hsqM := sq_nonneg M
  set C₀ : ℝ := |EulerProduct.meisselMertensConstant| + 2 * M ^ 2 + Real.log (2 * A ^ 2) + 40
  have hC₀_ge4 : 4 ≤ C₀ := by
    change 4 ≤ |EulerProduct.meisselMertensConstant| + 2 * M ^ 2 + Real.log (2 * A ^ 2) + 40
    linarith only [hMM_abs, hsqM, hlog2A]
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge4]
  set δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  set U₀ : ℝ := max 10 ((16 * (M + 1) * C₀) / (M * δ))
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp (U₀ ^ 2)))] with x hx
  set L : ℝ := Real.log x
  set U : ℝ := Real.log L
  have hU₀_ge10 : 10 ≤ U₀ := le_max_left _ _
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL_ge_exp : Real.exp (U₀ ^ 2) ≤ L := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL_ge_exp
  have hU_ge_sq : U₀ ^ 2 ≤ U := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge_exp
  have hU_ge100 : 100 ≤ U := by nlinarith only [hU₀_ge10, hU_ge_sq]
  have hU_pos : 0 < U := by linarith only [hU_ge100]
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU_ge100])
  have hL_ge100 : 100 ≤ L := by
    nlinarith only [Real.add_one_le_exp (U₀ ^ 2), hL_ge_exp, hU₀_ge10]
  have hx2 : 2 ≤ x := by linarith only [Real.add_one_le_exp L, Real.exp_log hx_pos, hL_ge100]
  set y : ℝ := Real.exp (L / U)
  set σ : ℝ := 1 + 1 / (L * U)
  have hσ1 : 1 < σ := lt_add_of_pos_right 1 (div_pos one_pos (mul_pos hL_pos hU_pos))
  have hLU_gt_U : U ≤ L / U := by
    rw [le_div_iff₀ hU_pos]
    have hsum := Real.sum_le_exp_of_nonneg hU_pos.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpow : U ^ 3 / 6 ≤ Real.exp U := by nlinarith only [hsum, hU_pos]
    nlinarith only [hpow, Real.exp_log hL_pos, hU_ge100]
  have hy2 : 2 ≤ y := by
    linarith only [hU_ge100.trans hLU_gt_U, Real.add_one_le_exp (L / U)]
  have hy_le_x : y ≤ x := by
    rw [← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr (div_le_self hL_pos.le (by linarith only [hU_ge100]))
  let Sy : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ M ≤ ‖f p‖ ^ 2)
  have hSy_prime : ∀ p ∈ Sy, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hprod_bd := prod_one_add_norm_sq_div_rpow_le hf hσ1 hSy_prime
  rw [show 1 / (σ - 1) = L * U by dsimp [σ]; field_simp; ring] at hprod_bd
  have h1LU : 1 + L * U ≤ 2 * L * U := by nlinarith only [hL_ge100, hU_ge100]
  have hprod_bd2 : ∏ p ∈ Sy, (1 + M * (p : ℝ) ^ (-σ)) ≤ 2 * A ^ 2 * L * U :=
    (by gcongr with p hp; exact (Finset.mem_filter.mp hp).2.2 :
      _ ≤ ∏ p ∈ Sy, (1 + ‖f p‖ ^ 2 * (p : ℝ) ^ (-σ))).trans
      (hprod_bd.trans (by nlinarith only [h1LU, sq_nonneg A]))
  have hlog_sum := Real.log_le_log (Finset.prod_pos fun _ _ ↦ by positivity) hprod_bd2
  rw [Real.log_prod (fun _ _ ↦ by positivity)] at hlog_sum
  have hexp_y : y ^ (σ - 1) = Real.exp (1 / U ^ 2) := by
    dsimp [y, σ]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hL_pos.ne', hU_pos.ne']
    ring
  have hsum_sq_Sy : ∑ p ∈ Sy, (M * (p : ℝ) ^ (-σ)) ^ 2 ≤ 2 * M ^ 2 := by
    calc ∑ p ∈ Sy, (M * (p : ℝ) ^ (-σ)) ^ 2
        ≤ ∑ p ∈ Sy, M ^ 2 * (p : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hSy_prime p hp).pos
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
          rw [sq, ← Real.rpow_add hp_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hSy_prime p hp).one_le)
            (by linarith only [hσ1])
      _ ≤ M ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) ^ (-(2 : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ 2 * (1 + 1 / ((2 : ℝ) - 1)) := mul_le_mul_of_nonneg_left
          (sum_Icc_rpow_neg_le (by norm_num) ⌊y⌋₊ (Nat.floor_pos.mpr (by linarith only [hy2])))
          (sq_nonneg M)
      _ = 2 * M ^ 2 := by ring
  have hsum_p_rpow : M * Real.exp (-(1 / U ^ 2)) * (∑ p ∈ Sy, (p : ℝ)⁻¹) ≤
      ∑ p ∈ Sy, M * (p : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (hSy_prime p hp).pos
    have hpy : (p : ℝ) ≤ y :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
        (Nat.floor_le (by positivity))
    have hp_rpow : y ^ (-(σ - 1)) * (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-σ) := by
      have hinv : y ^ (-(σ - 1)) ≤ (p : ℝ) ^ (-(σ - 1)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hp_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
          (Real.rpow_le_rpow hp_pos.le hpy (by linarith only [hσ1]))
      calc y ^ (-(σ - 1)) * (p : ℝ)⁻¹
          ≤ (p : ℝ) ^ (-(σ - 1)) * (p : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (p : ℝ) ^ (-σ) := by rw [← Real.rpow_add hp_pos]; congr 1; ring
    have hy_neg : y ^ (-(σ - 1)) = Real.exp (-(1 / U ^ 2)) := by
      rw [Real.rpow_neg (by positivity), hexp_y, Real.exp_neg]
    rw [← hy_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp_rpow hM_pos.le
  have hlog_rhs : Real.log (2 * A ^ 2 * L * U) = Real.log (2 * A ^ 2) + U + Real.log U := by
    rw [Real.log_mul (by positivity) hU_pos.ne', Real.log_mul (by positivity) hL_pos.ne']
  have hSy_inv_bd : M * Real.exp (-(1 / U ^ 2)) * (∑ p ∈ Sy, (p : ℝ)⁻¹) ≤
      Real.log (2 * A ^ 2) + U + Real.log U + 2 * M ^ 2 := by
    have hlb : (∑ p ∈ Sy, M * (p : ℝ) ^ (-σ)) - ∑ p ∈ Sy, (M * (p : ℝ) ^ (-σ)) ^ 2 ≤
        ∑ p ∈ Sy, Real.log (1 + M * (p : ℝ) ^ (-σ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun _ _ ↦ sub_sq_le_log_one_add (by positivity)
    linarith only [hsum_p_rpow, hsum_sq_Sy, hlb, hlog_sum, hlog_rhs]
  have hmert_x := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2)
  have hmert_y := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy2)
  have hlogy_eq : Real.log y = L / U := Real.log_exp (L / U)
  have hloglogy_eq : Real.log (Real.log y) = U - Real.log U := by
    rw [hlogy_eq, Real.log_div hL_pos.ne' hU_pos.ne']
  have h15x : 15 / Real.log x ≤ 1 := (div_le_one hL_pos).mpr (by linarith only [hL_ge100])
  have h15y : 15 / Real.log y ≤ 1 := by
    rw [hlogy_eq]
    exact (div_le_one (div_pos hL_pos hU_pos)).mpr
      (by have h1 := hU_ge100.trans hLU_gt_U; linarith only [h1])
  let P_all : ℝ → Finset ℕ := fun z ↦ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  have hP_mert : ∀ z : ℝ, ∑ p ∈ P_all z, (p : ℝ)⁻¹ = EulerProduct.mertensSecondSum z :=
    fun z ↦ by
      rw [EulerProduct.mertensSecondSum_eq]
      simp_rw [one_div]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [P_all, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩, fun ⟨h2, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩⟩
  have hsub_Py : P_all y ⊆ P_all x :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hy_le_x))
  have hmx2_raw := hmert_x.2
  have hmy1_raw := hmert_y.1
  have hmx1_raw := hmert_x.1
  have htail_bd : ∑ p ∈ P_all x \ P_all y, (p : ℝ)⁻¹ ≤ Real.log U + 2 := by
    rw [Finset.sum_sdiff_eq_sub hsub_Py, hP_mert x, hP_mert y]
    have hmx2 : EulerProduct.mertensSecondSum x ≤
        U + EulerProduct.meisselMertensConstant + 15 / Real.log x := by linarith only [hmx2_raw]
    have hmy1 : Real.log (Real.log y) + EulerProduct.meisselMertensConstant -
        15 / Real.log y ≤ EulerProduct.mertensSecondSum y := by linarith only [hmy1_raw]
    linarith only [hmx2, hmy1, hloglogy_eq, h15x, h15y]
  let S_lt : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ‖f p‖ ^ 2 < M)
  let S_ge : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ M ≤ ‖f p‖ ^ 2)
  have hpart : P_all x = S_lt ∪ S_ge := by
    ext p
    simp only [P_all, S_lt, S_ge, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hI, hp⟩ ↦ (lt_or_ge (‖f p‖ ^ 2) M).imp (⟨hI, hp, ·⟩) (⟨hI, hp, ·⟩),
      fun h ↦ h.elim (fun ⟨hI, hp, _⟩ ↦ ⟨hI, hp⟩) (fun ⟨hI, hp, _⟩ ↦ ⟨hI, hp⟩)⟩
  have hdisj_part : Disjoint S_lt S_ge := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_le_of_gt (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hS_ge_sub : S_ge ⊆ Sy ∪ (P_all x \ P_all y) := fun p hp ↦ by
    obtain ⟨hpI, hpr, hMp⟩ := Finset.mem_filter.mp hp
    by_cases hpy_fl : p ≤ ⌊y⌋₊
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpy_fl⟩, hpr, hMp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpI, hpr⟩,
        fun hmem ↦ hpy_fl (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2⟩)
  have hdisj_Sy : Disjoint Sy (P_all x \ P_all y) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ (Finset.mem_sdiff.mp hp2).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp1).2.1⟩)
  have hSy_inv_bd2 : ∑ p ∈ Sy, (p : ℝ)⁻¹ ≤
      Real.exp (1 / U ^ 2) * ((U + Real.log U + C₀) / M) := by
    rw [Real.exp_neg] at hSy_inv_bd
    let num : ℝ := Real.log (2 * A ^ 2) + U + Real.log U + 2 * M ^ 2
    refine ((le_div_iff₀ (by positivity)).mpr (by linarith only [hSy_inv_bd]) :
      _ ≤ num / (M * (Real.exp (1 / U ^ 2))⁻¹)).trans ?_
    rw [show num / (M * (Real.exp (1 / U ^ 2))⁻¹) =
        Real.exp (1 / U ^ 2) * (num / M) by
      field_simp [hM_pos.ne', (Real.exp_pos (1 / U ^ 2)).ne']]
    have hc : num ≤ U + Real.log U + C₀ := by
      change Real.log (2 * A ^ 2) + U + Real.log U + 2 * M ^ 2 ≤ U + Real.log U +
        (|EulerProduct.meisselMertensConstant| + 2 * M ^ 2 + Real.log (2 * A ^ 2) + 40)
      linarith only [hMM_abs, hsqM]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hM_pos.le) (by positivity)
  have hexp_small : Real.exp (1 / U ^ 2) ≤ 1 + 2 / U ^ 2 := by
    have hle1 : 1 / U ^ 2 ≤ 1 / 2 :=
      (div_le_div_iff₀ (sq_pos_of_pos hU_pos) two_pos).mpr (by nlinarith only [hU_ge100])
    have hle2 : 2 / U ^ 2 ≤ 1 := by
      rw [show 2 / U ^ 2 = 2 * (1 / U ^ 2) by ring]
      linarith only [hle1]
    have h1 := Real.add_one_le_exp (-(1 / U ^ 2))
    rw [Real.exp_neg] at h1
    have hpos_sub : 0 < 1 - 1 / U ^ 2 := by linarith only [hle1]
    refine ((le_inv_comm₀ (Real.exp_pos _) hpos_sub).mpr (by linarith only [h1])).trans ?_
    rw [inv_eq_one_div, div_le_iff₀ hpos_sub]
    have hnn : 0 ≤ (1 / U ^ 2) * (1 - 2 / U ^ 2) :=
      mul_nonneg (by positivity) (by linarith only [hle2])
    have hid : (1 + 2 / U ^ 2) * (1 - 1 / U ^ 2) = 1 + (1 / U ^ 2) * (1 - 2 / U ^ 2) := by ring
    linarith only [hnn, hid]
  have hlogU_le : Real.log U ≤ 2 * Real.sqrt U := by
    nth_rw 1 [← Real.sq_sqrt hU_pos.le, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hU_pos)]
  have hsqrtU_ge : U₀ ≤ Real.sqrt U := Real.le_sqrt_of_sq_le hU_ge_sq
  have hsqrtU_ge10 : 10 ≤ Real.sqrt U := hU₀_ge10.trans hsqrtU_ge
  have hU₀_bd : 16 * (M + 1) * C₀ / (M * δ) ≤ U₀ := le_max_right _ _
  have hsqrt_div : 1 / Real.sqrt U ≤ (M * δ) / (16 * (M + 1) * C₀) := by
    simpa using one_div_le_one_div_of_le (by positivity) (hU₀_bd.trans hsqrtU_ge)
  have hS_ge_bd : (∑ p ∈ S_ge, (p : ℝ)⁻¹) ≤ U / M + (δ / 2) * U := by
    have hunion_bd : ∑ p ∈ S_ge, (p : ℝ)⁻¹ ≤
        (∑ p ∈ Sy, (p : ℝ)⁻¹) + ∑ p ∈ P_all x \ P_all y, (p : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS_ge_sub fun _ _ _ ↦ by positivity).trans_eq
        (Finset.sum_union hdisj_Sy)
    have hsqrt_le_U : Real.sqrt U ≤ U := by
      nlinarith only [Real.sq_sqrt hU_pos.le, hsqrtU_ge10]
    have hU_sq_bd : 2 / U ^ 2 * (U + Real.log U + C₀) ≤ C₀ * Real.sqrt U := by
      have h1 : U + Real.log U + C₀ ≤ 3 * C₀ * U := by
        nlinarith only [hlogU_le, hsqrt_le_U, hC₀_ge4, hU_ge100]
      have h2 : 2 / U ^ 2 * (3 * C₀ * U) = 6 * C₀ / U := by field_simp [hU_pos.ne']; ring
      have h3 : 6 * C₀ / U ≤ C₀ * Real.sqrt U := by
        rw [div_le_iff₀ hU_pos]
        have h6 : (6 : ℝ) ≤ Real.sqrt U * U := by nlinarith only [hsqrtU_ge10, hU_ge100]
        nlinarith only [h6, hC₀_pos]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2.trans_le h3)
    have hnum_nn : 0 ≤ (U + Real.log U + C₀) / M :=
      div_nonneg (by linarith only [hU_pos, hlogU_nn, hC₀_pos]) hM_pos.le
    have hSy_clean : ∑ p ∈ Sy, (p : ℝ)⁻¹ ≤ U / M + (3 * C₀ * Real.sqrt U) / M := by
      have hprod1 := mul_le_mul_of_nonneg_right hexp_small hnum_nn
      have hexpand : (1 + 2 / U ^ 2) * ((U + Real.log U + C₀) / M) =
          U / M + (Real.log U + C₀ + 2 / U ^ 2 * (U + Real.log U + C₀)) / M := by ring
      have hnum : Real.log U + C₀ + 2 / U ^ 2 * (U + Real.log U + C₀) ≤ 3 * C₀ * Real.sqrt U := by
        nlinarith only [hlogU_le, hU_sq_bd, hC₀_ge4, hsqrtU_ge10]
      linarith only [hSy_inv_bd2, hprod1, hexpand, div_le_div_of_nonneg_right hnum hM_pos.le]
    have htail_clean : ∑ p ∈ P_all x \ P_all y, (p : ℝ)⁻¹ ≤ 2 * C₀ * Real.sqrt U := by
      nlinarith only [htail_bd, hlogU_le, hC₀_ge4, hsqrtU_ge10]
    have htot_err : (3 * C₀ * Real.sqrt U) / M + 2 * C₀ * Real.sqrt U ≤ (δ / 2) * U := by
      have hsqrt_mul : Real.sqrt U ≤ U * ((M * δ) / (16 * (M + 1) * C₀)) := by
        have hm := mul_le_mul_of_nonneg_left hsqrt_div hU_pos.le
        have hU_eq : U * (1 / Real.sqrt U) = Real.sqrt U := by
          nth_rw 1 [← Real.sq_sqrt hU_pos.le]
          field_simp [(Real.sqrt_pos.mpr hU_pos).ne']
        linarith only [hm, hU_eq]
      have hcomb : (3 * C₀ * Real.sqrt U) / M + 2 * C₀ * Real.sqrt U ≤
          ((3 * (M + 1) * C₀) / M) * Real.sqrt U := by
        rw [div_add' _ _ _ hM_pos.ne', div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        have hCM : 0 ≤ C₀ * Real.sqrt U * M := by positivity
        linarith only [hCM]
      calc (3 * C₀ * Real.sqrt U) / M + 2 * C₀ * Real.sqrt U
          ≤ ((3 * (M + 1) * C₀) / M) * (U * ((M * δ) / (16 * (M + 1) * C₀))) :=
            hcomb.trans (mul_le_mul_of_nonneg_left hsqrt_mul (by positivity))
        _ = (3 / 16) * δ * U := by
            field_simp [hM_pos.ne', hC₀_pos.ne', (by positivity : M + 1 ≠ 0)]
        _ ≤ (δ / 2) * U := by nlinarith only [hδ_pos, hU_pos]
    linarith only [hunion_bd, hSy_clean, htail_clean, htot_err]
  have hP_all_lb : U - (δ / 2) * U ≤ ∑ p ∈ P_all x, (p : ℝ)⁻¹ := by
    have hMM_lb : -C₀ ≤ EulerProduct.meisselMertensConstant - 15 / Real.log x := by
      change -(|EulerProduct.meisselMertensConstant| + 2 * M ^ 2 + Real.log (2 * A ^ 2) + 40) ≤
        EulerProduct.meisselMertensConstant - 15 / Real.log x
      linarith only [hMM_neg, h15x, hsqM, hlog2A]
    have hC₀_le : C₀ ≤ (δ / 2) * U := by
      have hdir : 16 * (M + 1) * C₀ ≤ U₀ * (M * δ) :=
        (div_le_iff₀ (mul_pos hM_pos hδ_pos)).mp hU₀_bd
      have hU₀_le_U : U₀ ≤ U := by nlinarith only [hU₀_ge10, hU_ge_sq]
      have hm1 := mul_le_mul_of_nonneg_right hU₀_le_U (by positivity : 0 ≤ M * δ)
      have hm2 : 16 * M * C₀ ≤ 16 * (M + 1) * C₀ := by nlinarith only [hC₀_pos]
      have hm3 : M * (16 * C₀) ≤ M * (δ * U) := by
        linarith only [hdir, hm1, hm2, show U * (M * δ) = M * (δ * U) by ring]
      have hm4 : 16 * C₀ ≤ δ * U := le_of_mul_le_mul_left hm3 hM_pos
      linarith only [hm4, hC₀_pos]
    have hmx1 : U + EulerProduct.meisselMertensConstant - 15 / Real.log x ≤
        EulerProduct.mertensSecondSum x := by linarith only [hmx1_raw]
    rw [hP_mert x]
    linarith only [hmx1, hMM_lb, hC₀_le]
  have hsum_eq : ∑ p ∈ P_all x, (p : ℝ)⁻¹ =
      (∑ p ∈ S_lt, (p : ℝ)⁻¹) + ∑ p ∈ S_ge, (p : ℝ)⁻¹ := by
    rw [hpart, Finset.sum_union hdisj_part]
  have hS_lt_lb : (1 - 1 / M - δ) * U ≤ ∑ p ∈ S_lt, (p : ℝ)⁻¹ := by
    have hid : U - (δ / 2) * U - (U / M + (δ / 2) * U) = (1 - 1 / M - δ) * U := by ring
    linarith only [hsum_eq, hP_all_lb, hS_ge_bd, hid]
  have hdiv_lb : 1 - 1 / M - δ ≤ (1 / U) * ∑ p ∈ S_lt, (p : ℝ)⁻¹ := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hU_pos]
    exact hS_lt_lb
  linarith only [hdiv_lb, hδ_le_ε]

/-- **Daboussi–Delange prime reciprocal density lower bound**: for every $f \in \mathcal{F}_A$ and
every $M > 1$,
$$\liminf_{x \to \infty} \frac{1}{\log\log x} \sum_{\substack{p \le x \\ |f(p)|^2 < M}} \frac{1}{p}
\ge 1 - \frac{1}{M}.$$ -/
theorem daboussi_delange_prime_reciprocal_liminf_ge {A : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) {M : ℝ} (hM : 1 < M) :
    1 - 1 / M ≤
      Filter.liminf (fun x : ℝ ↦
        (1 / Real.log (Real.log x)) *
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ‖f p‖ ^ 2 < M),
            (p : ℝ)⁻¹) Filter.atTop := by
  let G : ℝ → ℝ := fun x ↦
    (1 / Real.log (Real.log x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ‖f p‖ ^ 2 < M), (p : ℝ)⁻¹
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop G :=
    ⟨2, fun a ha ↦ by
      have ha' : ∀ᶠ x : ℝ in Filter.atTop, a ≤ G x := ha
      obtain ⟨x, hax, hx2⟩ := (ha'.and (daboussi_delange_eventually_le_two f M)).exists
      exact hax.trans hx2⟩
  by_contra! hlt
  set ε : ℝ := (1 - 1 / M - Filter.liminf G Filter.atTop) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hlt]
  have hle := Filter.le_liminf_of_le hcobdd (daboussi_delange_eventually_ge hf hM hε)
  dsimp [ε] at hle
  linarith only [hle, hlt]

end Papers.arxiv_2609_11070
