module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3), https://arxiv.org/abs/2604.15042,
   DOI: https://doi.org/10.1112/jlms.70761. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2604_15042.CRTExpansion
import Papers.arxiv_2604_15042.MediumPrimeSieve
import Papers.arxiv_2604_15042.SieveIntegral

/-!
# Sieve Measure Divisibility Bounds and Proposition `prop:mainpropaxioms`

This module translates the main-term estimates and CRT prime-power cancellation theorems into
probability bounds under `Papers.arxiv_2604_15042.sieveMeasure`, establishing Proposition
`prop:mainpropaxioms` parts (A)--(E) from `arXiv:2604.15042` (v3).

## Main declarations

- `Papers.arxiv_2604_15042.sum_inv_primes_Ioc_le`: quantitative second Mertens upper bound on
  $\sum_{R < p \le T} 1/p$.
- `Papers.arxiv_2604_15042.eventually_sieveMeasure_squarefree_dvd_le`,
  `Papers.arxiv_2604_15042.eventually_sieveMeasure_large_dvd_le`: large-prime divisibility upper
  bound (Lemma `lem:sieve-large-primes`, Proposition `prop:mainpropaxioms` part (B)).
- `Papers.arxiv_2604_15042.eventually_sum_sieveMeasure_medium_trunc_le`,
  `Papers.arxiv_2604_15042.eventually_sum_sieveMeasure_medium_le`: factorial-weighted medium-prime
  subset sum bounds (Lemma `lem:sieve-small-primes`, Proposition `prop:mainpropaxioms` part (C)).
- `Papers.arxiv_2604_15042.eventually_sieveMeasure_primePow_cancel`,
  `Papers.arxiv_2604_15042.eventually_sieveMeasure_tiny_primePow_cancel`: prime-power CRT
  cancellation for $w < p$ (`lem:mainpropD`, Proposition `prop:mainpropaxioms` part (D)) and the
  tiny-prime analogue for $p \le w$ with $p^4 \mid k_\ast$.
- `Papers.arxiv_2604_15042.eventually_sieveMeasure_tiny_valuation_le`: tiny-prime valuation
  bound for $p \le w$ with $p^4 \mid k_\ast$ (Lemma `lem:mainpropE`, Proposition
  `prop:mainpropaxioms` part (E)).
- `Papers.arxiv_2604_15042.eventually_prop_mainpropaxioms`: unified statement of Proposition
  `prop:mainpropaxioms` parts (A)--(E) for both signs
  $\sigma \in \{\mathrm{false}, \mathrm{true}\}$.

## Source correspondence

- `main__1_.tex` (v3), Subsections 6.2--6.5 and Section 8
  (`prop:mainpropaxioms`, `lem:sieve-large-primes`, `lem:sieve-small-primes`, `lem:mainpropD`,
  `lem:mainpropE`): all public theorems in this module.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Helper Identities for Prime Products, Asymptotics, and Prime Reciprocals -/

section Helpers

private lemma squarefree_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp ↦ (Nat.coprime_primes ha (hs p hp)).mpr fun h ↦ has (h ▸ hp)
    rw [Finset.prod_insert has]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih hs⟩

private lemma primeFactors_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hs_ne : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hs p hp).ne_zero
    rw [Finset.prod_insert has, Nat.primeFactors_mul ha.ne_zero hs_ne, ha.primeFactors, ih hs]
    ext q; simp

private lemma primeFactors_prod_prime_pow {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, 1 ≤ e p) :
    (∏ p ∈ P, p ^ e p).primeFactors = P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hae : e a ≠ 0 := by have := he a (Finset.mem_insert_self a s); omega
    have ha_pos : 0 < a ^ e a := pow_pos ha.pos _
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hes : ∀ p ∈ s, 1 ≤ e p := fun p hp ↦ he p (Finset.mem_insert_of_mem hp)
    have hs_pos : 0 < ∏ p ∈ s, p ^ e p := Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _
    rw [Finset.prod_insert has, Nat.primeFactors_mul ha_pos.ne' hs_pos.ne',
      Nat.primeFactors_prime_pow hae ha, ih hs hes]
    ext q; simp

private lemma finset_prod_dvd_of_prime_pow {P : Finset ℕ} {e : ℕ → ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ^ e p ∣ m) :
    (∏ p ∈ P, p ^ e p) ∣ m := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) :=
      Nat.Coprime.prod_right fun p hp ↦
        ((Nat.coprime_primes ha (hs p hp)).mpr fun h ↦ has (h ▸ hp)).pow _ _
    have hmul_eq : a ^ e a * ∏ p ∈ s, p ^ e p =
        Nat.lcm (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      have hg := Nat.gcd_mul_lcm (a ^ e a) (∏ p ∈ s, p ^ e p)
      rw [hcop.gcd_eq_one, one_mul] at hg
      exact hg.symm
    rw [Finset.prod_insert has, hmul_eq]
    exact Nat.lcm_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hs fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))

private lemma eventually_KParam_le_KPlusParam :
    ∀ᶠ x : ℝ in Filter.atTop, (KParam x : ℝ) ≤ KPlusParam x := by
  have hlt := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlt, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with x hx hL1 hx1
  have hL0 : 0 ≤ Real.log x := zero_le_one.trans hL1
  rw [Real.norm_eq_abs, abs_of_nonneg hL0, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_mul] at hx
  have hK : (KParam x : ℝ) ≤ (Real.log x) ^ (1 / 1000 : ℝ) := KParam_cast_le hx1
  have hpow : (Real.log x) ^ (1 / 1000 : ℝ) ≤ Real.log x := by
    calc (Real.log x) ^ (1 / 1000 : ℝ)
        ≤ (Real.log x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = Real.log x := Real.rpow_one _
  exact hK.trans (hpow.trans hx)

/-- Quantitative second Mertens upper bound over `(R, T]`: for `2 ≤ R ≤ T`,
`∑_{R < p ≤ T} 1 / p ≤ log (log T / log R) + 30 / log R`. -/
theorem sum_inv_primes_Ioc_le {R T : ℝ} (h2R : 2 ≤ R) (hRT : R ≤ T) :
    (∑ p ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ R < (p : ℝ)), (p : ℝ)⁻¹) ≤
      Real.log (Real.log T / Real.log R) + 30 / Real.log R := by
  have hT2 : 2 ≤ T := h2R.trans hRT
  have hR0 : 0 ≤ R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hset : (Finset.Icc 1 ⌊T⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ R < (p : ℝ)) =
      Nat.primesLE ⌊T⌋₊ \ Nat.primesLE ⌊R⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hpT⟩, hp, hRp⟩
      refine ⟨⟨hpT, hp⟩, fun ⟨hpR, _⟩ ↦ ?_⟩
      exact (not_le_of_gt hRp) ((Nat.le_floor_iff hR0).mp hpR)
    · rintro ⟨⟨hpT, hp⟩, hnot⟩
      refine ⟨⟨hp.one_le, hpT⟩, hp, ?_⟩
      by_contra! hle
      exact hnot ⟨(Nat.le_floor_iff hR0).mpr hle, hp⟩
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊T⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hRT), hp.2⟩
  have hdiff :
      (∑ p ∈ Nat.primesLE ⌊T⌋₊ \ Nat.primesLE ⌊R⌋₊, (p : ℝ)⁻¹) =
        EulerProduct.mertensSecondSum T - EulerProduct.mertensSecondSum R := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq, eq_sub_iff_add_eq]
    simpa only [one_div] using Finset.sum_sdiff (f := fun p : ℕ ↦ (p : ℝ)⁻¹) hsub
  rw [hset, hdiff]
  have hmT := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hT2)).2
  have hmR := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2R)).1
  have h15_le : 15 / Real.log T ≤ 15 / Real.log R :=
    div_le_div_of_nonneg_left (by norm_num) hlogR_pos (Real.log_le_log (by linarith) hRT)
  rw [Real.log_div hlogT_pos.ne' hlogR_pos.ne']
  calc EulerProduct.mertensSecondSum T - EulerProduct.mertensSecondSum R
      = (EulerProduct.mertensSecondSum T - Real.log (Real.log T) -
          EulerProduct.meisselMertensConstant) -
        (EulerProduct.mertensSecondSum R - Real.log (Real.log R) -
          EulerProduct.meisselMertensConstant) +
        (Real.log (Real.log T) - Real.log (Real.log R)) := by ring
    _ ≤ 15 / Real.log T - (-(15 / Real.log R)) +
        (Real.log (Real.log T) - Real.log (Real.log R)) := by gcongr
    _ ≤ 15 / Real.log R - (-(15 / Real.log R)) +
        (Real.log (Real.log T) - Real.log (Real.log R)) := by gcongr
    _ = Real.log (Real.log T) - Real.log (Real.log R) + 30 / Real.log R := by ring

end Helpers

/-! ### 2. Large-Prime Divisibility Bound (`prop:mainpropaxioms` (B)) -/

section LargePrimes

/-- General squarefree divisibility bound for `sieveMeasure σ x A`: for `1 ≤ kStar ≤ K₊(x)`,
squarefree `1 ≤ dStar ≤ x ^ (1 / 5)` supported on primes `w(x) < p`,
`(sieveMeasure σ x A).real {n | dStar ∣ signedShift σ n kStar} ≤ 6 * (8 ^ ω(dStar) / dStar)`. -/
theorem eventually_sieveMeasure_squarefree_dvd_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (σ : Bool) (kStar dStar : ℕ), 1 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
        1 ≤ dStar → Squarefree dStar →
        (∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ)) →
        (dStar : ℝ) ≤ x ^ (1 / 5 : ℝ) →
        (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar} ≤
          6 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) := by
  have hx_tenth : ∀ᶠ x : ℝ in atTop, x ^ (-(1 / 10 : ℝ)) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_two_le_wParam,
    eventually_sieveMainProd_ge hA, eventually_sieveMass_asymp hA,
    eventually_sieveSum_crt_approx hA, eventually_sieveMainTerm_general_le hA, hx_tenth] with
    x hx1 hw2 hprod_ge ⟨_, hmass⟩ hcrt hmgen hx10 σ kStar dStar hk1 hkPlus hd1 hdsf hd_gt hd_le
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  have hmp_pos : 0 < sieveMainProd x A := (Real.rpow_pos_of_pos hx0 _).trans_le hprod_ge
  have hcop : Nat.Coprime dStar (primorialW x) :=
    Nat.coprime_of_dvd fun p hp hpd hpW ↦ by
      have hp_gt := hd_gt p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
      linarith [(prime_dvd_primorialW_iff hw0 hp).mp hpW]
  obtain ⟨_, hlo, _, hx38, _⟩ := hmass σ
  have hcrt_bd := sieveMeasure_real_dvd_le_of_crt hx38 hlo hmp_pos
    (hcrt σ kStar hk1 hkPlus dStar hd1 hdsf hcop) hx0
  have h35_30 : 4 * x ^ (-(35 / 100 : ℝ)) ≤ 4 * x ^ (-(3 / 10 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  have hm_bd := hmgen kStar dStar hd1 hdsf hd_gt
  have hd_pos : (0 : ℝ) < (dStar : ℝ) := by exact_mod_cast hd1
  have h1 :
      2 * (|sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| / sieveMainProd x A) ≤
        4 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hm_bd hmp_pos.le
    rw [mul_div_cancel_right₀ _ hmp_pos.ne'] at hdiv
    linarith
  have h2 : 4 * x ^ (-(3 / 10 : ℝ)) ≤ 2 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) := by
    have hpow_split : x ^ (-(3 / 10 : ℝ)) = x ^ (-(1 / 10 : ℝ)) / x ^ (1 / 5 : ℝ) := by
      rw [div_eq_mul_inv (x ^ _), ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
      congr 1; norm_num
    have hinv_le : x ^ (-(1 / 10 : ℝ)) / x ^ (1 / 5 : ℝ) ≤ (1 / 2 : ℝ) / (dStar : ℝ) :=
      calc x ^ (-(1 / 10 : ℝ)) / x ^ (1 / 5 : ℝ)
          ≤ (1 / 2 : ℝ) / x ^ (1 / 5 : ℝ) := div_le_div_of_nonneg_right hx10 (by positivity)
        _ ≤ (1 / 2 : ℝ) / (dStar : ℝ) := div_le_div_of_nonneg_left (by norm_num) hd_pos hd_le
    have h18 : (1 : ℝ) ≤ (8 : ℝ) ^ dStar.primeFactors.card :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
    have hdiv_8 : (1 : ℝ) / (dStar : ℝ) ≤ (8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ) :=
      div_le_div_of_nonneg_right h18 hd_pos.le
    calc 4 * x ^ (-(3 / 10 : ℝ))
        = 4 * (x ^ (-(1 / 10 : ℝ)) / x ^ (1 / 5 : ℝ)) := by rw [hpow_split]
      _ ≤ 4 * ((1 / 2 : ℝ) / (dStar : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ = 2 * ((1 : ℝ) / (dStar : ℝ)) := by ring
      _ ≤ 2 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_8 (by norm_num)
  linarith

/-- Proposition `prop:mainpropaxioms` part (B) (and range `j ≤ s ≤ 2 * A * log kStar` for
`(5.10)`): for distinct primes `P` in `(RParam x A kStar, TParam x A kStar]` with
`P.card = j ≤ s ≤ 2 * A * log kStar`,
`(sieveMeasure σ x A).real {n | ∏ P ∣ signedShift σ n kStar} ≤ 6 * (8 ^ s / ∏ P)`. -/
theorem eventually_sieveMeasure_large_dvd_le {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (σ : Bool) (kStar s j : ℕ) (P : Finset ℕ),
        1 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
        j ≤ s → (s : ℝ) ≤ 2 * A * Real.log kStar →
        (∀ p ∈ P, p.Prime ∧ RParam x A kStar < (p : ℝ) ∧ (p : ℝ) ≤ TParam x A kStar) →
        P.card = j →
        (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
          6 * ((8 : ℝ) ^ s / ((∏ p ∈ P, p : ℕ) : ℝ)) := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_wParam_le_RParam hA0,
    eventually_sieveMeasure_squarefree_dvd_le hA0] with x hx1 hwR hdvd
    σ kStar s j P hk1 hkPlus hjs hs_le hP hcard
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP p hp).1
  have hdsf : Squarefree (∏ p ∈ P, p) := squarefree_prod_primes hP_prime
  have hdpf : (∏ p ∈ P, p).primeFactors = P := primeFactors_prod_primes hP_prime
  have hd1 : 1 ≤ ∏ p ∈ P, p := Finset.one_le_prod fun p hp ↦ (hP_prime p hp).one_le
  have hd_gt : ∀ p ∈ (∏ p ∈ P, p).primeFactors, wParam x < (p : ℝ) := fun p hp ↦ by
    rw [hdpf] at hp
    exact (hwR kStar hk1).trans_lt (hP p hp).2.1
  have hprod_le : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    by_cases hk2 : 2 ≤ kStar
    · have hk_gt1 : (1 : ℝ) < (kStar : ℝ) := by exact_mod_cast hk2
      have hlogk_pos : 0 < Real.log (kStar : ℝ) := Real.log_pos hk_gt1
      have hT1 : 1 ≤ TParam x A kStar := by
        rw [TParam_def]
        exact Real.one_le_rpow hx1 (by positivity)
      have h1 : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ TParam x A kStar ^ P.card := by
        rw [Nat.cast_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun p hp ↦ (hP p hp).2.2
      have h2 : TParam x A kStar ^ P.card ≤ TParam x A kStar ^ s := by
        rw [hcard]
        exact pow_le_pow_right₀ hT1 hjs
      have h3 : TParam x A kStar ^ s ≤ x ^ (1 / 5 : ℝ) := by
        rw [TParam_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        calc (1 / (10 * A * Real.log (kStar : ℝ))) * (s : ℝ)
            = (s : ℝ) / (10 * A * Real.log (kStar : ℝ)) := by ring
          _ ≤ (2 * A * Real.log (kStar : ℝ)) / (10 * A * Real.log (kStar : ℝ)) :=
              div_le_div_of_nonneg_right hs_le (by positivity)
          _ = 1 / 5 := by field_simp [hlogk_pos.ne', (by linarith : A ≠ 0)]; norm_num
      exact h1.trans (h2.trans h3)
    · have hk_eq1 : kStar = 1 := by omega
      subst hk_eq1
      have hP_empty : P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).1.two_le
        have hT1 : TParam x A 1 = 1 := by simp [TParam_def]
        have hpT := (hP p hp).2.2
        rw [hT1] at hpT
        linarith
      subst hP_empty
      simp only [Finset.prod_empty, Nat.cast_one]
      exact Real.one_le_rpow hx1 (by norm_num)
  have hbd := hdvd σ kStar (∏ p ∈ P, p) hk1 hkPlus hd1 hdsf hd_gt hprod_le
  rw [hdpf, hcard] at hbd
  have h8 : (8 : ℝ) ^ j ≤ (8 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hjs
  have hden_pos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by exact_mod_cast hd1
  calc (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar}
      ≤ 6 * ((8 : ℝ) ^ j / ((∏ p ∈ P, p : ℕ) : ℝ)) := hbd
    _ ≤ 6 * ((8 : ℝ) ^ s / ((∏ p ∈ P, p : ℕ) : ℝ)) := by gcongr

end LargePrimes

/-! ### 3. Medium-Prime Subset Sum Bounds (`prop:mainpropaxioms` (C)) -/

section MediumPrimes

/-- Truncated factorial-weighted medium-prime subset sum bound under `sieveMeasure σ x A`:
holds unconditionally for every `A ≥ 1`, `kStar ∈ [2, K(x)]`, `3 ≤ s`, and `j ≤ s ≤ A * log kStar`
over primes `w(x) < p ≤ min (RParam x A kStar) (x ^ (1 / (10 * s)))`. -/
theorem eventually_sum_sieveMeasure_medium_trunc_le :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_P > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ),
        kStar ∈ Finset.Icc 2 (KParam x) → ∀ s j : ℕ, 3 ≤ s → j ≤ s →
        (s : ℝ) ≤ A * Real.log kStar →
        ∑ P ∈ ((Finset.Icc 1 ⌊min (RParam x A kStar) (x ^ (1 / (10 * (s : ℝ))))⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
          (j.factorial : ℝ) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
        C_P * (C₃ * Real.log s) ^ s := by
  obtain ⟨C₃, hC₃, C_M, hC_M, hm_sum⟩ := eventually_sum_sieveMainTerm_medium_le
  refine ⟨C₃, hC₃, 2 * C_M + 1, by positivity, fun {A} hA ↦ ?_⟩
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hx_fifth : ∀ᶠ x : ℝ in atTop, 4 * x ^ (-(1 / 5 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ ↦ 4 * x ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul 4
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_KParam_le_KPlusParam,
    eventually_two_le_wParam, eventually_sieveMainProd_ge hA0, eventually_sieveMass_asymp hA0,
    eventually_sieveSum_crt_approx hA0, hm_sum hA, hx_fifth] with
    x hx2 hKKp hw2 hprod_ge ⟨_, hmass⟩ hcrt hm_x hx5 σ kStar hkStar s j hs hjs hs_le
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  have hk2 : 2 ≤ kStar := (Finset.mem_Icc.mp hkStar).1
  have hkK : kStar ≤ KParam x := (Finset.mem_Icc.mp hkStar).2
  have hk1 : 1 ≤ kStar := by omega
  have hkPlus : (kStar : ℝ) ≤ KPlusParam x :=
    (Nat.cast_le.mpr hkK).trans hKKp
  have hmp_pos : 0 < sieveMainProd x A := (Real.rpow_pos_of_pos hx0 _).trans_le hprod_ge
  obtain ⟨_, hlo, _, hx38, _⟩ := hmass σ
  let U : ℝ := min (RParam x A kStar) (x ^ (1 / (10 * (s : ℝ))))
  let SU : Finset ℕ := (Finset.Icc 1 ⌊U⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  let SR : Finset ℕ :=
    (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hSU_sub : SU ⊆ SR := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨(Finset.mem_Icc.mp hpI).1, (Finset.mem_Icc.mp hpI).2.trans
      (Nat.floor_mono (min_le_left _ _))⟩, hpP⟩
  have hpow_sub : SU.powersetCard j ⊆ SR.powersetCard j := Finset.powersetCard_mono hSU_sub
  have hpt : ∀ P ∈ SU.powersetCard j,
      (j.factorial : ℝ) *
          (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
        2 * ((j.factorial : ℝ) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| /
          sieveMainProd x A) + (j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) := fun P hP ↦ by
    have hPSU : P ⊆ SU := (Finset.mem_powersetCard.mp hP).1
    have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp (hPSU hp)).2.1
    have hd1 : 1 ≤ ∏ p ∈ P, p := Finset.one_le_prod fun p hp ↦ (hP_prime p hp).one_le
    have hdsf : Squarefree (∏ p ∈ P, p) := squarefree_prod_primes hP_prime
    have hcop : Nat.Coprime (∏ p ∈ P, p) (primorialW x) :=
      Nat.Coprime.prod_left fun p hp ↦
        (prime_coprime_primorialW_iff hw0 (hP_prime p hp)).mpr
          (Finset.mem_filter.mp (hPSU hp)).2.2
    have hcrt_bd := sieveMeasure_real_dvd_le_of_crt hx38 hlo hmp_pos
      (hcrt σ kStar hk1 hkPlus (∏ p ∈ P, p) hd1 hdsf hcop) hx0
    have h35_30 : 4 * x ^ (-(35 / 100 : ℝ)) ≤ 4 * x ^ (-(3 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (hcrt_bd.trans (add_le_add le_rfl h35_30))
      (Nat.cast_nonneg j.factorial)
    refine hmul.trans_eq ?_
    ring
  have hsum_le := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_add_distrib)
  have hmain_sum :
      ∑ P ∈ SU.powersetCard j,
          2 * ((j.factorial : ℝ) *
            |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| /
            sieveMainProd x A) ≤
        2 * C_M * (C₃ * Real.log s) ^ s := by
    have hsub_sum :
        ∑ P ∈ SU.powersetCard j,
            (j.factorial : ℝ) *
              |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| ≤
          C_M * (C₃ * Real.log s) ^ s * sieveMainProd x A :=
      (Finset.sum_le_sum_of_subset_of_nonneg hpow_sub fun _ _ _ ↦ by positivity).trans
        (hm_x kStar hkStar s j hs hjs hs_le)
    calc ∑ P ∈ SU.powersetCard j,
            2 * ((j.factorial : ℝ) *
              |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| /
                sieveMainProd x A)
        = (2 / sieveMainProd x A) * ∑ P ∈ SU.powersetCard j,
            (j.factorial : ℝ) *
              |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 / sieveMainProd x A) * (C_M * (C₃ * Real.log s) ^ s * sieveMainProd x A) :=
          mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ = 2 * C_M * (C₃ * Real.log s) ^ s := by field_simp [hmp_pos.ne']
  have herr_sum :
      ∑ _P ∈ SU.powersetCard j, (j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤
        (C₃ * Real.log s) ^ s := by
    have hSU_card_le : (SU.card : ℝ) ≤ x ^ (1 / (10 * (s : ℝ))) := by
      have hsub_Icc : SU ⊆ Finset.Icc 1 ⌊U⌋₊ := Finset.filter_subset _ _
      have hcard_Icc : (Finset.Icc 1 ⌊U⌋₊).card = ⌊U⌋₊ := by simp
      have hle_nat : SU.card ≤ ⌊U⌋₊ := (Finset.card_le_card hsub_Icc).trans_eq hcard_Icc
      have hU_nn : 0 ≤ U := le_min (RParam_pos (by linarith) kStar).le (by positivity)
      exact (Nat.cast_le.mpr hle_nat).trans ((Nat.floor_le hU_nn).trans (min_le_right _ _))
    have hdesc : (((SU.powersetCard j).card : ℝ) * (j.factorial : ℝ)) ≤
        x ^ (1 / 10 : ℝ) := by
      have hnat : (SU.powersetCard j).card * j.factorial = SU.card.descFactorial j := by
        rw [Finset.card_powersetCard, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hreal : ((SU.powersetCard j).card : ℝ) * (j.factorial : ℝ) ≤ (SU.card : ℝ) ^ j := by
        exact_mod_cast hnat ▸ Nat.descFactorial_le_pow SU.card j
      calc ((SU.powersetCard j).card : ℝ) * (j.factorial : ℝ)
          ≤ (SU.card : ℝ) ^ j := hreal
        _ ≤ (x ^ (1 / (10 * (s : ℝ)))) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hSU_card_le j
        _ = x ^ ((j : ℝ) / (10 * (s : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
        _ ≤ x ^ (1 / 10 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
            have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hj_le : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs
            nlinarith
    have herr_pow :
        ∑ _P ∈ SU.powersetCard j, (j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((SU.powersetCard j).card : ℝ) * ((j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))))
          = (((SU.powersetCard j).card : ℝ) * (j.factorial : ℝ)) * (4 * x ^ (-(3 / 10 : ℝ))) := by
            ring
        _ ≤ x ^ (1 / 10 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_right hdesc (by positivity)
        _ = 4 * x ^ (-(1 / 5 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ 1 := hx5
    have hlog3 : (1 : ℝ) ≤ Real.log s := by
      have hexp3 : Real.exp 1 ≤ (s : ℝ) := by
        have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < s))).mpr hexp3
    have hbase1 : (1 : ℝ) ≤ C₃ * Real.log s := by nlinarith
    exact herr_pow.trans (one_le_pow₀ hbase1)
  calc ∑ P ∈ SU.powersetCard j,
          (j.factorial : ℝ) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar}
      ≤ 2 * C_M * (C₃ * Real.log s) ^ s + (C₃ * Real.log s) ^ s :=
        hsum_le.trans (add_le_add hmain_sum herr_sum)
    _ = (2 * C_M + 1) * (C₃ * Real.log s) ^ s := by ring

/-- Full-range factorial-weighted medium-prime subset sum bound under `sieveMeasure σ x A`
(Lemma `lem:sieve-small-primes`, Proposition `prop:mainpropaxioms` part (C)): holds unconditionally
for all `A ≥ 1`, `kStar ∈ [2, K(x)]`, `3 ≤ s`, and `j ≤ s ≤ A * log kStar`. -/
theorem eventually_sum_sieveMeasure_medium_le :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_P > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ),
        kStar ∈ Finset.Icc 2 (KParam x) → ∀ s j : ℕ, 3 ≤ s → j ≤ s →
        (s : ℝ) ≤ A * Real.log kStar →
        ∑ P ∈ ((Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
          (j.factorial : ℝ) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
        C_P * (C₃ * Real.log s) ^ s := by
  obtain ⟨C₃, hC₃, C_M, hC_M, hm_sum⟩ := eventually_sum_sieveMainTerm_medium_le
  refine ⟨C₃, hC₃, 2 * C_M + 1, by positivity, fun {A} hA ↦ ?_⟩
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hx_hund : ∀ᶠ x : ℝ in atTop, 4 * x ^ (-(1 / 100 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ ↦ 4 * x ^ (-(1 / 100 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).const_mul 4
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_KParam_le_KPlusParam,
    eventually_two_le_wParam, eventually_sieveMainProd_ge hA0, eventually_sieveMass_asymp hA0,
    eventually_sieveSum_crt_approx hA0, hm_sum hA, hx_hund] with
    x hx2 hKKp hw2 hprod_ge ⟨_, hmass⟩ hcrt hm_x hx100 σ kStar hkStar s j hs hjs hs_le
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hw0 : 0 ≤ wParam x := by linarith
  have hk2 : 2 ≤ kStar := (Finset.mem_Icc.mp hkStar).1
  have hkK : kStar ≤ KParam x := (Finset.mem_Icc.mp hkStar).2
  have hk1 : 1 ≤ kStar := by omega
  have hkPlus : (kStar : ℝ) ≤ KPlusParam x := (Nat.cast_le.mpr hkK).trans hKKp
  have hmp_pos : 0 < sieveMainProd x A := (Real.rpow_pos_of_pos hx0 _).trans_le hprod_ge
  obtain ⟨_, hlo, _, hx38, _⟩ := hmass σ
  let SR : Finset ℕ :=
    (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hpt : ∀ P ∈ SR.powersetCard j,
      (j.factorial : ℝ) *
          (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
        2 * ((j.factorial : ℝ) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| /
          sieveMainProd x A) + (j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) := fun P hP ↦ by
    have hPSR : P ⊆ SR := (Finset.mem_powersetCard.mp hP).1
    have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp (hPSR hp)).2.1
    have hd1 : 1 ≤ ∏ p ∈ P, p := Finset.one_le_prod fun p hp ↦ (hP_prime p hp).one_le
    have hdsf : Squarefree (∏ p ∈ P, p) := squarefree_prod_primes hP_prime
    have hcop : Nat.Coprime (∏ p ∈ P, p) (primorialW x) :=
      Nat.Coprime.prod_left fun p hp ↦
        (prime_coprime_primorialW_iff hw0 (hP_prime p hp)).mpr
          (Finset.mem_filter.mp (hPSR hp)).2.2
    have hcrt_bd := sieveMeasure_real_dvd_le_of_crt hx38 hlo hmp_pos
      (hcrt σ kStar hk1 hkPlus (∏ p ∈ P, p) hd1 hdsf hcop) hx0
    have h35_30 : 4 * x ^ (-(35 / 100 : ℝ)) ≤ 4 * x ^ (-(3 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (hcrt_bd.trans (add_le_add le_rfl h35_30))
      (Nat.cast_nonneg j.factorial)
    refine hmul.trans_eq ?_
    ring
  have hsum_le := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_add_distrib)
  have hmain_sum :
      ∑ P ∈ SR.powersetCard j,
          2 * ((j.factorial : ℝ) *
            |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| /
            sieveMainProd x A) ≤
        2 * C_M * (C₃ * Real.log s) ^ s := by
    have hm_sub := hm_x kStar hkStar s j hs hjs hs_le
    calc ∑ P ∈ SR.powersetCard j,
            2 * ((j.factorial : ℝ) *
              |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| /
                sieveMainProd x A)
        = (2 / sieveMainProd x A) * ∑ P ∈ SR.powersetCard j,
            (j.factorial : ℝ) *
              |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 / sieveMainProd x A) * (C_M * (C₃ * Real.log s) ^ s * sieveMainProd x A) :=
          mul_le_mul_of_nonneg_left hm_sub (by positivity)
      _ = 2 * C_M * (C₃ * Real.log s) ^ s := by field_simp [hmp_pos.ne']
  have herr_sum :
      ∑ _P ∈ SR.powersetCard j, (j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤
        (C₃ * Real.log s) ^ s := by
    have hSR_card_le : (SR.card : ℝ) ≤ RParam x A kStar := by
      have hsub_Icc : SR ⊆ Finset.Icc 1 ⌊RParam x A kStar⌋₊ := Finset.filter_subset _ _
      have hcard_Icc : (Finset.Icc 1 ⌊RParam x A kStar⌋₊).card = ⌊RParam x A kStar⌋₊ := by simp
      have hle_nat : SR.card ≤ ⌊RParam x A kStar⌋₊ :=
        (Finset.card_le_card hsub_Icc).trans_eq hcard_Icc
      exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le (RParam_pos (by linarith) kStar).le)
    have hdesc : (((SR.powersetCard j).card : ℝ) * (j.factorial : ℝ)) ≤
        x ^ (29 / 100 : ℝ) := by
      have hnat : (SR.powersetCard j).card * j.factorial = SR.card.descFactorial j := by
        rw [Finset.card_powersetCard, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hreal : ((SR.powersetCard j).card : ℝ) * (j.factorial : ℝ) ≤ (SR.card : ℝ) ^ j := by
        exact_mod_cast hnat ▸ Nat.descFactorial_le_pow SR.card j
      calc ((SR.powersetCard j).card : ℝ) * (j.factorial : ℝ)
          ≤ (SR.card : ℝ) ^ j := hreal
        _ ≤ (RParam x A kStar) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hSR_card_le j
        _ = (x ^ (1 / (100 * (A + 1) * (kStar : ℝ) ^ 50))) ^ j := by rw [RParam_of_le hkK]
        _ = x ^ ((j : ℝ) / (100 * (A + 1) * (kStar : ℝ) ^ 50)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
        _ ≤ x ^ (29 / 100 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
            have hk_ge1 : (1 : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast hk1
            have hk50_pos : (0 : ℝ) < (kStar : ℝ) ^ 50 := pow_pos (by positivity) 50
            have hlogk_le : Real.log (kStar : ℝ) ≤ (kStar : ℝ) :=
              (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
            have hk_le_pow : (kStar : ℝ) ≤ (kStar : ℝ) ^ 50 := le_self_pow₀ hk_ge1 (by norm_num)
            have hj_le_s : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs
            have hj_le_prod : (j : ℝ) ≤ (A + 1) * (kStar : ℝ) ^ 50 :=
              hj_le_s.trans (hs_le.trans (mul_le_mul (by linarith) (hlogk_le.trans hk_le_pow)
                (Real.log_nonneg hk_ge1) (by linarith)))
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have herr_pow :
        ∑ _P ∈ SR.powersetCard j, (j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((SR.powersetCard j).card : ℝ) * ((j.factorial : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))))
          = (((SR.powersetCard j).card : ℝ) * (j.factorial : ℝ)) * (4 * x ^ (-(3 / 10 : ℝ))) := by
            ring
        _ ≤ x ^ (29 / 100 : ℝ) * (4 * x ^ (-(3 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_right hdesc (by positivity)
        _ = 4 * x ^ (-(1 / 100 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ 1 := hx100
    have hlog3 : (1 : ℝ) ≤ Real.log s := by
      have hexp3 : Real.exp 1 ≤ (s : ℝ) := by
        have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < s))).mpr hexp3
    exact herr_pow.trans (one_le_pow₀ (by nlinarith))
  calc ∑ P ∈ SR.powersetCard j,
          (j.factorial : ℝ) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar}
      ≤ 2 * C_M * (C₃ * Real.log s) ^ s + (C₃ * Real.log s) ^ s :=
        hsum_le.trans (add_le_add hmain_sum herr_sum)
    _ = (2 * C_M + 1) * (C₃ * Real.log s) ^ s := by ring

end MediumPrimes

/-! ### 4. Prime-Power CRT Cancellation & Tiny-Prime Valuation (`prop:mainpropaxioms` (D), (E)) -/

section PrimePowerCancel

/-- Proposition `prop:mainpropaxioms` part (D) (`lem:mainpropD`) for primes `p > w(x)`:
for `1 ≤ kStar ≤ K₊(x)`, distinct primes `P` with `w(x) < p` and `a p ≥ 2`,
`|(sieveMeasure σ x A).real {n | ∏ p ∈ P, p^(a p) ∣ n ± kStar} -
  (sieveMeasure σ x A).real {n | ∏ p ∈ P, p ∣ n ± kStar} / ∏ p ∈ P, p^(a p - 1)| ≤ x^(-3/10)`. -/
theorem eventually_sieveMeasure_primePow_cancel {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ), 1 ≤ kStar →
      (kStar : ℝ) ≤ KPlusParam x → ∀ (P : Finset ℕ) (a : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) ∧ 2 ≤ a p) →
      |(sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p ^ a p) ∣ signedShift σ n kStar} -
        (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} /
          ((∏ p ∈ P, p ^ (a p - 1) : ℕ) : ℝ)| ≤ x ^ (-(3 / 10 : ℝ)) := by
  have hx_pow : ∀ᶠ x : ℝ in atTop, 8 * x ^ (-(1 / 20 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ ↦ 8 * x ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).const_mul 8
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sieveMass_asymp hA,
    eventually_sieveSum_primePow_cancel hA, hx_pow] with
    x hx0 ⟨_, hmass⟩ hcancel hx20 σ kStar hk1 hkPlus P a hP
  obtain ⟨_, _, _, hx38, hm_pos⟩ := hmass σ
  rw [sieveMeasure_real_dvd_eq hm_pos, sieveMeasure_real_dvd_eq hm_pos, div_div,
    mul_comm (sieveMass σ x A), ← div_div, ← sub_div, abs_div, abs_of_pos hm_pos]
  have h1 := div_le_div_of_nonneg_right (hcancel σ kStar hk1 hkPlus P a hP) hm_pos.le
  have hx38_pos : 0 < (1 / 2 : ℝ) * x ^ (38 / 100 : ℝ) := by positivity
  have h2 : 4 * x ^ (3 / 100 : ℝ) / sieveMass σ x A ≤ x ^ (-(3 / 10 : ℝ)) := by
    calc 4 * x ^ (3 / 100 : ℝ) / sieveMass σ x A
        ≤ 4 * x ^ (3 / 100 : ℝ) / ((1 / 2 : ℝ) * x ^ (38 / 100 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hx38_pos hx38
      _ = 8 * (x ^ (3 / 100 : ℝ) * (x ^ (38 / 100 : ℝ))⁻¹) := by ring
      _ = (8 * x ^ (-(1 / 20 : ℝ))) * x ^ (-(3 / 10 : ℝ)) := by
          rw [← Real.rpow_neg hx0.le, ← Real.rpow_add hx0, mul_assoc, ← Real.rpow_add hx0]
          congr 2; norm_num
      _ ≤ 1 * x ^ (-(3 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hx20 (by positivity)
      _ = x ^ (-(3 / 10 : ℝ)) := one_mul _
  exact h1.trans h2

/-- Tiny-prime CRT cancellation under `sieveMeasure σ x A`: for `1 ≤ kStar ≤ K₊(x)`
and `d ≥ 1` whose prime factors satisfy `p ≤ w(x)` and `p^4 ∣ kStar`,
`|(sieveMeasure σ x A).real {n | (∏_{p∣d} p^4) * d ∣ n ± kStar} - 1 / d| ≤ x^(-3/10)`. -/
theorem eventually_sieveMeasure_tiny_primePow_cancel {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar : ℕ), 1 ≤ kStar →
      (kStar : ℝ) ≤ KPlusParam x → ∀ d : ℕ, 1 ≤ d →
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar) →
      |(sieveMeasure σ x A).real
          {n : ℕ | ((∏ p ∈ d.primeFactors, p ^ 4) * d) ∣ signedShift σ n kStar} -
        1 / (d : ℝ)| ≤ x ^ (-(3 / 10 : ℝ)) := by
  have hx_pow : ∀ᶠ x : ℝ in atTop, 8 * x ^ (-(1 / 20 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ ↦ 8 * x ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).const_mul 8
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sieveMass_asymp hA,
    eventually_sieveSum_tiny_primePow_cancel hA, hx_pow] with
    x hx0 ⟨_, hmass⟩ hcancel hx20 σ kStar hk1 hkPlus d hd1 hd_pf
  obtain ⟨_, _, _, hx38, hm_pos⟩ := hmass σ
  rw [sieveMeasure_real_dvd_eq hm_pos]
  have h1_eq : (1 : ℝ) / (d : ℝ) =
      (sieveSum gevreyAutoconvBumpTilted σ x A kStar 1 / (d : ℝ)) / sieveMass σ x A := by
    rw [← sieveMass_eq_sieveSum_one σ x A kStar, div_right_comm, div_self hm_pos.ne']
  rw [h1_eq, ← sub_div, abs_div, abs_of_pos hm_pos]
  have h1 := div_le_div_of_nonneg_right (hcancel σ kStar hk1 hkPlus d hd1 hd_pf) hm_pos.le
  have hx38_pos : 0 < (1 / 2 : ℝ) * x ^ (38 / 100 : ℝ) := by positivity
  have h2 : 4 * x ^ (3 / 100 : ℝ) / sieveMass σ x A ≤ x ^ (-(3 / 10 : ℝ)) := by
    calc 4 * x ^ (3 / 100 : ℝ) / sieveMass σ x A
        ≤ 4 * x ^ (3 / 100 : ℝ) / ((1 / 2 : ℝ) * x ^ (38 / 100 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hx38_pos hx38
      _ = 8 * (x ^ (3 / 100 : ℝ) * (x ^ (38 / 100 : ℝ))⁻¹) := by ring
      _ = (8 * x ^ (-(1 / 20 : ℝ))) * x ^ (-(3 / 10 : ℝ)) := by
          rw [← Real.rpow_neg hx0.le, ← Real.rpow_add hx0, mul_assoc, ← Real.rpow_add hx0]
          congr 2; norm_num
      _ ≤ 1 * x ^ (-(3 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hx20 (by positivity)
      _ = x ^ (-(3 / 10 : ℝ)) := one_mul _
  exact h1.trans h2

/-- Tiny-prime valuation bound under `sieveMeasure σ x A`
(Lemma `lem:mainpropE`, Proposition `prop:mainpropaxioms` part (E)):
for `1 ≤ kStar ≤ K₊(x)`, primes `P` with `p ≤ w(x)` and `p^4 ∣ kStar`, and `1 ≤ h p`,
`(sieveMeasure σ x A).real {n | ∀ p ∈ P, padicValNat p (n ± kStar) - padicValNat p kStar ≥ h p}`
is at most `(∏ p ∈ P, (p ^ h p)⁻¹) + x^(-3/10)`. -/
theorem eventually_sieveMeasure_tiny_valuation_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (σ : Bool) (kStar : ℕ), 1 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
        ∀ (P : Finset ℕ) (h : ℕ → ℕ),
          (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar ∧ 1 ≤ h p) →
          (sieveMeasure σ x A).real
              {n : ℕ | ∀ p ∈ P,
                padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥ h p} ≤
            (∏ p ∈ P, ((p : ℝ) ^ h p)⁻¹) + x ^ (-(3 / 10 : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sieveMass_asymp hA,
    eventually_sieveMeasure_tiny_primePow_cancel hA] with
    x hx1 ⟨_, hmass⟩ htiny σ kStar hk1 hkPlus P h hP
  obtain ⟨_, _, _, _, hm_pos⟩ := hmass σ
  let d : ℕ := ∏ p ∈ P, p ^ (padicValNat p kStar - 4 + h p)
  have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp ↦ one_le_pow₀ (hP p hp).1.one_le
  have hdpf : d.primeFactors = P :=
    primeFactors_prod_prime_pow (fun p hp ↦ (hP p hp).1)
      (fun p hp ↦ by have := (hP p hp).2.2.2; omega)
  have hd_pf : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar := fun p hp ↦ by
    rw [hdpf] at hp
    exact ⟨(hP p hp).2.1, (hP p hp).2.2.1⟩
  have hprod_eq :
      (∏ p ∈ d.primeFactors, p ^ 4) * d = ∏ p ∈ P, p ^ (padicValNat p kStar + h p) := by
    rw [hdpf]
    dsimp only [d]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hk_ne : kStar ≠ 0 := by omega
    have h4_le : 4 ≤ padicValNat p kStar := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (hP p hp).1.ne_one hk_ne).mp (hP p hp).2.2.1
    rw [← pow_add, show 4 + (padicValNat p kStar - 4 + h p) = padicValNat p kStar + h p by omega]
  have hKPlus_lt : KPlusParam x < x := by
    rw [KPlusParam_def]
    calc x ^ (1 / 100 : ℝ) < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hle_ae :
      {n : ℕ | ∀ p ∈ P, padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥ h p}
        ≤ᵐ[sieveMeasure σ x A]
      {n : ℕ | ((∏ p ∈ d.primeFactors, p ^ 4) * d) ∣ signedShift σ n kStar} := by
    filter_upwards [ae_sieveMeasure_support hx1.le hm_pos] with n ⟨hnx, _, _, _⟩ hnE
    have hkn : kStar < n := by exact_mod_cast (hkPlus.trans_lt hKPlus_lt).trans_le hnx
    have hn0 : 0 < n := by omega
    have hshift_pos : 0 < signedShift σ n kStar := signedShift_pos hn0 fun _ ↦ hkn
    rw [hprod_eq]
    refine finset_prod_dvd_of_prime_pow (fun p hp ↦ (hP p hp).1) fun p hp ↦ ?_
    have hsub_ge : h p ≤ padicValNat p (signedShift σ n kStar) - padicValNat p kStar := hnE p hp
    have h_ge1 : 1 ≤ h p := (hP p hp).2.2.2
    have hle_val : padicValNat p kStar + h p ≤ multiplicity p (signedShift σ n kStar) := by
      rw [← Nat.padicValNat_def]
      omega
    exact (Nat.pow_dvd_iff_le_multiplicity (hP p hp).1.ne_one hshift_pos.ne').mpr hle_val
  have hmeas_le :
      (sieveMeasure σ x A).real
          {n : ℕ | ∀ p ∈ P, padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥ h p} ≤
        (sieveMeasure σ x A).real
          {n : ℕ | ((∏ p ∈ d.primeFactors, p ^ 4) * d) ∣ signedShift σ n kStar} := by
    simp only [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)
  have htiny_bd := (abs_le.mp (htiny σ kStar hk1 hkPlus d hd1 hd_pf)).2
  have hP_pos : (0 : ℝ) < ((∏ p ∈ P, p ^ h p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).1.pos _
  have hP_le_d : ((∏ p ∈ P, p ^ h p : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Finset.prod_le_prod fun p hp ↦
      Nat.pow_le_pow_right (hP p hp).1.pos (by omega)
  have hinv_le : 1 / (d : ℝ) ≤ ∏ p ∈ P, ((p : ℝ) ^ h p)⁻¹ := by
    rw [Finset.prod_inv_distrib, one_div]
    have hcast : ((∏ p ∈ P, p ^ h p : ℕ) : ℝ) = ∏ p ∈ P, (p : ℝ) ^ h p := by push_cast; rfl
    rw [← hcast]
    exact inv_anti₀ hP_pos hP_le_d
  linarith

/-- Unified Proposition `prop:mainpropaxioms` for both signs `σ : Bool` and every `A ≥ 1`:
packages the support/divisibility property (A), the large-prime bound (B), the full-range
medium-prime bound (C), the prime-power cancellation bound (D), and the tiny-prime valuation
bound (E). -/
theorem eventually_prop_mainpropaxioms :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_P > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ σ : Bool,
        (sieveMeasure σ x A {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n} = 1 ∧
         ∀ᵐ (n : ℕ) ∂(sieveMeasure σ x A),
           x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n ∧
           (∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n)) ∧
        (∀ (kStar s j : ℕ) (P : Finset ℕ), 1 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
          j ≤ s → (s : ℝ) ≤ 2 * A * Real.log kStar →
          (∀ p ∈ P, p.Prime ∧ RParam x A kStar < (p : ℝ) ∧ (p : ℝ) ≤ TParam x A kStar) →
          P.card = j →
          (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
            6 * ((8 : ℝ) ^ s / ((∏ p ∈ P, p : ℕ) : ℝ))) ∧
        (∀ (kStar : ℕ), kStar ∈ Finset.Icc 2 (KParam x) → ∀ s j : ℕ, 3 ≤ s → j ≤ s →
          (s : ℝ) ≤ A * Real.log kStar →
          ∑ P ∈ ((Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
            (j.factorial : ℝ) *
              (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} ≤
          C_P * (C₃ * Real.log s) ^ s) ∧
        (∀ (kStar : ℕ), 1 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
          ∀ (P : Finset ℕ) (a : ℕ → ℕ),
          (∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) ∧ 2 ≤ a p) →
          |(sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p ^ a p) ∣ signedShift σ n kStar} -
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} /
              ((∏ p ∈ P, p ^ (a p - 1) : ℕ) : ℝ)| ≤ x ^ (-(3 / 10 : ℝ))) ∧
        (∀ (kStar : ℕ), 1 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
          ∀ (P : Finset ℕ) (h : ℕ → ℕ),
          (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar ∧ 1 ≤ h p) →
          (sieveMeasure σ x A).real
              {n : ℕ | ∀ p ∈ P,
                padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥ h p} ≤
            (∏ p ∈ P, ((p : ℝ) ^ h p)⁻¹) + x ^ (-(3 / 10 : ℝ))) := by
  obtain ⟨C₃, hC₃, C_P, hC_P, hmed⟩ := eventually_sum_sieveMeasure_medium_le
  refine ⟨C₃, hC₃, C_P, hC_P, fun {A} hA ↦ ?_⟩
  have hA0 : (0 : ℝ) ≤ A := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_sieveMass_asymp hA0,
    eventually_sieveMeasure_large_dvd_le hA, hmed hA,
    eventually_sieveMeasure_primePow_cancel hA0,
    eventually_sieveMeasure_tiny_valuation_le hA0] with
    x hx1 ⟨_, hmass⟩ hB hC hD hE σ
  obtain ⟨_, _, _, _, hm_pos⟩ := hmass σ
  refine ⟨⟨sieveMeasure_support_eq_one (by linarith) hm_pos,
      ae_sieveMeasure_support hx1 hm_pos⟩,
    fun kStar s j P hk1 hkPlus hjs hs_le hP hcard ↦ hB σ kStar s j P hk1 hkPlus hjs hs_le hP hcard,
    fun kStar hkStar s j hs hjs hs_le ↦ hC σ kStar hkStar s j hs hjs hs_le,
    fun kStar hk1 hkPlus P a hP ↦ hD σ kStar hk1 hkPlus P a hP,
    fun kStar hk1 hkPlus P h hP ↦ hE σ kStar hk1 hkPlus P h hP⟩

end PrimePowerCancel

end Papers.arxiv_2604_15042

