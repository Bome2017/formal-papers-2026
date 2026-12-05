module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Resolution of Erdős
   Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421,
   https://arxiv.org/abs/2601.07421. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2601_07421.CarryChain
public import Papers.arxiv_2601_07421.CarryCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Effective Asymptotic Bounds and Corollaries for Erdős Problem #728

This module formalizes Theorem  (`general_gap`), Theorem
 (`general_gap_wider_primes`), Corollary
(`hasAsymptoticDensity_choose_dvd_central_binom`), and Corollary
(`hasAsymptoticDensity_prod_Icc_dvd_central_binom`) from
`main.tex`, proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `general_gap_wider_primes`: effective density-`1` gap theorem with wider prime cutoff
  `P(m) = ⌊exp (c_p √(log m))⌋₊` and optimal coefficient `(1 - δ) / 2` when `c_p ^ 2 < I(δ)`.
* `general_gap`: existence of absolute constants `c₁, c₂ > 0` with the density-`1` valuation gap
  above `c₂ * log m / log p` for primes `p ≤ 2 * k` and `k ≤ ⌊exp (c₁ √(log m))⌋₊`.
* `hasAsymptoticDensity_choose_dvd_central_binom`: density-`1` divisibility
  `choose (m + k) m ∣ choose (2 * m) m` for `k ≤ ⌊exp (c √(log m))⌋₊` and `c < √(log 2)`.
* `hasAsymptoticDensity_prod_Icc_dvd_central_binom`: density-`1` divisibility
  `∏ i ∈ Icc 1 k, (m + i) ∣ choose (2 * m) m` for `k ≤ ⌊c log m⌋₊` and `c < 1 / (2 log 2)`.

## Source correspondence

* `main.tex`:
  *  — `general_gap_wider_primes`
  *  — `general_gap`
  *  — `hasAsymptoticDensity_choose_dvd_central_binom`
  *  — `hasAsymptoticDensity_prod_Icc_dvd_central_binom`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07421

open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Nat Topology

/-! ### Dyadic-to-Density and Eventual-Subset Bridges -/

private lemma natInitialCount_le_of_dyadic {B : Set ℕ} [DecidablePred (· ∈ B)] {β : ℝ}
    (hβ : 0 ≤ β) {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (hdy : ∀ M : ℕ, M₀ ≤ M → (((Icc M (2 * M)).filter (· ∈ B)).card : ℝ) ≤ β * M) :
    ∀ N : ℕ, (natInitialCount B N : ℝ) ≤ β * N + 2 * M₀ := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < 2 * M₀
    · nlinarith [show (natInitialCount B N : ℝ) ≤ N by exact_mod_cast natInitialCount_le B N,
        show (N : ℝ) < 2 * M₀ by exact_mod_cast hN, mul_nonneg hβ (Nat.cast_nonneg N)]
    · push Not at hN
      set M := N / 2
      have hsub : (range N).filter (· ∈ B) ⊆
          (range M).filter (· ∈ B) ∪ (Icc M (2 * M)).filter (· ∈ B) := fun n hn ↦ by
        simp only [mem_filter, mem_range, mem_union, mem_Icc] at hn ⊢
        exact (lt_or_ge n M).imp (fun h ↦ ⟨h, hn.2⟩) fun h ↦ ⟨⟨h, by omega⟩, hn.2⟩
      have hcard : (natInitialCount B N : ℝ) ≤
          (natInitialCount B M : ℝ) + (((Icc M (2 * M)).filter (· ∈ B)).card : ℝ) := by
        exact_mod_cast (by
          rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter]
          exact (card_le_card hsub).trans (card_union_le _ _) :
          natInitialCount B N ≤ natInitialCount B M + ((Icc M (2 * M)).filter (· ∈ B)).card)
      have h2M : 2 * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * M ≤ N)
      nlinarith [ih M (by omega), hdy M (by omega)]

private lemma hasAsymptoticDensity_one_of_dyadic {S : Set ℕ}
    (hdy : ∀ β : ℝ, 0 < β → ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∃ bad : ℕ → Finset ℕ, ∀ M : ℕ, M₀ ≤ M →
        (∀ m ∈ Icc M (2 * M), m ∉ S → m ∈ bad M) ∧ ((bad M).card : ℝ) ≤ β * M) :
    HasAsymptoticDensity S 1 := by
  classical
  have hcompl : HasAsymptoticDensity Sᶜ 0 := by
    rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀, bad, hbad⟩ := hdy (ε / 2) (by linarith)
    have hcount : ∀ N : ℕ, (natInitialCount Sᶜ N : ℝ) ≤ (ε / 2) * N + 2 * M₀ :=
      natInitialCount_le_of_dyadic (B := Sᶜ) (by linarith) hM₀ fun M hM ↦
        (by exact_mod_cast card_le_card (fun m hm ↦ (hbad M hM).1 m
          (mem_filter.mp hm).1 (mem_filter.mp hm).2) :
          (((Icc M (2 * M)).filter (· ∈ Sᶜ)).card : ℝ) ≤ ((bad M).card : ℝ)).trans (hbad M hM).2
    refine ⟨max 1 (Nat.ceil (4 * (M₀ : ℝ) / ε) + 1), fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
    have hceil : 4 * (M₀ : ℝ) / ε < (N : ℝ) := by
      have h1 : (Nat.ceil (4 * (M₀ : ℝ) / ε) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans hN
      linarith [Nat.le_ceil (4 * (M₀ : ℝ) / ε)]
    have hdens_lt : natInitialDensity Sᶜ N < ε := by
      rw [natInitialDensity_def, div_lt_iff₀ hN_pos]
      linarith [hcount N, (div_lt_iff₀ hε).mp hceil]
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg Sᶜ N)]
  simpa only [compl_compl, sub_zero] using hcompl.compl

private lemma hasAsymptoticDensity_one_of_eventually_subset {S₁ S₂ : Set ℕ} (m₀ : ℕ)
    (hS₂ : HasAsymptoticDensity S₂ 1) (hsub : ∀ m : ℕ, m₀ ≤ m → m ∈ S₂ → m ∈ S₁) :
    HasAsymptoticDensity S₁ 1 := by
  let F : Set ℕ := {m : ℕ | m < m₀}
  have hdiff : HasAsymptoticDensity (S₂ᶜ \ F) 0 := by
    rw [hasAsymptoticDensity_iff]
    exact squeeze_zero (natInitialDensity_nonneg _)
      (fun N ↦ natInitialDensity_mono_set Set.sdiff_subset N)
      (hasAsymptoticDensity_iff.mp (by simpa only [sub_self] using hS₂.compl))
  have hFB : HasAsymptoticDensity (F ∪ S₂ᶜ) 0 := by
    rw [← Set.union_sdiff_self]
    simpa only [add_zero] using
      (Set.finite_lt_nat m₀).hasAsymptoticDensity_zero.union_disjoint disjoint_sdiff_self_right
        hdiff
  have hS₁c : HasAsymptoticDensity S₁ᶜ 0 := by
    rw [hasAsymptoticDensity_iff]
    exact squeeze_zero (natInitialDensity_nonneg _)
      (fun N ↦ natInitialDensity_mono_set (B₁ := S₁ᶜ) (B₂ := F ∪ S₂ᶜ)
        (fun m hm ↦ (lt_or_ge m m₀).imp id fun hle hm2 ↦ absurd (hsub m hle hm2) hm) N)
      (hasAsymptoticDensity_iff.mp hFB)
  simpa only [compl_compl, sub_zero] using hS₁c.compl

/-! ### Elementary Calculus, Telescoping, and Growth Bounds -/

private lemma lt_log_of_ceil_exp_add_one_le {x : ℝ} {M : ℕ}
    (hM : Nat.ceil (Real.exp x) + 1 ≤ M) : x < Real.log (M : ℝ) := by
  have h1 : (Nat.ceil (Real.exp x) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
  exact (Real.log_exp x).symm ▸
    Real.log_lt_log (Real.exp_pos _) ((Nat.le_ceil _).trans_lt (by linarith))

private lemma tendsto_sum_atTop_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simpa [sum_insert ha] using
      (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_log_nat_atTop : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_exp_neg_mul_log_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun M : ℕ ↦ Real.exp (-r * Real.log (M : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (tendsto_log_nat_atTop.const_mul_atTop hr)

private lemma tendsto_sqrt_log_two_mul_atTop :
    Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (2 * (M : ℝ)))) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦
    ⟨Nat.ceil (Real.exp ((max B 0) ^ 2)) + 1, fun M hM ↦ ?_⟩
  have hlog2M : (max B 0) ^ 2 ≤ Real.log (2 * (M : ℝ)) :=
    (lt_log_of_ceil_exp_add_one_le hM).le.trans
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.one_le_of_lt hM)) (by linarith))
  exact (le_max_left B 0).trans
    ((Real.sqrt_sq (le_max_right B 0)).symm ▸ Real.sqrt_le_sqrt hlog2M)

private lemma sqrt_log_two_mul_le_two_mul_sqrt_log {M : ℕ} (hM : 2 ≤ M) :
    Real.sqrt (Real.log (2 * (M : ℝ))) ≤ 2 * Real.sqrt (Real.log (M : ℝ)) := by
  have hlog2 : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have hlog_le : Real.log (2 * (M : ℝ)) ≤ 4 * Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : M ≠ 0))]
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ M)]
  exact (Real.sqrt_le_sqrt hlog_le).trans_eq (by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)])

private lemma tendsto_log_div_sqrt_log_two_mul_atTop :
    Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / Real.sqrt (Real.log (2 * (M : ℝ)))) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  let C : ℝ := 2 * max B 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max 2 (Nat.ceil (Real.exp (C ^ 2)) + 1), fun M hM ↦ ?_⟩
  have hlogM_ge : C ^ 2 ≤ Real.log (M : ℝ) :=
    (lt_log_of_ceil_exp_add_one_le ((le_max_right _ _).trans hM)).le
  have hsqrt_ge : C ≤ Real.sqrt (Real.log (M : ℝ)) :=
    (Real.sqrt_sq hC.le).symm ▸ Real.sqrt_le_sqrt hlogM_ge
  have hs2_pos : 0 < Real.sqrt (Real.log (2 * (M : ℝ))) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * M)))
  have hmul : Real.sqrt (Real.log (2 * (M : ℝ))) * (C / 2) ≤ Real.log (M : ℝ) := calc
    Real.sqrt (Real.log (2 * (M : ℝ))) * (C / 2)
        ≤ (2 * Real.sqrt (Real.log (M : ℝ))) * (C / 2) := mul_le_mul_of_nonneg_right
          (sqrt_log_two_mul_le_two_mul_sqrt_log ((le_max_left _ _).trans hM)) (by linarith)
    _ = C * Real.sqrt (Real.log (M : ℝ)) := by ring
    _ ≤ Real.sqrt (Real.log (M : ℝ)) * Real.sqrt (Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
    _ = Real.log (M : ℝ) := Real.mul_self_sqrt ((sq_nonneg C).trans hlogM_ge)
  exact (le_max_left B 1).trans (by
    have hdiv := (le_div_iff₀' hs2_pos).mpr hmul; dsimp [C] at hdiv; linarith)

private lemma tendsto_exp_linear_sqrt_sub_log_zero (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun M : ℕ ↦
      Real.exp (a * Real.sqrt (Real.log (2 * (M : ℝ))) - b * Real.log (M : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun M ↦ (Real.exp_pos _).le) ?_
    (tendsto_exp_neg_mul_log_zero (half_pos hb))
  let A : ℝ := max a 0; let K : ℝ := 4 * A / b + 1
  have hK : 0 < K := by dsimp [K, A]; positivity
  refine eventually_atTop.mpr ⟨max 2 (Nat.ceil (Real.exp (K ^ 2)) + 1), fun M hM ↦ ?_⟩
  have hlogM_ge : K ^ 2 ≤ Real.log (M : ℝ) :=
    (lt_log_of_ceil_exp_add_one_le ((le_max_right _ _).trans hM)).le
  have hsqrt_ge : K ≤ Real.sqrt (Real.log (M : ℝ)) :=
    (Real.sqrt_sq hK.le).symm ▸ Real.sqrt_le_sqrt hlogM_ge
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := (sq_nonneg K).trans hlogM_ge
  have hsqrt_mul : Real.sqrt (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) / K :=
    (le_div_iff₀ hK).mpr ((mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hlogM_nn))
  have hcoeff : 2 * A / K ≤ b / 2 := (div_le_iff₀ hK).mpr <| by
    have hb_ne : b ≠ 0 := hb.ne'; dsimp [K]; field_simp; linarith
  have ha_le : a * Real.sqrt (Real.log (2 * (M : ℝ))) ≤ (b / 2) * Real.log (M : ℝ) := calc
    a * Real.sqrt (Real.log (2 * (M : ℝ))) ≤ A * Real.sqrt (Real.log (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left a 0) (Real.sqrt_nonneg _)
    _ ≤ A * (2 * Real.sqrt (Real.log (M : ℝ))) := mul_le_mul_of_nonneg_left
        (sqrt_log_two_mul_le_two_mul_sqrt_log ((le_max_left _ _).trans hM)) (le_max_right a 0)
    _ ≤ A * (2 * (Real.log (M : ℝ) / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_mul (by norm_num))
          (le_max_right a 0)
    _ = (2 * A / K) * Real.log (M : ℝ) := by ring
    _ ≤ (b / 2) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlogM_nn
  rw [Real.exp_le_exp]; linarith

private lemma sum_primesLE_rpow_le {t P : ℕ} (ht : 3 ≤ t) :
    ∑ p ∈ Nat.primesLE P, (p : ℝ) ^ (1 - (t : ℝ)) ≤ ((2 : ℝ) ^ (t - 3))⁻¹ := by
  have hpt : ∀ n ∈ Icc 2 P,
      (n : ℝ) ^ (1 - (t : ℝ)) ≤ ((2 : ℝ) ^ (t - 3))⁻¹ * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    intro n hn
    have hn_nat : 2 ≤ n := (mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
    have hdiff_inv : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
      have := hn_pos.ne'; have := hn1_pos.ne'
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp; ring
    have hexp_eq : (1 - (t : ℝ)) = -(((t - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hdiff_inv, hexp_eq, Real.rpow_neg hn_pos.le, Real.rpow_natCast, ← mul_inv]
    refine (inv_le_inv₀ (pow_pos hn_pos _)
      (mul_pos (pow_pos (by norm_num) _) (mul_pos hn_pos hn1_pos))).mpr ?_
    rw [show (n : ℝ) ^ (t - 1) = (n : ℝ) ^ (t - 3) * (n : ℝ) ^ 2 by
      rw [← pow_add]; congr 1; omega]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn_nat) (t - 3))
      (by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_nat])
      (mul_pos hn_pos hn1_pos).le (pow_nonneg hn_pos.le _)
  have htel : ∑ n ∈ Icc 2 P, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ 1 := by
    by_cases hP : P < 2
    · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
    · have himg : Icc 2 P = (range (P - 1)).image (· + 2) := by
        ext n; simp only [mem_Icc, mem_image, mem_range]
        exact ⟨fun ⟨hn2, hnP⟩ ↦ ⟨n - 2, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
      rw [himg, sum_image (fun _ _ _ _ h ↦ by omega),
        show ∑ k ∈ range (P - 1), (((k + 2 - 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) =
          ∑ k ∈ range (P - 1), (((k + 1 : ℕ) : ℝ)⁻¹ - (((k + 1) + 1 : ℕ) : ℝ)⁻¹) from rfl,
        sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) (P - 1)]
      simp only [zero_add, Nat.cast_one, inv_one, sub_le_self_iff]; positivity
  calc ∑ p ∈ Nat.primesLE P, (p : ℝ) ^ (1 - (t : ℝ))
      ≤ ∑ n ∈ Icc 2 P, (n : ℝ) ^ (1 - (t : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (Nat.primesLE_eq_filter_Icc_two P ▸ filter_subset _ _)
          fun n _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
    _ ≤ ∑ n ∈ Icc 2 P, ((2 : ℝ) ^ (t - 3))⁻¹ * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := sum_le_sum hpt
    _ ≤ ((2 : ℝ) ^ (t - 3))⁻¹ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left htel (by positivity)).trans_eq (mul_one _)

private lemma tendsto_inv_two_pow_ceil_log_log :
    Tendsto (fun M : ℕ ↦ ((2 : ℝ) ^ (Nat.ceil (Real.log (Real.log (M : ℝ))) - 3))⁻¹)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  refine hpow.comp (tendsto_atTop_atTop.mpr fun B ↦
    ⟨Nat.ceil (Real.exp (Real.exp ((B + 3 : ℕ) : ℝ))) + 1, fun M hM ↦ ?_⟩)
  have hlog2 : ((B + 3 : ℕ) : ℝ) ≤ Nat.ceil (Real.log (Real.log (M : ℝ))) :=
    (Real.log_exp _).symm.trans_le
      ((Real.log_lt_log (Real.exp_pos _) (lt_log_of_ceil_exp_add_one_le hM)).le.trans
        (Nat.le_ceil _))
  have hB3 : B + 3 ≤ Nat.ceil (Real.log (Real.log (M : ℝ))) := by exact_mod_cast hlog2
  omega

/-! ### Main Effective Gap Theorem -/

private noncomputable def badCarryEff (η δ₀ : ℝ) (p M : ℕ) : Finset ℕ := by
  classical
  exact (Icc M (2 * M)).filter fun m ↦
    (carrySum p (digitDepthWith η p M) m : ℝ) < ((1 - δ₀) / 2) * (digitDepthWith η p M : ℝ)

private lemma mem_badCarryEff {η δ₀ : ℝ} {p M m : ℕ} :
    m ∈ badCarryEff η δ₀ p M ↔
      m ∈ Icc M (2 * M) ∧
        (carrySum p (digitDepthWith η p M) m : ℝ) <
          ((1 - δ₀) / 2) * (digitDepthWith η p M : ℝ) := by
  classical
  change m ∈ (Icc M (2 * M)).filter _ ↔ _
  exact mem_filter

private noncomputable def badSetEff (c cₚ η δ₀ : ℝ) (M : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊).biUnion fun p ↦
    badCarryEff η δ₀ p M ∪
      badSpikeSet p ⌊Real.exp (c * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊
        (Nat.ceil (Real.log (Real.log (M : ℝ)))) M

private lemma mem_badSetEff {c cₚ η δ₀ : ℝ} {M m : ℕ} :
    m ∈ badSetEff c cₚ η δ₀ M ↔
      ∃ p ∈ Nat.primesLE ⌊Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊,
        m ∈ badCarryEff η δ₀ p M ∨
          m ∈ badSpikeSet p ⌊Real.exp (c * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊
            (Nat.ceil (Real.log (Real.log (M : ℝ)))) M := by
  change m ∈ (Nat.primesLE _).biUnion _ ↔ _
  simp only [mem_biUnion, mem_union]

private lemma badCarryEff_card_le {p : ℕ} (hp : p.Prime) (η δ₀ : ℝ) (M : ℕ) :
    ((badCarryEff η δ₀ p M).card : ℝ) ≤
      (M + 1 : ℝ) * (uniformModMeasure p (digitDepthWith η p M) hp.pos).real
        {r : Fin (p ^ digitDepthWith η p M) |
          (carrySum p (digitDepthWith η p M) r.val : ℝ) ≤
            ((1 - δ₀) / 2) * (digitDepthWith η p M : ℝ)} +
        2 * (p : ℝ) ^ digitDepthWith η p M := by
  classical
  set L := digitDepthWith η p M; set Q := p ^ L
  have hQ_pos : 0 < Q := pow_pos hp.pos L
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  set S : Finset (ZMod Q) :=
    univ.filter fun r ↦ (carrySum p L r.val : ℝ) < ((1 - δ₀) / 2) * (L : ℝ)
  have hsub : badCarryEff η δ₀ p M ⊆ {m ∈ Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S} := fun m hm ↦ by
    obtain ⟨hmIcc, hlt⟩ := mem_badCarryEff.mp hm
    refine mem_filter.mpr ⟨hmIcc, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [ZMod.val_natCast, carrySum_mod_pow hp.two_le L m]; exact hlt
  set E : Set (Fin (p ^ L)) :=
    {r : Fin (p ^ L) | (carrySum p L r.val : ℝ) ≤ ((1 - δ₀) / 2) * (L : ℝ)}
  set sEvt : Finset (Fin (p ^ L)) := univ.filter fun r ↦ r ∈ E
  have hS_inj : S.card ≤ sEvt.card :=
    card_le_card_of_injOn (fun r : ZMod Q ↦ (⟨r.val, ZMod.val_lt r⟩ : Fin Q))
      (fun r hr ↦ by
        simp only [S, sEvt, E, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
        exact hr.le)
      fun _ _ _ _ h ↦ ZMod.val_injective Q (congrArg Fin.val h)
  have hS_le_Q : (S.card : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (by simpa [ZMod.card Q] using card_le_univ S : S.card ≤ Q)
  have hS_prob : (S.card : ℝ) / (Q : ℝ) ≤ (uniformModMeasure p L hp.pos).real E := by
    rw [uniformModMeasure_eq_uniformOn,
      show E = (sEvt : Set (Fin (p ^ L))) by ext r; simp [sEvt],
      uniformOn_univ_real_finset, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hS_inj) (Nat.cast_nonneg Q)
  calc ((badCarryEff η δ₀ p M).card : ℝ)
      ≤ ({m ∈ Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}.card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (S.card : ℝ) * ((M + 1 : ℝ) / (Q : ℝ) + 2) := card_Icc_mod_mem_le hQ_pos M S
    _ = (M + 1 : ℝ) * ((S.card : ℝ) / (Q : ℝ)) + 2 * (S.card : ℝ) := by ring
    _ ≤ (M + 1 : ℝ) * (uniformModMeasure p L hp.pos).real E + 2 * (Q : ℝ) := by gcongr
    _ = (M + 1 : ℝ) * (uniformModMeasure p L hp.pos).real E + 2 * (p : ℝ) ^ L := by
        simp only [Q, Nat.cast_pow]

private lemma choose_delta0_eps_eta {cₚ δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hrate : cₚ ^ 2 < rateI δ) :
    ∃ δ₀ ε η : ℝ,
      δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ δ₀ < δ ∧ 0 < ε ∧ ε < rateI δ₀ ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧
        cₚ ^ 2 < (1 - η) * (rateI δ₀ - ε) ∧ 1 - δ < (1 - η) * (1 - δ₀) := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (rateI_continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hrate))
  let δ₀ := max (δ / 2) (δ - r / 2)
  have hδ₀_lt : δ₀ < δ := max_lt (by linarith [hδ.1]) (by linarith)
  have hδ₀_mem : δ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by linarith [hδ.1]), hδ₀_lt.trans hδ.2⟩
  have hrate₀ : cₚ ^ 2 < rateI δ₀ := hr_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hδ₀_lt)]
    linarith [le_max_right (δ / 2) (δ - r / 2)]
  let ε := (rateI δ₀ - cₚ ^ 2) / 2
  have hr_gt : cₚ ^ 2 < rateI δ₀ - ε := by dsimp [ε]; linarith
  have hr_pos : 0 < rateI δ₀ - ε := (sq_nonneg cₚ).trans_lt hr_gt
  let a₁ := 1 - cₚ ^ 2 / (rateI δ₀ - ε)
  let a₂ := (δ - δ₀) / (1 - δ₀)
  have h1m0 : 0 < 1 - δ₀ := sub_pos.mpr hδ₀_mem.2
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; rw [sub_pos, div_lt_one hr_pos]; exact hr_gt
  have ha₂_pos : 0 < a₂ := div_pos (sub_pos.mpr hδ₀_lt) h1m0
  have ha₂_lt : a₂ < 1 := by dsimp [a₂]; rw [div_lt_one h1m0]; linarith [hδ.2]
  let η := (1 / 2 : ℝ) * min a₁ a₂
  refine ⟨δ₀, ε, η, hδ₀_mem, hδ₀_lt, by dsimp [ε]; linarith,
    by dsimp [ε]; linarith [sq_nonneg cₚ],
    ⟨mul_pos (by norm_num) (lt_min ha₁_pos ha₂_pos),
      by dsimp [η]; linarith [lt_of_le_of_lt (min_le_right a₁ a₂) ha₂_lt]⟩,
    (div_lt_iff₀ hr_pos).mp (by
      have hlt : η < a₁ := by dsimp [η]; linarith [lt_min ha₁_pos ha₂_pos, min_le_left a₁ a₂]
      dsimp [a₁] at hlt; linarith),
    (div_lt_iff₀ h1m0).mp (by
      have hlt : η < a₂ := by dsimp [η]; linarith [lt_min ha₁_pos ha₂_pos, min_le_right a₁ a₂]
      have h2 : a₂ = 1 - (1 - δ) / (1 - δ₀) := by dsimp [a₂]; field_simp; ring
      linarith)⟩

private lemma badCarry_fixed_prime_tendsto_zero {p : ℕ} (hp : p.Prime)
    {δ₀ η : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ ((badCarryEff η δ₀ p M).card : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
  obtain ⟨γ, C, hγ, hC, hbd⟩ := prob_carrySum_le_fixed_prime hp hδ₀
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  let r : ℝ := γ * (1 - η) / Real.log (p : ℝ)
  have hr_pos : 0 < r := div_pos (mul_pos hγ (sub_pos.mpr hη.2)) hlogp_pos
  let bound : ℕ → ℝ := fun M ↦
    2 * C * Real.exp γ * Real.exp (-r * Real.log (M : ℝ)) + 2 * Real.exp (-η * Real.log (M : ℝ))
  refine squeeze_zero'
    (Eventually.of_forall fun M ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    (show Tendsto bound atTop (𝓝 0) by
      simpa only [mul_zero, add_zero] using
        ((tendsto_exp_neg_mul_log_zero hr_pos).const_mul (2 * C * Real.exp γ)).add
          ((tendsto_exp_neg_mul_log_zero hη.1).const_mul 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (((tendsto_log_nat_atTop.const_mul_atTop (sub_pos.mpr hη.2)).atTop_div_const
      hlogp_pos).eventually_ge_atTop 1)
  refine eventually_atTop.mpr ⟨max 2 M₁, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := by have := (le_max_left _ _).trans hM; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hL1 : 1 ≤ digitDepthWith η p M := by
    rw [digitDepthWith_def]
    exact (Nat.le_floor_iff (by linarith [hM₁ M ((le_max_right _ _).trans hM)])).mpr
      (by simpa only [Nat.cast_one] using hM₁ M ((le_max_right _ _).trans hM))
  have hprob := hbd (digitDepthWith η p M) hL1
  have hpow := pow_digitDepthWith_le hη.2.le hp.two_le hM1
  have hL_gt : (1 - η) * Real.log (M : ℝ) / Real.log (p : ℝ) - 1 <
      (digitDepthWith η p M : ℝ) := by
    rw [digitDepthWith_def]
    linarith [Nat.lt_floor_add_one ((1 - η) * Real.log (M : ℝ) / Real.log (p : ℝ))]
  have hexp1 : Real.exp (-γ * (digitDepthWith η p M : ℝ)) ≤
      Real.exp γ * Real.exp (-r * Real.log (M : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hm := mul_le_mul_of_nonpos_left hL_gt.le (neg_nonpos.mpr hγ.le)
    have hr_eq : r * Real.log (M : ℝ) =
        γ * ((1 - η) * Real.log (M : ℝ) / Real.log (p : ℝ)) := by dsimp [r]; ring
    linarith
  have hM1_le : (M + 1 : ℝ) / (M : ℝ) ≤ 2 :=
    (div_le_iff₀ hM_pos).mpr (by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1])
  have hrpow_div : (M : ℝ) ^ (1 - η) / (M : ℝ) = Real.exp (-η * Real.log (M : ℝ)) := by
    rw [Real.rpow_def_of_pos hM_pos, ← Real.exp_log hM_pos, ← Real.exp_sub, Real.log_exp]
    congr 1; ring
  calc ((badCarryEff η δ₀ p M).card : ℝ) / (M : ℝ)
      ≤ ((M + 1 : ℝ) * (C * Real.exp (-γ * (digitDepthWith η p M : ℝ))) +
          2 * (p : ℝ) ^ digitDepthWith η p M) / (M : ℝ) := div_le_div_of_nonneg_right
        ((badCarryEff_card_le hp η δ₀ M).trans
          (add_le_add (mul_le_mul_of_nonneg_left hprob (Nat.cast_add_one_pos M).le) le_rfl))
        hM_pos.le
    _ = ((M + 1 : ℝ) / (M : ℝ)) * (C * Real.exp (-γ * (digitDepthWith η p M : ℝ))) +
          2 * ((p : ℝ) ^ digitDepthWith η p M / (M : ℝ)) := by ring
    _ ≤ 2 * (C * (Real.exp γ * Real.exp (-r * Real.log (M : ℝ)))) +
          2 * ((M : ℝ) ^ (1 - η) / (M : ℝ)) := by gcongr
    _ = bound M := by rw [hrpow_div]; dsimp [bound]; ring

private lemma badCarryEff_large_prime_card_le {r cₚ η δ₀ C₀ : ℝ} {p M : ℕ}
    (hr : 0 < r) (hcp : 0 < cₚ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hM2 : 2 ≤ M)
    (hp : p.Prime) (hL_gt : (1 - η) * Real.log (M : ℝ) /
      (cₚ * Real.sqrt (Real.log (2 * (M : ℝ)))) - 1 < (digitDepthWith η p M : ℝ))
    (hprob : (uniformModMeasure p (digitDepthWith η p M) hp.pos).real
      {m : Fin (p ^ digitDepthWith η p M) |
        (carrySum p (digitDepthWith η p M) m.val : ℝ) ≤
          ((1 - δ₀) / 2) * (digitDepthWith η p M : ℝ)} ≤
      C₀ * Real.exp (-r * (digitDepthWith η p M : ℝ))) :
    ((badCarryEff η δ₀ p M).card : ℝ) / (M : ℝ) ≤
      (2 * C₀ * Real.exp (r + (r * (1 - η) / cₚ) * Real.log 2) *
          Real.exp (-(r * (1 - η) / cₚ - cₚ) * Real.sqrt (Real.log (2 * (M : ℝ)))) +
        2 * Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ))) - η * Real.log (M : ℝ))) /
        Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ)))) := by
  set s₂ := Real.sqrt (Real.log (2 * (M : ℝ)))
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hs₂_ge1 : 1 ≤ s₂ := (Real.sqrt_one).symm ▸ Real.sqrt_le_sqrt
    ((Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos _)
      ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).le.trans
        (by exact_mod_cast (by omega : 4 ≤ 2 * M))))
  have hlogM_ge : s₂ - Real.log 2 ≤ Real.log (M : ℝ) / s₂ := by
    have hs₂_pos : 0 < s₂ := by linarith
    have hdiv_eq : Real.log (M : ℝ) / s₂ = s₂ - Real.log 2 / s₂ := by
      have hsq : s₂ * s₂ = Real.log (2 * (M : ℝ)) :=
        Real.mul_self_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M)))
      rw [Real.log_mul (by norm_num) hM_pos.ne'] at hsq; field_simp; linarith
    rw [hdiv_eq]; linarith [div_le_self (Real.log_pos one_lt_two).le hs₂_ge1]
  have hexp_unif : Real.exp (-r * (digitDepthWith η p M : ℝ)) ≤
      Real.exp (r + (r * (1 - η) / cₚ) * Real.log 2) *
        Real.exp (-(r * (1 - η) / cₚ - cₚ) * s₂) / Real.exp (cₚ * s₂) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h2 := mul_le_mul_of_nonneg_left hlogM_ge (div_nonneg (sub_nonneg.mpr hη.2.le) hcp.le)
    have hL_bd : (1 - η) / cₚ * (s₂ - Real.log 2) - 1 ≤ (digitDepthWith η p M : ℝ) := by
      linarith [show (1 - η) / cₚ * (Real.log (M : ℝ) / s₂) - 1 =
        (1 - η) * Real.log (M : ℝ) / (cₚ * s₂) - 1 by ring]
    have hmul := mul_le_mul_of_nonneg_left hL_bd hr.le
    linarith [show r + (r * (1 - η) / cₚ) * Real.log 2 + -(r * (1 - η) / cₚ - cₚ) * s₂ +
      -(cₚ * s₂) = -(r * ((1 - η) / cₚ * (s₂ - Real.log 2) - 1)) by ring]
  have hrpow_div : (M : ℝ) ^ (1 - η) / (M : ℝ) =
      Real.exp (cₚ * s₂ - η * Real.log (M : ℝ)) / Real.exp (cₚ * s₂) := by
    rw [Real.rpow_def_of_pos hM_pos, ← Real.exp_log hM_pos, ← Real.exp_sub, Real.log_exp,
      ← Real.exp_sub]; congr 1; ring
  have hM_div : (M + 1 : ℝ) / (M : ℝ) ≤ 2 :=
    (div_le_iff₀ hM_pos).mpr (by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1])
  have hpow := pow_digitDepthWith_le hη.2.le hp.two_le hM1
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    (MeasureTheory.measureReal_nonneg.trans hprob) (Real.exp_pos _)
  calc ((badCarryEff η δ₀ p M).card : ℝ) / (M : ℝ)
      ≤ ((M + 1 : ℝ) * (C₀ * Real.exp (-r * (digitDepthWith η p M : ℝ))) +
          2 * (p : ℝ) ^ digitDepthWith η p M) / (M : ℝ) := div_le_div_of_nonneg_right
        ((badCarryEff_card_le hp η δ₀ M).trans
          (add_le_add (mul_le_mul_of_nonneg_left hprob (Nat.cast_add_one_pos M).le) le_rfl))
        hM_pos.le
    _ = ((M + 1 : ℝ) / (M : ℝ)) * (C₀ * Real.exp (-r * (digitDepthWith η p M : ℝ))) +
          2 * ((p : ℝ) ^ digitDepthWith η p M / (M : ℝ)) := by ring
    _ ≤ 2 * (C₀ * (Real.exp (r + (r * (1 - η) / cₚ) * Real.log 2) *
          Real.exp (-(r * (1 - η) / cₚ - cₚ) * s₂) / Real.exp (cₚ * s₂))) +
          2 * ((M : ℝ) ^ (1 - η) / (M : ℝ)) := by gcongr
    _ = _ := by rw [hrpow_div]; ring

private lemma badSpike_sum_div_le {c cₚ : ℝ} {M K P t : ℕ} (hM : 1 ≤ M) (ht : 3 ≤ t)
    (hK : 1 ≤ K) (hK_le : (K : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log (2 * (M : ℝ)))))
    (hP_le : (P : ℝ) ≤ Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ)))))
    (hpi : ((Nat.primesLE P).card : ℝ) ≤ (P : ℝ)) :
    (∑ p ∈ Nat.primesLE P, ((badSpikeSet p K t M).card : ℝ)) / (M : ℝ) ≤
      2 * ((2 : ℝ) ^ (t - 3))⁻¹ +
        2 * Real.exp ((c + cₚ) * Real.sqrt (Real.log (2 * (M : ℝ))) - Real.log (M : ℝ)) := by
  set s₂ := Real.sqrt (Real.log (2 * (M : ℝ)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_div : (M + 1 : ℝ) / (M : ℝ) ≤ 2 :=
    (div_le_iff₀ hM_pos).mpr (by linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM])
  have hsum1 : ∑ p ∈ Nat.primesLE P, ((badSpikeSet p K t M).card : ℝ) ≤
      (M + 1 : ℝ) * ∑ p ∈ Nat.primesLE P, (p : ℝ) ^ (1 - (t : ℝ)) +
        2 * (K : ℝ) * ((Nat.primesLE P).card : ℝ) :=
    (sum_le_sum fun p hp ↦
      badSpikeSet_card_le_rpow (Nat.prime_of_mem_primesLE hp) hK t M).trans_eq
      (by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring)
  have hKP : (K : ℝ) * ((Nat.primesLE P).card : ℝ) ≤ Real.exp ((c + cₚ) * s₂) :=
    (mul_le_mul hK_le (hpi.trans hP_le) (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_mul])
  calc (∑ p ∈ Nat.primesLE P, ((badSpikeSet p K t M).card : ℝ)) / (M : ℝ)
      ≤ ((M + 1 : ℝ) * ((2 : ℝ) ^ (t - 3))⁻¹ + 2 * Real.exp ((c + cₚ) * s₂)) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by
          nlinarith [sum_primesLE_rpow_le (P := P) ht, show 0 ≤ (M + 1 : ℝ) by positivity])
          hM_pos.le
    _ = ((M + 1 : ℝ) / (M : ℝ)) * ((2 : ℝ) ^ (t - 3))⁻¹ +
          2 * (Real.exp ((c + cₚ) * s₂) / (M : ℝ)) := by ring
    _ ≤ 2 * ((2 : ℝ) ^ (t - 3))⁻¹ + 2 * Real.exp ((c + cₚ) * s₂ - Real.log (M : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log hM_pos]; gcongr

private lemma badSetEff_card_le_dyadic {c cₚ δ₀ ε η : ℝ} (hc : 0 < c) (hcp : 0 < cₚ)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε_lt : ε < rateI δ₀)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hmargin : cₚ ^ 2 < (1 - η) * (rateI δ₀ - ε)) :
    ∀ β : ℝ, 0 < β → ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ M : ℕ, M₀ ≤ M → ((badSetEff c cₚ η δ₀ M).card : ℝ) ≤ β * (M : ℝ) := by
  obtain ⟨p₀, C₀, _, hUnif⟩ := prob_carrySum_le_uniform hδ₀ hε
  let r : ℝ := rateI δ₀ - ε
  have hr_pos : 0 < r := sub_pos.mpr hε_lt
  let coeff : ℝ := r * (1 - η) / cₚ - cₚ
  have hcoeff_pos : 0 < coeff := by dsimp [coeff, r]; rw [sub_pos, lt_div_iff₀ hcp]; linarith
  let A_unif : ℝ := 2 * C₀ * Real.exp (r + (r * (1 - η) / cₚ) * Real.log 2)
  have hfin_lim : Tendsto
      (fun M : ℕ ↦ ∑ p ∈ Nat.primesLE p₀, ((badCarryEff η δ₀ p M).card : ℝ) / (M : ℝ))
      atTop (𝓝 0) := tendsto_sum_atTop_zero _ _ fun p hp ↦
    badCarry_fixed_prime_tendsto_zero (Nat.prime_of_mem_primesLE hp) hδ₀ hη
  have hunif_lim : Tendsto
      (fun M : ℕ ↦ A_unif * Real.exp (-coeff * Real.sqrt (Real.log (2 * (M : ℝ)))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (tendsto_sqrt_log_two_mul_atTop.const_mul_atTop hcoeff_pos))).const_mul A_unif
  have htot_lim := (((hfin_lim.add
    (by simpa only [mul_zero] using
      (tendsto_exp_linear_sqrt_sub_log_zero cₚ hη.1).const_mul 2)).add hunif_lim).add
    (by simpa only [mul_zero] using tendsto_inv_two_pow_ceil_log_log.const_mul 2)).add
    (by simpa only [one_mul, mul_zero] using
      (tendsto_exp_linear_sqrt_sub_log_zero (c + cₚ) zero_lt_one).const_mul 2)
  simp only [add_zero] at htot_lim
  intro β hβ
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htot_lim.eventually (Iio_mem_nhds hβ))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (tendsto_log_div_sqrt_log_two_mul_atTop.eventually_ge_atTop (cₚ / (1 - η)))
  refine ⟨max M₁ (max M₂ (max 2 (Nat.ceil (Real.exp (Real.exp 3)) + 1))), by omega, fun M hM ↦ ?_⟩
  obtain ⟨hM_M₁, hM_M₂, hM2, hM_exp3⟩ := by simpa only [max_le_iff] using hM
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have ht3 : 3 ≤ Nat.ceil (Real.log (Real.log (M : ℝ))) := by
    exact_mod_cast (Real.log_exp 3).symm.trans_le
      ((Real.log_lt_log (Real.exp_pos _) (lt_log_of_ceil_exp_add_one_le hM_exp3)).le.trans
        (Nat.le_ceil _))
  set s₂ := Real.sqrt (Real.log (2 * (M : ℝ))); set K := ⌊Real.exp (c * s₂)⌋₊
  set P := ⌊Real.exp (cₚ * s₂)⌋₊; set t := Nat.ceil (Real.log (Real.log (M : ℝ)))
  have hK1 : 1 ≤ K := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by simpa only [Nat.cast_one] using Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _)))
  have hP_le : (P : ℝ) ≤ Real.exp (cₚ * s₂) := Nat.floor_le (Real.exp_pos _).le
  have hK_le : (K : ℝ) ≤ Real.exp (c * s₂) := Nat.floor_le (Real.exp_pos _).le
  have hpi_le_P : ((Nat.primesLE P).card : ℝ) ≤ (P : ℝ) := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact_mod_cast (card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
  have hs₂_pos : 0 < s₂ :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * M)))
  have h1_le_quot : 1 ≤ (1 - η) * Real.log (M : ℝ) / (cₚ * s₂) := by
    have hmul : cₚ * s₂ ≤ (1 - η) * Real.log (M : ℝ) := by
      have h1 : cₚ / (1 - η) * s₂ ≤ Real.log (M : ℝ) := (le_div_iff₀ hs₂_pos).mp (hM₂ M hM_M₂)
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hη.2).le
      rwa [← mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr hη.2).ne'] at h2
    exact (one_le_div (mul_pos hcp hs₂_pos)).mpr hmul
  have hdepth_ge1 : ∀ p ∈ Nat.primesLE P, 1 ≤ digitDepthWith η p M ∧
      (1 - η) * Real.log (M : ℝ) / (cₚ * s₂) - 1 < (digitDepthWith η p M : ℝ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hlogp_le : Real.log (p : ℝ) ≤ cₚ * s₂ :=
      (Real.log_exp (cₚ * s₂)).symm ▸ Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos)
        ((by exact_mod_cast Nat.le_of_mem_primesLE hp : (p : ℝ) ≤ (P : ℝ)).trans hP_le)
    have hquot_ge : (1 - η) * Real.log (M : ℝ) / (cₚ * s₂) ≤
        (1 - η) * Real.log (M : ℝ) / Real.log (p : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hη.2.le)
        (Real.log_nonneg (by exact_mod_cast hM1))) hlogp_pos hlogp_le
    rw [digitDepthWith_def]
    exact ⟨(Nat.le_floor_iff (by linarith)).mpr
        (by simpa only [Nat.cast_one] using h1_le_quot.trans hquot_ge),
      by linarith [Nat.lt_floor_add_one ((1 - η) * Real.log (M : ℝ) / Real.log (p : ℝ))]⟩
  have hfin_sum :
      (∑ p ∈ (Nat.primesLE P).filter (· < p₀), ((badCarryEff η δ₀ p M).card : ℝ)) / (M : ℝ) ≤
        ∑ p ∈ Nat.primesLE p₀, ((badCarryEff η δ₀ p M).card : ℝ) / (M : ℝ) := by
    rw [sum_div]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(mem_filter.mp hp).2.le, Nat.prime_of_mem_primesLE (mem_filter.mp hp).1⟩)
      fun _ _ _ ↦ by positivity
  have hbig_sum :
      (∑ p ∈ (Nat.primesLE P).filter (p₀ ≤ ·), ((badCarryEff η δ₀ p M).card : ℝ)) / (M : ℝ) ≤
        2 * Real.exp (cₚ * s₂ - η * Real.log (M : ℝ)) + A_unif * Real.exp (-coeff * s₂) := by
    let B_unif : ℝ := (A_unif * Real.exp (-coeff * s₂) +
      2 * Real.exp (cₚ * s₂ - η * Real.log (M : ℝ))) / Real.exp (cₚ * s₂)
    rw [sum_div]
    refine (sum_le_sum fun p hp_mem ↦ badCarryEff_large_prime_card_le hr_pos hcp hη hM2
      (Nat.prime_of_mem_primesLE (mem_filter.mp hp_mem).1)
      (hdepth_ge1 p (mem_filter.mp hp_mem).1).2
      (hUnif p (Nat.prime_of_mem_primesLE (mem_filter.mp hp_mem).1)
        (mem_filter.mp hp_mem).2 _ (hdepth_ge1 p (mem_filter.mp hp_mem).1).1)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard_le_exp : (((Nat.primesLE P).filter (p₀ ≤ ·)).card : ℝ) ≤ Real.exp (cₚ * s₂) :=
      (by exact_mod_cast card_filter_le _ _ :
        (((Nat.primesLE P).filter (p₀ ≤ ·)).card : ℝ) ≤ ((Nat.primesLE P).card : ℝ)).trans
        (hpi_le_P.trans hP_le)
    have hB_nn : 0 ≤ B_unif := by dsimp [B_unif, A_unif]; positivity
    exact (mul_le_mul_of_nonneg_right hcard_le_exp hB_nn).trans_eq (by
      dsimp [B_unif]; have hexp_ne : Real.exp (cₚ * s₂) ≠ 0 := (Real.exp_pos _).ne'
      field_simp; ring)
  have hspike_sum := badSpike_sum_div_le hM1 ht3 hK1 hK_le hP_le hpi_le_P
  have hdiv_le : ((badSetEff c cₚ η δ₀ M).card : ℝ) / (M : ℝ) ≤
      (∑ p ∈ (Nat.primesLE P).filter (· < p₀), ((badCarryEff η δ₀ p M).card : ℝ)) / (M : ℝ) +
        (∑ p ∈ (Nat.primesLE P).filter (p₀ ≤ ·), ((badCarryEff η δ₀ p M).card : ℝ)) / (M : ℝ) +
        (∑ p ∈ Nat.primesLE P, ((badSpikeSet p K t M).card : ℝ)) / (M : ℝ) := by
    have h1 : (badSetEff c cₚ η δ₀ M).card ≤
        (∑ p ∈ Nat.primesLE P, (badCarryEff η δ₀ p M).card) +
        (∑ p ∈ Nat.primesLE P, (badSpikeSet p K t M).card) := card_biUnion_le.trans
      ((sum_le_sum fun p _ ↦ card_union_le _ _).trans_eq (sum_add_distrib))
    have hpart := sum_filter_add_sum_filter_not (Nat.primesLE P) (· < p₀)
      (fun p ↦ (badCarryEff η δ₀ p M).card)
    simp only [not_lt] at hpart
    have hbad_split : ((badSetEff c cₚ η δ₀ M).card : ℝ) ≤
        (∑ p ∈ (Nat.primesLE P).filter (· < p₀), ((badCarryEff η δ₀ p M).card : ℝ)) +
        (∑ p ∈ (Nat.primesLE P).filter (p₀ ≤ ·), ((badCarryEff η δ₀ p M).card : ℝ)) +
        (∑ p ∈ Nat.primesLE P, ((badSpikeSet p K t M).card : ℝ)) := by
      exact_mod_cast (by omega : (badSetEff c cₚ η δ₀ M).card ≤ _)
    simpa only [add_div] using div_le_div_of_nonneg_right hbad_split hM_pos.le
  dsimp only [s₂, t] at hbig_sum hspike_sum hdiv_le
  exact ((div_lt_iff₀ hM_pos).mp (lt_of_le_of_lt (by linarith) (hM₁ M hM_M₁))).le

private lemma log_eq_pow4_sqrt_sqrt {x R : ℝ} (hR : 0 ≤ R) (hx : R ^ 4 ≤ x) :
    R ≤ Real.sqrt (Real.sqrt x) ∧ x = (Real.sqrt (Real.sqrt x)) ^ 4 := by
  refine ⟨(Real.sqrt_sq hR).symm ▸ Real.sqrt_le_sqrt ((Real.sqrt_sq (sq_nonneg R)).symm ▸
    Real.sqrt_le_sqrt (by rw [show (R ^ 2) ^ 2 = R ^ 4 by ring]; exact hx)), ?_⟩
  rw [show (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ((pow_nonneg hR 4).trans hx)]

private lemma good_mem_small_prime {c cₚ δ δ₀ η R : ℝ} {M m k p K t L : ℕ}
    (hccp : c < cₚ) (hcp1 : cₚ < 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmargin2 : 1 - δ < (1 - η) * (1 - δ₀))
    (hR1 : 1 ≤ R) (hRC : 14 / (((1 - η) * (1 - δ₀) - (1 - δ)) / 2) ≤ R)
    (hM2 : 2 ≤ M) (hm2 : 2 ≤ m) (hm2M : m ≤ 2 * M) (hlogM_ge : R ^ 4 ≤ Real.log (M : ℝ))
    (ht : (t : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (Real.log (M : ℝ))) + 1)
    (hlogp_pos : 0 < Real.log (p : ℝ))
    (hlogp_le : Real.log (p : ℝ) ≤ cₚ * Real.sqrt (Real.log (2 * (M : ℝ))))
    (hL_lb : (1 - η) * Real.log (M : ℝ) - Real.log (p : ℝ) ≤ (L : ℝ) * Real.log (p : ℝ))
    (hJ_ub : (spikeRadius p K : ℝ) * Real.log (p : ℝ) ≤ c * Real.sqrt (Real.log (2 * (M : ℝ))))
    (hkappa : ((1 - δ₀) / 2) * (L : ℝ) ≤ (kappa p m : ℝ))
    (hchoose : (((m + k).choose m).factorization p : ℝ) ≤ (spikeRadius p K : ℝ) + (t : ℝ)) :
    ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ)) ≤
      (kappa p m : ℝ) - (((m + k).choose m).factorization p : ℝ) := by
  let γ₂ : ℝ := ((1 - η) * (1 - δ₀) - (1 - δ)) / 2
  have hγ₂_pos : 0 < γ₂ := by dsimp [γ₂]; linarith
  set s := Real.sqrt (Real.sqrt (Real.log (M : ℝ)))
  have hR_pos : 0 < R := by linarith
  obtain ⟨hs_ge_R, hs4⟩ := log_eq_pow4_sqrt_sqrt hR_pos.le hlogM_ge
  set s₂ := Real.sqrt (Real.log (2 * (M : ℝ)))
  have hs2_le : s₂ ≤ 2 * s ^ 2 := (sqrt_log_two_mul_le_two_mul_sqrt_log hM2).trans_eq
    (by rw [Real.sq_sqrt (Real.sqrt_nonneg _)])
  have hs2_le_s3 : s₂ ≤ 2 * s ^ 3 := hs2_le.trans (by nlinarith [hR1.trans hs_ge_R])
  have he1 : (c + (1 + (1 - δ₀) / 2) * cₚ) * s₂ ≤ 5 * s ^ 3 :=
    (mul_le_mul_of_nonneg_right (by nlinarith [hδ₀.1, hδ₀.2] :
      c + (1 + (1 - δ₀) / 2) * cₚ ≤ 5 / 2) (Real.sqrt_nonneg _)).trans (by linarith)
  have he2 : (4 * s) * (cₚ * s₂) ≤ 8 * s ^ 3 :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcp1.le
      (Real.sqrt_nonneg _)).trans (by linarith : 1 * s₂ ≤ 2 * s ^ 2)) (by linarith)).trans_eq
      (by ring)
  have he3 : ((1 - δ) / 2) * Real.log 2 ≤ s ^ 3 :=
    (by nlinarith [hδ.1, hδ.2, Real.log_two_lt_d9] : ((1 - δ) / 2) * Real.log 2 ≤ 1).trans
      (one_le_pow₀ (hR1.trans hs_ge_R))
  have hγ₂_bd : 14 * s ^ 3 ≤ γ₂ * Real.log (M : ℝ) := by
    have hC_le : 14 ≤ γ₂ * s := by linarith [(div_le_iff₀ hγ₂_pos).mp (hRC.trans hs_ge_R)]
    rw [hs4]
    exact (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (by linarith) 3)).trans_eq (by ring)
  have hlogm_ub : Real.log (m : ℝ) ≤ Real.log (M : ℝ) + Real.log 2 := by
    rw [add_comm, ← Real.log_mul (by norm_num) (Nat.cast_pos.mpr (by omega : 0 < M)).ne']
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm2M)
  have hL1 := mul_le_mul_of_nonneg_left hL_lb (by linarith [hδ₀.2] : 0 ≤ (1 - δ₀) / 2)
  have htp := mul_le_mul ht hlogp_le hlogp_pos.le (by linarith)
  have hmp := mul_le_mul_of_nonneg_left hlogm_ub (by linarith [hδ.2] : 0 ≤ (1 - δ) / 2)
  have hp0 := mul_le_mul_of_nonneg_left hlogp_le (by linarith [hδ₀.2] : 0 ≤ (1 - δ₀) / 2)
  have hexp : (((1 - δ₀) / 2) * (L : ℝ) - ((spikeRadius p K : ℝ) + (t : ℝ)) -
      ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ))) * Real.log (p : ℝ) =
      ((1 - δ₀) / 2) * ((L : ℝ) * Real.log (p : ℝ)) - (spikeRadius p K : ℝ) * Real.log (p : ℝ) -
        (t : ℝ) * Real.log (p : ℝ) - ((1 - δ) / 2) * Real.log (m : ℝ) := by
    have := hlogp_pos.ne'; field_simp; ring
  have hmul_pos : 0 ≤ ((kappa p m : ℝ) - (((m + k).choose m).factorization p : ℝ) -
      ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ))) * Real.log (p : ℝ) :=
    le_trans (by rw [hexp]; dsimp [γ₂] at hγ₂_bd; linarith)
      (mul_le_mul_of_nonneg_right (by linarith) hlogp_pos.le)
  linarith [nonneg_of_mul_nonneg_left hmul_pos hlogp_pos]

private lemma good_mem_of_notMem_badSetEff {c cₚ δ δ₀ η : ℝ} (hc : 0 < c) (hccp : c < cₚ)
    (hcp1 : cₚ < 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmargin2 : 1 - δ < (1 - η) * (1 - δ₀)) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ m ∈ Icc M (2 * M),
      m ∉ badSetEff c cₚ η δ₀ M →
      ∀ k ≤ ⌊Real.exp (c * Real.sqrt (Real.log (m : ℝ)))⌋₊, ∀ p : ℕ, p.Prime →
        (kappa p m : ℝ) - (((m + k).choose m).factorization p : ℝ) ≥
          ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ)) *
            (if p ≤ ⌊Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))⌋₊ then 1 else 0) := by
  let γ₂ : ℝ := ((1 - η) * (1 - δ₀) - (1 - δ)) / 2
  let R : ℝ := max 1 (max (Real.log 2 / (cₚ - c)) (14 / γ₂))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨max 2 (Nat.ceil (Real.exp (R ^ 4)) + 1), le_max_left _ _,
    fun M hM m hmIcc hm_not k hk p hp ↦ ?_⟩
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  obtain ⟨hMm, hm2M⟩ := mem_Icc.mp hmIcc
  have hm2 : 2 ≤ m := hM2.trans hMm
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_ge : R ^ 4 ≤ Real.log (M : ℝ) :=
    (lt_log_of_ceil_exp_add_one_le ((le_max_right _ _).trans hM)).le
  have hlogm_ge : R ^ 4 ≤ Real.log (m : ℝ) :=
    hlogM_ge.trans (Real.log_le_log hM_pos (by exact_mod_cast hMm))
  by_cases hp_cut : p ≤ ⌊Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))⌋₊
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp_cut hn), mul_one]
    have hsqrt_le : Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (Real.log (2 * (M : ℝ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm2M))
    set K := ⌊Real.exp (c * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊
    set t := Nat.ceil (Real.log (Real.log (M : ℝ)))
    have hk_le_K : k ≤ K := hk.trans (Nat.floor_mono
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le hc.le)))
    have hp_le_P : p ≤ ⌊Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊ :=
      hp_cut.trans (Nat.floor_mono
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le (hc.trans hccp).le)))
    have hp_mem : p ∈ Nat.primesLE ⌊Real.exp (cₚ * Real.sqrt (Real.log (2 * (M : ℝ))))⌋₊ :=
      Nat.mem_primesLE.mpr ⟨hp_le_P, hp⟩
    have hcarry_ge : ((1 - δ₀) / 2) * (digitDepthWith η p M : ℝ) ≤
        (carrySum p (digitDepthWith η p M) m : ℝ) := by_contra fun hlt ↦
      hm_not (mem_badSetEff.mpr ⟨p, hp_mem, Or.inl (mem_badCarryEff.mpr ⟨hmIcc, not_le.mp hlt⟩)⟩)
    have hkappa_ge : ((1 - δ₀) / 2) * (digitDepthWith η p M : ℝ) ≤ (kappa p m : ℝ) :=
      hcarry_ge.trans <| Nat.cast_le.mpr <|
        (carrySum_le_radixCarry hp.two_le _ m).trans_eq (kappa_eq_radixCarry hp m).symm
    have hspike_lt : maxIntervalVal p m K < spikeRadius p K + t := by_contra fun hge ↦
      hm_not (mem_badSetEff.mpr ⟨p, hp_mem, Or.inr (mem_badSpikeSet.mpr ⟨hmIcc, not_lt.mp hge⟩)⟩)
    have hchoose_le : (((m + k).choose m).factorization p : ℝ) ≤
        (spikeRadius p K : ℝ) + (t : ℝ) := by
      exact_mod_cast ((choose_factorization_le_maxIntervalVal hp m k).trans
        (maxIntervalVal_mono_right hk_le_K)).trans hspike_lt.le
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlogp_le : Real.log (p : ℝ) ≤ cₚ * Real.sqrt (Real.log (2 * (M : ℝ))) :=
      (Real.log_le_log (Nat.cast_pos.mpr hp.pos) ((by exact_mod_cast hp_le_P : (p : ℝ) ≤ _).trans
        (Nat.floor_le (Real.exp_pos _).le))).trans_eq (Real.log_exp _)
    have hL_lb : (1 - η) * Real.log (M : ℝ) - Real.log (p : ℝ) ≤
        (digitDepthWith η p M : ℝ) * Real.log (p : ℝ) := by
      rw [digitDepthWith_def]
      have hmul := mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one ((1 - η) * Real.log (M : ℝ) / Real.log (p : ℝ))).le hlogp_pos.le
      have hne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
      field_simp at hmul ⊢; linarith
    have hK_pos : 1 ≤ K := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
      (by simpa only [Nat.cast_one] using Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _)))
    have hJ_ub : (spikeRadius p K : ℝ) * Real.log (p : ℝ) ≤
        c * Real.sqrt (Real.log (2 * (M : ℝ))) := by
      rw [spikeRadius_def, ← Real.log_pow]
      have hpow_le : (p : ℝ) ^ Nat.log p K ≤ (K : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self p (by omega : K ≠ 0)
      exact (Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) hpow_le).trans
        ((Real.log_le_log (Nat.cast_pos.mpr hK_pos) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
          (Real.log_exp _))
    set s := Real.sqrt (Real.sqrt (Real.log (M : ℝ)))
    obtain ⟨hs_ge_R, hs4⟩ := log_eq_pow4_sqrt_sqrt hR_pos.le hlogM_ge
    have ht_le : (t : ℝ) ≤ 4 * s + 1 := by
      have hloglog : Real.log (Real.log (M : ℝ)) ≤ 4 * s := by
        rw [hs4, Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < s)]
      linarith [Nat.ceil_lt_add_one (Real.log_nonneg (hs4 ▸ one_le_pow₀ (by linarith)))]
    exact good_mem_small_prime hccp hcp1 hδ hδ₀ hmargin2 hR_ge1
      ((le_max_right _ _).trans (le_max_right _ _)) hM2 hm2 hm2M hlogM_ge ht_le hlogp_pos
      hlogp_le hL_lb hJ_ub hkappa_ge hchoose_le
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_cut), mul_zero]; push Not at hp_cut
    have hP_lt : Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ))) < (p : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))),
        (by exact_mod_cast hp_cut :
          (⌊Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))⌋₊ : ℝ) + 1 ≤ p)]
    have hsqrt_ge : Real.log 2 / (cₚ - c) ≤ Real.sqrt (Real.log (m : ℝ)) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans <| (by nlinarith : R ≤ R ^ 2).trans <|
        (Real.sqrt_sq (sq_nonneg R)).symm ▸ Real.sqrt_le_sqrt
          (by rw [show (R ^ 2) ^ 2 = R ^ 4 by ring]; exact hlogm_ge)
    have h2k_lt_p : 2 * k < p := by
      have hlog2_le : Real.log 2 ≤ (cₚ - c) * Real.sqrt (Real.log (m : ℝ)) :=
        ((div_le_iff₀ (sub_pos.mpr hccp)).mp hsqrt_ge).trans_eq (mul_comm _ _)
      have h2k_le : ((2 * k : ℕ) : ℝ) ≤ Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ))) := by
        push_cast
        calc 2 * (k : ℝ) ≤ 2 * Real.exp (c * Real.sqrt (Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_left ((by exact_mod_cast hk : (k : ℝ) ≤ _).trans
                (Nat.floor_le (Real.exp_pos _).le)) (by norm_num)
          _ = Real.exp (Real.log 2 + c * Real.sqrt (Real.log (m : ℝ))) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
          _ ≤ Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      exact_mod_cast h2k_le.trans_lt hP_lt
    linarith [show (((m + k).choose m).factorization p : ℝ) ≤ (kappa p m : ℝ) from
      Nat.cast_le.mpr ((choose_factorization_le_maxIntervalVal hp m k).trans
        (large_prime_kappa_ge hp h2k_lt_p).1)]

/-- **General gap with a wider prime range**: for `0 < c < cₚ < √(log 2)`
and `δ ∈ (0, 1)` with `cₚ ^ 2 < rateI δ`, the set of natural numbers `m` satisfying the lower
bound `kappa p m - v_p((m + k).choose m) ≥ ((1 - δ) / 2) * (log m / log p)` for all
`k ≤ ⌊exp (c √(log m))⌋₊` and all primes `p ≤ ⌊exp (cₚ √(log m))⌋₊` (and `≥ 0` for larger
primes) has asymptotic density `1`. -/
theorem general_gap_wider_primes {c cₚ δ : ℝ} (hc : 0 < c) (hccp : c < cₚ)
    (hcp : cₚ < Real.sqrt (Real.log 2)) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hrate : cₚ ^ 2 < rateI δ) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | ∀ k ≤ ⌊Real.exp (c * Real.sqrt (Real.log m))⌋₊,
        ∀ p : ℕ, p.Prime →
          (kappa p m : ℝ) - (((m + k).choose m).factorization p : ℝ) ≥
            ((1 - δ) / 2) * (Real.log m / Real.log p) *
              (if p ≤ ⌊Real.exp (cₚ * Real.sqrt (Real.log m))⌋₊ then 1 else 0)}
      1 := by
  have hcp1 : cₚ < 1 :=
    hcp.trans_le (Real.sqrt_le_one.mpr (Real.log_two_lt_d9.le.trans (by norm_num)))
  obtain ⟨δ₀, ε, η, hδ₀, _, hε_pos, hε_lt, hη, hmargin1, hmargin2⟩ :=
    choose_delta0_eps_eta hδ hrate
  obtain ⟨M₁, _, hgood⟩ := good_mem_of_notMem_badSetEff hc hccp hcp1 hδ hδ₀ hmargin2
  have hbad := badSetEff_card_le_dyadic hc (hc.trans hccp) hδ₀ hε_pos hε_lt hη hmargin1
  refine hasAsymptoticDensity_one_of_dyadic fun β hβ ↦ ?_
  obtain ⟨M₂, _, hM₂⟩ := hbad β hβ
  refine ⟨max M₁ M₂, le_trans (by omega : 1 ≤ M₁) (le_max_left _ _),
    badSetEff c cₚ η δ₀, fun M hM ↦ ⟨fun m hmIcc hm_not ↦ ?_,
      hM₂ M ((le_max_right _ _).trans hM)⟩⟩
  by_contra hm_bad; exact hm_not (hgood M ((le_max_left _ _).trans hM) m hmIcc hm_bad)

/-! ### Main General Gap Theorem and Pomerance-Threshold Corollaries -/

private lemma exists_delta_of_sq_lt_log_two {cₚ : ℝ} (hcp : cₚ ^ 2 < Real.log 2) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, cₚ ^ 2 < rateI δ := by
  obtain ⟨δ, h1, h2⟩ := ((tendsto_rateI_nhdsWithin_one.eventually (Ioi_mem_nhds hcp)).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨δ, h2, h1⟩

private lemma gap_rhs_nonneg {δ : ℝ} (hδ : δ < 1) {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (P : ℕ) :
    0 ≤ ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ)) *
      (if p ≤ P then (1 : ℝ) else 0) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hm)
  have hp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  split_ifs <;> positivity

/-- **General valuation gap**: there exist absolute constants
`c₁, c₂ > 0` such that on a set of natural numbers `m` of asymptotic density `1`,
`kappa p m - v_p((m + k).choose m) ≥ c₂ * (log m / log p) * [p ≤ 2 * k]` for all
`k ≤ ⌊exp (c₁ √(log m))⌋₊` and all primes `p`. -/
theorem general_gap :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ProbabilityTheory.HasAsymptoticDensity
        {m : ℕ | ∀ k ≤ ⌊Real.exp (c₁ * Real.sqrt (Real.log m))⌋₊,
          ∀ p : ℕ, p.Prime →
            (kappa p m : ℝ) - (((m + k).choose m).factorization p : ℝ) ≥
              c₂ * (Real.log m / Real.log p) * (if p ≤ 2 * k then 1 else 0)}
        1 := by
  have hquarter : ((1 / 2 : ℝ) ^ 2) < Real.log 2 :=
    (by norm_num : ((1 / 2 : ℝ) ^ 2) < 0.6931471803).trans Real.log_two_gt_d9
  obtain ⟨δ, hδ, hrate⟩ := exists_delta_of_sq_lt_log_two hquarter
  refine ⟨1 / 4, by norm_num, (1 - δ) / 2, by linarith [hδ.2], ?_⟩
  have hwide := general_gap_wider_primes (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (Real.lt_sqrt_of_sq_lt hquarter) hδ hrate
  refine hasAsymptoticDensity_one_of_eventually_subset
    (max 2 (Nat.ceil (Real.exp ((4 * Real.log 2) ^ 2)) + 1)) hwide fun m hm hm_in k hk p hp ↦ ?_
  have hwide_k := hm_in k hk p hp
  by_cases hp2k : p ≤ 2 * k
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp2k hn), mul_one]
    have hsqrt_ge : 4 * Real.log 2 ≤ Real.sqrt (Real.log (m : ℝ)) :=
      (Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.log_pos one_lt_two).le)).symm ▸
        Real.sqrt_le_sqrt (lt_log_of_ceil_exp_add_one_le ((le_max_right _ _).trans hm)).le
    have hp_cut : p ≤ ⌊Real.exp ((1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)))⌋₊ := by
      refine (Nat.le_floor_iff (Real.exp_pos _).le).mpr ?_
      calc (p : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hp2k
        _ ≤ 2 * Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log (m : ℝ))) :=
            mul_le_mul_of_nonneg_left ((by exact_mod_cast hk : (k : ℝ) ≤ _).trans
              (Nat.floor_le (Real.exp_pos _).le)) (by norm_num)
        _ = Real.exp (Real.log 2 + (1 / 4 : ℝ) * Real.sqrt (Real.log (m : ℝ))) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
    rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hp_cut hn), mul_one] at hwide_k
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2k), mul_zero]
    linarith [gap_rhs_nonneg hδ.2 ((le_max_left _ _).trans hm) hp
      ⌊Real.exp ((1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)))⌋₊]

private lemma hasAsymptoticDensity_choose_dvd_central_binom_pos {c : ℝ}
    (hc_pos : 0 < c) (hc : c < Real.sqrt (Real.log 2)) :
    HasAsymptoticDensity
      {m : ℕ | ∀ k ≤ ⌊Real.exp (c * Real.sqrt (Real.log m))⌋₊,
        (m + k).choose m ∣ (2 * m).choose m}
      1 := by
  let cₚ : ℝ := (c + Real.sqrt (Real.log 2)) / 2
  have hcp : cₚ < Real.sqrt (Real.log 2) := by dsimp [cₚ]; linarith
  have hcp_sq : cₚ ^ 2 < Real.log 2 := (Real.sq_sqrt (Real.log_pos one_lt_two).le) ▸
    sq_lt_sq' (by dsimp [cₚ]; linarith [Real.sqrt_pos.mpr (Real.log_pos one_lt_two)]) hcp
  obtain ⟨δ, hδ, hrate⟩ := exists_delta_of_sq_lt_log_two hcp_sq
  have hwide := general_gap_wider_primes hc_pos (by dsimp [cₚ]; linarith) hcp hδ hrate
  refine hasAsymptoticDensity_one_of_eventually_subset 2 hwide fun m hm2 hm_in k hk ↦ ?_
  refine (Nat.factorization_prime_le_iff_dvd (Nat.choose_ne_zero (Nat.le_add_right m k))
    (Nat.choose_ne_zero (by omega : m ≤ 2 * m))).mp fun p hp ↦ ?_
  simpa only [kappa_def] using (Nat.cast_le (α := ℝ)).mp (by
    linarith [hm_in k hk p hp,
      gap_rhs_nonneg hδ.2 hm2 hp ⌊Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))⌋₊] :
    (((m + k).choose m).factorization p : ℝ) ≤ (kappa p m : ℝ))

/-- **Pomerance-threshold binomial divisibility**: for every
`c < √(log 2)`, the divisibility `(m + k).choose m ∣ (2 * m).choose m` holds for all
`k ≤ ⌊exp (c √(log m))⌋₊` on a set of natural numbers `m` of asymptotic density `1`. -/
theorem hasAsymptoticDensity_choose_dvd_central_binom {c : ℝ}
    (hc : c < Real.sqrt (Real.log 2)) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | ∀ k ≤ ⌊Real.exp (c * Real.sqrt (Real.log m))⌋₊,
        (m + k).choose m ∣ (2 * m).choose m}
      1 := by
  by_cases hc_pos : 0 < c
  · exact hasAsymptoticDensity_choose_dvd_central_binom_pos hc_pos hc
  · push Not at hc_pos
    let c₀ : ℝ := Real.sqrt (Real.log 2) / 4
    have hbase := hasAsymptoticDensity_choose_dvd_central_binom_pos (c := c₀)
      (by dsimp [c₀]; positivity)
      (by dsimp [c₀]; linarith [Real.sqrt_pos.mpr (Real.log_pos one_lt_two)])
    refine hasAsymptoticDensity_one_of_eventually_subset 0 hbase fun m _ hm_in k hk ↦
      hm_in k (hk.trans (Nat.floor_mono (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hc_pos.trans (by dsimp [c₀]; positivity))
          (Real.sqrt_nonneg _)))))

private lemma hasAsymptoticDensity_prod_Icc_dvd_central_binom_pos {c : ℝ}
    (hc_pos : 0 < c) (hc : c < 1 / (2 * Real.log 2)) :
    HasAsymptoticDensity
      {m : ℕ | ∀ k ≤ ⌊c * Real.log m⌋₊,
        ∏ i ∈ Icc 1 k, (m + i) ∣ (2 * m).choose m}
      1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δ : ℝ := (1 - 2 * c * Real.log 2) / 2
  have h2c : 2 * c * Real.log 2 < 1 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp hc]
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [δ]; linarith, by dsimp [δ]; have := mul_pos hc_pos hlog2_pos; linarith⟩
  let cₚ : ℝ := min (Real.sqrt (rateI δ) / 2) (Real.sqrt (Real.log 2) / 2)
  let c₁ : ℝ := cₚ / 2
  have hrate_pos : 0 < rateI δ := rateI_pos hδ
  have hcp_pos : 0 < cₚ := lt_min (by positivity) (by positivity)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hcp_lt : cₚ < Real.sqrt (Real.log 2) :=
    (min_le_right _ _).trans_lt (half_lt_self (Real.sqrt_pos.mpr hlog2_pos))
  have hrate : cₚ ^ 2 < rateI δ :=
    (pow_le_pow_left₀ hcp_pos.le (min_le_left _ _) 2).trans_lt
      (by rw [div_pow, Real.sq_sqrt hrate_pos.le]; linarith)
  have hwide := general_gap_wider_primes hc₁_pos (by dsimp [c₁]; linarith) hcp_lt hδ hrate
  let R : ℝ := 27 * c / c₁ ^ 3
  refine hasAsymptoticDensity_one_of_eventually_subset
    (max 2 (Nat.ceil (Real.exp (R ^ 2)) + 1)) hwide fun m hm hm_in k hk ↦ ?_
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hsqrt_ge : R ≤ Real.sqrt (Real.log (m : ℝ)) :=
    (Real.sqrt_sq (show 0 ≤ R by dsimp [R]; positivity)).symm ▸
      Real.sqrt_le_sqrt (lt_log_of_ceil_exp_add_one_le ((le_max_right _ _).trans hm)).le
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hm2)
  have hclog_le_exp : c * Real.log (m : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (m : ℝ))) := by
    set s := Real.sqrt (Real.log (m : ℝ)); set u := c₁ * s
    have hu_nn : 0 ≤ u := mul_nonneg hc₁_pos.le (Real.sqrt_nonneg _)
    have hpow3 : (u / 3) ^ 3 ≤ Real.exp u :=
      (pow_le_pow_left₀ (by linarith) (by linarith : u / 3 ≤ u / 3 + 1) 3).trans <|
        (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (u / 3)) 3).trans_eq <| by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hR_mul : 27 * c ≤ c₁ ^ 3 * s := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_ge (pow_nonneg hc₁_pos.le 3)
      have hne : c₁ ^ 3 ≠ 0 := (pow_pos hc₁_pos 3).ne'
      dsimp [R] at h1; field_simp at h1; linarith
    calc c * Real.log (m : ℝ) = (27 * c) * Real.log (m : ℝ) / 27 := by ring
      _ ≤ (c₁ ^ 3 * s) * s ^ 2 / 27 := by rw [← Real.sq_sqrt hlogm_nn]; gcongr
      _ = (u / 3) ^ 3 := by dsimp [u]; ring
      _ ≤ Real.exp u := hpow3
  have hk_real : (k : ℝ) ≤ c * Real.log (m : ℝ) :=
    (by exact_mod_cast hk : (k : ℝ) ≤ _).trans (Nat.floor_le (mul_nonneg hc_pos.le hlogm_nn))
  have hk_le_K : k ≤ ⌊Real.exp (c₁ * Real.sqrt (Real.log (m : ℝ)))⌋₊ :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr (hk_real.trans hclog_le_exp)
  have hprod_ne : ∏ i ∈ Icc 1 k, (m + i) ≠ 0 := by rw [prod_ne_zero_iff]; intro i _; omega
  refine (Nat.factorization_prime_le_iff_dvd hprod_ne
    (Nat.choose_ne_zero (by omega : m ≤ 2 * m))).mp fun p hp ↦ ?_
  rw [show (∏ i ∈ Icc 1 k, (m + i)).factorization p =
      ((m + k).choose m).factorization p + (k !).factorization p by
    rw [← intervalProdVal_def, ← choose_factorization_add_factorial p m k, Nat.choose_symm_add]]
  have hgap := hm_in k hk_le_K p hp
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  by_cases hpk : p ≤ k
  · have hp_cut : p ≤ ⌊Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))⌋₊ :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr <|
        (by exact_mod_cast hpk : (p : ℝ) ≤ (k : ℝ)).trans <|
          (hk_real.trans hclog_le_exp).trans <| Real.exp_le_exp.mpr <|
            mul_le_mul_of_nonneg_right (by dsimp [c₁]; linarith) (Real.sqrt_nonneg _)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp_cut hn), mul_one] at hgap
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 :=
      sub_pos.mpr (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
    have hp_cast_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hfac_div : ((k !).factorization p : ℝ) ≤ c * Real.log (m : ℝ) / ((p : ℝ) - 1) := by
      refine (le_div_iff₀ hp1_pos).mpr (le_trans ?_ hk_real)
      rw [mul_comm, ← hp_cast_sub]
      exact_mod_cast Nat.sub_one_mul_factorization_factorial hp ▸ Nat.sub_le k _
    have hlogp_le : Real.log (p : ℝ) ≤ ((p : ℝ) - 1) * Real.log 2 :=
      (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (by
        have := Nat.lt_two_pow_self (n := p - 1)
        exact_mod_cast (by omega : p ≤ 2 ^ (p - 1)) : (p : ℝ) ≤ (2 : ℝ) ^ (p - 1))).trans_eq
        (by rw [Real.log_pow, hp_cast_sub])
    have hfac_le_gap : c * Real.log (m : ℝ) / ((p : ℝ) - 1) ≤
        ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ)) := by
      have h1 : c / ((p : ℝ) - 1) ≤ (1 - δ) / (2 * ((p : ℝ) - 1) * Real.log 2) := by
        have hdiv := div_le_div_of_nonneg_right (show c ≤ (1 - δ) / (2 * Real.log 2) by
          dsimp [δ]; rw [le_div_iff₀ (by positivity)]
          linarith [show c * (2 * Real.log 2) = 2 * c * Real.log 2 by ring]) hp1_pos.le
        rwa [div_div, mul_right_comm 2 (Real.log 2) ((p : ℝ) - 1)] at hdiv
      have h2 : (1 - δ) / (2 * ((p : ℝ) - 1) * Real.log 2) ≤
          (1 - δ) / (2 * Real.log (p : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith [hδ.2]) (by positivity) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right (h1.trans h2) hlogm_nn
      linarith [show c * Real.log (m : ℝ) / ((p : ℝ) - 1) =
          c / ((p : ℝ) - 1) * Real.log (m : ℝ) by ring,
        show (1 - δ) / (2 * Real.log (p : ℝ)) * Real.log (m : ℝ) =
          ((1 - δ) / 2) * (Real.log (m : ℝ) / Real.log (p : ℝ)) by ring]
    simpa only [kappa_def] using (by
      exact_mod_cast (by linarith [hfac_div.trans hfac_le_gap] :
        (((m + k).choose m).factorization p : ℝ) + ((k !).factorization p : ℝ) ≤
          (kappa p m : ℝ)) :
      ((m + k).choose m).factorization p + (k !).factorization p ≤ kappa p m)
  · have hfac0 : (k !).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      absurd ((Nat.Prime.dvd_factorial hp).mp hd) hpk
    rw [hfac0, add_zero]
    simpa only [kappa_def] using (Nat.cast_le (α := ℝ)).mp (by
      linarith [gap_rhs_nonneg hδ.2 hm2 hp
        ⌊Real.exp (cₚ * Real.sqrt (Real.log (m : ℝ)))⌋₊] :
      (((m + k).choose m).factorization p : ℝ) ≤ (kappa p m : ℝ))

/-- **Pomerance-threshold interval-product divisibility**: for every
`c < 1 / (2 * log 2)`, the divisibility `∏ i ∈ Icc 1 k, (m + i) ∣ (2 * m).choose m` holds for
all `k ≤ ⌊c * log m⌋₊` on a set of natural numbers `m` of asymptotic density `1`. -/
theorem hasAsymptoticDensity_prod_Icc_dvd_central_binom {c : ℝ}
    (hc : c < 1 / (2 * Real.log 2)) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | ∀ k ≤ ⌊c * Real.log m⌋₊,
        ∏ i ∈ Finset.Icc 1 k, (m + i) ∣ (2 * m).choose m}
      1 := by
  by_cases hc_pos : 0 < c
  · exact hasAsymptoticDensity_prod_Icc_dvd_central_binom_pos hc_pos hc
  · push Not at hc_pos
    let c₀ : ℝ := 1 / (4 * Real.log 2)
    have hbase := hasAsymptoticDensity_prod_Icc_dvd_central_binom_pos (c := c₀)
      (by dsimp [c₀]; positivity) (by
        dsimp [c₀]
        exact div_lt_div_of_pos_left one_pos (by positivity)
          (by linarith [Real.log_pos one_lt_two]))
    refine hasAsymptoticDensity_one_of_eventually_subset 0 hbase fun m _ hm_in k hk ↦
      hm_in k (hk.trans (Nat.floor_mono
        (mul_le_mul_of_nonneg_right (hc_pos.trans (by dsimp [c₀]; positivity))
          (Real.log_natCast_nonneg m))))

end Papers.arxiv_2601_07421
