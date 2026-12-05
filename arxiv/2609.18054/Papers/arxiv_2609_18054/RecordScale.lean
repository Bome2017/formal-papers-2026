module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18054.Setup
public import Papers.arxiv_2609_18054.AnalyticEstimates
public import Papers.arxiv_2609_18054.TargetDynamics
public import Papers.arxiv_2609_18054.Recurrence
public import Papers.arxiv_2609_18054.Exceptions

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Fourth-Moment Exception Bound, Good-Source Abundance, and Record-Scale Summary

Formalizes the remaining results of Section 6 of `arXiv:2609.18054`:
the fourth-moment bound on integers with at most three prime divisors above `Y = (log X)^3`,
asymptotic growth of `ewSeq` and record-scale cutoffs, the `O_T(X / L^2)` bound on bad sources
and `(1 - o(1)) F_N` good-source abundance, and the combined record-scale summary proposition for
the weighted prime-exchange argument.

## Main declarations
- Fourth-moment exception bound: `exists_card_kappa_le_three_le`.
- Asymptotic growth of `ewSeq` and cutoffs: `tendsto_ewSeq_real`, `tendsto_cutoffL`,
  `tendsto_cutoffY`, `tendsto_cutoffK`, `exists_cutoff_bounds_at_proper_scale`.
- Good-source abundance: `exists_fullCount_sub_goodCount_le`,
  `exists_goodCount_ge_one_sub_mul_fullCount`.
- Distinct prime factor count bound and summary: `two_pow_omega_le`, `omega_le_log_div_log_two`,
  `exists_record_scale_summary`.

## Source correspondence
- `04-arithmetic-exceptions.tex`:
  - `\label{lem:fourth-moment}`: `exists_card_kappa_le_three_le`.
  - `\label{prop:good-sources}`: `exists_fullCount_sub_goodCount_le`,
    `exists_goodCount_ge_one_sub_mul_fullCount`.
  - `\label{prop:record-scale-summary}`: `exists_record_scale_summary`.

## Formalization Notes
None.
-/

public section

open Filter Finset

namespace Papers.arxiv_2609_18054

section MertensFourthMoment

private lemma sum_inv_primes_Ioc_eq_mertens_diff {Y Z : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ r ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun r : ℕ ↦ r.Prime ∧ Y < (r : ℝ)),
        (1 : ℝ) / (r : ℝ) =
      EulerProduct.mertensSecondSum Z - EulerProduct.mertensSecondSum Y := by
  have hsub : Nat.primesLE ⌊Y⌋₊ ⊆ Nat.primesLE ⌊Z⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono hYZ)
  have hR_eq : (Finset.Icc 1 ⌊Z⌋₊).filter (fun r : ℕ ↦ r.Prime ∧ Y < (r : ℝ)) =
      Nat.primesLE ⌊Z⌋₊ \ Nat.primesLE ⌊Y⌋₊ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hrZ⟩, hr_pr, hYr⟩
      refine ⟨⟨hrZ, hr_pr⟩, ?_⟩
      rintro ⟨hrY, _⟩
      exact absurd ((Nat.floor_lt hY0).mpr hYr) (not_lt.mpr hrY)
    · rintro ⟨⟨hrZ, hr_pr⟩, hnot⟩
      refine ⟨⟨hr_pr.one_le, hrZ⟩, hr_pr, (Nat.floor_lt hY0).mp ?_⟩
      by_contra hle
      exact hnot ⟨not_lt.mp hle, hr_pr⟩
  rw [EulerProduct.mertensSecondSum_eq Z, EulerProduct.mertensSecondSum_eq Y, hR_eq]
  have hsdiff := Finset.sum_sdiff hsub (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))
  linarith

private lemma mertens_interval_bounds {X : ℝ} (hX16 : 16 ≤ X) (hL200 : 200 ≤ cutoffL X) :
    cutoffY X ≤ X ^ (1 / 8 : ℝ) ∧
    (2 : ℝ) ≤ cutoffY X ∧
    (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) ∧
    cutoffL X / 4 + 3 ≤
      ∑ r ∈ (Finset.Icc 1 ⌊X ^ (1 / 8 : ℝ)⌋₊).filter
        (fun r : ℕ ↦ r.Prime ∧ cutoffY X < (r : ℝ)), (1 : ℝ) / (r : ℝ) ∧
    ∑ r ∈ (Finset.Icc 1 ⌊X ^ (1 / 8 : ℝ)⌋₊).filter
        (fun r : ℕ ↦ r.Prime ∧ cutoffY X < (r : ℝ)), (1 : ℝ) / (r : ℝ) ≤
      2 * cutoffL X := by
  let L : ℝ := cutoffL X
  let Y : ℝ := cutoffY X
  let Z : ℝ := X ^ (1 / 8 : ℝ)
  let R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun r : ℕ ↦ r.Prime ∧ Y < (r : ℝ))
  let μ : ℝ := ∑ r ∈ R, (1 : ℝ) / (r : ℝ)
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hL_pos : 0 < L := by linarith
  have hexpL : Real.exp L = Real.log X := by
    dsimp only [L]
    rw [cutoffL_def, Real.exp_log hlogX_pos]
  have hL_sq_le : L ^ 2 / 4 ≤ Real.log X := by
    have hadd : L / 2 + 1 ≤ Real.exp (L / 2) := Real.add_one_le_exp (L / 2)
    have hnn : 0 ≤ L / 2 + 1 := by linarith
    have hsq : (L / 2 + 1) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 :=
      pow_le_pow_left₀ hnn hadd 2
    have hexp_sq : (Real.exp (L / 2)) ^ 2 = Real.exp L := by
      rw [sq, ← Real.exp_add, add_halves]
    nlinarith
  have h50L_le : 50 * L ≤ Real.log X := by
    have : 50 * L ≤ L ^ 2 / 4 := by nlinarith
    exact this.trans hL_sq_le
  have h10000_le : 10000 ≤ Real.log X := by linarith
  have hY2 : 2 ≤ Y := by
    dsimp only [Y]
    rw [cutoffY_def]
    have : (2 : ℝ) ≤ 10000 ^ (3 : ℕ) := by norm_num
    have hpow : (10000 : ℝ) ^ (3 : ℕ) ≤ (Real.log X) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h10000_le 3
    linarith
  have hY_pos : 0 < Y := by linarith
  have hlogY_eq : Real.log Y = 3 * L := by
    dsimp only [Y, L]
    rw [cutoffY_def, cutoffL_def, Real.log_pow]
    ring
  have hlogY_ge : 600 ≤ Real.log Y := by linarith
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hlogZ_eq : Real.log Z = (1 / 8 : ℝ) * Real.log X := by
    dsimp only [Z]
    exact Real.log_rpow hX_pos (1 / 8 : ℝ)
  have hlogZ_ge : 6 * L ≤ Real.log Z := by linarith
  have hlogZ_1200 : 1200 ≤ Real.log Z := by linarith
  have hlogZ_pos : 0 < Real.log Z := by linarith
  have hY_lt_Z : Y < Z := by
    have hZ_pos : 0 < Z := Real.rpow_pos_of_pos hX_pos _
    rw [← Real.log_lt_log_iff hY_pos hZ_pos]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  have hμ_eq : μ = EulerProduct.mertensSecondSum Z - EulerProduct.mertensSecondSum Y :=
    sum_inv_primes_Ioc_eq_mertens_diff hY_pos.le hY_lt_Z.le
  have hmZ := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hZ2
  have hmY := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hY2
  have herrZ : 15 / Real.log Z ≤ 1 := (div_le_one hlogZ_pos).mpr (by linarith)
  have herrY : 15 / Real.log Y ≤ 1 := (div_le_one hlogY_pos).mpr (by linarith)
  have hdiff_abs : |μ - (Real.log (Real.log Z) - Real.log (Real.log Y))| ≤ 2 := by
    have htri := abs_sub
      (EulerProduct.mertensSecondSum Z - Real.log (Real.log Z) -
        EulerProduct.meisselMertensConstant)
      (EulerProduct.mertensSecondSum Y - Real.log (Real.log Y) -
        EulerProduct.meisselMertensConstant)
    have halg : (EulerProduct.mertensSecondSum Z - Real.log (Real.log Z) -
          EulerProduct.meisselMertensConstant) -
        (EulerProduct.mertensSecondSum Y - Real.log (Real.log Y) -
          EulerProduct.meisselMertensConstant) =
        μ - (Real.log (Real.log Z) - Real.log (Real.log Y)) := by
      rw [hμ_eq]
      ring
    rw [halg] at htri
    linarith
  have hllZ : Real.log (Real.log Z) = L - Real.log 8 := by
    rw [hlogZ_eq]
    have hlogX_ne : Real.log X ≠ 0 := hlogX_pos.ne'
    have h8_ne : (8 : ℝ) ≠ 0 := by norm_num
    rw [show (1 / 8 : ℝ) * Real.log X = Real.log X / 8 by ring, Real.log_div hlogX_ne h8_ne]
    rfl
  have hllY : Real.log (Real.log Y) = Real.log 3 + Real.log L := by
    rw [hlogY_eq, Real.log_mul (by norm_num) hL_pos.ne']
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hlog3_le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog8_le : Real.log 8 ≤ 7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hlogL_le : Real.log L ≤ L / 4 := by
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    rw [Real.log_sqrt hL_pos.le] at h1
    have hsq : (8 * Real.sqrt L) ^ 2 ≤ L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hL_pos.le]
      nlinarith
    have h8sqrt : 8 * Real.sqrt L ≤ L :=
      le_of_pow_le_pow_left₀ (by norm_num) hL_pos.le hsq
    linarith
  have hμ_abs := abs_le.mp hdiff_abs
  refine ⟨hY_lt_Z.le, hY2, hZ2, ?_, ?_⟩
  · linarith [hμ_abs.1]
  · linarith [hμ_abs.2]

private lemma sum_ind_dvd_le_kappa {R : Finset ℕ} {Y : ℝ} (hR : ∀ r ∈ R, r.Prime ∧ Y < (r : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) ≤ (kappa Y n : ℝ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hsum_eq : ∑ r ∈ R, (if r ∣ n then (1 : ℝ) else 0) =
      ((R.filter (fun r ↦ r ∣ n)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hsub : R.filter (fun r ↦ r ∣ n) ⊆
      (primeSupport n).filter (fun (r : ℕ) ↦ Y < (r : ℝ)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrR, hrdvd⟩
    obtain ⟨hr_pr, hrY⟩ := hR r hrR
    exact Finset.mem_filter.mpr
      ⟨(mem_primeSupport_of_ne_zero hn0).mpr ⟨hr_pr, hrdvd⟩, hrY⟩
  rw [hsum_eq, kappa_def]
  exact_mod_cast Finset.card_le_card hsub

/-- Few large prime divisors: the number of positive integers `n ≤ X` with
`kappa (cutoffY X) n ≤ 3` is `O(X / (cutoffL X) ^ 2)`. -/
theorem exists_card_kappa_le_three_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ kappa (cutoffY X) n ≤ 3)).card : ℝ) ≤
        C * (X / (cutoffL X) ^ 2) := by
  classical
  refine ⟨7680, by norm_num, max 16 (Real.exp (Real.exp 200)), le_max_left _ _, fun X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hL200 : 200 ≤ cutoffL X := by
    have hexp2 : Real.exp (Real.exp 200) ≤ X := (le_max_right _ _).trans hX
    have hlog1 : Real.exp 200 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp2
    have hlog2 : 200 ≤ Real.log (Real.log X) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog1
    simpa [cutoffL_def] using hlog2
  have hL_pos : 0 < cutoffL X := by linarith
  have hL1 : 1 ≤ cutoffL X := by linarith
  let Z : ℝ := X ^ (1 / 8 : ℝ)
  let R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun r : ℕ ↦ r.Prime ∧ cutoffY X < (r : ℝ))
  let μ : ℝ := ∑ r ∈ R, (1 : ℝ) / (r : ℝ)
  have hR_pr : ∀ r ∈ R, r.Prime := fun r hr ↦ (Finset.mem_filter.mp hr).2.1
  have hR_cond : ∀ r ∈ R, r.Prime ∧ cutoffY X < (r : ℝ) := fun r hr ↦ (Finset.mem_filter.mp hr).2
  obtain ⟨_, _, hZ2, hμ_lo, hμ_hi⟩ := mertens_interval_bounds hX16 hL200
  have hZ_pos : 0 < Z := by linarith
  have hR_card_le_Z : (R.card : ℝ) ≤ Z := by
    have h1 : R.card ≤ ⌊Z⌋₊ := by
      calc R.card ≤ (Finset.Icc 1 ⌊Z⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = ⌊Z⌋₊ := by simp
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hZ_pos.le)
  have hR_pow4 : (R.card : ℝ) ^ 4 ≤ X ^ (1 / 2 : ℝ) := by
    have h1 : (R.card : ℝ) ^ 4 ≤ Z ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hR_card_le_Z 4
    have hZ4 : Z ^ 4 = X ^ (1 / 2 : ℝ) := by
      dsimp only [Z]
      rw [← Real.rpow_natCast (X ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hX_pos.le]
      norm_num
    linarith
  have hX12_le_X : X ^ (1 / 2 : ℝ) ≤ X := by
    calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hL_le_L2 : cutoffL X ≤ (cutoffL X) ^ 2 := by nlinarith
  have hX_le_XL2 : X ≤ X * (cutoffL X) ^ 2 := by
    have : 1 ≤ (cutoffL X) ^ 2 := by nlinarith
    nlinarith
  have hm4 := fourth_moment_transfer hR_pr hX1
  let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ kappa (cutoffY X) n ≤ 3)
  have hS_sub : S ⊆ Finset.Icc 1 ⌊X⌋₊ := Finset.filter_subset _ _
  have hterm_lb : ∀ n ∈ S,
      (cutoffL X / 4) ^ 4 ≤
        ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - μ) ^ 4 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hkap⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
    have hν_le : (∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) ≤ 3 :=
      (sum_ind_dvd_le_kappa hR_cond hn1).trans (by exact_mod_cast hkap)
    have hdiff : cutoffL X / 4 ≤ μ - (∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) := by linarith
    have hpow : (cutoffL X / 4) ^ 4 ≤ (μ - (∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hdiff 4
    have heven : (μ - (∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0)) ^ 4 =
        ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - μ) ^ 4 := by ring
    linarith
  have hsum_lb : (S.card : ℝ) * (cutoffL X / 4) ^ 4 ≤
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - μ) ^ 4 := by
    calc (S.card : ℝ) * (cutoffL X / 4) ^ 4
        = ∑ _n ∈ S, (cutoffL X / 4) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - μ) ^ 4 :=
          Finset.sum_le_sum hterm_lb
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((∑ r ∈ R, if r ∣ n then (1 : ℝ) else 0) - μ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun n _ _ ↦ by
            have : Even 4 := by decide
            exact this.pow_nonneg _
  have hrhs_le :
      X * (μ + 3 * μ ^ 2) + 16 * (R.card : ℝ) ^ 4 ≤ 30 * X * (cutoffL X) ^ 2 := by
    have hμ_sq : μ ^ 2 ≤ 4 * (cutoffL X) ^ 2 := by nlinarith
    have hμ_comb : μ + 3 * μ ^ 2 ≤ 14 * (cutoffL X) ^ 2 := by linarith
    have h1 : X * (μ + 3 * μ ^ 2) ≤ 14 * X * (cutoffL X) ^ 2 :=
      (mul_le_mul_of_nonneg_left hμ_comb hX_pos.le).trans_eq (by ring)
    have h2 : 16 * (R.card : ℝ) ^ 4 ≤ 16 * X * (cutoffL X) ^ 2 := by
      have ha : (R.card : ℝ) ^ 4 ≤ X * (cutoffL X) ^ 2 :=
        (hR_pow4.trans hX12_le_X).trans hX_le_XL2
      linarith
    linarith
  have hL4_pos : 0 < (cutoffL X / 4) ^ 4 := by positivity
  have hdiv_le : (S.card : ℝ) ≤ (30 * X * (cutoffL X) ^ 2) / (cutoffL X / 4) ^ 4 := by
    rw [le_div_iff₀ hL4_pos]
    linarith
  refine hdiv_le.trans_eq ?_
  have hL_ne : cutoffL X ≠ 0 := hL_pos.ne'
  field_simp
  ring

end MertensFourthMoment

section CutoffGrowth

private theorem exists_index_gt_of_ewSeq_le (B : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B < ewSeq N := by
  have himg : (ewSeq '' {k : ℕ | 1 ≤ k ∧ ewSeq k ≤ B}).Finite := by
    refine (Set.finite_le_nat B).subset ?_
    rintro _ ⟨k, ⟨_, hle⟩, rfl⟩
    exact hle
  have hfin : {k : ℕ | 1 ≤ k ∧ ewSeq k ≤ B}.Finite :=
    himg.of_finite_image (fun a ha b hb hab ↦ ewSeq_injective ha.1 hb.1 hab)
  obtain ⟨N₁, hN₁⟩ := hfin.bddAbove
  refine ⟨max 1 (N₁ + 1), fun N hN ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hN_le := hN₁ ⟨le_trans (le_max_left _ _) hN, hle⟩
  have hN_gt : N₁ < N := by
    have := le_trans (le_max_right _ _) hN
    omega
  omega

/-- The real cast `(ewSeq N : ℝ)` tends to infinity as `N → ∞`. -/
theorem tendsto_ewSeq_real :
    Filter.Tendsto (fun N : ℕ ↦ (ewSeq N : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N₀, hN₀⟩ := exists_index_gt_of_ewSeq_le (Nat.ceil B)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have h2 : (Nat.ceil B : ℝ) < (ewSeq N : ℝ) := by exact_mod_cast hN₀ N hN
  linarith

/-- `cutoffL X → ∞` as `X → ∞`. -/
theorem tendsto_cutoffL : Filter.Tendsto cutoffL Filter.atTop Filter.atTop := by
  rw [show cutoffL = fun X ↦ Real.log (Real.log X) from funext cutoffL_def]
  exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- `cutoffY X → ∞` as `X → ∞`. -/
theorem tendsto_cutoffY : Filter.Tendsto cutoffY Filter.atTop Filter.atTop := by
  rw [show cutoffY = fun X ↦ (Real.log X) ^ 3 from funext cutoffY_def]
  exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp Real.tendsto_log_atTop

/-- `cutoffK X → ∞` as `X → ∞`. -/
theorem tendsto_cutoffK : Filter.Tendsto cutoffK Filter.atTop Filter.atTop := by
  rw [show cutoffK = fun X ↦ (cutoffL X) ^ 4 from funext cutoffK_def]
  exact (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_cutoffL

/-- At the proper scale `X = p * ewSeq N` (with `1 ≤ p`), each of `cutoffL X`, `cutoffY X`, and
`cutoffK X` exceeds any prescribed bound `B` for all sufficiently large `N`. -/
theorem exists_cutoff_bounds_at_proper_scale (p : ℕ) (hp : 1 ≤ p) (B : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      B < cutoffL ((p : ℝ) * (ewSeq N : ℝ)) ∧
      B < cutoffY ((p : ℝ) * (ewSeq N : ℝ)) ∧
      B < cutoffK ((p : ℝ) * (ewSeq N : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hX_tendsto : Filter.Tendsto (fun N : ℕ ↦ (p : ℝ) * (ewSeq N : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hp_pos tendsto_ewSeq_real
  have hL := (tendsto_cutoffL.comp hX_tendsto).eventually (Filter.eventually_gt_atTop B)
  have hY := (tendsto_cutoffY.comp hX_tendsto).eventually (Filter.eventually_gt_atTop B)
  have hK := (tendsto_cutoffK.comp hX_tendsto).eventually (Filter.eventually_gt_atTop B)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hL.and (hY.and hK))
  exact ⟨N₀, fun N hN ↦ hN₀ N hN⟩

end CutoffGrowth

section GoodSourcePopulation

private lemma real_le_div_cutoffL_sq (B : ℝ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → B ≤ X / (cutoffL X) ^ 2 := by
  set M : ℝ := max 0 B
  set X₀ : ℝ := max 16 (max (Real.exp (Real.exp 1)) ((16 * M) ^ 2))
  refine ⟨X₀, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hL1 : 1 ≤ cutoffL X := by
    have hexp : Real.exp (Real.exp 1) ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
    have h1 : Real.exp 1 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
    have h2 : 1 ≤ Real.log (Real.log X) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    simpa [cutoffL_def] using h2
  have hL_pos : 0 < cutoffL X := by linarith
  have hL_le_logX : cutoffL X ≤ Real.log X := by
    rw [cutoffL_def]
    exact (Real.log_le_sub_one_of_pos hlogX_pos).trans (by linarith)
  have hlogX_le_rpow : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have hpos : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    have h1 : Real.log (X ^ (1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    rw [Real.log_rpow hX_pos] at h1
    linarith
  have hL2_le : (cutoffL X) ^ 2 ≤ 16 * X ^ (1 / 2 : ℝ) := by
    have h1 : cutoffL X ≤ 4 * X ^ (1 / 4 : ℝ) := hL_le_logX.trans hlogX_le_rpow
    have h2 : (cutoffL X) ^ 2 ≤ (4 * X ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hL_pos.le h1 2
    have hrp : (X ^ (1 / 4 : ℝ)) ^ 2 = X ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (X ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]
      norm_num
    nlinarith [hrp]
  have h16M_le : 16 * M ≤ X ^ (1 / 2 : ℝ) := by
    have hsq : (16 * M) ^ 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
    have h1 := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrp : ((16 * M) ^ 2) ^ (1 / 2 : ℝ) = 16 * M := by
      rw [← Real.rpow_natCast (16 * M) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hX12_sq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hX_pos]
    norm_num
  have hL2_pos : 0 < (cutoffL X) ^ 2 := sq_pos_of_pos hL_pos
  rw [le_div_iff₀ hL2_pos]
  calc B * (cutoffL X) ^ 2
      ≤ M * (cutoffL X) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hL2_pos.le
    _ ≤ M * (16 * X ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hL2_le (le_max_left _ _)
    _ = (16 * M) * X ^ (1 / 2 : ℝ) := by ring
    _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h16M_le (Real.rpow_nonneg hX_pos.le _)
    _ = X := hX12_sq

/-- Almost all selected `T`-full values are good sources: for fixed `T`, `p ∈ T`, and post-cutoff
episode start `m + 1`, `F_N - G_N = O_T(X / L ^ 2)` at large proper records `N > m`. -/
theorem exists_fullCount_sub_goodCount_le {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {p n₀ m : ℕ} (hpT : p ∈ T)
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
      ((fullCount T N - goodCount T p m N : ℕ) : ℝ) ≤
        C * (((p : ℝ) * (ewSeq N : ℝ)) / (cutoffL ((p : ℝ) * (ewSeq N : ℝ))) ^ 2) := by
  classical
  have hp : p.Prime := hT p hpT
  have hp1 : 1 ≤ p := hp.one_le
  obtain ⟨X₁, hX₁_16, hbd₁⟩ := exists_card_isTFull_cutoffK_lt_le hT hcard (ε := 1) zero_lt_one
  obtain ⟨X₂, hX₂_16, hbd₂⟩ := exists_card_sq_prime_dvd_le (ε := 1) zero_lt_one
  obtain ⟨C₃, hC₃_pos, X₃, hX₃_16, hbd₃⟩ := exists_card_kappa_le_three_le
  obtain ⟨X₄, hX₄_16, hbd₄⟩ := real_le_div_cutoffL_sq (m : ℝ)
  set X₀ : ℝ := max (max X₁ X₂) (max X₃ X₄)
  obtain ⟨N₀, hN₀⟩ := exists_index_gt_of_ewSeq_le (Nat.ceil X₀)
  refine ⟨3 + C₃, by linarith, N₀, fun N hNN₀ hmN hrec ↦ ?_⟩
  set X : ℝ := (p : ℝ) * (ewSeq N : ℝ)
  have hX_ge : X₀ ≤ X := by
    have h1 : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
    have h2 : (Nat.ceil X₀ : ℝ) < (ewSeq N : ℝ) := by exact_mod_cast hN₀ N hNN₀
    have h3 : (ewSeq N : ℝ) ≤ X :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp1)
    linarith
  have hX₁ : X₁ ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX_ge
  have hX₂ : X₂ ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX_ge
  have hX₃ : X₃ ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX_ge
  have hX₄ : X₄ ≤ X := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX_ge
  let Fset := (Finset.Icc 1 N).filter (fun i ↦ IsTFull T (ewSeq i))
  let Gset := goodSourceIndices T p m N
  have hG_sub_F : Gset ⊆ Fset := by
    intro i hi
    rcases mem_goodSourceIndices_iff.mp hi with ⟨hmi, hiN, hfull, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hiN⟩, hfull⟩
  have hsub_card : fullCount T N - goodCount T p m N = (Fset \ Gset).card := by
    rw [fullCount_def, goodCount_def]
    exact (Finset.card_sdiff_of_subset hG_sub_F).symm
  let Bad := (Finset.Ioc m N).filter (fun i ↦
    IsTFull T (ewSeq i) ∧ ¬ IsGoodSource T (cutoffY X) (cutoffK X) (ewSeq i))
  have hsdiff_sub : Fset \ Gset ⊆ Finset.Icc 1 m ∪ Bad := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiF, hiG⟩
    rcases Finset.mem_filter.mp hiF with ⟨hi_icc, hi_full⟩
    rcases Finset.mem_Icc.mp hi_icc with ⟨hi1, hiN⟩
    by_cases him : i ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hi1, him⟩)
    · have hmi : m < i := Nat.lt_of_not_ge him
      have hnot_good : ¬ IsGoodSource T (cutoffY X) (cutoffK X) (ewSeq i) := fun hgood ↦
        hiG (mem_goodSourceIndices_iff.mpr ⟨hmi, hiN, hi_full, hgood⟩)
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmi, hiN⟩, hi_full, hnot_good⟩)
  let E₁ := (Finset.Icc 1 ⌊X⌋₊).filter
    (fun n ↦ IsTFull T n ∧ cutoffK X < (targetPart T n : ℝ))
  let E₂ := @Finset.filter ℕ (fun n ↦ ∃ r : ℕ, r.Prime ∧ cutoffY X < (r : ℝ) ∧ r ^ 2 ∣ n)
    (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)
  let E₃ := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ kappa (cutoffY X) n ≤ 3)
  have hBad_map : ∀ i ∈ Bad, ewSeq i ∈ E₁ ∪ E₂ ∪ E₃ := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_ioc, hi_full, hi_not_good⟩
    rcases Finset.mem_Ioc.mp hi_ioc with ⟨hmi, hiN⟩
    have hi1 : 1 ≤ i := by omega
    have hlt_mul : ewSeq i < p * ewSeq N := by
      have h := ewSeq_lt_mul_properMax hT hcard hpT hcut hm hstart hmi hiN hi_full
      rwa [properMax_eq_of_isProperRecord hrec] at h
    have hew_le_fl : ewSeq i ≤ ⌊X⌋₊ := by
      apply Nat.le_floor
      have : (ewSeq i : ℝ) < (p : ℝ) * (ewSeq N : ℝ) := by exact_mod_cast hlt_mul
      exact this.le
    have hew_icc : ewSeq i ∈ Finset.Icc 1 ⌊X⌋₊ :=
      Finset.mem_Icc.mpr ⟨one_le_ewSeq hi1, hew_le_fl⟩
    rw [isGoodSource_def] at hi_not_good
    by_cases h1 : (targetPart T (ewSeq i) : ℝ) ≤ cutoffK X
    · by_cases h2 : ∀ r : ℕ, r.Prime → cutoffY X < (r : ℝ) → ¬ r ^ 2 ∣ ewSeq i
      · have h3 : ¬ 4 ≤ kappa (cutoffY X) (ewSeq i) := fun h4 ↦ hi_not_good ⟨h1, h2, h4⟩
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hew_icc, by omega⟩)
      · push Not at h2
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hew_icc, h2⟩))
    · have hK_lt : cutoffK X < (targetPart T (ewSeq i) : ℝ) := lt_of_not_ge h1
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hew_icc, hi_full, hK_lt⟩))
  have hBad_inj : Set.InjOn ewSeq (Bad : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : 1 ≤ i₁ := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).1).1
      omega
    have h2 : 1 ≤ i₂ := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).1).1
      omega
    exact ewSeq_injective h1 h2 heq
  have hBad_le : Bad.card ≤ E₁.card + E₂.card + E₃.card := by
    have h1 : Bad.card ≤ (E₁ ∪ E₂ ∪ E₃).card :=
      Finset.card_le_card_of_injOn ewSeq hBad_map hBad_inj
    have h2 : (E₁ ∪ E₂ ∪ E₃).card ≤ (E₁ ∪ E₂).card + E₃.card := Finset.card_union_le _ _
    have h3 : (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := Finset.card_union_le _ _
    omega
  have hnat_le : fullCount T N - goodCount T p m N ≤ m + E₁.card + E₂.card + E₃.card := by
    rw [hsub_card]
    have h1 : (Fset \ Gset).card ≤ (Finset.Icc 1 m ∪ Bad).card := Finset.card_le_card hsdiff_sub
    have h2 : (Finset.Icc 1 m ∪ Bad).card ≤ (Finset.Icc 1 m).card + Bad.card :=
      Finset.card_union_le _ _
    have hm_card : (Finset.Icc 1 m).card = m := by simp
    omega
  have hreal_le : ((fullCount T N - goodCount T p m N : ℕ) : ℝ) ≤
      (m : ℝ) + (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
    exact_mod_cast hnat_le
  have hb₁ : (E₁.card : ℝ) ≤ 1 * (X / (cutoffL X) ^ 2) := hbd₁ X hX₁
  have hb₂ : (E₂.card : ℝ) ≤ 1 * (X / (cutoffL X) ^ 2) := hbd₂ X hX₂
  have hb₃ : (E₃.card : ℝ) ≤ C₃ * (X / (cutoffL X) ^ 2) := hbd₃ X hX₃
  have hb₄ : (m : ℝ) ≤ X / (cutoffL X) ^ 2 := hbd₄ X hX₄
  linarith

/-- Almost all selected `T`-full values are good sources in relative terms: for any `ε > 0`,
`(1 - ε) * F_N ≤ G_N` at all sufficiently large post-cutoff proper records `N > m`. -/
theorem exists_goodCount_ge_one_sub_mul_fullCount {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {p n₀ m : ℕ} (hpT : p ∈ T)
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
      (1 - ε) * (fullCount T N : ℝ) ≤ (goodCount T p m N : ℝ) := by
  have hp : p.Prime := hT p hpT
  have hp1 : 1 ≤ p := hp.one_le
  obtain ⟨c_pop, hc_pop, N₁, hpop⟩ :=
    exists_source_population_lower_bound hT hcard hcut hm hstart
  obtain ⟨C_exc, hC_exc, N₂, hexc⟩ :=
    exists_fullCount_sub_goodCount_le hT hcard hpT hcut hm hstart
  let B_H : ℝ := Real.exp (Real.exp 1)
  obtain ⟨N₃, hN₃⟩ := exists_index_gt_of_ewSeq_le (Nat.ceil B_H)
  let B_L : ℝ := max 1 (C_exc * (p : ℝ) / (ε * c_pop))
  obtain ⟨N₄, hN₄⟩ := exists_cutoff_bounds_at_proper_scale p hp1 B_L
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hmN hrec ↦ ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN₃_le : N₃ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN₄_le : N₄ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  let H : ℝ := (ewSeq N : ℝ)
  let X : ℝ := (p : ℝ) * H
  have hH_gt : Real.exp (Real.exp 1) < H := by
    have h1 : B_H ≤ (Nat.ceil B_H : ℝ) := Nat.le_ceil B_H
    have h2 : (Nat.ceil B_H : ℝ) < (ewSeq N : ℝ) := by exact_mod_cast hN₃ N hN₃_le
    exact h1.trans_lt h2
  have hH_pos : 0 < H := lt_trans (Real.exp_pos _) hH_gt
  have hlogH_gt1 : 1 < Real.log H := by
    have h1 : Real.exp 1 < Real.log H := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hH_gt
    have h2 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans h1
  have hloglogH_pos : 0 < Real.log (Real.log H) := Real.log_pos hlogH_gt1
  have hL_bd : B_L < cutoffL X := (hN₄ N hN₄_le).1
  have hL_pos : 0 < cutoffL X := by
    have h1 : (1 : ℝ) ≤ B_L := le_max_left _ _
    linarith
  have hHX : H ≤ X := le_mul_of_one_le_left hH_pos.le (by exact_mod_cast hp1)
  have hloglog_le_L : Real.log (Real.log H) ≤ cutoffL X := by
    rw [cutoffL_def]
    have hlogH_pos : 0 < Real.log H := by linarith
    exact Real.log_le_log hlogH_pos (Real.log_le_log hH_pos hHX)
  have hpop_N := hpop N hN₁ hmN hrec
  have hexc_N := hexc N hN₂ hmN hrec
  have hsub_cast : (fullCount T N : ℝ) - (goodCount T p m N : ℝ) =
      ((fullCount T N - goodCount T p m N : ℕ) : ℝ) := by
    rw [Nat.cast_sub (goodCount_le_fullCount T p m N)]
  have hC_ratio : C_exc * (p : ℝ) / cutoffL X ≤ ε * c_pop := by
    have hBL_right : C_exc * (p : ℝ) / (ε * c_pop) ≤ cutoffL X :=
      (le_max_right _ _).trans hL_bd.le
    rw [div_le_iff₀ hL_pos]
    have hmul := (div_le_iff₀ (by positivity : 0 < ε * c_pop)).mp hBL_right
    linarith
  have hloss_le : C_exc * (X / (cutoffL X) ^ 2) ≤ ε * (fullCount T N : ℝ) := by
    have hstep1 : C_exc * (X / (cutoffL X) ^ 2) ≤
        (C_exc * (p : ℝ) / cutoffL X) * (H / Real.log (Real.log H)) := by
      have h1 : 0 < Real.log (Real.log H) * cutoffL X := mul_pos hloglogH_pos hL_pos
      have h2 : Real.log (Real.log H) * cutoffL X ≤ (cutoffL X) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hloglog_le_L hL_pos.le
      have hdiv : 1 / (cutoffL X) ^ 2 ≤ 1 / (Real.log (Real.log H) * cutoffL X) :=
        one_div_le_one_div_of_le h1 h2
      have hmul : C_exc * X * (1 / (cutoffL X) ^ 2) ≤
          C_exc * X * (1 / (Real.log (Real.log H) * cutoffL X)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      have heqL : C_exc * (X / (cutoffL X) ^ 2) = C_exc * X * (1 / (cutoffL X) ^ 2) := by ring
      have heqR : (C_exc * (p : ℝ) / cutoffL X) * (H / Real.log (Real.log H)) =
          C_exc * X * (1 / (Real.log (Real.log H) * cutoffL X)) := by
        dsimp only [X]
        ring
      linarith
    have hstep2 : (C_exc * (p : ℝ) / cutoffL X) * (H / Real.log (Real.log H)) ≤
        (ε * c_pop) * (H / Real.log (Real.log H)) :=
      mul_le_mul_of_nonneg_right hC_ratio (div_nonneg hH_pos.le hloglogH_pos.le)
    have hstep3 : (ε * c_pop) * (H / Real.log (Real.log H)) ≤ ε * (fullCount T N : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpop_N hε.le
    exact hstep1.trans (hstep2.trans hstep3)
  linarith

end GoodSourcePopulation

section RecordScaleSummary

/-- Elementary prime-counting lower bound `2 ^ omega n ≤ n` for every `n ≥ 1`. -/
theorem two_pow_omega_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ omega n ≤ n := by
  calc 2 ^ omega n
      = 2 ^ (primeSupport n).card := by rw [omega_eq_card_primeSupport]
    _ = ∏ _p ∈ n.primeFactors, 2 := by rw [primeSupport_def, Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- Elementary logarithmic bound `omega n ≤ log n / log 2` for every `n ≥ 1`. -/
theorem omega_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (omega n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow_nat : 2 ^ omega n ≤ n := two_pow_omega_le hn
  have hpow : (2 : ℝ) ^ omega n ≤ (n : ℝ) := by exact_mod_cast hpow_nat
  have hlog := Real.log_le_log (pow_pos zero_lt_two (omega n)) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog

/-- Record-scale inputs for the weighted prime-exchange comparison: at sufficiently large
proper-record indices `N > m`, the envelope `ewSeq i < X`, lag-two predecessor bounds
`A_f ≤ M_N ≪_T H_N ^ 2 log ^ 2 H_N`, divisor product bounds `A_f * d ≪_T H_N ^ 3 log ^ 2 H_N` and
`omega (A_f * d) ≤ C_ω * log X`, population bounds `F_N ≫_T X / L`, `F_N - G_N ≪_T X / L ^ 2`, and
`G_N ≥ (1 - ε) F_N`, as well as cutoff thresholds `t < Y` (`t ∈ T`) and `2 ≤ L`, all hold
simultaneously. -/
theorem exists_record_scale_summary {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hcard : 2 ≤ T.card) {p n₀ m : ℕ} (hpT : p ∈ T)
    (hcut : IsNegSatCutoff T n₀) (hm : n₀ < m + 1)
    (hstart : StartsTCoveredEpisode T (m + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_M C_P C_ω c_F C_exc : ℝ,
      0 < C_M ∧ 0 < C_P ∧ 0 < C_ω ∧ 0 < c_F ∧ 0 < C_exc ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m < N → IsProperRecord T N →
        (∀ t ∈ T, (t : ℝ) < cutoffY ((p : ℝ) * (ewSeq N : ℝ))) ∧
        2 ≤ cutoffL ((p : ℝ) * (ewSeq N : ℝ)) ∧
        (∀ i ∈ Finset.Ioc m N, IsTFull T (ewSeq i) →
          (ewSeq i : ℝ) < (p : ℝ) * (ewSeq N : ℝ) ∧
          ewSeq (i - 2) ≤ prefixMax N ∧
          (ewSeq (i - 2) : ℝ) ≤
            C_M * (ewSeq N : ℝ) ^ 2 * (Real.log (ewSeq N : ℝ)) ^ 2 ∧
          ∀ d : ℕ, d ∣ ewSeq i →
            (ewSeq (i - 2) : ℝ) * (d : ℝ) ≤
              C_P * (ewSeq N : ℝ) ^ 3 * (Real.log (ewSeq N : ℝ)) ^ 2 ∧
            (omega (ewSeq (i - 2) * d) : ℝ) ≤
              C_ω * Real.log ((p : ℝ) * (ewSeq N : ℝ))) ∧
        c_F * (((p : ℝ) * (ewSeq N : ℝ)) / cutoffL ((p : ℝ) * (ewSeq N : ℝ))) ≤
          (fullCount T N : ℝ) ∧
        ((fullCount T N - goodCount T p m N : ℕ) : ℝ) ≤
          C_exc *
            (((p : ℝ) * (ewSeq N : ℝ)) / (cutoffL ((p : ℝ) * (ewSeq N : ℝ))) ^ 2) ∧
        (1 - ε) * (fullCount T N : ℝ) ≤ (goodCount T p m N : ℝ) := by
  have hp : p.Prime := hT p hpT
  have hp1 : 1 ≤ p := hp.one_le
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨_, C_M, _, hC_M, N₁, hrec_bd⟩ :=
    exists_record_history_bounds hT hcard hcut hm hstart
  obtain ⟨c_pop, hc_pop, N₂, hpop_bd⟩ :=
    exists_source_population_lower_bound hT hcard hcut hm hstart
  obtain ⟨C_exc, hC_exc, N₃, hexc_bd⟩ :=
    exists_fullCount_sub_goodCount_le hT hcard hpT hcut hm hstart
  obtain ⟨N₄, hgood_bd⟩ :=
    exists_goodCount_ge_one_sub_mul_fullCount hT hcard hpT hcut hm hstart hε
  let B_cut : ℝ := max 2 ((T.sup id : ℕ) : ℝ)
  obtain ⟨N₅, hcut_bd⟩ := exists_cutoff_bounds_at_proper_scale p hp1 B_cut
  obtain ⟨N₆, hH_gt⟩ := exists_index_gt_of_ewSeq_le (Nat.ceil (Real.exp (Real.exp 1)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C_M, (p : ℝ) * C_M, 5 / Real.log 2, c_pop / (p : ℝ), C_exc,
    hC_M, mul_pos hp_pos_R hC_M, div_pos (by norm_num) hlog2_pos, div_pos hc_pop hp_pos_R, hC_exc,
    max (max N₁ N₂) (max (max N₃ N₄) (max N₅ N₆)), fun N hN hmN hrec ↦ ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN₃ : N₃ ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN₄ : N₄ ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN₅ : N₅ ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN₆ : N₆ ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  let H : ℝ := (ewSeq N : ℝ)
  let X : ℝ := (p : ℝ) * H
  have hrec_N := hrec_bd N hN₁ hmN hrec
  have hcut_N := hcut_bd N hN₅
  have hH_exp : Real.exp (Real.exp 1) < H := by
    have h1 : Real.exp (Real.exp 1) ≤ (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) < (ewSeq N : ℝ) := by
      exact_mod_cast hH_gt N hN₆
    exact h1.trans_lt h2
  have hH_pos : 0 < H := lt_trans (Real.exp_pos _) hH_exp
  have hlogH_gt1 : 1 < Real.log H := by
    have h1 : Real.exp 1 < Real.log H := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hH_exp
    have h2 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans h1
  have hloglogH_pos : 0 < Real.log (Real.log H) := Real.log_pos hlogH_gt1
  have hL_ge2 : 2 ≤ cutoffL X := ((le_max_left _ _).trans_lt hcut_N.1).le
  have hL_pos : 0 < cutoffL X := by linarith
  have hHX : H ≤ X := le_mul_of_one_le_left hH_pos.le (by exact_mod_cast hp1)
  have hloglog_le_L : Real.log (Real.log H) ≤ cutoffL X := by
    rw [cutoffL_def]
    exact Real.log_le_log (by linarith) (Real.log_le_log hH_pos hHX)
  refine ⟨?_, hL_ge2, ?_, ?_, hexc_bd N hN₃ hmN hrec, hgood_bd N hN₄ hmN hrec⟩
  · intro t ht
    have hle : (t : ℝ) ≤ ((T.sup id : ℕ) : ℝ) := by exact_mod_cast Finset.le_sup (f := id) ht
    exact lt_of_le_of_lt (hle.trans (le_max_right _ _)) hcut_N.2.1
  · intro i hi hfull
    rcases Finset.mem_Ioc.mp hi with ⟨hmi, hiN⟩
    have hi_props := isTFree_or_isTFull_pred_of_isTFull_gt hcard hcut hm hstart hmi hfull
    have hi3 : 3 ≤ i := hi_props.1
    have hfi_lt : ewSeq i < p * ewSeq N := by
      have h := ewSeq_lt_mul_properMax hT hcard hpT hcut hm hstart hmi hiN hfull
      rwa [properMax_eq_of_isProperRecord hrec] at h
    have hfi_lt_R : (ewSeq i : ℝ) < X := by
      change (ewSeq i : ℝ) < (p : ℝ) * (ewSeq N : ℝ)
      exact_mod_cast hfi_lt
    have hAf_le_M : ewSeq (i - 2) ≤ prefixMax N :=
      ewSeq_le_prefixMax (by omega) (by omega)
    have hAf_le_bd : (ewSeq (i - 2) : ℝ) ≤ C_M * H ^ 2 * (Real.log H) ^ 2 :=
      le_trans (by exact_mod_cast hAf_le_M) hrec_N.2.1
    refine ⟨hfi_lt_R, hAf_le_M, hAf_le_bd, fun d hd ↦ ?_⟩
    have hfi_pos : 1 ≤ ewSeq i := one_le_ewSeq (by omega)
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hfi_pos
    have hd_le_fi : d ≤ ewSeq i := Nat.le_of_dvd hfi_pos hd
    have hd_lt_X : (d : ℝ) < X := lt_of_le_of_lt (by exact_mod_cast hd_le_fi) hfi_lt_R
    have hAfd_bd : (ewSeq (i - 2) : ℝ) * (d : ℝ) ≤
        ((p : ℝ) * C_M) * H ^ 3 * (Real.log H) ^ 2 := by
      have hmul : (ewSeq (i - 2) : ℝ) * (d : ℝ) ≤ (C_M * H ^ 2 * (Real.log H) ^ 2) * X :=
        mul_le_mul hAf_le_bd hd_lt_X.le (Nat.cast_nonneg d)
          (mul_nonneg (mul_nonneg hC_M.le (sq_nonneg H)) (sq_nonneg _))
      refine hmul.trans_eq ?_
      dsimp only [X]
      ring
    have hAfd_pos : 1 ≤ ewSeq (i - 2) * d := Nat.mul_pos (one_le_ewSeq (by omega)) hd_pos
    have hAfd_le_X5 : ((ewSeq (i - 2) * d : ℕ) : ℝ) ≤ X ^ (5 : ℕ) := by
      have hAf_H4 : ewSeq (i - 2) ≤ (ewSeq N) ^ 4 := le_trans hAf_le_M hrec_N.2.2
      have hAf_X4 : (ewSeq (i - 2) : ℝ) ≤ X ^ (4 : ℕ) := by
        have h1 : (ewSeq (i - 2) : ℝ) ≤ (ewSeq N : ℝ) ^ (4 : ℕ) := by exact_mod_cast hAf_H4
        exact h1.trans (pow_le_pow_left₀ hH_pos.le hHX 4)
      calc ((ewSeq (i - 2) * d : ℕ) : ℝ)
          = (ewSeq (i - 2) : ℝ) * (d : ℝ) := by push_cast; rfl
        _ ≤ X ^ (4 : ℕ) * X := mul_le_mul hAf_X4 hd_lt_X.le (Nat.cast_nonneg d) (by positivity)
        _ = X ^ (5 : ℕ) := by ring
    have hω_le : (omega (ewSeq (i - 2) * d) : ℝ) ≤ (5 / Real.log 2) * Real.log X := by
      have h1 := omega_le_log_div_log_two hAfd_pos
      have hAfd_pos_R : (0 : ℝ) < ((ewSeq (i - 2) * d : ℕ) : ℝ) := by exact_mod_cast hAfd_pos
      have h2 : Real.log ((ewSeq (i - 2) * d : ℕ) : ℝ) ≤ 5 * Real.log X := by
        have h3 := Real.log_le_log hAfd_pos_R hAfd_le_X5
        rw [Real.log_pow] at h3
        simpa using h3
      calc (omega (ewSeq (i - 2) * d) : ℝ)
          ≤ Real.log ((ewSeq (i - 2) * d : ℕ) : ℝ) / Real.log 2 := h1
        _ ≤ (5 * Real.log X) / Real.log 2 := div_le_div_of_nonneg_right h2 hlog2_pos.le
        _ = (5 / Real.log 2) * Real.log X := by ring
    exact ⟨hAfd_bd, hω_le⟩
  · have hpop_N := hpop_bd N hN₂ hmN hrec
    calc (c_pop / (p : ℝ)) * (X / cutoffL X)
        = c_pop * (H / cutoffL X) := by dsimp only [X]; field_simp [hp_pos_R.ne']
      _ ≤ c_pop * (H / Real.log (Real.log H)) := by gcongr
      _ ≤ (fullCount T N : ℝ) := hpop_N

end RecordScaleSummary

end Papers.arxiv_2609_18054
