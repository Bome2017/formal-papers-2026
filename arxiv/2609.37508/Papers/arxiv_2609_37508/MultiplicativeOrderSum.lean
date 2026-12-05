module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2609_37508.Defs

import PaperLib.NumberTheory.ArithmeticFunction.DivisorTotientBound
import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal Sums and Multiplicative Order of Two

This module proves the auxiliary divisor-sum bound `σ₁(n) / n ≪ log (log (3 * n))` together with
the two multiplicative-order estimates for `s(d) = ord_d(2)` needed in Romanoff-type second-moment
arguments:

1. `Papers.arxiv_2609_37508.sigma_one_div_le_const_mul_log_log`: there exists `C > 0` such that
   `(ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ≤ C * Real.log (Real.log (3 * (n : ℝ)))`
   for all `1 ≤ n`.
2. `Papers.arxiv_2609_37508.ordTwoSmallSum_le_const_mul_log`: there exists `C > 0` such that
   `Papers.arxiv_2609_37508.ordTwoSmallSum T ≤ C * Real.log T` uniformly for all `2 ≤ T`.
3. `Papers.arxiv_2609_37508.summable_inv_mul_ordTwo_rpow` and
   `Papers.arxiv_2609_37508.summable_ite_odd_inv_mul_ordTwo_rpow`:
   for every `ε` with `0 < ε < 1`, the reciprocal series
   `∑_{d odd} 1 / (d * (ordTwo d) ^ (1 - ε))` converges.

## Main declarations

* `Papers.arxiv_2609_37508.sigma_one_div_le_const_mul_log_log`: upper bound
  `σ₁(n) / n ≤ C * log (log (3 * n))` for `1 ≤ n`.
* `Papers.arxiv_2609_37508.ordTwoSmallSum_le_const_mul_log`: uniform bound
  `ordTwoSmallSum T ≤ C * log T` for `2 ≤ T`.
* `Papers.arxiv_2609_37508.summable_inv_mul_ordTwo_rpow`: summability over `{d : ℕ // Odd d}` of
  `1 / (d * (ordTwo d) ^ (1 - ε))` for `0 < ε < 1`.
* `Papers.arxiv_2609_37508.summable_ite_odd_inv_mul_ordTwo_rpow`: indicator-on-`ℕ` summability of
  `if Odd d then 1 / (d * (ordTwo d) ^ (1 - ε)) else 0` for `0 < ε < 1`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (Lemma 2.2).
-/

@[expose] public section

namespace Papers.arxiv_2609_37508

private lemma one_lt_log_three : 1 < Real.log 3 := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three

private lemma log_log_three_pos : 0 < Real.log (Real.log 3) :=
  Real.log_pos one_lt_log_three

private lemma reciprocalDivisorSum_le_self (n : ℕ) :
    Nat.reciprocalDivisorSum n ≤ (n : ℝ) := by
  rw [Nat.reciprocalDivisorSum_def]
  have hle : ∑ d ∈ n.divisors, (d : ℝ)⁻¹ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    exact inv_le_one_of_one_le₀ hd1
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have hcard : n.divisors.card ≤ n := by
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  calc ∑ d ∈ n.divisors, (d : ℝ)⁻¹
      ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := hle
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast hcard

/-- Standard divisor-sum upper bound: there exists `C > 0` such that
`(ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ≤ C * Real.log (Real.log (3 * (n : ℝ)))`
for every natural number `n ≥ 1`. -/
theorem sigma_one_div_le_const_mul_log_log :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ≤ C * Real.log (Real.log (3 * (n : ℝ))) := by
  let c₀ : ℝ := Real.log (Real.log 3)
  have hc₀ : 0 < c₀ := log_log_three_pos
  let C : ℝ := max (Real.exp 11) (7 / c₀)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 11) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3n : (3 : ℝ) ≤ 3 * (n : ℝ) := by linarith
  have hloglog3n : c₀ ≤ Real.log (Real.log (3 * (n : ℝ))) :=
    Real.log_le_log (zero_lt_one.trans one_lt_log_three)
      (Real.log_le_log (by norm_num) h3n)
  have hloglog3n_nonneg : 0 ≤ Real.log (Real.log (3 * (n : ℝ))) := hc₀.le.trans hloglog3n
  rw [← Nat.reciprocalDivisorSum_eq_sigma_div hn0]
  by_cases hn8 : 8 ≤ n
  · have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact Real.log_pos this
    have hloglog_mono : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (3 * (n : ℝ))) :=
      Real.log_le_log hlogn_pos (Real.log_le_log hn_pos (by linarith))
    calc Nat.reciprocalDivisorSum n
        ≤ (n : ℝ) / (n.totient : ℝ) := Nat.reciprocalDivisorSum_le_div_totient hn0
      _ ≤ Real.exp 11 * Real.log (Real.log (n : ℝ)) := Nat.div_totient_le_const_mul_log_log hn8
      _ ≤ Real.exp 11 * Real.log (Real.log (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hloglog_mono (Real.exp_pos 11).le
      _ ≤ C * Real.log (Real.log (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hloglog3n_nonneg
  · have hn7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    calc Nat.reciprocalDivisorSum n
        ≤ (n : ℝ) := reciprocalDivisorSum_le_self n
      _ ≤ 7 := hn7
      _ = (7 / c₀) * c₀ := by field_simp [hc₀.ne']
      _ ≤ C * c₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀.le
      _ ≤ C * Real.log (Real.log (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hloglog3n hC_pos.le

private lemma ordTwoSmallFinset_subset_divisors (T : ℝ) :
    ordTwoSmallFinset T ⊆ (ordTwoBound T).divisors := by
  intro d hd
  obtain ⟨hd_odd, hle⟩ := mem_ordTwoSmallFinset_iff.mp hd
  refine Nat.mem_divisors.mpr ⟨?_, (ordTwoBound_pos T).ne'⟩
  have hmem : ordTwo d ∈ Finset.Icc 1 ⌊T⌋₊ :=
    Finset.mem_Icc.mpr ⟨ordTwo_pos_of_odd hd_odd, Nat.le_floor hle⟩
  rw [ordTwoBound_def]
  exact dvd_trans (ordTwo_dvd_two_pow_sub_one hd_odd)
    (Finset.dvd_prod_of_mem (fun j ↦ 2 ^ j - 1) hmem)

private lemma log_three_mul_ordTwoBound_le {T : ℝ} (hT : 2 ≤ T) :
    Real.log (3 * (ordTwoBound T : ℝ)) ≤ 2 * T ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  have hbound_nat : ordTwoBound T ≤ 2 ^ (⌊T⌋₊ * ⌊T⌋₊) := by
    rw [ordTwoBound_def]
    calc ∏ j ∈ Finset.Icc 1 ⌊T⌋₊, (2 ^ j - 1)
        ≤ ∏ _j ∈ Finset.Icc 1 ⌊T⌋₊, 2 ^ ⌊T⌋₊ := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right two_pos (Finset.mem_Icc.mp hj).2)
      _ = (2 ^ ⌊T⌋₊) ^ (Finset.Icc 1 ⌊T⌋₊).card := Finset.prod_const _
      _ = (2 ^ ⌊T⌋₊) ^ ⌊T⌋₊ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ = 2 ^ (⌊T⌋₊ * ⌊T⌋₊) := (pow_mul 2 ⌊T⌋₊ ⌊T⌋₊).symm
  have hbound_real : 3 * (ordTwoBound T : ℝ) ≤ 3 * (2 : ℝ) ^ (⌊T⌋₊ * ⌊T⌋₊) := by
    exact_mod_cast Nat.mul_le_mul_left 3 hbound_nat
  have hpos_lhs : 0 < 3 * (ordTwoBound T : ℝ) := by
    have := ordTwoBound_pos T
    positivity
  have hlog_le : Real.log (3 * (ordTwoBound T : ℝ)) ≤
      Real.log (3 * (2 : ℝ) ^ (⌊T⌋₊ * ⌊T⌋₊)) :=
    Real.log_le_log hpos_lhs hbound_real
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)), Real.log_pow] at hlog_le
  have hfl : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT0
  have hfl_sq : ((⌊T⌋₊ * ⌊T⌋₊ : ℕ) : ℝ) ≤ T ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊T⌋₊]
  have hlog2_le : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlog3_le : Real.log 3 ≤ 1.1 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul : ((⌊T⌋₊ * ⌊T⌋₊ : ℕ) : ℝ) * Real.log 2 ≤ T ^ 2 * 0.7 :=
    mul_le_mul hfl_sq hlog2_le hlog2_nonneg (by positivity)
  nlinarith

/-- Uniform reciprocal-sum bound for odd moduli with small multiplicative order of `2`:
there exists `C > 0` such that `Papers.arxiv_2609_37508.ordTwoSmallSum T ≤ C * Real.log T` for all
`T ≥ 2`. -/
theorem ordTwoSmallSum_le_const_mul_log :
    ∃ C > (0 : ℝ), ∀ T : ℝ, 2 ≤ T → ordTwoSmallSum T ≤ C * Real.log T := by
  obtain ⟨C₁, hC₁_pos, hsigma⟩ := sigma_one_div_le_const_mul_log_log
  refine ⟨3 * C₁, by positivity, fun T hT ↦ ?_⟩
  have hNpos : 0 < ordTwoBound T := ordTwoBound_pos T
  have hsum_le_rec : ordTwoSmallSum T ≤ Nat.reciprocalDivisorSum (ordTwoBound T) := by
    rw [ordTwoSmallSum_def, Nat.reciprocalDivisorSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (ordTwoSmallFinset_subset_divisors T)
      fun _ _ _ ↦ by positivity
  have hrec_eq : Nat.reciprocalDivisorSum (ordTwoBound T) =
      (ArithmeticFunction.sigma 1 (ordTwoBound T) : ℝ) / (ordTwoBound T : ℝ) :=
    Nat.reciprocalDivisorSum_eq_sigma_div hNpos.ne'
  have h1 : (ArithmeticFunction.sigma 1 (ordTwoBound T) : ℝ) / (ordTwoBound T : ℝ) ≤
      C₁ * Real.log (Real.log (3 * (ordTwoBound T : ℝ))) :=
    hsigma (ordTwoBound T) hNpos
  have h3N : (3 : ℝ) ≤ 3 * (ordTwoBound T : ℝ) := by
    have : (1 : ℝ) ≤ (ordTwoBound T : ℝ) := by exact_mod_cast hNpos
    linarith
  have hlog3N_pos : 0 < Real.log (3 * (ordTwoBound T : ℝ)) :=
    lt_of_lt_of_le (zero_lt_one.trans one_lt_log_three) (Real.log_le_log (by norm_num) h3N)
  have hloglog : Real.log (Real.log (3 * (ordTwoBound T : ℝ))) ≤ Real.log (2 * T ^ 2) :=
    Real.log_le_log hlog3N_pos (log_three_mul_ordTwoBound_le hT)
  have hlog_2T2 : Real.log (2 * T ^ 2) ≤ 3 * Real.log T := by
    have hTpos : 0 < T := by linarith
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hTpos.ne'), Real.log_pow]
    have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    push_cast
    linarith
  calc ordTwoSmallSum T
      ≤ C₁ * Real.log (Real.log (3 * (ordTwoBound T : ℝ))) :=
        hsum_le_rec.trans (hrec_eq ▸ h1)
    _ ≤ C₁ * (3 * Real.log T) :=
        mul_le_mul_of_nonneg_left (hloglog.trans hlog_2T2) hC₁_pos.le
    _ = (3 * C₁) * Real.log T := by ring

private lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀' hδ).mpr (by linarith)

private lemma rpow_neg_sub_succ_rpow_neg_le {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-p) - ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ p * (k : ℝ) ^ (-(p + 1)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-p)
  let s : Set ℝ := Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs : Convex ℝ s := convex_Icc _ _
  have hderiv : ∀ x ∈ s, HasDerivWithinAt f ((-p) * x ^ (-p - 1)) s x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    exact (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).hasDerivWithinAt
  have hbound : ∀ x ∈ s, ‖(-p) * x ^ (-p - 1)‖ ≤ p * (k : ℝ) ^ (-(p + 1)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have hrpow_nonneg : 0 ≤ x ^ (-p - 1) := Real.rpow_nonneg hx_pos.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg (neg_lt_zero.mpr hp), neg_neg,
      abs_of_nonneg hrpow_nonneg, show -p - 1 = -(p + 1) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    exact Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)
  have hmvt := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ k))
    (Set.right_mem_Icc.mpr (by exact_mod_cast Nat.le_succ k))
  have hdist : ‖((k + 1 : ℕ) : ℝ) - (k : ℝ)‖ = 1 := by
    push_cast
    norm_num
  rw [hdist, mul_one, Real.norm_eq_abs] at hmvt
  exact (le_abs_self _).trans (by simpa [f, abs_sub_comm] using hmvt)

private lemma sum_Icc_sub_mul_eq_summation_by_parts (A w : ℕ → ℝ) (hA0 : A 0 = 0)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (A k - A (k - 1)) * w k =
      A K * w K + ∑ k ∈ Finset.Ico 1 K, A k * (w k - w (k + 1)) := by
  induction K, hK using Nat.le_induction with
  | base => simp [hA0]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_filter_ordTwo_eq_inv_le (F : Finset {d : ℕ // Odd d}) {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ F.filter (fun d ↦ ordTwo d.1 = k), (d.1 : ℝ)⁻¹ ≤
      ordTwoSmallSum (k : ℝ) - ordTwoSmallSum ((k - 1 : ℕ) : ℝ) := by
  have hsub_fin : ordTwoSmallFinset ((k - 1 : ℕ) : ℝ) ⊆ ordTwoSmallFinset (k : ℝ) := by
    intro n hn
    rw [mem_ordTwoSmallFinset_iff] at hn ⊢
    exact ⟨hn.1, hn.2.trans (by exact_mod_cast Nat.sub_le k 1)⟩
  have hsdiff : ordTwoSmallSum (k : ℝ) - ordTwoSmallSum ((k - 1 : ℕ) : ℝ) =
      ∑ n ∈ ordTwoSmallFinset (k : ℝ) \ ordTwoSmallFinset ((k - 1 : ℕ) : ℝ), (n : ℝ)⁻¹ := by
    rw [ordTwoSmallSum_def, ordTwoSmallSum_def, sub_eq_iff_eq_add]
    exact (Finset.sum_sdiff hsub_fin).symm
  rw [hsdiff]
  let emb : {d : ℕ // Odd d} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ∑ d ∈ F.filter (fun d ↦ ordTwo d.1 = k), (d.1 : ℝ)⁻¹ =
      ∑ n ∈ (F.filter (fun d ↦ ordTwo d.1 = k)).map emb, (n : ℝ)⁻¹ :=
    (Finset.sum_map _ emb (fun n : ℕ ↦ (n : ℝ)⁻¹)).symm
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
  intro n hn
  rw [Finset.mem_map] at hn
  obtain ⟨d, hd, hdn⟩ := hn
  have hord : ordTwo d.1 = k := (Finset.mem_filter.mp hd).2
  change d.1 = n at hdn
  subst hdn
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · exact mem_ordTwoSmallFinset_iff.mpr ⟨d.2, by rw [hord]⟩
  · rw [mem_ordTwoSmallFinset_iff]
    rintro ⟨_, hle⟩
    have hle_nat : ordTwo d.1 ≤ k - 1 := by exact_mod_cast hle
    omega

/-- Convergence of the reciprocal multiplicative-order series over odd positive integers:
for every `0 < ε < 1`, `fun d : {d : ℕ // Odd d} ↦ 1 / (d * (ordTwo d) ^ (1 - ε))` is summable. -/
theorem summable_inv_mul_ordTwo_rpow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Summable fun d : {d : ℕ // Odd d} ↦ (1 : ℝ) / ((d : ℝ) * (ordTwo d.1 : ℝ) ^ (1 - ε)) := by
  obtain ⟨C, hC_pos, hord_bound⟩ := ordTwoSmallSum_le_const_mul_log
  let p : ℝ := 1 - ε
  have hp_pos : 0 < p := sub_pos.mpr hε1
  let δ : ℝ := min (ε / 2) ((1 - ε) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε0) (half_pos hp_pos)
  have hδ_le : δ ≤ (1 - ε) / 2 := min_le_right _ _
  let q : ℝ := 2 - ε - δ
  have hq_gt : 1 < q := by dsimp [q]; linarith
  have hsumm_tail : Summable fun k : ℕ ↦ (k : ℝ) ^ (-q) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let C' : ℝ := C * (p / δ)
  let B : ℝ := C / p + 1 + C' * ∑' k : ℕ, (k : ℝ) ^ (-q)
  refine summable_of_sum_le (c := B) (fun _ ↦ by positivity) fun F ↦ ?_
  let K : ℕ := max 2 (F.sup fun d ↦ ordTwo d.1)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by omega
  let A : ℕ → ℝ := fun k ↦ ordTwoSmallSum (k : ℝ)
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-p)
  have hA0 : A 0 = 0 := ordTwoSmallSum_eq_zero_of_lt_one (by norm_num)
  have hmaps : ∀ d ∈ F, ordTwo d.1 ∈ Finset.Icc 1 K := fun d hd ↦
    Finset.mem_Icc.mpr ⟨ordTwo_pos_of_odd d.2,
      (Finset.le_sup (f := fun x : {d : ℕ // Odd d} ↦ ordTwo x.1) hd).trans (le_max_right _ _)⟩
  have hdecomp : ∑ d ∈ F, (1 : ℝ) / ((d : ℝ) * (ordTwo d.1 : ℝ) ^ p) =
      ∑ k ∈ Finset.Icc 1 K,
        ∑ d ∈ F.filter (fun d ↦ ordTwo d.1 = k), (d.1 : ℝ)⁻¹ * w k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    have hk_eq : ordTwo d.1 = k := (Finset.mem_filter.mp hd).2
    dsimp [w]
    rw [hk_eq, one_div, mul_inv, ← Real.rpow_neg (Nat.cast_nonneg k)]
  have hstep1 : ∑ k ∈ Finset.Icc 1 K,
      ∑ d ∈ F.filter (fun d ↦ ordTwo d.1 = k), (d.1 : ℝ)⁻¹ * w k ≤
      ∑ k ∈ Finset.Icc 1 K, (A k - A (k - 1)) * w k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_filter_ordTwo_eq_inv_le F (Finset.mem_Icc.mp hk).1)
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hsbp : ∑ k ∈ Finset.Icc 1 K, (A k - A (k - 1)) * w k =
      A K * w K + ∑ k ∈ Finset.Ico 1 K, A k * (w k - w (k + 1)) :=
    sum_Icc_sub_mul_eq_summation_by_parts A w hA0 hK1
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hAK_bound : A K * w K ≤ C / p := by
    have hAK : A K ≤ C * Real.log (K : ℝ) := hord_bound (K : ℝ) hK_real
    have hlogK : Real.log (K : ℝ) ≤ (K : ℝ) ^ p / p := log_le_rpow_div hK_pos hp_pos
    have hK_pow : (K : ℝ) ^ p * w K = 1 := by
      dsimp [w]
      rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
    calc A K * w K
        ≤ (C * Real.log (K : ℝ)) * w K :=
          mul_le_mul_of_nonneg_right hAK (Real.rpow_nonneg hK_pos.le _)
      _ ≤ (C * ((K : ℝ) ^ p / p)) * w K := by gcongr
      _ = (C / p) * ((K : ℝ) ^ p * w K) := by ring
      _ = C / p := by rw [hK_pow, mul_one]
  have hsplit_ico : ∑ k ∈ Finset.Ico 1 K, A k * (w k - w (k + 1)) =
      A 1 * (w 1 - w 2) + ∑ k ∈ Finset.Ico 2 K, A k * (w k - w (k + 1)) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hterm1 : A 1 * (w 1 - w 2) ≤ 1 := by
    have hA1 : A 1 = 1 := by
      simpa [A] using ordTwoSmallSum_one
    have hw1 : w 1 = 1 := by simp [w]
    have hw2_nonneg : 0 ≤ w 2 := Real.rpow_nonneg (by norm_num) _
    rw [hA1, hw1, one_mul]
    linarith
  have htail_sum : ∑ k ∈ Finset.Ico 2 K, A k * (w k - w (k + 1)) ≤
      C' * ∑' k : ℕ, (k : ℝ) ^ (-q) := by
    have hterm_le : ∀ k ∈ Finset.Ico 2 K,
        A k * (w k - w (k + 1)) ≤ C' * (k : ℝ) ^ (-q) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hAk_nonneg : 0 ≤ A k := ordTwoSmallSum_nonneg _
      have hAk : A k ≤ C * Real.log (k : ℝ) := hord_bound (k : ℝ) (by exact_mod_cast hk2)
      have hw_diff_nonneg : 0 ≤ w k - w (k + 1) := by
        dsimp [w]
        exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hk_pos
          (by exact_mod_cast Nat.le_succ k) (by linarith))
      have hw_diff : w k - w (k + 1) ≤ p * (k : ℝ) ^ (-(p + 1)) :=
        rpow_neg_sub_succ_rpow_neg_le hp_pos hk1
      have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) ^ δ / δ := log_le_rpow_div hk_pos hδ_pos
      have hexp : (k : ℝ) ^ δ * (k : ℝ) ^ (-(p + 1)) = (k : ℝ) ^ (-q) := by
        rw [← Real.rpow_add hk_pos]
        congr 1
        dsimp [p, q]
        ring
      calc A k * (w k - w (k + 1))
          ≤ (C * Real.log (k : ℝ)) * (p * (k : ℝ) ^ (-(p + 1))) :=
            mul_le_mul hAk hw_diff hw_diff_nonneg (mul_nonneg hC_pos.le (Real.log_natCast_nonneg k))
        _ ≤ (C * ((k : ℝ) ^ δ / δ)) * (p * (k : ℝ) ^ (-(p + 1))) := by gcongr
        _ = C' * ((k : ℝ) ^ δ * (k : ℝ) ^ (-(p + 1))) := by dsimp [C']; ring
        _ = C' * (k : ℝ) ^ (-q) := by rw [hexp]
    calc ∑ k ∈ Finset.Ico 2 K, A k * (w k - w (k + 1))
        ≤ ∑ k ∈ Finset.Ico 2 K, C' * (k : ℝ) ^ (-q) := Finset.sum_le_sum hterm_le
      _ = C' * ∑ k ∈ Finset.Ico 2 K, (k : ℝ) ^ (-q) := (Finset.mul_sum _ _ _).symm
      _ ≤ C' * ∑' k : ℕ, (k : ℝ) ^ (-q) := by
          gcongr
          exact hsumm_tail.sum_le_tsum (Finset.Ico 2 K) fun k _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg k) _
  calc ∑ d ∈ F, (1 : ℝ) / ((d : ℝ) * (ordTwo d.1 : ℝ) ^ (1 - ε))
      = ∑ d ∈ F, (1 : ℝ) / ((d : ℝ) * (ordTwo d.1 : ℝ) ^ p) := rfl
    _ ≤ A K * w K + ∑ k ∈ Finset.Ico 1 K, A k * (w k - w (k + 1)) :=
        hdecomp.le.trans (hstep1.trans hsbp.le)
    _ = A K * w K + (A 1 * (w 1 - w 2) + ∑ k ∈ Finset.Ico 2 K, A k * (w k - w (k + 1))) := by
        rw [hsplit_ico]
    _ ≤ B := by linarith

/-- Indicator form of `Papers.arxiv_2609_37508.summable_inv_mul_ordTwo_rpow` over `ℕ`: for every
`0 < ε < 1`, `fun d : ℕ ↦ if Odd d then 1 / (d * (ordTwo d) ^ (1 - ε)) else 0` is summable. -/
theorem summable_ite_odd_inv_mul_ordTwo_rpow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Summable fun d : ℕ ↦ if Odd d then (1 : ℝ) / ((d : ℝ) * (ordTwo d : ℝ) ^ (1 - ε)) else 0 := by
  have hsub := summable_inv_mul_ordTwo_rpow hε0 hε1
  have hcoe : Summable ((fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) * (ordTwo d : ℝ) ^ (1 - ε))) ∘
      (Subtype.val : {d : ℕ | Odd d} → ℕ)) := hsub
  rw [summable_subtype_iff_indicator] at hcoe
  refine hcoe.congr fun d ↦ ?_
  by_cases hd : Odd d <;> simp [hd]

end Papers.arxiv_2609_37508
