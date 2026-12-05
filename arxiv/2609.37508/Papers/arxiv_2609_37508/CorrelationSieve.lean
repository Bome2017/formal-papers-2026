module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_37508.Defs

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.Sieve.BetaSieveLemma
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Sieve Correlation Estimate for Sums of Two Squares

This module formalizes the uniform upper-bound sieve estimate for shifted correlations of sums of
two squares $\mathcal{S} = \{a^2 + b^2 : a, b \in \mathbb{Z}_{\ge 0}\}$, together with its
odd-divisor corollary, following Xiangyu Wang's *A Short Proof of a Theorem of Pan and Zhang*
(`main.tex`, `arXiv:2609.37508`):

1. `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le`: for $x \ge 2$ and every nonzero integer
   $h$, uniformly in $h$,
   $$\#\{n \le x : n \in \mathcal{S},\, n + h \in \mathcal{S}\} \ll
   \frac{x}{\log x} \prod_{\substack{p \mid h \\ p \equiv 3 \pmod 4}} (1 + 1 / p).$$
2. `Papers.arxiv_2609_37508.prod_one_add_inv_le_sum_odd_divisors`: for every nonzero natural number
   $h$,
   $$\prod_{\substack{p \mid h \\ p \equiv 3 \pmod 4}} \left(1 + \frac{1}{p}\right) \le
   \sum_{\substack{d \mid h \\ d\ \mathrm{odd}}} \frac{1}{d}.$$
3. `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le_sum_odd_divisors`: the resulting
   odd-divisor correlation bound for positive integers $h$.

## Main declarations

* `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le`
* `Papers.arxiv_2609_37508.prod_one_add_inv_le_sum_odd_divisors`
* `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le_sum_odd_divisors`

## Source correspondence

Corresponds to `main.tex`:

* Section 2 (Lemma 2.1): `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le`,
  `Papers.arxiv_2609_37508.prod_one_add_inv_le_sum_odd_divisors`,
  `Papers.arxiv_2609_37508.correlation_sumTwoSquares_le_sum_odd_divisors`.
-/

public section

namespace Papers.arxiv_2609_37508

/-! ### Elementary Real, Divisor, and Reciprocal Helpers -/

private lemma one_sub_div_pos {p : ℕ} (hp : 3 ≤ p) {c : ℝ} (hc : c ≤ 2) :
    0 < 1 - c / (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private lemma one_sub_ratio_nonneg {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) :=
  (_root_.div_pos (one_sub_div_pos hp (by norm_num)) (one_sub_div_pos hp le_rfl)).le

private lemma one_le_one_sub_ratio {p : ℕ} (hp : 3 ≤ p) :
    1 ≤ (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [one_le_div (one_sub_div_pos hp le_rfl)]
  linarith [show 1 / (p : ℝ) ≤ 2 / (p : ℝ) by gcongr; norm_num]

private lemma one_le_div_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ x / Real.log x := by
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  exact (one_le_div hlog_pos).mpr (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)])

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)]
  rw [Real.log_rpow hx0] at h1
  exact (le_inv_mul_iff₀ hδ).mpr h1

private lemma rpow_mul_log_le_forty {x a : ℝ} (hx : 1 ≤ x) (ha : a ≤ 39 / 40) :
    x ^ a * Real.log x ≤ 40 * x := by
  have hlog := log_le_inv_mul_rpow hx (by norm_num : (0 : ℝ) < 1 / 40)
  calc x ^ a * Real.log x
      ≤ x ^ a * ((1 / 40 : ℝ)⁻¹ * x ^ (1 / 40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (by linarith) _)
    _ = 40 * (x ^ a * x ^ (1 / 40 : ℝ)) := by norm_num; ring
    _ = 40 * x ^ (a + 1 / 40) := by rw [← Real.rpow_add (by linarith)]
    _ ≤ 40 * x ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
    _ = 40 * x := by rw [Real.rpow_one]

private lemma one_le_prod_one_add_inv (S : Finset ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (by linarith [show (0 : ℝ) ≤ (a : ℝ)⁻¹ by positivity]) ih

private lemma sum_Icc_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith

private lemma sum_Icc_divisors_card_le_mul_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hswap : ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (k ∣ ·)).card : ℝ) := by
    have hrow : ∀ d ∈ Finset.Icc 1 N,
        (d.divisors.card : ℝ) = ∑ k ∈ Finset.Icc 1 N, if k ∣ d then (1 : ℝ) else 0 := fun d hd ↦ by
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdN := (Finset.mem_Icc.mp hd).2
      have hsub : d.divisors = (Finset.Icc 1 N).filter (· ∣ d) := by
        ext k; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hkd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hkd hd1,
          (Nat.le_of_dvd hd1 hkd).trans hdN⟩, hkd⟩, fun ⟨_, hkd⟩ ↦ ⟨hkd, by omega⟩⟩
      rw [hsub, Finset.sum_boole]
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_boole]
  rw [hswap]
  have hcol : ∀ k ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (k ∣ ·)).card : ℝ) ≤ (N : ℝ) * (k : ℝ)⁻¹ := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hsub : (Finset.Icc 1 N).filter (k ∣ ·) ⊆ (Finset.Icc 1 (N / k)).image (k * ·) := by
      intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdIcc, m, rfl⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hdIcc
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, (Nat.le_div_iff_mul_le hk1).mpr
        (by linarith [mul_comm k m, (Finset.mem_Icc.mp hdIcc).2])⟩, rfl⟩
    have hcard : ((Finset.Icc 1 N).filter (k ∣ ·)).card ≤ N / k :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self N k
    exact ((Nat.cast_le (α := ℝ)).mpr hcard).trans (hdiv.trans_eq (div_eq_mul_inv _ _))
  refine (Finset.sum_le_sum hcol).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log N hN) (Nat.cast_nonneg N)

private lemma sum_Icc_inv_sq_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ b ∈ Finset.Icc (M + 1) K, ((b : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
  have hsub : ∀ R : ℕ, M ≤ R →
      ∑ b ∈ Finset.Icc (M + 1) R, ((b : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - (R : ℝ)⁻¹ := by
    intro R hMR
    induction R, hMR using Nat.le_induction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hM.trans hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [show (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ by
          field_simp [hk_pos.ne', hk1_pos.ne']; push_cast; ring]
        refine inv_anti₀ (mul_pos hk_pos hk1_pos) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hk1_pos.le
      linarith
  rcases le_or_gt M K with hMK | hKM
  · linarith [hsub K hMK, show (0 : ℝ) ≤ (K : ℝ)⁻¹ by positivity]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-! ### Peeling Lemma and Large-Divisor Tail Bound -/

private lemma exists_dvd_between_of_primeFactors_le :
    ∀ d : ℕ, 1 ≤ d → ∀ {z Y : ℝ}, 1 ≤ Y →
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) → Y < (d : ℝ) →
        ∃ b : ℕ, b ∣ d ∧ Y < (b : ℝ) ∧ (b : ℝ) ≤ Y * z := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd z Y hY hp hYd
    by_cases hdYz : (d : ℝ) ≤ Y * z
    · exact ⟨d, dvd_rfl, hYd, hdYz⟩
    · have hYz_lt : Y * z < (d : ℝ) := lt_of_not_ge hdYz
      have hd2 : 2 ≤ d := by exact_mod_cast (hY.trans_lt hYd : (1 : ℝ) < d)
      let p := d.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      have hp_le : (p : ℝ) ≤ z := hp p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩)
      let d' := d / p
      have hd'_lt : d' < d := Nat.div_lt_self (by omega) hp_prime.two_le
      have hd'_dvd : d' ∣ d := Nat.div_dvd_of_dvd hp_dvd
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
      have hd'_pf : ∀ q ∈ d'.primeFactors, (q : ℝ) ≤ z := fun q hq ↦
        hp q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans hd'_dvd, by omega⟩)
      have hYd' : Y < (d' : ℝ) := by
        have hmul : (d' : ℝ) * (p : ℝ) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel hp_dvd
        have hYzp : Y * (p : ℝ) ≤ Y * z := mul_le_mul_of_nonneg_left hp_le (by linarith)
        nlinarith
      obtain ⟨b, hbd', hb_lo, hb_hi⟩ := ih d' hd'_lt hd'_pos hY hd'_pf hYd'
      exact ⟨b, hbd'.trans hd'_dvd, hb_lo, hb_hi⟩

private lemma card_Icc_dvd_sq_or_add_dvd_sq_le (N b h : ℕ) (hb : 1 ≤ b) :
    (((Finset.Icc 1 N).filter fun n ↦ b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h).card : ℝ) ≤
      2 * (N : ℝ) / (b : ℝ) ^ 2 + 1 := by
  have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb
  have hsplit : (Finset.Icc 1 N).filter (fun n ↦ b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ b ^ 2 ∣ n) ∪
        (Finset.Icc 1 N).filter (fun n ↦ b ^ 2 ∣ n + h) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, h0 | h1⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, h1⟩)
  have h1 : ((Finset.Icc 1 N).filter fun n ↦ b ^ 2 ∣ n).card ≤ N / b ^ 2 :=
    (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (N / b ^ 2)) (fun n ↦ n / b ^ 2)
      (fun n hn ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnIcc, hdvd⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnIcc).1 hdvd)
          hb2_pos, Nat.div_le_div_right (Finset.mem_Icc.mp hnIcc).2⟩)
      fun n₁ hn₁ n₂ hn₂ heq ↦ by
        dsimp only at heq
        rw [← Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2, heq,
          Nat.div_mul_cancel (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2]).trans (by simp)
  have h2 : ((Finset.Icc 1 N).filter fun n ↦ b ^ 2 ∣ n + h).card ≤ N / b ^ 2 + 1 :=
    (Finset.card_le_card_of_injOn (t := Finset.range (N / b ^ 2 + 1)) (fun n ↦ (n - 1) / b ^ 2)
      (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1).2; omega))))
      fun n₁ hn₁ n₂ hn₂ heq ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn₁) with ⟨hn₁Icc, hd₁⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn₂) with ⟨hn₂Icc, hd₂⟩
        have h1pos := (Finset.mem_Icc.mp hn₁Icc).1
        have h2pos := (Finset.mem_Icc.mp hn₂Icc).1
        dsimp only at heq
        have haux : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≤ v → (u - 1) / b ^ 2 = (v - 1) / b ^ 2 →
            b ^ 2 ∣ u + h → b ^ 2 ∣ v + h → u = v := fun u v hu1 hv1 huv hq hud hvd ↦ by
          have hdvd_diff : b ^ 2 ∣ v - u := by
            rw [show v - u = (v + h) - (u + h) by omega]; exact Nat.dvd_sub hvd hud
          let q := (v - 1) / b ^ 2
          have h1 : b ^ 2 * q + (u - 1) % b ^ 2 = u - 1 := by
            dsimp only [q]; rw [← hq]; exact Nat.div_add_mod (u - 1) (b ^ 2)
          have h2 : b ^ 2 * q + (v - 1) % b ^ 2 = v - 1 := Nat.div_add_mod (v - 1) (b ^ 2)
          have hsub1 : v - u = (v - 1) - (u - 1) := by omega
          have hle1 : b ^ 2 * q ≤ u - 1 := h1 ▸ Nat.le_add_right _ _
          have hle2 : v - 1 < b ^ 2 * q + b ^ 2 := by linarith [h2, Nat.mod_lt (v - 1) hb2_pos]
          have hlt_diff : v - u < b ^ 2 := by omega
          have := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff; omega
        rcases le_total n₁ n₂ with hle | hle
        · exact haux n₁ n₂ h1pos h2pos hle heq hd₁ hd₂
        · exact (haux n₂ n₁ h2pos h1pos hle heq.symm hd₂ hd₁).symm).trans (by simp)
  have hcard : ((Finset.Icc 1 N).filter fun n ↦ b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h).card ≤
      2 * (N / b ^ 2) + 1 := by
    have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _); omega
  have hb2_r : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  have hdiv : ((N / b ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) ^ 2 := by
    rw [le_div_iff₀ hb2_r]; exact_mod_cast Nat.div_mul_le_self N (b ^ 2)
  calc (((Finset.Icc 1 N).filter fun n ↦ b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h).card : ℝ)
      ≤ 2 * ((N / b ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ 2 * (N : ℝ) / (b : ℝ) ^ 2 + 1 := by rw [mul_div_assoc]; gcongr

private lemma card_large_d_le {x : ℝ} (hx : Real.exp 608 ≤ x) (h : ℕ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
      ∃ b ∈ Finset.Icc (⌊x ^ (1 / 10 : ℝ)⌋₊ + 1) ⌊x ^ (1 / 8 : ℝ)⌋₊,
        b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h).card : ℝ) ≤
      4 * x ^ (9 / 10 : ℝ) + x ^ (1 / 8 : ℝ) := by
  classical
  let M := ⌊x ^ (1 / 10 : ℝ)⌋₊
  let K := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (608 : ℝ)]
  have hpow10 := Real.rpow_le_rpow (Real.exp_pos 10).le
    ((Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 608)).trans hx) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hx10 : 2 ≤ x ^ (1 / 10 : ℝ) := by
    rw [← Real.exp_mul, show (10 : ℝ) * (1 / 10) = 1 by norm_num] at hpow10
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hM1 : 1 ≤ M := Nat.le_floor (by linarith)
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
      ∃ b ∈ Finset.Icc (M + 1) K, b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h) ⊆
      (Finset.Icc (M + 1) K).biUnion fun b ↦
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, b, hb, hbn⟩
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hnIcc, hbn⟩⟩
  have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
      ∃ b ∈ Finset.Icc (M + 1) K, b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h).card : ℝ) ≤
      2 * x * (∑ b ∈ Finset.Icc (M + 1) K, ((b : ℝ) ^ 2)⁻¹) +
        ((Finset.Icc (M + 1) K).card : ℝ) := by
    refine ((Nat.cast_le (α := ℝ)).mpr
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    rw [Nat.cast_sum, show ((Finset.Icc (M + 1) K).card : ℝ) =
      ∑ _b ∈ Finset.Icc (M + 1) K, (1 : ℝ) by simp]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    rw [← div_eq_mul_inv]
    exact (card_Icc_dvd_sq_or_add_dvd_sq_le ⌊x⌋₊ b h hb1).trans (by gcongr)
  have hM_ge : x ^ (1 / 10 : ℝ) / 2 ≤ (M : ℝ) := by
    have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith [Nat.lt_floor_add_one (x ^ (1 / 10 : ℝ))]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hterm1 : 2 * x * (M : ℝ)⁻¹ ≤ 4 * x ^ (9 / 10 : ℝ) := by
    have h1 : (M : ℝ)⁻¹ ≤ 2 / x ^ (1 / 10 : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hM_pos (by positivity)]; linarith
    have h2 : x * (x ^ (1 / 10 : ℝ))⁻¹ = x ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_neg (by linarith)]
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc 2 * x * (M : ℝ)⁻¹ ≤ 2 * x * (2 / x ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * x ^ (9 / 10 : ℝ) := by rw [div_eq_mul_inv, ← h2]; ring
  have hterm2 : ((Finset.Icc (M + 1) K).card : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
    ((Nat.cast_le (α := ℝ)).mpr (by simp only [Nat.card_Icc]; omega)).trans
      (Nat.floor_le (by positivity))
  have h2x_inv : 2 * x * (∑ b ∈ Finset.Icc (M + 1) K, ((b : ℝ) ^ 2)⁻¹) ≤ 2 * x * (M : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le M K hM1) (by positivity)
  linarith

/-! ### $P_z$-Square-Part Factorization -/

private noncomputable def pModSet (z : ℝ) : Finset ℕ := Nat.primesMod 4 3 z

private lemma mem_pModSet_iff {z : ℝ} {p : ℕ} :
    p ∈ pModSet z ↔ p.Prime ∧ (p : ℝ) ≤ z ∧ p % 4 = 3 := by
  rw [pModSet, Nat.mem_primesMod_iff]
  change p.Prime ∧ (p : ℝ) ≤ z ∧ (p : ℤ) ≡ ((3 : ℕ) : ℤ) [ZMOD ((4 : ℕ) : ℤ)] ↔ _
  rw [Int.natCast_modEq_iff, Nat.ModEq]

private lemma three_le_of_mem_pModSet {z : ℝ} {p : ℕ} (hp : p ∈ pModSet z) : 3 ≤ p := by
  have := (mem_pModSet_iff.mp hp).2.2; omega

private noncomputable def pPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ pModSet z, p ^ (n.factorization p / 2)

private lemma one_le_pPart (z : ℝ) (n : ℕ) : 1 ≤ pPart z n :=
  Finset.prod_pos fun _ hp ↦ pow_pos (mem_pModSet_iff.mp hp).1.pos _

private lemma pPart_primeFactors_subset (z : ℝ) (n : ℕ) :
    (pPart z n).primeFactors ⊆ pModSet z := fun q hq ↦ by
  have hqp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨p, hp, hqp_dvd⟩ := (hqp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
  have hqp_eq : q = p := ((Nat.dvd_prime (mem_pModSet_iff.mp hp).1).mp
    (hqp.dvd_of_dvd_pow hqp_dvd)).resolve_left hqp.ne_one
  exact hqp_eq ▸ hp

private lemma pPart_sq_mul_rest_eq {z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hns : IsSumTwoSquares n) :
    (pPart z n) ^ 2 * (∏ p ∈ n.primeFactors \ pModSet z, p ^ (n.factorization p)) = n := by
  classical
  have hsq : (pPart z n) ^ 2 = ∏ p ∈ pModSet z, p ^ (n.factorization p) := by
    rw [pPart, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← pow_mul, mul_comm]; congr 1
    by_cases hmem : p ∈ n.primeFactors
    · obtain ⟨k, hk⟩ := isSumTwoSquares_iff_factorization.mp hns p hmem
        (mem_pModSet_iff.mp hp).2.2
      omega
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        exact hmem (Nat.mem_primeFactors.mpr ⟨(mem_pModSet_iff.mp hp).1,
          Nat.dvd_of_factorization_pos hne, by omega⟩)
      rw [h0]; norm_num
  have hsplit_pMod : (∏ p ∈ pModSet z, p ^ (n.factorization p)) =
      ∏ p ∈ n.primeFactors ∩ pModSet z, p ^ (n.factorization p) := by
    symm; refine Finset.prod_subset Finset.inter_subset_right fun p hp hnot ↦ ?_
    have h0 : n.factorization p = 0 := by
      by_contra hne
      exact hnot (Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨(mem_pModSet_iff.mp hp).1, Nat.dvd_of_factorization_pos hne, by omega⟩, hp⟩)
    rw [h0, pow_zero]
  rw [hsq, hsplit_pMod, mul_comm, show n.primeFactors \ pModSet z =
    n.primeFactors \ (n.primeFactors ∩ pModSet z) by ext p; simp,
    Finset.prod_sdiff Finset.inter_subset_left]
  exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm

private lemma not_dvd_of_not_dvd_pPart {z : ℝ} {n p : ℕ} (hn : 1 ≤ n) (hns : IsSumTwoSquares n)
    (hp : p ∈ pModSet z) (hndvd : ¬ p ∣ pPart z n) : ¬ p ∣ n := by
  classical
  have hpp := (mem_pModSet_iff.mp hp).1
  rw [← pPart_sq_mul_rest_eq (z := z) hn hns]
  intro hdvd
  rcases hpp.dvd_mul.mp hdvd with hsq | hrest
  · exact hndvd (hpp.dvd_of_dvd_pow hsq)
  · obtain ⟨q, hq, hq_dvd⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hrest
    rcases Finset.mem_sdiff.mp hq with ⟨hq_pf, hq_nmem⟩
    have hqp : p = q := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq_pf)).mp
      (hpp.dvd_of_dvd_pow hq_dvd)).resolve_left hpp.ne_one
    exact hq_nmem (hqp ▸ hp)

private lemma prod_pModSet_nonneg (z : ℝ) : 0 ≤ ∏ p ∈ pModSet z, (1 - 2 / (p : ℝ)) :=
  Finset.prod_nonneg fun _ hp ↦ (one_sub_div_pos (three_le_of_mem_pModSet hp) le_rfl).le

private lemma prod_h_ratio_nonneg (h : ℕ) :
    0 ≤ ∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))) :=
  Finset.prod_nonneg fun _ hp ↦
    one_sub_ratio_nonneg (by have := (Finset.mem_filter.mp hp).2; omega)

private lemma prod_mul_inv_nonneg {z : ℝ} {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hd₁_pf : d₁.primeFactors ⊆ pModSet z) (hd₂_pf : d₂.primeFactors ⊆ pModSet z) :
    0 ≤ ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹ :=
  Finset.prod_nonneg fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_mod := (hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).elim
      (fun h1 ↦ hd₁_pf (Nat.mem_primeFactors.mpr ⟨hpp, h1, by omega⟩))
      (fun h2 ↦ hd₂_pf (Nat.mem_primeFactors.mpr ⟨hpp, h2, by omega⟩))
    exact (inv_pos.mpr (one_sub_div_pos (three_le_of_mem_pModSet hp_mod) le_rfl)).le

private lemma siftedPrimeProd_spec (z : ℝ) (d₁ d₂ : ℕ) :
    let S := (pModSet z).filter (fun p ↦ ¬ p ∣ d₁ * d₂)
    let P := ∏ p ∈ S, p
    P.primeFactors = S ∧ Squarefree P ∧ ∀ q ∈ P.primeFactors, 2 < q ∧ ¬ q ∣ d₁ * d₂ := by
  classical
  intro S P
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (mem_pModSet_iff.mp (Finset.mem_filter.mp hp).1).1
  have hP_pf : P.primeFactors = S := Nat.primeFactors_prod hS_prime
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS_prime p hp) (hS_prime q hq)).mpr hne))
    (fun p hp ↦ (hS_prime p hp).squarefree)
  refine ⟨hP_pf, hP_sq, fun q hq ↦ ?_⟩
  rw [hP_pf] at hq
  exact ⟨by linarith [three_le_of_mem_pModSet (Finset.mem_filter.mp hq).1],
    (Finset.mem_filter.mp hq).2⟩

/-! ### Sieve Dimension, Linear-Form Solution Counts, and Product Bounds -/

private lemma exists_sieveDimension_const :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : ℕ) (g : ℕ → ℝ),
      Nat.IsMultiplicativeOnDivisors P g → (∀ p ∈ P.primeFactors, 2 < p) →
      (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 2 / (p : ℝ)) →
      Nat.IsOneSidedSieveDimension P g 2 K := by
  obtain ⟨C_up, hCup, h_inv⟩ :=
    EulerProduct.exists_abs_inv_mertensGenProd_div_rpow_log_sub_le (b := 2) zero_lt_two
  obtain ⟨C_dn, hCdn, h_mul⟩ :=
    EulerProduct.exists_abs_mertensGenProd_mul_rpow_log_sub_le (b := 2) zero_lt_two
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmc_pos := EulerProduct.mertensGenConst_pos 2
  let A_up : ℝ := (EulerProduct.mertensGenConst 2) ^ (-2 : ℝ) + C_up / Real.log 2
  let B_up : ℝ := (EulerProduct.mertensGenConst 2) ^ (2 : ℝ) + C_dn / Real.log 2
  have hA_pos : 0 < A_up := by positivity
  have hB_pos : 0 < B_up := by positivity
  have h_inv_bd : ∀ t : ℝ, 2 ≤ t → (EulerProduct.mertensGenProd 2 t)⁻¹ ≤ A_up * (Real.log t) ^ 2 :=
    fun t ht ↦ by
      have hbd := (abs_le.mp (h_inv t ht)).2; rw [Real.rpow_ofNat] at hbd
      have hC := div_le_div_of_nonneg_left hCup.le hlog2_pos (Real.log_le_log zero_lt_two ht)
      exact (div_le_iff₀ (sq_pos_of_pos (Real.log_pos (by linarith)))).mp (by linarith)
  have h_mul_bd : ∀ t : ℝ, 2 ≤ t → EulerProduct.mertensGenProd 2 t ≤ B_up / (Real.log t) ^ 2 :=
    fun t ht ↦ by
      have hbd := (abs_le.mp (h_mul t ht)).2; rw [Real.rpow_ofNat] at hbd
      have hC := div_le_div_of_nonneg_left hCdn.le hlog2_pos (Real.log_le_log zero_lt_two ht)
      exact (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (by linarith)))).mpr (by linarith)
  let K : ℝ := max 1 (max (A_up * (Real.log 3) ^ 2) (4 * A_up * B_up))
  refine ⟨K, le_max_left _ _, fun P g hmult hp2 hg ↦ ?_⟩
  rw [Nat.isOneSidedSieveDimension_iff]
  refine ⟨zero_lt_two, le_max_left _ _, hmult, fun p hp ↦ ⟨(hg p hp).1, (hg p hp).2.trans_lt (by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2 p hp
    rw [div_lt_one (by linarith)]; linarith)⟩, fun w z' hw hwz ↦ ?_⟩
  let F := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z')
  have hF_le : (∏ p ∈ F, (1 - g p)⁻¹) ≤ ∏ p ∈ F, (1 - 2 / (p : ℝ))⁻¹ :=
    Finset.prod_le_prod₀ (fun p hp ↦ inv_nonneg.mpr (sub_pos.mpr ((hg p
      (Finset.mem_filter.mp hp).1).2.trans_lt (by
        have := one_sub_div_pos (hp2 p (Finset.mem_filter.mp hp).1) le_rfl; linarith))).le)
      fun p hp ↦ inv_anti₀ (one_sub_div_pos (hp2 p (Finset.mem_filter.mp hp).1) le_rfl)
        (sub_le_sub_left (hg p (Finset.mem_filter.mp hp).1).2 1)
  let Sz := (Finset.Icc 1 ⌊z'⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ (2 : ℝ) < (q : ℝ))
  have hSz_ge1 : ∀ q ∈ Sz, (1 : ℝ) ≤ (1 - 2 / (q : ℝ))⁻¹ := fun q hq ↦ by
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq_p, hq2⟩
    have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_p.pos
    exact (one_le_inv₀ (sub_pos.mpr ((div_lt_one hqp).mpr hq2))).mpr
      (by linarith [show 0 ≤ 2 / (q : ℝ) by positivity])
  have hF_sub_Sz : F ⊆ Sz := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, _, hpz⟩
    have hpp := Nat.prime_of_mem_primeFactors hpP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor hpz.le⟩, hpp,
      by exact_mod_cast hp2 p hpP⟩
  have hSz_eq : (∏ q ∈ Sz, (1 - 2 / (q : ℝ))⁻¹) = (EulerProduct.mertensGenProd 2 z')⁻¹ := by
    rw [EulerProduct.mertensGenProd_apply, Finset.prod_inv_distrib]
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  by_cases hw3 : w < 3
  · have hprod1 : (∏ p ∈ F, (1 - 2 / (p : ℝ))⁻¹) ≤ (EulerProduct.mertensGenProd 2 z')⁻¹ := by
      rw [← hSz_eq]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ hF_sub_Sz
        (fun q hq ↦ by linarith [hSz_ge1 q (hF_sub_Sz hq)]) (fun q hq _ ↦ hSz_ge1 q hq)
    have hlogw_le : Real.log w ≤ Real.log 3 := Real.log_le_log (by linarith) hw3.le
    have hlogz_eq : (Real.log z') ^ 2 = (Real.log w) ^ 2 * (Real.log z' / Real.log w) ^ 2 := by
      field_simp [hlogw_pos.ne']
    have hK_le : A_up * (Real.log 3) ^ 2 ≤ K := le_max_of_le_right (le_max_left _ _)
    calc (∏ p ∈ F, (1 - g p)⁻¹) ≤ (EulerProduct.mertensGenProd 2 z')⁻¹ := hF_le.trans hprod1
      _ ≤ A_up * (Real.log z') ^ 2 := h_inv_bd z' (hw.trans hwz)
      _ = A_up * (Real.log w) ^ 2 * (Real.log z' / Real.log w) ^ 2 := by rw [hlogz_eq]; ring
      _ ≤ A_up * (Real.log 3) ^ 2 * (Real.log z' / Real.log w) ^ 2 := by gcongr
      _ ≤ K * (Real.log z' / Real.log w) ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
  · have hw3' : 3 ≤ w := le_of_not_gt hw3
    let Sw := (Finset.Icc 1 ⌊w - 1⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ (2 : ℝ) < (q : ℝ))
    have hSw_sub_Sz : Sw ⊆ Sz := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqp, hq2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqIcc).1,
        (Finset.mem_Icc.mp hqIcc).2.trans (Nat.floor_mono (by linarith))⟩, hqp, hq2⟩
    have hF_sub_diff : F ⊆ Sz \ Sw := fun p hp ↦
      Finset.mem_sdiff.mpr ⟨hF_sub_Sz hp, fun hpSw ↦ by
        have hle_w1 : (p : ℝ) ≤ w - 1 :=
          (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hpSw).1).2 |>.trans
            (Nat.floor_le (by linarith))
        linarith [(Finset.mem_filter.mp hp).2.1]⟩
    have hSw_eq : (∏ q ∈ Sw, (1 - 2 / (q : ℝ))⁻¹) = (EulerProduct.mertensGenProd 2 (w - 1))⁻¹ := by
      rw [EulerProduct.mertensGenProd_apply, Finset.prod_inv_distrib]
    have hdiff_eq : (∏ q ∈ Sz \ Sw, (1 - 2 / (q : ℝ))⁻¹) =
        (EulerProduct.mertensGenProd 2 z')⁻¹ * EulerProduct.mertensGenProd 2 (w - 1) := by
      have hm := Finset.prod_sdiff hSw_sub_Sz (f := fun q : ℕ ↦ (1 - 2 / (q : ℝ))⁻¹)
      rw [hSz_eq, hSw_eq] at hm
      rw [← hm, mul_assoc, inv_mul_cancel₀ (EulerProduct.mertensGenProd_pos 2 (w - 1)).ne', mul_one]
    have hprod2 : (∏ p ∈ F, (1 - 2 / (p : ℝ))⁻¹) ≤
        (EulerProduct.mertensGenProd 2 z')⁻¹ * EulerProduct.mertensGenProd 2 (w - 1) := by
      rw [← hdiff_eq]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ hF_sub_diff
        (fun q hq ↦ by linarith [hSz_ge1 q (Finset.mem_sdiff.mp (hF_sub_diff hq)).1])
        (fun q hq _ ↦ hSz_ge1 q (Finset.mem_sdiff.mp hq).1)
    have hlog_w1_pos : 0 < Real.log (w - 1) := Real.log_pos (by linarith)
    have hlog_w_le : Real.log w ≤ 2 * Real.log (w - 1) := by
      have h1 := Real.log_le_log (by linarith) (by nlinarith : w ≤ (w - 1) ^ 2)
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hratio_sq : (Real.log z' / Real.log (w - 1)) ^ 2 ≤
        4 * (Real.log z' / Real.log w) ^ 2 := by
      have hlogz_nn : 0 ≤ Real.log z' := Real.log_nonneg (by linarith)
      have hdiv : Real.log z' / Real.log (w - 1) ≤ 2 * (Real.log z' / Real.log w) := by
        rw [div_le_iff₀ hlog_w1_pos]
        calc Real.log z' = (Real.log z' / Real.log w) * Real.log w := by field_simp [hlogw_pos.ne']
          _ ≤ (Real.log z' / Real.log w) * (2 * Real.log (w - 1)) :=
              mul_le_mul_of_nonneg_left hlog_w_le (div_nonneg hlogz_nn hlogw_pos.le)
          _ = 2 * (Real.log z' / Real.log w) * Real.log (w - 1) := by ring
      calc (Real.log z' / Real.log (w - 1)) ^ 2
          ≤ (2 * (Real.log z' / Real.log w)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hlogz_nn hlog_w1_pos.le) hdiv 2
        _ = 4 * (Real.log z' / Real.log w) ^ 2 := by ring
    have hK_le : 4 * A_up * B_up ≤ K := le_max_of_le_right (le_max_right _ _)
    calc (∏ p ∈ F, (1 - g p)⁻¹)
        ≤ (EulerProduct.mertensGenProd 2 z')⁻¹ * EulerProduct.mertensGenProd 2 (w - 1) :=
          hF_le.trans hprod2
      _ ≤ (A_up * (Real.log z') ^ 2) * (B_up / (Real.log (w - 1)) ^ 2) :=
          mul_le_mul (h_inv_bd z' (hw.trans hwz)) (h_mul_bd (w - 1) (by linarith))
            (EulerProduct.mertensGenProd_pos 2 (w - 1)).le (by positivity)
      _ = A_up * B_up * (Real.log z' / Real.log (w - 1)) ^ 2 := by rw [div_pow]; ring
      _ ≤ (4 * A_up * B_up) * (Real.log z' / Real.log w) ^ 2 := by
          nlinarith [hratio_sq, show (0 : ℝ) ≤ A_up * B_up by positivity]
      _ ≤ K * (Real.log z' / Real.log w) ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)

private lemma linearFormSolutionCount_two_lcm_eq {d₁ d₂ r₀ h P p : ℕ}
    (hP0 : P ≠ 0) (hp : p.Prime) (hpP : p ∣ P)
    (hP_fac : ∀ q ∈ P.primeFactors, 2 < q ∧ ¬ q ∣ d₁ * d₂) :
    Int.linearFormSolutionCount 2 ![(↑((d₁ ^ 2).lcm (d₂ ^ 2)) : ℤ),
      (↑((d₁ ^ 2).lcm (d₂ ^ 2)) : ℤ)]
      ![(r₀ : ℤ), (r₀ : ℤ) + (h : ℤ)] p = if p ∣ h then 1 else 2 := by
  have hndvd : ¬ p ∣ d₁ * d₂ := (hP_fac p (Nat.mem_primeFactors.mpr ⟨hp, hpP, hP0⟩)).2
  let L := (d₁ ^ 2).lcm (d₂ ^ 2)
  have hndvdL : ¬ p ∣ L := fun hpL ↦ by
    rcases hp.dvd_mul.mp (hpL.trans (Nat.lcm_dvd_mul (d₁ ^ 2) (d₂ ^ 2))) with h1 | h2
    · exact hndvd ((hp.dvd_of_dvd_pow h1).trans (dvd_mul_right d₁ d₂))
    · exact hndvd ((hp.dvd_of_dvd_pow h2).trans (dvd_mul_left d₂ d₁))
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  let Lz : ZMod p := (L : ZMod p); let rz : ZMod p := (r₀ : ZMod p); let hz : ZMod p := (h : ZMod p)
  have hLz_ne : Lz ≠ 0 := fun h0 ↦ hndvdL ((ZMod.natCast_eq_zero_iff L p).mp h0)
  let x₁ : ZMod p := -(rz * Lz⁻¹); let x₂ : ZMod p := -((rz + hz) * Lz⁻¹)
  have hfilter : (Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin 2, (((![(L : ℤ), (L : ℤ)] i : ℤ) : ZMod p) * x +
        ((![(r₀ : ℤ), (r₀ : ℤ) + (h : ℤ)] i : ℤ) : ZMod p)) = 0) = {x₁, x₂} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast, Int.cast_add, Finset.mem_insert, Finset.mem_singleton]
    change (Lz * x + rz) * (Lz * x + (rz + hz)) = 0 ↔ x = x₁ ∨ x = x₂
    rw [_root_.mul_eq_zero]
    have hsolve : ∀ c : ZMod p, Lz * x + c = 0 ↔ x = -(c * Lz⁻¹) := fun c ↦ ⟨fun hc ↦ by
      have hm := congrArg (Lz⁻¹ * ·) hc
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hLz_ne, one_mul, mul_zero,
        add_eq_zero_iff_eq_neg, mul_comm Lz⁻¹ c] at hm, fun h ↦ by
      rw [h, mul_neg, ← mul_assoc, mul_comm Lz c, mul_assoc, mul_inv_cancel₀ hLz_ne, mul_one,
        neg_add_cancel]⟩
    exact or_congr (hsolve rz) (hsolve (rz + hz))
  rw [hfilter]
  split_ifs with hph
  · have hhz : hz = 0 := (ZMod.natCast_eq_zero_iff h p).mpr hph
    have heq : x₁ = x₂ := by simp only [x₁, x₂, hhz, add_zero]
    rw [← heq, Finset.insert_eq_self.mpr (Finset.mem_singleton_self x₁), Finset.card_singleton]
  · have hhz : hz ≠ 0 := fun h0 ↦ hph ((ZMod.natCast_eq_zero_iff h p).mp h0)
    have hne : x₁ ≠ x₂ := fun heq ↦ by
      have hneg := congrArg (fun t : ZMod p ↦ (-t) * Lz) heq
      dsimp only [x₁, x₂] at hneg
      rw [neg_neg, neg_neg, mul_assoc, mul_assoc, inv_mul_cancel₀ hLz_ne, mul_one, mul_one] at hneg
      exact hhz (by linear_combination -hneg)
    exact Finset.card_pair hne

private lemma linearFormSolutionCount_two_le_card_divisors {a b : Fin 2 → ℤ} {P d : ℕ}
    (hP : Squarefree P) (hdP : d ∣ P)
    (hp_le : ∀ p, p.Prime → p ∣ P → Int.linearFormSolutionCount 2 a b p ≤ 2) :
    Int.linearFormSolutionCount 2 a b d ≤ d.divisors.card := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hdP
    rcases eq_or_ne d 1 with rfl | hd1
    · simp
    · let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hndvd : ¬ p ∣ d / p := fun hdiv ↦ hp.ne_one (Nat.isUnit_iff.mp
        ((hP.squarefree_of_dvd hdP) p (by
          rw [show d = p * (d / p) from (Nat.mul_div_cancel' hpd).symm]
          exact mul_dvd_mul_left p hdiv)))
      have hcop : Nat.Coprime (d / p) p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hd_eq : d / p * p = d := Nat.div_mul_cancel hpd
      have hsol : Int.linearFormSolutionCount 2 a b d =
          Int.linearFormSolutionCount 2 a b (d / p) * Int.linearFormSolutionCount 2 a b p := by
        conv_lhs => rw [← hd_eq]
        exact Int.linearFormSolutionCount_mul_of_coprime 2 a b hcop
      have hdiv_card : d.divisors.card = (d / p).divisors.card * 2 := by
        conv_lhs => rw [← hd_eq]
        rw [hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm]
      rw [hsol, hdiv_card]
      exact Nat.mul_le_mul (ih (d / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hp.two_le)
        ((Nat.div_dvd_of_dvd hpd).trans hdP)) (hp_le p hp (hpd.trans hdP))

private lemma prod_one_sub_nu_le {z : ℝ} {d₁ d₂ r₀ h : ℕ}
    (hh : 1 ≤ h) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hd₁_pf : d₁.primeFactors ⊆ pModSet z) (hd₂_pf : d₂.primeFactors ⊆ pModSet z) :
    let S := (pModSet z).filter (fun p ↦ ¬ p ∣ d₁ * d₂)
    let P := ∏ p ∈ S, p
    let L := (d₁ ^ 2).lcm (d₂ ^ 2)
    let a : Fin 2 → ℤ := ![(L : ℤ), (L : ℤ)]
    let b : Fin 2 → ℤ := ![(r₀ : ℤ), (r₀ : ℤ) + (h : ℤ)]
    (∏ p ∈ P.primeFactors, (1 - Int.linearFormNu 2 a b p)) ≤
      (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
        (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
        (∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹) := by
  classical
  intro S P L a b
  obtain ⟨hP_pf, hP_sq, hP_fac⟩ := siftedPrimeProd_spec z d₁ d₂
  have hP_nu : ∀ p ∈ P.primeFactors, 1 - Int.linearFormNu 2 a b p =
      (1 - 2 / (p : ℝ)) * (if p ∣ h then (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) else 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp3n : 3 ≤ p := three_le_of_mem_pModSet (Finset.mem_filter.mp (hP_pf ▸ hp)).1
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3n
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp0]
    have h2 : 1 - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) := by field_simp [hp0]
    rw [Int.linearFormNu_apply, ite_eq_right_iff.mpr (hpp.ne_zero · |>.elim),
      linearFormSolutionCount_two_lcm_eq hP_sq.ne_zero hpp (Nat.dvd_of_mem_primeFactors hp) hP_fac]
    split_ifs
    · rw [Nat.cast_one, h1, h2]; field_simp [hp0, hp2]
    · rw [Nat.cast_ofNat, mul_one]
  have hprod_split : (∏ p ∈ P.primeFactors, (1 - Int.linearFormNu 2 a b p)) =
      (∏ p ∈ P.primeFactors, (1 - 2 / (p : ℝ))) *
        ∏ p ∈ P.primeFactors with p ∣ h, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))) := by
    rw [Finset.prod_congr rfl hP_nu, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have h_fac1 : (∏ p ∈ P.primeFactors, (1 - 2 / (p : ℝ))) =
      (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
        ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹ := by
    have hS_part : pModSet z = S ∪ (pModSet z).filter (fun p ↦ p ∣ d₁ * d₂) := by
      ext p; simp only [S, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S ((pModSet z).filter (fun p ↦ p ∣ d₁ * d₂)) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hfilter_eq : (pModSet z).filter (fun p ↦ p ∣ d₁ * d₂) = (d₁ * d₂).primeFactors := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨fun ⟨hp_mod, hpd⟩ ↦ ⟨(mem_pModSet_iff.mp hp_mod).1, hpd,
          Nat.mul_ne_zero (by omega) (by omega)⟩,
        fun ⟨hpp, hpd, _⟩ ↦ ⟨?_, hpd⟩⟩
      rcases hpp.dvd_mul.mp hpd with hd1 | hd2
      · exact hd₁_pf (Nat.mem_primeFactors.mpr ⟨hpp, hd1, by omega⟩)
      · exact hd₂_pf (Nat.mem_primeFactors.mpr ⟨hpp, hd2, by omega⟩)
    have hprod_pMod : (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) =
        (∏ p ∈ S, (1 - 2 / (p : ℝ))) * ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ)) := by
      conv_lhs => rw [hS_part]
      rw [Finset.prod_union hdisj, hfilter_eq]
    have hcancel : (∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))) *
        (∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp ↦ mul_inv_cancel₀ ?_
      rw [← hfilter_eq] at hp
      exact (one_sub_div_pos (three_le_of_mem_pModSet (Finset.mem_filter.mp hp).1) le_rfl).ne'
    rw [hP_pf]
    calc ∏ p ∈ S, (1 - 2 / (p : ℝ))
        = (∏ p ∈ S, (1 - 2 / (p : ℝ))) *
            ((∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))) *
              ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹) := by rw [hcancel, mul_one]
      _ = ((∏ p ∈ S, (1 - 2 / (p : ℝ))) * ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))) *
            ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹ := by ring
      _ = (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
            ∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹ := by rw [hprod_pMod]
  have h_fac2 : (∏ p ∈ P.primeFactors with p ∣ h, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) ≤
      ∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hph⟩
      have hpS := (Finset.mem_filter.mp (hP_pf ▸ hpP)).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨(mem_pModSet_iff.mp hpS).1, hph, by omega⟩, (mem_pModSet_iff.mp hpS).2.2⟩
    · have hp3n : 3 ≤ p := three_le_of_mem_pModSet
        (Finset.mem_filter.mp (hP_pf ▸ (Finset.mem_filter.mp hp).1)).1
      exact one_sub_ratio_nonneg hp3n
    · have := (Finset.mem_filter.mp hp).2
      exact one_le_one_sub_ratio (by omega)
  have hfac1_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - 2 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp ↦ (one_sub_div_pos (three_le_of_mem_pModSet
      (Finset.mem_filter.mp (hP_pf ▸ hp)).1) le_rfl).le
  calc (∏ p ∈ P.primeFactors, (1 - Int.linearFormNu 2 a b p))
      = (∏ p ∈ P.primeFactors, (1 - 2 / (p : ℝ))) *
          ∏ p ∈ P.primeFactors with p ∣ h, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))) := hprod_split
    _ ≤ (∏ p ∈ P.primeFactors, (1 - 2 / (p : ℝ))) *
          ∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left h_fac2 hfac1_nn
    _ = (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
          (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
          (∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹) := by
        rw [h_fac1]; ring

private lemma prod_pModSet_one_sub_two_div_le :
    ∃ C_m > (0 : ℝ), ∀ x : ℝ, Real.exp 608 ≤ x →
      ∏ p ∈ pModSet (x ^ (1 / 152 : ℝ)), (1 - 2 / (p : ℝ)) ≤ C_m / Real.log x := by
  obtain ⟨C₁, hC₁, hprog⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  let C_m : ℝ := 152 * Real.exp (C₁ * (1 + Real.log 4))
  refine ⟨C_m, by positivity, fun x hx ↦ ?_⟩
  let z := x ^ (1 / 152 : ℝ)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 608) hx
  have hz4 : Real.exp 4 ≤ z := by
    have hpow := Real.rpow_le_rpow (Real.exp_pos 608).le hx (by norm_num : (0 : ℝ) ≤ 1 / 152)
    rwa [← Real.exp_mul, show (608 : ℝ) * (1 / 152) = 4 by norm_num] at hpow
  have h_ee_z : Real.exp (Real.exp 1) ≤ z :=
    (Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])).trans hz4
  have h4_logz : (4 : ℝ) ≤ (Real.log z) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hz4
  have hSW := hprog 4 (by norm_num) 3 ⟨-1, 1, by norm_num⟩ z h_ee_z h4_logz
  have htot : ((4 : ℕ).totient : ℝ) = 2 := by norm_num [show (4 : ℕ).totient = 2 by decide]
  rw [htot] at hSW
  have hsub_sum : (∑ p ∈ (Nat.primesMod 4 3 z).filter (fun p ↦ 4 < p), (1 / (p : ℝ))) ≤
      ∑ p ∈ pModSet z, (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hsum_lb : Real.log (Real.log z) / 2 - C₁ * (1 + Real.log 4) / 2 ≤
      ∑ p ∈ pModSet z, (1 / (p : ℝ)) := by linarith [(abs_le.mp hSW).1, hsub_sum]
  have hexp_le : ∏ p ∈ pModSet z, (1 - 2 / (p : ℝ)) ≤
      Real.exp (-2 * ∑ p ∈ pModSet z, (1 / (p : ℝ))) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀
      (fun p hp ↦ (one_sub_div_pos (three_le_of_mem_pModSet hp) le_rfl).le) fun p _ ↦ ?_
    rw [show 1 - 2 / (p : ℝ) = -2 / (p : ℝ) + 1 by ring,
      show -2 * (1 / (p : ℝ)) = -2 / (p : ℝ) by ring]
    exact Real.add_one_le_exp (-2 / (p : ℝ))
  have hexp_bd : Real.exp (-2 * ∑ p ∈ pModSet z, (1 / (p : ℝ))) ≤
      Real.exp (-Real.log (Real.log z) + C₁ * (1 + Real.log 4)) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.rpow_one] at h4_logz
  have hlogz_pos : 0 < Real.log z := by linarith
  have hlogz_eq : Real.log z = (1 / 152 : ℝ) * Real.log x := by dsimp [z]; rw [Real.log_rpow hx_pos]
  have hlogx_pos : 0 < Real.log x := by linarith
  calc ∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))
      ≤ Real.exp (-Real.log (Real.log z) + C₁ * (1 + Real.log 4)) := hexp_le.trans hexp_bd
    _ = (Real.log z)⁻¹ * Real.exp (C₁ * (1 + Real.log 4)) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log hlogz_pos]
    _ = C_m / Real.log x := by rw [hlogz_eq]; dsimp [C_m]; field_simp [hlogx_pos.ne']

private lemma prod_h_ratio_le :
    ∃ C_h > (0 : ℝ), ∀ h : ℕ, 1 ≤ h →
      (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) ≤
        C_h * ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
  have hsum_sq : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let C_h : ℝ := (3 / 2 : ℝ) * Real.exp (4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)
  refine ⟨C_h, by positivity, fun h _ ↦ ?_⟩
  let Sh := h.primeFactors.filter (fun p ↦ p % 4 = 3)
  let S3 := Sh.filter (· = 3)
  let S5 := Sh.filter (· ≠ 3)
  have hpart : Sh = S3 ∪ S5 := by
    ext p; simp only [S3, S5, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S3 S5 := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have h_S3 : (∏ p ∈ S3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) ≤
      (3 / 2 : ℝ) * ∏ p ∈ S3, (1 + (p : ℝ)⁻¹) := by
    by_cases h3 : 3 ∈ Sh
    · have hS3_eq : S3 = {3} := by
        ext p; simp only [S3, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hp ▸ h3, hp⟩⟩
      rw [hS3_eq, Finset.prod_singleton, Finset.prod_singleton]; norm_num
    · have hS3_eq : S3 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        h3 ((Finset.mem_filter.mp hp).2 ▸ (Finset.mem_filter.mp hp).1)
      rw [hS3_eq, Finset.prod_empty, Finset.prod_empty]; norm_num
  have h_S5_term : ∀ p ∈ S5, (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) ≤
        Real.exp (4 * (1 / (p : ℝ) ^ 2)) * (1 + (p : ℝ)⁻¹) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpSh, hpne3⟩
    have hp4 := (Finset.mem_filter.mp hpSh).2; have hp5n : 5 ≤ p := by omega
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5n
    have hden_pos : 0 < (p : ℝ) ^ 2 - (p : ℝ) - 2 := by nlinarith
    have hid : (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) =
        (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 2)) * (1 + (p : ℝ)⁻¹) := by
      have h1 : (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0)]
      have hden_eq : (p : ℝ) ^ 2 - (p : ℝ) - 2 = ((p : ℝ) - 2) * ((p : ℝ) + 1) := by ring
      rw [h1, hden_eq]; field_simp [(by linarith : (p : ℝ) - 2 ≠ 0),
        (by linarith : (p : ℝ) + 1 ≠ 0), (by linarith : (p : ℝ) ≠ 0)]; ring
    have hrat : 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 2) ≤ 4 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
    have hexp : 1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 2) ≤ Real.exp (4 * (1 / (p : ℝ) ^ 2)) := by
      have he := Real.add_one_le_exp (4 / (p : ℝ) ^ 2)
      rw [show 4 * (1 / (p : ℝ) ^ 2) = 4 / (p : ℝ) ^ 2 by ring]; linarith
    exact hid ▸ mul_le_mul_of_nonneg_right hexp (by positivity)
  have hS5_nn : ∀ p ∈ S5, 0 ≤ (1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)) := fun p hp ↦
    one_sub_ratio_nonneg (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2; omega)
  have h_S5 : (∏ p ∈ S5, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) ≤
      Real.exp (4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) * ∏ p ∈ S5, (1 + (p : ℝ)⁻¹) := by
    have h1 := Finset.prod_le_prod₀ hS5_nn h_S5_term
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at h1
    have hexp_le : Real.exp (4 * ∑ p ∈ S5, 1 / (p : ℝ) ^ 2) ≤
        Real.exp (4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hsum_sq.sum_le_tsum S5 (fun _ _ ↦ by positivity)) (by norm_num))
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_le (Finset.prod_nonneg fun _ _ ↦ by positivity))
  change (∏ p ∈ Sh, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) ≤ C_h * ∏ p ∈ Sh, (1 + (p : ℝ)⁻¹)
  rw [hpart, Finset.prod_union hdisj, Finset.prod_union hdisj]
  calc (∏ p ∈ S3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
        (∏ p ∈ S5, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ))))
      ≤ ((3 / 2 : ℝ) * ∏ p ∈ S3, (1 + (p : ℝ)⁻¹)) *
          (Real.exp (4 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) * ∏ p ∈ S5, (1 + (p : ℝ)⁻¹)) :=
        mul_le_mul h_S3 h_S5 (Finset.prod_nonneg hS5_nn) (by positivity)
    _ = C_h * ((∏ p ∈ S3, (1 + (p : ℝ)⁻¹)) * ∏ p ∈ S5, (1 + (p : ℝ)⁻¹)) := by dsimp [C_h]; ring

private lemma lcm_sq_eq_of_gcd (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) :
    let g₀ := d₁.gcd d₂
    (d₁ ^ 2).lcm (d₂ ^ 2) = g₀ ^ 2 * (d₁ / g₀) ^ 2 * (d₂ / g₀) ^ 2 := by
  intro g₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left d₂ hd₁
  have hcop_sq : ((d₁ / g₀) ^ 2).Coprime ((d₂ / g₀) ^ 2) :=
    (Nat.coprime_div_gcd_div_gcd hg₀_pos).pow 2 2
  have hd₁_eq : d₁ = g₀ * (d₁ / g₀) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hd₂_eq : d₂ = g₀ * (d₂ / g₀) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have hgcd_sq : (d₁ ^ 2).gcd (d₂ ^ 2) = g₀ ^ 2 := by
    conv_lhs => rw [hd₁_eq, hd₂_eq, mul_pow, mul_pow]
    rw [Nat.gcd_mul_left, hcop_sq.gcd_eq_one, mul_one]
  have hlcm_id := Nat.gcd_mul_lcm (d₁ ^ 2) (d₂ ^ 2)
  rw [hgcd_sq] at hlcm_id
  have hmul : g₀ ^ 2 * (d₁ ^ 2).lcm (d₂ ^ 2) =
      g₀ ^ 2 * (g₀ ^ 2 * (d₁ / g₀) ^ 2 * (d₂ / g₀) ^ 2) := by
    rw [hlcm_id]
    calc d₁ ^ 2 * d₂ ^ 2 = (g₀ * (d₁ / g₀)) ^ 2 * (g₀ * (d₂ / g₀)) ^ 2 := by rw [← hd₁_eq, ← hd₂_eq]
      _ = g₀ ^ 2 * (g₀ ^ 2 * (d₁ / g₀) ^ 2 * (d₂ / g₀) ^ 2) := by ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hg₀_pos 2) hmul

private lemma sum_lcm_sq_mul_prod_inv_le :
    ∃ C_d > (0 : ℝ), ∀ (M : ℕ) (A : Finset ℕ), (∀ q ∈ A, 3 ≤ q) →
      (∑ p ∈ ((Finset.Icc 1 M).filter fun d ↦ d.primeFactors ⊆ A) ×ˢ
          ((Finset.Icc 1 M).filter fun d ↦ d.primeFactors ⊆ A),
        (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
          ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹) ≤ C_d := by
  obtain ⟨C_τ, hC_τ, hτ⟩ := TauCeti.exists_pos_card_divisors_le_rpow (ε := 1 / 4) (by norm_num)
  have hsum32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let Z : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hZ_pos : 1 ≤ Z := by
    simpa [Z] using hsum32.sum_le_tsum {1} (fun _ _ ↦ by positivity)
  let C_d : ℝ := C_τ ^ 6 * Z ^ 3
  refine ⟨C_d, by positivity, fun M A hA3 ↦ ?_⟩
  let D := (Finset.Icc 1 M).filter fun d ↦ d.primeFactors ⊆ A
  have hsingle : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ m.primeFactors.card ≤ C_τ ^ 2 * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have h2_le_div : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
        rw [Nat.card_divisors (by omega),
          show 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 by simp]
        exact Finset.prod_le_prod fun p hp ↦ by
          have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega)
            (Nat.dvd_of_mem_primeFactors hp)
          omega
      have h3_le : (3 : ℝ) ^ m.primeFactors.card ≤ C_τ ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (3 : ℝ) ^ m.primeFactors.card ≤ ((2 ^ m.primeFactors.card : ℕ) : ℝ) ^ 2 := by
          calc (3 : ℝ) ^ m.primeFactors.card ≤ (4 : ℝ) ^ m.primeFactors.card :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ = ((2 ^ m.primeFactors.card : ℕ) : ℝ) ^ 2 := by
                push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        have hsq : ((2 ^ m.primeFactors.card : ℕ) : ℝ) ^ 2 ≤ (m.divisors.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2_le_div) 2
        have hτ_sq : (m.divisors.card : ℝ) ^ 2 ≤ (C_τ * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ m) 2
        have hrpow : (C_τ * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = C_τ ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
        exact h1.trans (hsq.trans (hτ_sq.trans_eq hrpow))
      have hrpow_eq : ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ (1 / 2 : ℝ) = ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hm_pos.le,
          ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]; congr 1; norm_num
      calc ((m : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ m.primeFactors.card
          ≤ ((m : ℝ) ^ 2)⁻¹ * (C_τ ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3_le (by positivity)
        _ = C_τ ^ 2 * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← hrpow_eq]; ring
  have hterm : ∀ p ∈ D ×ˢ D, (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
        ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹ ≤
        C_τ ^ 6 * ((p.1.gcd p.2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((p.1 / p.1.gcd p.2 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (((p.2 / p.1.gcd p.2 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
    have hd2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    let g₀ := p.1.gcd p.2; let u₁ := p.1 / g₀; let u₂ := p.2 / g₀
    have hg₀ : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left p.2 hd1
    have hu₁ : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left p.1 p.2)) hg₀
    have hu₂ : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hd2 (Nat.gcd_dvd_right p.1 p.2)) hg₀
    have hq_mem : ∀ q ∈ (p.1 * p.2).primeFactors, q ∈ A := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact (hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).elim
        (fun hq1 ↦ (Finset.mem_filter.mp hp1).2 (Nat.mem_primeFactors.mpr ⟨hqp, hq1, by omega⟩))
        (fun hq2 ↦ (Finset.mem_filter.mp hp2).2 (Nat.mem_primeFactors.mpr ⟨hqp, hq2, by omega⟩))
    have hprod_le : (∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹) ≤
        (3 : ℝ) ^ (p.1 * p.2).primeFactors.card := by
      rw [show (3 : ℝ) ^ (p.1 * p.2).primeFactors.card =
        ∏ _q ∈ (p.1 * p.2).primeFactors, (3 : ℝ) by simp]
      refine Finset.prod_le_prod₀ (fun q hq ↦ inv_nonneg.mpr
        (one_sub_div_pos (hA3 q (hq_mem q hq)) le_rfl).le) fun q hq ↦ by
          have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hA3 q (hq_mem q hq)
          rw [inv_le_iff_one_le_mul₀' (one_sub_div_pos (hA3 q (hq_mem q hq)) le_rfl)]
          have h2q : 2 / (q : ℝ) ≤ 2 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3
          linarith
    have hpf_sub : (p.1 * p.2).primeFactors ⊆
        g₀.primeFactors ∪ (u₁.primeFactors ∪ u₂.primeFactors) := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd' : q ∣ (g₀ * u₁) * (g₀ * u₂) := by
        rw [← (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm,
          ← (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm]
        exact Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqd' with hqgu1 | hqgu2
      · rcases hqp.dvd_mul.mp hqgu1 with hqg | hqu1
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hqg, by omega⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hqu1, by omega⟩))
      · rcases hqp.dvd_mul.mp hqgu2 with hqg | hqu2
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hqg, by omega⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hqp, hqu2, by omega⟩))
    have hpf_card : (p.1 * p.2).primeFactors.card ≤
        g₀.primeFactors.card + u₁.primeFactors.card + u₂.primeFactors.card := by
      have := (Finset.card_le_card hpf_sub).trans (Finset.card_union_le _ _)
      have := Finset.card_union_le u₁.primeFactors u₂.primeFactors; omega
    have h3_pow : (3 : ℝ) ^ (p.1 * p.2).primeFactors.card ≤ (3 : ℝ) ^ g₀.primeFactors.card *
        (3 : ℝ) ^ u₁.primeFactors.card * (3 : ℝ) ^ u₂.primeFactors.card :=
      (pow_le_pow_right₀ (by norm_num) hpf_card).trans_eq (by rw [pow_add, pow_add])
    have hlcm_inv : (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ =
        ((g₀ : ℝ) ^ 2)⁻¹ * ((u₁ : ℝ) ^ 2)⁻¹ * ((u₂ : ℝ) ^ 2)⁻¹ := by
      have hlcm := lcm_sq_eq_of_gcd p.1 p.2 hd1
      change (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ)) = g₀ ^ 2 * u₁ ^ 2 * u₂ ^ 2 at hlcm
      rw [hlcm]; push_cast; rw [mul_inv, mul_inv]
    calc (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
          ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹
        ≤ (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ * ((3 : ℝ) ^ g₀.primeFactors.card *
            (3 : ℝ) ^ u₁.primeFactors.card * (3 : ℝ) ^ u₂.primeFactors.card) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans h3_pow) (by positivity)
      _ = (((g₀ : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ g₀.primeFactors.card) *
            (((u₁ : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ u₁.primeFactors.card) *
            (((u₂ : ℝ) ^ 2)⁻¹ * (3 : ℝ) ^ u₂.primeFactors.card) := by rw [hlcm_inv]; ring
      _ ≤ (C_τ ^ 2 * ((g₀ : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (C_τ ^ 2 * ((u₁ : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
            (C_τ ^ 2 * ((u₂ : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          mul_le_mul (mul_le_mul (hsingle g₀ hg₀) (hsingle u₁ hu₁) (by positivity) (by positivity))
            (hsingle u₂ hu₂) (by positivity) (by positivity)
      _ = C_τ ^ 6 * ((g₀ : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((u₁ : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
            ((u₂ : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
  let decomp : ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦ (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let T := Finset.Icc 1 M ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
  have hmaps : ∀ p ∈ D ×ˢ D, decomp p ∈ T := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1
    have hg₀ := Nat.gcd_pos_of_pos_left p.2 h1.1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg₀,
      (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)).trans h1.2⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos
        (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)) hg₀, (Nat.div_le_self _ _).trans h1.2⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2.1 (Nat.gcd_dvd_right p.1 p.2)) hg₀,
        (Nat.div_le_self _ _).trans h2.2⟩⟩⟩
  have hinj : Set.InjOn decomp (D ×ˢ D : Set (ℕ × ℕ)) := fun p₁ _ p₂ _ heq ↦ by
    dsimp only [decomp] at heq
    have hgcd := congrArg Prod.fst heq
    have hu₁ := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) heq
    have hu₂ := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) heq
    dsimp only at hgcd hu₁ hu₂
    have h1a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
    have h2a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)).symm
    have h1b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
    have h2b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)).symm
    exact Prod.ext (by rw [h1a, h2a, hu₁, hgcd]) (by rw [h1b, h2b, hu₂, hgcd])
  let f : ℕ × ℕ × ℕ → ℝ := fun t ↦ C_τ ^ 6 * ((t.1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
    ((t.2.1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((t.2.2 : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hsum_bd : (∑ p ∈ D ×ˢ D, (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
      ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹) ≤ ∑ t ∈ T, f t := by
    refine (Finset.sum_le_sum hterm).trans ?_
    have himg : (∑ p ∈ D ×ˢ D, f (decomp p)) = ∑ t ∈ (D ×ˢ D).image decomp, f t :=
      (Finset.sum_image (f := f) (fun x hx y hy hxy ↦
        hinj (by simpa using hx) (by simpa using hy) hxy)).symm
    exact himg ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ _ ↦ by dsimp only [f]; positivity)
  have hT_eq : ∑ t ∈ T, f t = C_τ ^ 6 * (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) ^ 3 := by
    dsimp only [T, f]; rw [Finset.sum_product]; simp_rw [Finset.sum_product]
    simp_rw [mul_assoc, ← Finset.mul_sum]; simp_rw [← Finset.sum_mul]; ring
  have hpow_le : (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) ^ 3 ≤ Z ^ 3 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (hsum32.sum_le_tsum (Finset.Icc 1 M) (fun _ _ ↦ by positivity)) 3
  exact hsum_bd.trans (hT_eq.symm ▸ mul_le_mul_of_nonneg_left hpow_le (by positivity))

/-! ### Case 2 Sieve Bound and Main Correlation Theorem -/

private lemma card_good_pair_le {x : ℝ} {h d₁ d₂ : ℕ} (K_r : ℝ)
    (hx : Real.exp 608 ≤ x) (hh : 1 ≤ h) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hd₁_pf : d₁.primeFactors ⊆ pModSet (x ^ (1 / 152 : ℝ)))
    (hd₂_pf : d₂.primeFactors ⊆ pModSet (x ^ (1 / 152 : ℝ)))
    (hdim_all : ∀ (P : ℕ) (g : ℕ → ℝ),
      Nat.IsMultiplicativeOnDivisors P g → (∀ p ∈ P.primeFactors, 2 < p) →
      (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 2 / (p : ℝ)) →
      Nat.IsOneSidedSieveDimension P g 2 K_r) :
    let z := x ^ (1 / 152 : ℝ)
    let L := (d₁ ^ 2).lcm (d₂ ^ 2)
    let good := (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
      d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h ∧
        ∀ q ∈ pModSet z, ¬ q ∣ d₁ * d₂ → ¬ q ∣ n ∧ ¬ q ∣ n + h
    (good.card : ℝ) ≤
      1 + (x / (L : ℝ)) * (1 + Real.exp (-1) * K_r ^ 10) *
          (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
          (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
          (∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹) +
        (2 ^ 19 * x ^ (1 / 8 : ℝ)) * (1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ))) := by
  classical
  intro z L good
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (608 : ℝ)]
  have hz4 : Real.exp 4 ≤ z := by
    have hpow := Real.rpow_le_rpow (Real.exp_pos 608).le hx (by norm_num : (0 : ℝ) ≤ 1 / 152)
    rwa [← Real.exp_mul, show (608 : ℝ) * (1 / 152) = 4 by norm_num] at hpow
  have hz2 : 2 ≤ z := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hD_le : (z + 1) ^ (19 : ℝ) ≤ 2 ^ 19 * x ^ (1 / 8 : ℝ) := by
    have hpow19 := Real.rpow_le_rpow (by linarith) (by linarith : z + 1 ≤ 2 * z)
      (by norm_num : (0 : ℝ) ≤ 19)
    have h2z : (2 * z) ^ (19 : ℝ) = 2 ^ 19 * x ^ (1 / 8 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_ofNat,
        ← Real.rpow_mul (by linarith : 0 ≤ x)]; norm_num
    exact hpow19.trans_eq h2z
  have hD_ge1 : 1 ≤ 2 ^ 19 * x ^ (1 / 8 : ℝ) := by
    have := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    nlinarith [show (1 : ℝ) ≤ 2 ^ 19 by norm_num]
  by_cases hempty : good = ∅
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero 2 (by omega))
        (pow_ne_zero 2 (by omega)))
    have hK_nn : 0 ≤ K_r := by
      linarith [(hdim_all 1 (fun d ↦ if d = 1 then 1 else 0)
        (Nat.isMultiplicativeOnDivisors_ite_one 1) (by simp) (by simp)).2.1]
    have hp1 := prod_pModSet_nonneg z; have hp2 := prod_h_ratio_nonneg h
    have hp3 := prod_mul_inv_nonneg hd₁ hd₂ hd₁_pf hd₂_pf
    have hlog_nn := Real.log_nonneg hD_ge1; positivity
  · obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero 2 (by omega))
      (pow_ne_zero 2 (by omega)))
    let r₀ := n₀ % L
    let a : Fin 2 → ℤ := ![(L : ℤ), (L : ℤ)]
    let b : Fin 2 → ℤ := ![(r₀ : ℤ), (r₀ : ℤ) + (h : ℤ)]
    let S := (pModSet z).filter (fun p ↦ ¬ p ∣ d₁ * d₂)
    let P := ∏ p ∈ S, p
    obtain ⟨hP_pf, hP_sq, hP_fac⟩ := siftedPrimeProd_spec z d₁ d₂
    have hgood_mod : ∀ n ∈ good, n % L = r₀ := fun n hn ↦ by
      have hsub_dvd : ∀ u v : ℕ, u ∈ good → v ∈ good → u ≤ v → L ∣ v - u := fun u v hu hv _ ↦
        Nat.lcm_dvd (Nat.dvd_sub (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hu).2.1)
          (by rw [show v - u = (v + h) - (u + h) by omega]
              exact Nat.dvd_sub (Finset.mem_filter.mp hv).2.2.1 (Finset.mem_filter.mp hu).2.2.1)
      rcases le_total n₀ n with hle | hle
      · obtain ⟨k, hk⟩ := hsub_dvd n₀ n hn₀ hn hle
        rw [show n = L * k + n₀ by omega, Nat.mul_add_mod]
      · obtain ⟨k, hk⟩ := hsub_dvd n n₀ hn hn₀ hle
        rw [show r₀ = n₀ % L from rfl, show n₀ = L * k + n by omega, Nat.mul_add_mod]
    have hcard_split : good.card ≤ 1 + (good.erase r₀).card :=
      (Finset.card_le_card (fun n hn ↦ if hnr : n = r₀ then by
        rw [hnr]; exact Finset.mem_insert_self _ _
        else Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnr, hn⟩))).trans
        ((Finset.card_insert_le _ _).trans (by omega))
    have hcard_erase : (good.erase r₀).card ≤ Int.linearFormsSiftedCount 2 a b (x / (L : ℝ)) P := by
      rw [Int.linearFormsSiftedCount_def]
      refine Finset.card_le_card_of_injOn (fun n ↦ n / L) (fun n hn ↦ ?_)
        fun n₁ hn₁ n₂ hn₂ heq ↦ by
          dsimp only at heq
          rw [← Nat.div_add_mod n₁ L, ← Nat.div_add_mod n₂ L, heq,
            hgood_mod n₁ (Finset.mem_erase.mp (Finset.mem_coe.mp hn₁)).2,
            hgood_mod n₂ (Finset.mem_erase.mp (Finset.mem_coe.mp hn₂)).2]
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hn) with ⟨hnr, hngood⟩
      have hngood_s := Finset.mem_filter.mp hngood
      have hnIcc := Finset.mem_Icc.mp hngood_s.1
      have hdiv_add : L * (n / L) + r₀ = n := by
        rw [← hgood_mod n hngood]; exact Nat.div_add_mod n L
      have ht1 : 1 ≤ n / L := by
        by_contra h0
        have ht0 : n / L = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
        rw [ht0, mul_zero, zero_add] at hdiv_add; exact hnr hdiv_add.symm
      have ht_fl : n / L ≤ ⌊x / (L : ℝ)⌋₊ := Nat.le_floor <| by
        rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
        exact (by exact_mod_cast (show (n / L) * L ≤ ⌊x⌋₊ by rw [mul_comm]; omega) :
          ((n / L : ℕ) : ℝ) * (L : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      have hcop_P : (∏ i : Fin 2, (a i * ↑(n / L) + b i)).natAbs.gcd P = 1 := by
        have hdiv_z : (L : ℤ) * ↑(n / L) + (r₀ : ℤ) = (n : ℤ) := by exact_mod_cast hdiv_add
        have hprod_eq : (∏ i : Fin 2, (a i * ↑(n / L) + b i)) =
            (n : ℤ) * ((n : ℤ) + (h : ℤ)) := by
          rw [Fin.prod_univ_two]; simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [show (L : ℤ) * ↑(n / L) + ((r₀ : ℤ) + (h : ℤ)) =
            ((L : ℤ) * ↑(n / L) + (r₀ : ℤ)) + (h : ℤ) by ring, hdiv_z]
        rw [hprod_eq, Int.natAbs_mul, Int.natAbs_natCast, ← Nat.cast_add, Int.natAbs_natCast]
        refine Nat.coprime_of_dvd fun q hq hqd1 hqd2 ↦ ?_
        have hqS := Finset.mem_filter.mp
          (hP_pf ▸ Nat.mem_primeFactors.mpr ⟨hq, hqd2, hP_sq.ne_zero⟩)
        exact (hq.dvd_mul.mp hqd1).elim (hngood_s.2.2.2 q hqS.1 hqS.2).1
          (hngood_s.2.2.2 q hqS.1 hqS.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht_fl⟩, hcop_P⟩
    have hpos_sol : ∀ p, p.Prime → p ∣ P → 0 < Int.linearFormSolutionCount 2 a b p := fun p hp hpP ↦
      by rw [linearFormSolutionCount_two_lcm_eq hP_sq.ne_zero hp hpP hP_fac]; split_ifs <;> norm_num
    have hlt_sol : ∀ p, p.Prime → p ∣ P → Int.linearFormSolutionCount 2 a b p < p := fun p hp hpP ↦
      by rw [linearFormSolutionCount_two_lcm_eq hP_sq.ne_zero hp hpP hP_fac]
         have hp3 := (hP_fac p (Nat.mem_primeFactors.mpr ⟨hp, hpP, hP_sq.ne_zero⟩)).1
         split_ifs <;> omega
    let bs := Int.linearFormsBoundingSieve 2 a b (x / (L : ℝ)) P hP_sq hpos_sol hlt_sol
    have hdim : Nat.IsOneSidedSieveDimension bs.prodPrimes bs.nu 2 K_r := by
      rw [Int.linearFormsBoundingSieve_prodPrimes, Int.linearFormsBoundingSieve_nu]
      refine hdim_all P (Int.linearFormNu 2 a b)
        ((Int.isMultiplicative_linearFormNu 2 a b).isMultiplicativeOnDivisors P)
        (fun p hp ↦ (hP_fac p hp).1) fun p hp ↦ ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [Int.linearFormNu_apply, ite_eq_right_iff.mpr (hpp.ne_zero · |>.elim),
        linearFormSolutionCount_two_lcm_eq hP_sq.ne_zero hpp
          (Nat.dvd_of_mem_primeFactors hp) hP_fac]
      exact ⟨by split_ifs <;> positivity, by split_ifs <;> [gcongr; exact le_rfl]; norm_num⟩
    have hsifted := bs.siftedSum_le_betaSieve_upper
      (by rw [Int.linearFormsBoundingSieve_totalMass]; positivity) hdim (z := z + 1) (s := 19)
      (D := (z + 1) ^ (19 : ℝ)) (by linarith)
      (fun p hp ↦ by
        rw [Int.linearFormsBoundingSieve_prodPrimes] at hp
        linarith [(mem_pModSet_iff.mp (Finset.mem_filter.mp (hP_pf ▸ hp)).1).2.1])
      (by norm_num : 9 * (2 : ℝ) + 1 ≤ 19) rfl
    rw [Int.linearFormsBoundingSieve_siftedSum, Int.linearFormsBoundingSieve_totalMass,
      Int.linearFormsBoundingSieve_prodPrimes, Int.linearFormsBoundingSieve_nu] at hsifted
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    rw [max_eq_left (div_nonneg (by linarith) hL_pos_r.le)] at hsifted
    have hK_nn : 0 ≤ K_r := by linarith [hdim.2.1]
    have hmain_fac : (x / (L : ℝ)) * (1 + Real.exp (9 * 2 - 19) * K_r ^ 10) *
        (∏ p ∈ P.primeFactors, (1 - Int.linearFormNu 2 a b p)) ≤
        (x / (L : ℝ)) * (1 + Real.exp (-1) * K_r ^ 10) * (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
          (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
          (∏ p ∈ (d₁ * d₂).primeFactors, (1 - 2 / (p : ℝ))⁻¹) := by
      have hprod := prod_one_sub_nu_le (z := z) (d₁ := d₁) (d₂ := d₂) (r₀ := r₀) (h := h)
        hh hd₁ hd₂ hd₁_pf hd₂_pf
      change (∏ p ∈ P.primeFactors, (1 - Int.linearFormNu 2 a b p)) ≤ _ at hprod
      rw [show (9 : ℝ) * 2 - 19 = -1 by norm_num]
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
    have hrem_bd : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < (z + 1) ^ (19 : ℝ)),
        |bs.rem d|) ≤ (2 ^ 19 * x ^ (1 / 8 : ℝ)) * (1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ))) := by
      let N := ⌊2 ^ 19 * x ^ (1 / 8 : ℝ)⌋₊
      have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hD_ge1)
      have hN_le : (N : ℝ) ≤ 2 ^ 19 * x ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
      have hlog_N := Real.log_le_log (by exact_mod_cast hN1) hN_le
      refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
            Nat.le_floor ((Finset.mem_filter.mp hd).2.le.trans hD_le)⟩)
          fun _ _ _ ↦ by positivity).trans ((sum_Icc_divisors_card_le_mul_log N hN1).trans
          (mul_le_mul hN_le (by linarith) (by linarith [Real.log_natCast_nonneg N])
            (by positivity))))
      have hd_div := (Finset.mem_filter.mp hd).1
      refine (Int.abs_linearFormsBoundingSieve_rem_le 2 a b (x / (L : ℝ)) P
        hP_sq hpos_sol hlt_sol (Nat.pos_of_mem_divisors hd_div)).trans ?_
      exact_mod_cast linearFormSolutionCount_two_le_card_divisors hP_sq
        (Nat.dvd_of_mem_divisors hd_div) fun p hp hpP ↦ by
          rw [linearFormSolutionCount_two_lcm_eq hP_sq.ne_zero hp hpP hP_fac]
          split_ifs <;> norm_num
    have hcast_split : (good.card : ℝ) ≤
        1 + (Int.linearFormsSiftedCount 2 a b (x / (L : ℝ)) P : ℝ) := by
      exact_mod_cast hcard_split.trans (Nat.add_le_add_left hcard_erase 1)
    linarith

private lemma correlation_sumTwoSquares_Icc_large_x :
    ∃ C₁ > (0 : ℝ), ∀ (x : ℝ), Real.exp 608 ≤ x → ∀ (h : ℕ), 1 ≤ h →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) ≤
        C₁ * (x / Real.log x) *
          ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
  obtain ⟨K_r, hKr1, hdim_all⟩ := exists_sieveDimension_const
  obtain ⟨C_m, hCm, h_pMod_bd⟩ := prod_pModSet_one_sub_two_div_le
  obtain ⟨C_h, hCh, h_hratio_bd⟩ := prod_h_ratio_le
  obtain ⟨C_d, hCd, h_lcm_bd⟩ := sum_lcm_sq_mul_prod_inv_le
  let C_main : ℝ := (1 + Real.exp (-1) * K_r ^ 10) * C_m * C_h * C_d
  let C₁ : ℝ := 200 + 40 + C_main + 2 ^ 19 * 35200
  refine ⟨C₁, by positivity, fun x hx h hh ↦ ?_⟩
  classical
  let z := x ^ (1 / 152 : ℝ); let M := ⌊x ^ (1 / 10 : ℝ)⌋₊; let K := ⌊x ^ (1 / 8 : ℝ)⌋₊
  let S := (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦ IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)
  let S_large := (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
    ∃ b ∈ Finset.Icc (M + 1) K, b ^ 2 ∣ n ∨ b ^ 2 ∣ n + h
  let Pairs := ((Finset.Icc 1 M).filter fun d ↦ d.primeFactors ⊆ pModSet z) ×ˢ
    ((Finset.Icc 1 M).filter fun d ↦ d.primeFactors ⊆ pModSet z)
  let good : ℕ × ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
    p.1 ^ 2 ∣ n ∧ p.2 ^ 2 ∣ n + h ∧ ∀ q ∈ pModSet z, ¬ q ∣ p.1 * p.2 → ¬ q ∣ n ∧ ¬ q ∣ n + h
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (608 : ℝ)]
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp (608 : ℝ)]
  have hS_sub : S ⊆ S_large ∪ Pairs.biUnion good := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hns, hnhs⟩
    have hn1 := (Finset.mem_Icc.mp hnIcc).1
    let d₁ := pPart z n; let d₂ := pPart z (n + h)
    have hd₁_pos := one_le_pPart z n; have hd₂_pos := one_le_pPart z (n + h)
    have hd₁_pf := pPart_primeFactors_subset z n; have hd₂_pf := pPart_primeFactors_subset z (n + h)
    have hYz_le : x ^ (1 / 10 : ℝ) * z ≤ x ^ (1 / 8 : ℝ) := by
      dsimp only [z]; rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hY_ge1 : 1 ≤ x ^ (1 / 10 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    by_cases hbig : M < d₁ ∨ M < d₂
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, ?_⟩)
      rcases hbig with h1 | h2
      · obtain ⟨b, hbd, hb_lo, hb_hi⟩ := exists_dvd_between_of_primeFactors_le d₁ hd₁_pos hY_ge1
          (fun p hp ↦ (mem_pModSet_iff.mp (hd₁_pf hp)).2.1) ((Nat.floor_lt (by positivity)).mp h1)
        exact ⟨b, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hb_lo),
          Nat.le_floor (hb_hi.trans hYz_le)⟩, Or.inl ((pow_dvd_pow_of_dvd hbd 2).trans
            (by rw [← pPart_sq_mul_rest_eq (z := z) hn1 hns]; exact dvd_mul_right _ _))⟩
      · obtain ⟨b, hbd, hb_lo, hb_hi⟩ := exists_dvd_between_of_primeFactors_le d₂ hd₂_pos hY_ge1
          (fun p hp ↦ (mem_pModSet_iff.mp (hd₂_pf hp)).2.1) ((Nat.floor_lt (by positivity)).mp h2)
        exact ⟨b, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hb_lo),
          Nat.le_floor (hb_hi.trans hYz_le)⟩, Or.inr ((pow_dvd_pow_of_dvd hbd 2).trans
            (by rw [← pPart_sq_mul_rest_eq (z := z) (by omega) hnhs]; exact dvd_mul_right _ _))⟩
    · push Not at hbig
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(d₁, d₂),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₁_pos, hbig.1⟩,
          hd₁_pf⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₂_pos, hbig.2⟩, hd₂_pf⟩⟩,
        Finset.mem_filter.mpr ⟨hnIcc,
          by rw [← pPart_sq_mul_rest_eq (z := z) hn1 hns]; exact dvd_mul_right _ _,
          by rw [← pPart_sq_mul_rest_eq (z := z) (by omega) hnhs]; exact dvd_mul_right _ _,
          fun q hq hndvd ↦ ⟨not_dvd_of_not_dvd_pPart hn1 hns hq
              (fun hd ↦ hndvd (hd.trans (dvd_mul_right d₁ d₂))),
            not_dvd_of_not_dvd_pPart (by omega) hnhs hq
              (fun hd ↦ hndvd (hd.trans (dvd_mul_left d₂ d₁)))⟩⟩⟩)
  have hS_card : (S.card : ℝ) ≤ (S_large.card : ℝ) + ∑ p ∈ Pairs, ((good p).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h_large_bd : (S_large.card : ℝ) ≤ 200 * (x / Real.log x) := by
    have hx_le := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 8 : ℝ) ≤ 9 / 10)
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
    calc (S_large.card : ℝ) * Real.log x
        ≤ (4 * x ^ (9 / 10 : ℝ) + x ^ (1 / 8 : ℝ)) * Real.log x :=
          mul_le_mul_of_nonneg_right (card_large_d_le hx h) hlog_pos.le
      _ ≤ 5 * (x ^ (9 / 10 : ℝ) * Real.log x) := by nlinarith
      _ ≤ 5 * (40 * x) :=
          mul_le_mul_of_nonneg_left (rpow_mul_log_le_forty hx1 (by norm_num)) (by norm_num)
      _ = 200 * x := by ring
  have hPairs_card : (Pairs.card : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    have hsub : ((Finset.Icc 1 M).filter fun d ↦ d.primeFactors ⊆ pModSet z).card ≤ M :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hM_le : (M : ℝ) ≤ x ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_product _ _ ▸ Nat.mul_le_mul hsub hsub)).trans
      (by
        push_cast
        calc (M : ℝ) * (M : ℝ) ≤ x ^ (1 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
              mul_le_mul hM_le hM_le (Nat.cast_nonneg _) (by positivity)
          _ = x ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num)
  have hPairs_sum : ∑ p ∈ Pairs, ((good p).card : ℝ) ≤
      (Pairs.card : ℝ) * (1 + (2 ^ 19 * x ^ (1 / 8 : ℝ)) *
        (1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ)))) +
      (1 + Real.exp (-1) * K_r ^ 10) * x * (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
        (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
        (∑ p ∈ Pairs, (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
          ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹) := by
    calc ∑ p ∈ Pairs, ((good p).card : ℝ)
        ≤ ∑ p ∈ Pairs, ((1 + (2 ^ 19 * x ^ (1 / 8 : ℝ)) *
              (1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ)))) +
            (1 + Real.exp (-1) * K_r ^ 10) * x * (∏ q ∈ pModSet z, (1 - 2 / (q : ℝ))) *
              (∏ q ∈ h.primeFactors with q % 4 = 3, ((1 - 1 / (q : ℝ)) / (1 - 2 / (q : ℝ)))) *
              ((((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
                ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          exact (card_good_pair_le (x := x) (h := h) (d₁ := p.1) (d₂ := p.2) K_r hx hh
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
            (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2 hdim_all).trans_eq (by ring)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have ht0_bd : (Pairs.card : ℝ) ≤ 40 * (x / Real.log x) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
    exact (mul_le_mul_of_nonneg_right hPairs_card hlog_pos.le).trans
      (rpow_mul_log_le_forty hx1 (by norm_num))
  have hrem_bd : (Pairs.card : ℝ) * ((2 ^ 19 * x ^ (1 / 8 : ℝ)) *
      (1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ)))) ≤ (2 ^ 19 * 35200) * (x / Real.log x) := by
    have hlog_19 : 1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ)) ≤ 22 * Real.log x := by
      have hlog2_ge : 1 ≤ 2 * Real.log 2 := by linarith [Real.half_le_log_two]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat,
        Real.log_rpow (by linarith)]; linarith [Real.log_le_log zero_lt_two hx2]
    have hlog_sq : (Real.log x) ^ 2 ≤ 1600 * x ^ (1 / 20 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlog_pos.le
        (log_le_inv_mul_rpow hx1 (by norm_num : (0 : ℝ) < 1 / 40)) 2
      have h2 : ((1 / 40 : ℝ)⁻¹ * x ^ (1 / 40 : ℝ)) ^ 2 = 1600 * x ^ (1 / 20 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 40 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
        norm_num
      exact h1.trans_eq h2
    have hD_ge1 : 1 ≤ 2 ^ 19 * x ^ (1 / 8 : ℝ) := by
      have := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      nlinarith [show (1 : ℝ) ≤ 2 ^ 19 by norm_num]
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
    calc (Pairs.card : ℝ) * ((2 ^ 19 * x ^ (1 / 8 : ℝ)) *
          (1 + Real.log (2 ^ 19 * x ^ (1 / 8 : ℝ)))) * Real.log x
        ≤ x ^ (1 / 5 : ℝ) * ((2 ^ 19 * x ^ (1 / 8 : ℝ)) * (22 * Real.log x)) * Real.log x := by
          gcongr; exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg hD_ge1])
      _ = 2 ^ 19 * 22 * (x ^ (1 / 5 : ℝ) * x ^ (1 / 8 : ℝ)) * (Real.log x) ^ 2 := by ring
      _ ≤ 2 ^ 19 * 22 * (x ^ (1 / 5 : ℝ) * x ^ (1 / 8 : ℝ)) * (1600 * x ^ (1 / 20 : ℝ)) := by gcongr
      _ = 2 ^ 19 * 35200 * x ^ (3 / 8 : ℝ) := by
          rw [show 2 ^ 19 * 22 * (x ^ (1 / 5 : ℝ) * x ^ (1 / 8 : ℝ)) * (1600 * x ^ (1 / 20 : ℝ)) =
            2 ^ 19 * 35200 * (x ^ (1 / 5 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (1 / 20 : ℝ)) by ring,
            ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
      _ ≤ 2 ^ 19 * 35200 * x := by
          gcongr; conv_rhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hmain_bd : (1 + Real.exp (-1) * K_r ^ 10) * x * (∏ p ∈ pModSet z, (1 - 2 / (p : ℝ))) *
      (∏ p ∈ h.primeFactors with p % 4 = 3, ((1 - 1 / (p : ℝ)) / (1 - 2 / (p : ℝ)))) *
      (∑ p ∈ Pairs, (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
        ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹) ≤
      C_main * (x / Real.log x) * ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
    have hK_nn : 0 ≤ K_r := by linarith [hKr1]
    have hp1_nn := prod_pModSet_nonneg z; have hp2_nn := prod_h_ratio_nonneg h
    have hlcm_nn : 0 ≤ ∑ p ∈ Pairs, (((p.1 ^ 2).lcm (p.2 ^ 2) : ℕ) : ℝ)⁻¹ *
        ∏ q ∈ (p.1 * p.2).primeFactors, (1 - 2 / (q : ℝ))⁻¹ :=
      Finset.sum_nonneg fun p hp ↦ mul_nonneg (by positivity) (by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact prod_mul_inv_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2)
    have h1 := h_pMod_bd x hx; have h2 := h_hratio_bd h hh
    have h3 := h_lcm_bd M (pModSet z) (fun q hq ↦ three_le_of_mem_pModSet hq)
    calc _ ≤ (1 + Real.exp (-1) * K_r ^ 10) * x * (C_m / Real.log x) *
            (C_h * ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹)) * C_d := by gcongr
      _ = C_main * (x / Real.log x) *
            ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by dsimp [C_main]; ring
  have hmul : (200 + 40 + 2 ^ 19 * 35200) * (x / Real.log x) ≤
      (200 + 40 + 2 ^ 19 * 35200) * (x / Real.log x) *
        ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) :=
    le_mul_of_one_le_right (mul_nonneg (by norm_num) (div_nonneg (by linarith) hlog_pos.le))
      (one_le_prod_one_add_inv _)
  have := hPairs_sum; dsimp [C₁]
  linarith [hS_card, h_large_bd, ht0_bd, hrem_bd, hmain_bd]

private lemma correlation_sumTwoSquares_pos_nat :
    ∃ C > (0 : ℝ), ∀ (x : ℝ), 2 ≤ x → ∀ (h : ℕ), 1 ≤ h →
      (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) ≤
        C * (x / Real.log x) * ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
  obtain ⟨C₁, hC₁, hbig⟩ := correlation_sumTwoSquares_Icc_large_x
  refine ⟨max (C₁ + 1) (Real.exp 608 + 1), by positivity, fun x hx h hh ↦ ?_⟩
  have hprod_ge1 := one_le_prod_one_add_inv (h.primeFactors.filter fun p ↦ p % 4 = 3)
  have hdiv_ge1 := one_le_div_log_of_two_le hx
  by_cases hlarge : Real.exp 608 ≤ x
  · have hsub : (Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ ↦
        IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)) ⊆
        insert 0 ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
          IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)) := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnr, hn_s⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hnr)⟩, hn_s⟩)
    have hcard : (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) ≤
        1 + (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
          IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
        (by omega : 1 + ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
          IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card ≥ _)
    have h1_bd : (1 : ℝ) ≤ 1 * (x / Real.log x) *
        ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
      rw [one_mul]; exact one_le_mul_of_one_le_of_one_le hdiv_ge1 hprod_ge1
    have hbig' := hbig x hlarge h hh
    calc (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
          IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ)
        ≤ (C₁ + 1) * (x / Real.log x) *
            ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by linarith
      _ ≤ max (C₁ + 1) (Real.exp 608 + 1) * (x / Real.log x) *
            ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by gcongr; exact le_max_left _ _
  · have hcard : (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) ≤ Real.exp 608 + 1 := by
      have h2 : (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
          IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      linarith [Nat.floor_le (by linarith : 0 ≤ x), lt_of_not_ge hlarge]
    have hmul : Real.exp 608 + 1 ≤ (Real.exp 608 + 1) * (x / Real.log x) *
        ∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hdiv_ge1 hprod_ge1)
    exact hcard.trans (hmul.trans (by gcongr; exact le_max_right _ _))

/-- Uniform upper-bound sieve estimate for correlations of two translates of sums of two squares:
there exists `C > 0` such that for all `x ≥ 2` and all nonzero integers `h`,
`#{n ≤ x : n ∈ 𝒮, n + h ∈ 𝒮} ≤ C * (x / log x) * ∏_{p ∣ |h|, p ≡ 3 [MOD 4]} (1 + 1/p)`. -/
theorem correlation_sumTwoSquares_le :
    ∃ C > (0 : ℝ), ∀ (x : ℝ), 2 ≤ x → ∀ (h : ℤ), h ≠ 0 →
      (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ 0 ≤ (n : ℤ) + h ∧ IsSumTwoSquares ((n : ℤ) + h).toNat).card : ℝ) ≤
        C * (x / Real.log x) *
          ∏ p ∈ h.natAbs.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹) := by
  obtain ⟨C, hC, hpos⟩ := correlation_sumTwoSquares_pos_nat
  refine ⟨C, hC, fun x hx h hh ↦ ?_⟩
  let k : ℕ := h.natAbs; have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hh
  rcases lt_or_gt_of_ne hh with hneg | hpos_z
  · have hk_eq : (k : ℤ) = -h := Int.ofNat_natAbs_of_nonpos hneg.le
    have hcard_le : ((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ 0 ≤ (n : ℤ) + h ∧ IsSumTwoSquares ((n : ℤ) + h).toNat).card ≤
        ((Finset.range (⌊x⌋₊ + 1)).filter fun m : ℕ ↦
          IsSumTwoSquares m ∧ IsSumTwoSquares (m + k)).card :=
      Finset.card_le_card_of_injOn (fun n ↦ ((n : ℤ) + h).toNat)
        (fun n hn ↦ by
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnr, hns, hnn, hm_s⟩
          have hnr' := Finset.mem_range.mp hnr
          have hlt_z : (n : ℤ) + h < (n : ℤ) := by linarith
          have hlt_n : ((n : ℤ) + h).toNat < n := by omega
          have hadd : ((n : ℤ) + h).toNat + k = n := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_n.trans hnr'), hm_s,
            by rwa [hadd]⟩)
        fun n₁ hn₁ n₂ hn₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2.2.1
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2.2.1
          dsimp only at heq; omega
    exact ((Nat.cast_le (α := ℝ)).mpr hcard_le).trans (hpos x hx k hk1)
  · have hk_eq : (k : ℤ) = h := Int.natAbs_of_nonneg hpos_z.le
    have hfilt_eq : (Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ ↦
        IsSumTwoSquares n ∧ 0 ≤ (n : ℤ) + h ∧ IsSumTwoSquares ((n : ℤ) + h).toNat) =
        (Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
          IsSumTwoSquares n ∧ IsSumTwoSquares (n + k) := by
      ext n; simp only [Finset.mem_filter, ← hk_eq]
      exact ⟨fun ⟨hnr, hns, _, hnhs⟩ ↦ ⟨hnr, hns,
        by rwa [show n + k = ((n : ℤ) + (k : ℤ)).toNat by omega]⟩,
        fun ⟨hnr, hns, hnhs⟩ ↦ ⟨hnr, hns, by omega,
        by rwa [show ((n : ℤ) + (k : ℤ)).toNat = n + k by omega]⟩⟩
    exact hfilt_eq ▸ hpos x hx k hk1

/-! ### Odd-Divisor Product Bound and Correlation Corollary -/

/-- For every nonzero natural number `h`, the Euler product `∏_{p ∣ h, p ≡ 3 [MOD 4]} (1 + 1/p)`
is at most the odd-divisor reciprocal sum `∑_{d ∣ h, Odd d} 1/d`. -/
theorem prod_one_add_inv_le_sum_odd_divisors {h : ℕ} (hh : h ≠ 0) :
    (∏ p ∈ h.primeFactors with p % 4 = 3, (1 + (p : ℝ)⁻¹)) ≤
      ∑ d ∈ h.divisors with Odd d, (d : ℝ)⁻¹ := by
  let S : Finset ℕ := h.primeFactors.filter (fun p ↦ p % 4 = 3)
  change (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) ≤ ∑ d ∈ h.divisors with Odd d, (d : ℝ)⁻¹
  rw [Finset.prod_one_add]
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hS_odd : ∀ p ∈ S, Odd p := fun p hp ↦
    Nat.odd_iff.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) :=
    fun T₁ hT₁ T₂ hT₂ heq ↦ by
      dsimp only at heq
      rw [← Nat.primeFactors_prod fun p hp ↦
            hS_prime p (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁) hp),
        ← Nat.primeFactors_prod fun p hp ↦
            hS_prime p (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂) hp), heq]
  have hterm : (∑ T ∈ S.powerset, ∏ p ∈ T, (p : ℝ)⁻¹) =
      ∑ T ∈ S.powerset, ((∏ p ∈ T, p : ℕ) : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun T _ ↦ by rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hterm, ← Finset.sum_image (f := fun d : ℕ ↦ (d : ℝ)⁻¹) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)
  rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
  have hTS := Finset.mem_powerset.mp hT
  have hdvd : (∏ p ∈ T, p) ∣ h :=
    (Finset.prod_dvd_prod_of_subset T h.primeFactors id
      (hTS.trans (Finset.filter_subset _ _))).trans (Nat.prod_primeFactors_dvd h)
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hh⟩,
    Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one (fun p hp ↦ hS_odd p (hTS hp))⟩

/-- Odd-divisor correlation bound for sums of two squares: there exists `C > 0` such that for all
`x ≥ 2` and all positive integers `h`,
`#{n ≤ x : n ∈ 𝒮, n + h ∈ 𝒮} ≤ C * (x / log x) * ∑_{d ∣ h, Odd d} 1/d`. -/
theorem correlation_sumTwoSquares_le_sum_odd_divisors :
    ∃ C > (0 : ℝ), ∀ (x : ℝ), 2 ≤ x → ∀ (h : ℕ), 0 < h →
      (((Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)).card : ℝ) ≤
        C * (x / Real.log x) * ∑ d ∈ h.divisors with Odd d, (d : ℝ)⁻¹ := by
  obtain ⟨C, hC, hcorr⟩ := correlation_sumTwoSquares_le
  refine ⟨C, hC, fun x hx h hh ↦ ?_⟩
  have hfilt_eq : (Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ ↦
      IsSumTwoSquares n ∧ IsSumTwoSquares (n + h)) =
      (Finset.range (⌊x⌋₊ + 1)).filter fun n : ℕ ↦
        IsSumTwoSquares n ∧ 0 ≤ (n : ℤ) + (h : ℤ) ∧ IsSumTwoSquares ((n : ℤ) + (h : ℤ)).toNat := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hnr, hns, hnhs⟩ ↦ ⟨hnr, hns, by omega,
      by rwa [show ((n : ℤ) + (h : ℤ)).toNat = n + h by omega]⟩,
      fun ⟨hnr, hns, _, hnhs⟩ ↦ ⟨hnr, hns,
      by rwa [show n + h = ((n : ℤ) + (h : ℤ)).toNat by omega]⟩⟩
  have hbound := hcorr x hx (h : ℤ) (Int.natCast_ne_zero.mpr hh.ne')
  rw [← hfilt_eq, Int.natAbs_natCast] at hbound
  have hcoeff_nn : 0 ≤ C * (x / Real.log x) :=
    mul_nonneg hC.le (div_nonneg (by linarith) (Real.log_pos (by linarith)).le)
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (prod_one_add_inv_le_sum_odd_divisors hh.ne') hcoeff_nn)

end Papers.arxiv_2609_37508
