module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Benli, Cécile Dartyge, Charlotte
   Dombrowsky, Paul Pollack, Lola Thompson, "On the digits of the sum of proper divisors",
   arXiv:2607.18981, https://arxiv.org/abs/2607.18981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18981.Defs
import PaperLib.NumberTheory.Pretentious.Lipschitz
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient

/-!
# Binary Extension and General Missing-Digit Preimage Bound

Proves Theorem 1.4 (`thm_bcddt`, for all bases $g \ge 2$) and Appendix A (`thm_bcddt_binary`,
extending the missing-digit upper bound to $g = 2$) of Benli–Dartyge–Dombrowsky–Pollack–Thompson,
*On the digits of the sum of proper divisors* (`arXiv:2607.18981`), entirely under standard Lean
axioms:

* `modNegOneOddValCount_le_factorization_sigma`: $R_q(n) \le \nu_q(\sigma(n))$ for any prime $q$
  and $n \ge 1$ (and specialization `oddPrimeOddValCount_le_factorization_sigma_two`).
* `sum_half_pow_modNegOneOddValCount_le` and `sum_half_pow_oddPrimeOddValCount_le`:
  mean-value upper bounds for $(1/2)^{R_q(n)}$ and $(1/2)^{R(n)}$ via the Hall–Tenenbaum
  nonnegative multiplicative bound, Mertens' theorem, and prime reciprocals in arithmetic
  progressions.
* `thm_bcddt_binary`: Appendix A ($g = 2$).
* `thm_bcddt`: Theorem 1.4 (all bases $g \ge 2$).
-/

public section

namespace Papers.arxiv_2607_18981

open Finset

/-! ### 1. Lower bound $\nu_q(\sigma(n)) \ge R_q(n)$ -/

private lemma add_one_dvd_sum_pow_odd (p m : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * m + 2), p ^ i := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    rw [show p ^ (2 * m + 2) + p ^ (2 * m + 2 + 1) = p ^ (2 * m + 2) * (p + 1) by ring]
    exact dvd_mul_left (p + 1) _

private lemma dvd_sigma_prime_pow_of_modEq_neg_one {q p k : ℕ}
    (hp : p.Prime) (hmod : (p : ℤ) ≡ -1 [ZMOD (q : ℤ)]) (hk : Odd k) :
    q ∣ ArithmeticFunction.sigma 1 (p ^ k) := by
  rcases hk with ⟨m, rfl⟩
  have hqdvd : q ∣ p + 1 := by
    have hdvdZ : (q : ℤ) ∣ (-1 : ℤ) - (p : ℤ) := Int.modEq_iff_dvd.mp hmod
    have hdvdZ' : (q : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
      rw [show ((p + 1 : ℕ) : ℤ) = -((-1 : ℤ) - (p : ℤ)) by push_cast; ring]
      exact dvd_neg.mpr hdvdZ
    exact Int.ofNat_dvd.mp hdvdZ'
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  have hsum : ∑ j ∈ Finset.range (2 * m + 1 + 1), p ^ (j * 1) =
      ∑ j ∈ Finset.range (2 * m + 2), p ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_one]
  rw [hsum]
  exact hqdvd.trans (add_one_dvd_sum_pow_odd p m)

private lemma sigma_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ArithmeticFunction.sigma 1 n := by
  have := Nat.sumProperDivisors_add_self hn; omega

/-- For every prime `q` and positive integer `n`, the `q`-adic valuation of `σ(n)` is at least
`modNegOneOddValCount q n`. -/
theorem modNegOneOddValCount_le_factorization_sigma {q n : ℕ} (hq : q.Prime) (hn : 1 ≤ n) :
    modNegOneOddValCount q n ≤ (ArithmeticFunction.sigma 1 n).factorization q := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp _ =>
    rw [modNegOneOddValCount_prime_pow q hp]
    split_ifs with hcond
    · exact hq.factorization_pos_of_dvd (sigma_one_pos (Nat.one_le_pow k p hp.pos)).ne'
        (dvd_sigma_prime_pow_of_modEq_neg_one hp hcond.1 hcond.2)
    · exact Nat.zero_le _
  | coprime a b ha hb hcop iha ihb =>
    rw [modNegOneOddValCount_mul_of_coprime q hcop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Nat.factorization_mul (sigma_one_pos (by omega)).ne' (sigma_one_pos (by omega)).ne',
      Finsupp.add_apply]
    exact Nat.add_le_add (iha (by omega)) (ihb (by omega))

/-- For every positive integer `n`, `oddPrimeOddValCount n ≤ (σ(n)).factorization 2`
(i.e. $R(n) \le \nu_2(\sigma(n))$). -/
theorem oddPrimeOddValCount_le_factorization_sigma_two {n : ℕ} (hn : 1 ≤ n) :
    oddPrimeOddValCount n ≤ (ArithmeticFunction.sigma 1 n).factorization 2 := by
  rw [oddPrimeOddValCount_eq_modNegOneOddValCount_two]
  exact modNegOneOddValCount_le_factorization_sigma Nat.prime_two hn

/-! ### 2. Mean-value upper bounds for $(1/2)^{R_q(n)}$ and $(1/2)^{R(n)}$ -/

private lemma three_le_exp_exp_one : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  exact h2.trans (Real.exp_le_exp.mpr h1)

private lemma primesInRange_zero_eq_primesLE {x : ℝ} (hx : 0 ≤ x) :
    Pretentious.primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p
  rw [Pretentious.mem_primesInRange, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff hx).mpr hpx, hp⟩,
    fun ⟨hpfl, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpfl⟩⟩

/-- Mean-value upper bound for the multiplicative function $(1/2)^{R_q(n)}$ for any prime $q$:
$\sum_{1 \le n \le x} (1/2)^{R_q(n)} \ll_q x / (\log x)^{1 / (2 \varphi(q))}$. -/
theorem sum_half_pow_modNegOneOddValCount_le {q : ℕ} (hq : q.Prime) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ modNegOneOddValCount q n ≤
        C * x / (Real.log x) ^ (1 / (2 * (q.totient : ℝ))) := by
  let h : ArithmeticFunction ℝ :=
    { toFun := fun n ↦ if n = 0 then 0 else (1 / 2 : ℝ) ^ modNegOneOddValCount q n
      map_zero' := by simp }
  have h_apply : ∀ n ≠ 0, h n = (1 / 2 : ℝ) ^ modNegOneOddValCount q n := fun n hn ↦ by
    change (if n = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ modNegOneOddValCount q n) = _
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn]
  have hmult : h.IsMultiplicative := by
    refine ⟨by rw [h_apply 1 one_ne_zero, modNegOneOddValCount_one, pow_zero],
      fun {m n} hcop ↦ ?_⟩
    by_cases hm : m = 0; · subst hm; simp
    by_cases hn : n = 0; · subst hn; simp
    rw [h_apply (m * n) (mul_ne_zero hm hn), h_apply m hm, h_apply n hn,
      modNegOneOddValCount_mul_of_coprime q hcop, pow_add]
  have hnn : ∀ n, 0 ≤ h n := fun n ↦ by
    by_cases hn : n = 0; · subst hn; simp
    rw [h_apply n hn]; positivity
  have hpow : ∀ p k, p.Prime → 1 ≤ k → h (p ^ k) ≤ 1 := fun p k hp _ ↦ by
    rw [h_apply (p ^ k) (pow_ne_zero k hp.ne_zero)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq.pos)
  let θ : ℝ := 1 / (2 * (q.totient : ℝ))
  have hθ_pos : 0 < θ := by positivity
  let Xq : ℝ := max (Real.exp (Real.exp 1)) (Real.exp (q : ℝ))
  have hXq_ge_ee : Real.exp (Real.exp 1) ≤ Xq := le_max_left _ _
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let Bq : ℝ := EulerProduct.meisselMertensConstant + 15 / Real.log 3 +
    (1 / 2 : ℝ) * (C₁ * (1 + Real.log (q : ℝ)) / (q.totient : ℝ))
  let Clarge : ℝ := 25 * Real.exp 1 * Real.exp Bq
  let Csmall : ℝ := (Real.log Xq) ^ θ + 1
  have hClarge_pos : 0 < Clarge := by positivity
  refine ⟨max Clarge Csmall, lt_of_lt_of_le hClarge_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpow_pos : 0 < (Real.log x) ^ θ := Real.rpow_pos_of_pos hlogx_pos θ
  by_cases hx_big : Xq ≤ x
  · have hx_ee : Real.exp (Real.exp 1) ≤ x := hXq_ge_ee.trans hx_big
    have hx_q : (q : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h2 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx_big)
      rwa [Real.log_exp] at h2
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ modNegOneOddValCount q n =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n :=
      Finset.sum_congr rfl fun n hn ↦ (h_apply n (by have := (Finset.mem_Icc.mp hn).1; omega)).symm
    rw [hsum_eq]
    have hHT := Pretentious.sum_Icc_le_of_isMultiplicative_nonneg hmult hnn (A := 1)
      (by norm_num) hpow (by linarith : 2 ≤ x)
    have hprime_sum_eq : ∑ p ∈ Pretentious.primesInRange 0 x, h p / (p : ℝ) =
        EulerProduct.mertensSecondSum x -
          (1 / 2 : ℝ) * ∑ p ∈ Nat.primesMod q (-1) x, (1 / (p : ℝ)) := by
      rw [primesInRange_zero_eq_primesLE (by linarith), EulerProduct.mertensSecondSum_eq,
        Nat.primesMod_def, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
      rw [h_apply p hpp.ne_zero, modNegOneOddValCount_prime q hpp]
      split_ifs <;> ring
    have hfilt_le : ∑ p ∈ (Nat.primesMod q (-1) x).filter (fun p ↦ q < p), (1 / (p : ℝ)) ≤
        ∑ p ∈ Nat.primesMod q (-1) x, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    have hMM_ub : EulerProduct.mertensSecondSum x ≤
        Real.log (Real.log x) + EulerProduct.meisselMertensConstant + 15 / Real.log 3 := by
      have h1 := (abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
          (by linarith : 2 ≤ x))).2
      have h2 : 15 / Real.log x ≤ 15 / Real.log 3 :=
        div_le_div_of_nonneg_left (by norm_num) hlog3_pos (Real.log_le_log (by norm_num) hx)
      linarith
    have hSW_lb : Real.log (Real.log x) / (q.totient : ℝ) -
        C₁ * (1 + Real.log (q : ℝ)) / (q.totient : ℝ) ≤
        ∑ p ∈ (Nat.primesMod q (-1) x).filter (fun p ↦ q < p), (1 / (p : ℝ)) := by
      linarith [(abs_le.mp (hSW q hq.pos (-1) ⟨-1, 0, by ring⟩ x hx_ee hx_q)).1]
    have hexp_arg : ∑ p ∈ Pretentious.primesInRange 0 x, h p / (p : ℝ) ≤
        (1 - θ) * Real.log (Real.log x) + Bq := by
      have hsub : (1 / 2 : ℝ) * (Real.log (Real.log x) / (q.totient : ℝ)) =
          θ * Real.log (Real.log x) := by dsimp [θ]; ring
      have hBq_eq : Bq = EulerProduct.meisselMertensConstant + 15 / Real.log 3 +
          (1 / 2 : ℝ) * (C₁ * (1 + Real.log (q : ℝ)) / (q.totient : ℝ)) := rfl
      linarith
    have hexp_le : Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, h p / (p : ℝ)) ≤
        Real.exp Bq * (Real.log x) ^ (1 - θ) := by
      calc Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, h p / (p : ℝ))
          ≤ Real.exp ((1 - θ) * Real.log (Real.log x) + Bq) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp Bq * Real.exp (Real.log (Real.log x) * (1 - θ)) := by
            rw [Real.exp_add]; ring_nf
        _ = Real.exp Bq * (Real.log x) ^ (1 - θ) := by rw [Real.rpow_def_of_pos hlogx_pos]
    have halg : (x / Real.log x) * (Real.log x) ^ (1 - θ) = x / (Real.log x) ^ θ := by
      rw [Real.rpow_sub hlogx_pos, Real.rpow_one]
      field_simp [hlogx_pos.ne', hrpow_pos.ne']
    have hstep1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n ≤ Clarge * x / (Real.log x) ^ θ := by
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n
          ≤ (24 * 1 + 1) * Real.exp 1 * (x / Real.log x) *
              Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, h p / (p : ℝ)) := hHT
        _ ≤ 25 * Real.exp 1 * (x / Real.log x) * (Real.exp Bq * (Real.log x) ^ (1 - θ)) := by
            rw [show (24 * (1 : ℝ) + 1) = 25 by norm_num]
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = Clarge * ((x / Real.log x) * (Real.log x) ^ (1 - θ)) := by dsimp [Clarge]; ring
        _ = Clarge * x / (Real.log x) ^ θ := by rw [halg]; ring
    exact hstep1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hrpow_pos.le)
  · push Not at hx_big
    have hsum_le_x : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ modNegOneOddValCount q n ≤ x := by
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ modNegOneOddValCount q n
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le (by linarith)
    have hrpow_le : (Real.log x) ^ θ ≤ Csmall := by
      calc (Real.log x) ^ θ ≤ (Real.log Xq) ^ θ :=
            Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hx_big.le) hθ_pos.le
        _ ≤ Csmall := by dsimp [Csmall]; linarith
    have hx_le : x ≤ Csmall * x / (Real.log x) ^ θ := by
      rw [le_div_iff₀ hrpow_pos]
      calc x * (Real.log x) ^ θ ≤ x * Csmall := mul_le_mul_of_nonneg_left hrpow_le (by linarith)
        _ = Csmall * x := mul_comm _ _
    exact (hsum_le_x.trans hx_le).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hrpow_pos.le)

/-- Mean-value upper bound for $(1/2)^{R(n)}$:
$\sum_{1 \le n \le x} (1/2)^{R(n)} \ll x / \sqrt{\log x}$. -/
theorem sum_half_pow_oddPrimeOddValCount_le :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ oddPrimeOddValCount n ≤
        C * x / Real.sqrt (Real.log x) := by
  obtain ⟨C, hC, h⟩ := sum_half_pow_modNegOneOddValCount_le Nat.prime_two
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := h x hx
  simp only [Nat.totient_two, Nat.cast_one, mul_one,
    ← oddPrimeOddValCount_eq_modNegOneOddValCount_two, ← Real.sqrt_eq_rpow] at h1
  exact h1

/-! ### 3. Shared counting and analytic helper lemmas -/

private lemma card_Icc_filter_mod_eq_le (x : ℝ) (hx : 0 ≤ x) {M : ℕ} (hM : 1 ≤ M) (r : ℕ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = r % M)).card : ℝ) ≤ x / (M : ℝ) + 1 := by
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = r % M)).card ≤ ⌊x⌋₊ / M + 1 := by
    have hinj : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = r % M)).image (· / M)).card =
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = r % M)).card :=
      Finset.card_image_of_injOn fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        calc a = a % M + M * (a / M) := (Nat.mod_add_div a M).symm
          _ = b % M + M * (b / M) := by rw [ha', hb', hab]
          _ = b := Nat.mod_add_div b M
    rw [← hinj]
    calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = r % M)).image (· / M)).card
        ≤ (Finset.range (⌊x⌋₊ / M + 1)).card := Finset.card_le_card fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
      _ = ⌊x⌋₊ / M + 1 := Finset.card_range _
  have hdiv_le : ((⌊x⌋₊ / M : ℕ) : ℝ) ≤ x / (M : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
    calc ((⌊x⌋₊ / M : ℕ) : ℝ) * (M : ℝ) = ((⌊x⌋₊ / M * M : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ M
      _ ≤ x := Nat.floor_le hx
  have hcast : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = r % M)).card : ℝ) ≤
      ((⌊x⌋₊ / M : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private lemma card_biUnion_mod_le {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) (R S : Finset ℕ)
    (hS : S ⊆ R.biUnion (fun b ↦
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = (M - b) % M))) :
    (S.card : ℝ) ≤ (R.card : ℝ) * (x / (M : ℝ) + 1) := by
  calc (S.card : ℝ)
      ≤ ((R.biUnion (fun b ↦ (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ n % M = (M - b) % M))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS
    _ ≤ ∑ b ∈ R, (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = (M - b) % M)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ R, (x / (M : ℝ) + 1) :=
        Finset.sum_le_sum fun b _ ↦ card_Icc_filter_mod_eq_le x hx hM (M - b)
    _ = (R.card : ℝ) * (x / (M : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma card_split_dvd_sigma (M : ℕ) (S : Finset ℕ) :
    S.card ≤ (S.filter (fun n ↦ M ∣ ArithmeticFunction.sigma 1 n)).card +
      (S.filter (fun n ↦ ¬ M ∣ ArithmeticFunction.sigma 1 n)).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  exact Finset.card_le_card fun n hn ↦ by
    by_cases hd : M ∣ ArithmeticFunction.sigma 1 n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hd⟩)

private lemma mod_eq_of_dvd_sigma {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hdvd : M ∣ ArithmeticFunction.sigma 1 n) :
    n % M = (M - Nat.sumProperDivisors n % M) % M := by
  have hsum_mod : (Nat.sumProperDivisors n % M + n % M) % M = 0 := by
    rw [← Nat.add_mod, Nat.sumProperDivisors_add_self hn]
    exact Nat.mod_eq_zero_of_dvd hdvd
  set b := Nat.sumProperDivisors n % M; set c := n % M
  have hb_lt : b < M := Nat.mod_lt _ hM
  have hc_lt : c < M := Nat.mod_lt _ hM
  rcases Nat.dvd_of_mod_eq_zero hsum_mod with ⟨t, ht⟩
  have ht_le : t ≤ 1 := by nlinarith
  interval_cases t
  · have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    rw [hb0, hc0, Nat.sub_zero, Nat.mod_self]
  · have hc_eq : c = M - b := by omega
    rw [hc_eq, Nat.mod_eq_of_lt (by omega)]

private lemma card_filter_count_lt_le (f : ℕ → ℕ) (x : ℝ) (B : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊) (hlt : ∀ n ∈ S, f n ≤ B) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ B * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ f n := by
  calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ f n := Finset.sum_le_sum fun n hn ↦ by
        calc (1 : ℝ) = (2 : ℝ) ^ f n * (1 / 2 : ℝ) ^ f n := by rw [← mul_pow]; norm_num
          _ ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ f n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hlt n hn))
                (by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (2 : ℝ) ^ B * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 2 : ℝ) ^ f n := (Finset.mul_sum _ _ _).symm

private lemma pow_le_exp_neg_of_rpow_ge {γ L M : ℝ} (hγ1 : γ < 1)
    (hM : 0 < M) (hL : M ^ (1 / (1 - γ)) ≤ L) :
    M * L ^ γ ≤ L := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) hL
  have h1 : M ≤ L ^ (1 - γ) := by
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ = M ^ ((1 / (1 - γ)) * (1 - γ)) := by rw [one_div_mul_cancel h1γ.ne']
      _ = (M ^ (1 / (1 - γ))) ^ (1 - γ) := Real.rpow_mul hM.le _ _
      _ ≤ L ^ (1 - γ) := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hL h1γ.le
  calc M * L ^ γ ≤ L ^ (1 - γ) * L ^ γ :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    _ = L ^ ((1 - γ) + γ) := (Real.rpow_add hLpos _ _).symm
    _ = L := by rw [sub_add_cancel, Real.rpow_one]

private lemma mul_log_le_self_of_ge {A t : ℝ} (hA : 0 < A) (ht : (2 * A) ^ 2 ≤ t) :
    A * Real.log t ≤ t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hsqrt_ge : 2 * A ≤ Real.sqrt t := by
    calc 2 * A = Real.sqrt ((2 * A) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hlog_le : Real.log (Real.sqrt t) ≤ Real.sqrt t :=
    le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)) (by linarith)
  calc A * Real.log t = 2 * A * Real.log (Real.sqrt t) := by rw [Real.log_sqrt ht_pos.le]; ring
    _ ≤ 2 * A * Real.sqrt t := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ Real.sqrt t * Real.sqrt t :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg t)
    _ = t := Real.mul_self_sqrt ht_pos.le

private lemma exists_bound_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (B : ℝ → ℝ) (hB : ∀ x, 3 ≤ x → 0 ≤ B x)
    (hf : ∀ i ∈ s, ∃ C > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀, f i x ≤ C * B x) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀, ∑ i ∈ s, f i x ≤ C * B x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 3, fun x hx ↦ by simp [hB x hx]⟩
  | @insert a s ha ih =>
    obtain ⟨C₁, hC₁, X₁, h1⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨C₂, hC₂, X₂, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max X₁ X₂, fun x hx ↦ ?_⟩
    rw [Finset.sum_insert ha, add_mul]
    exact add_le_add (h1 x ((le_max_left _ _).trans hx)) (h2 x ((le_max_right _ _).trans hx))

/-! ### 4. Appendix A: binary case ($g = 2$) of Theorem 1.4 -/

/-- **Appendix A** (binary extension of Theorem 1.4): for every $\gamma \in (0, 1)$ and every
nonempty proper subset $\mathcal{D} \subsetneq \{0, 1\}$, the count of integers $1 \le n \le x$
whose proper-divisor sum $s(n)$ has all binary digits in $\mathcal{D}$ is
$O(x \exp(-(\log \log x)^\gamma))$ for sufficiently large $x$. -/
theorem thm_bcddt_binary {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {D : Finset ℕ}
    (hD_ne : D.Nonempty) (hD_ssub : D ⊂ Finset.range 2) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ Nat.sumProperDivisors n ∈ missingDigitsSet 2 D)).card : ℝ) ≤
        C * x * Real.exp (-(Real.log (Real.log x)) ^ γ) := by
  have hD_cases : D = {0} ∨ D = {1} := by
    have hsub : D ⊆ {0, 1} := by
      have : Finset.range 2 = {0, 1} := by decide
      rw [← this]; exact hD_ssub.subset
    have hlt : D.card < 2 := by simpa using Finset.card_lt_card hD_ssub
    have hpos : 0 < D.card := Finset.card_pos.mpr hD_ne
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
    have ha : a ∈ ({0, 1} : Finset ℕ) := hsub (Finset.mem_singleton_self a)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  rcases hD_cases with rfl | rfl
  · refine ⟨1, one_pos, 3, fun x hx ↦ ?_⟩
    have hempty : (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Nat.sumProperDivisors n ∈ missingDigitsSet 2 {0}) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun n _ ↦ by
        rw [missingDigitsSet_binary_singleton_zero]; simp
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨C₁, hC₁, hmean⟩ := sum_half_pow_oddPrimeOddValCount_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let cK : ℝ := 2 / Real.log 2 + 1
    have hcK_pos : 0 < cK := by positivity
    let X₁ : ℝ := Real.exp ((2 * (cK + 2)) ^ 2)
    let X₂ : ℝ := Real.exp (Real.exp (6 ^ (1 / (1 - γ))))
    refine ⟨2 * cK + 2 * C₁, by positivity, max (Real.exp (Real.exp 1)) (max X₁ X₂), fun x hx ↦ ?_⟩
    have hx_ee : Real.exp (Real.exp 1) ≤ x := (le_max_left _ _).trans hx
    have hx3 : 3 ≤ x := three_le_exp_exp_one.trans hx_ee
    have hx1 : X₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx2 : X₂ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_ee; rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge_e
    set L : ℝ := Real.log (Real.log x); set u : ℝ := L ^ γ; set K : ℕ := ⌈2 * u / Real.log 2⌉₊
    have hL_ge_1 : 1 ≤ L := by
      have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e; rwa [Real.log_exp] at this
    have hu_ge_1 : 1 ≤ u := Real.one_le_rpow hL_ge_1 hγ0.le
    have hu_le_L : u ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le hL_ge_1 hγ1.le).trans (le_of_eq (Real.rpow_one L))
    have hK_ge : 2 * u / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
    have hK_pos : 1 ≤ K := Nat.pos_iff_ne_zero.mpr fun h0 ↦ by
      have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
      rw [h0, Nat.cast_zero] at this; exact lt_irrefl 0 this
    have hK_lt : (K : ℝ) < 2 * u / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hK_le_cKu : (K : ℝ) ≤ cK * u := by
      have : 2 * u / Real.log 2 = (2 / Real.log 2) * u := by ring
      dsimp [cK]; linarith
    set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.sumProperDivisors n ∈ missingDigitsSet 2 {1})
    set S₁ := S.filter (fun n ↦ 2 ^ K ∣ ArithmeticFunction.sigma 1 n)
    set S₂ := S.filter (fun n ↦ ¬ 2 ^ K ∣ ArithmeticFunction.sigma 1 n)
    let Rset : Finset ℕ := (Finset.Ico 1 K).image (fun j ↦ 2 ^ j - 1) ∪ {2 ^ K - 1}
    have hRcard : Rset.card ≤ K := by
      have h1 : Rset.card ≤ ((Finset.Ico 1 K).image (fun j ↦ 2 ^ j - 1)).card + 1 :=
        Finset.card_union_le _ _
      have h2 : ((Finset.Ico 1 K).image (fun j ↦ 2 ^ j - 1)).card ≤ (Finset.Ico 1 K).card :=
        Finset.card_image_le
      rw [Nat.card_Ico] at h2; omega
    have hS₁_sub : S₁ ⊆ Rset.biUnion (fun b ↦
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % 2 ^ K = (2 ^ K - b) % 2 ^ K)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hdvd⟩
      rcases Finset.mem_filter.mp hnS with ⟨hnIcc, hs_mem⟩
      obtain ⟨j, hj1, hs_eq⟩ := mem_missingDigitsSet_binary_singleton_one.mp hs_mem
      refine Finset.mem_biUnion.mpr ⟨Nat.sumProperDivisors n % 2 ^ K, ?_,
        Finset.mem_filter.mpr ⟨hnIcc,
          mod_eq_of_dvd_sigma Nat.one_le_two_pow (Finset.mem_Icc.mp hnIcc).1 hdvd⟩⟩
      by_cases hjK : j < K
      · apply Finset.mem_union_left
        have hlt : 2 ^ j - 1 < 2 ^ K := by
          have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hjK; omega
        rw [hs_eq, Nat.mod_eq_of_lt hlt]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjK⟩, rfl⟩
      · push Not at hjK; apply Finset.mem_union_right
        rw [Finset.mem_singleton, hs_eq]
        have h2K_pos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        rcases Nat.pow_dvd_pow 2 hjK with ⟨t, ht⟩
        have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at ht; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
        have heq : 2 ^ j - 1 = (2 ^ K - 1) + 2 ^ K * (t - 1) := by
          have : 2 ^ K * t = 2 ^ K + 2 ^ K * (t - 1) := by
            conv_lhs => rw [show t = 1 + (t - 1) by omega, mul_add, mul_one]
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hS₁_le : (S₁.card : ℝ) ≤ (K : ℝ) * (x / (2 : ℝ) ^ K + 1) := by
      have h1 := card_biUnion_mod_le Nat.one_le_two_pow (by linarith) Rset S₁ hS₁_sub
      rw [show ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K by push_cast; rfl] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) (by positivity))
    have h2K_ge : Real.exp (2 * u) ≤ (2 : ℝ) ^ K := by
      calc Real.exp (2 * u) ≤ Real.exp ((K : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ hlog2_pos).mp hK_ge)
        _ = (2 : ℝ) ^ K := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hK_div_2K : (K : ℝ) * (x / (2 : ℝ) ^ K) ≤ cK * x * Real.exp (-u) := by
      have hinv : (1 : ℝ) / (2 : ℝ) ^ K ≤ Real.exp (-2 * u) := by
        rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) h2K_ge
      have hprod : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
      calc (K : ℝ) * (x / (2 : ℝ) ^ K) = (K : ℝ) * x * (1 / (2 : ℝ) ^ K) := by ring
        _ ≤ (cK * Real.exp u) * x * Real.exp (-2 * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hK_le_cKu.trans
              (mul_le_mul_of_nonneg_left hu_exp hcK_pos.le)) (by linarith)) hinv
              (by positivity) (by positivity)
        _ = cK * x * Real.exp (-u) := by rw [← hprod]; ring
    have hK_le_exp : (K : ℝ) ≤ cK * x * Real.exp (-u) := by
      have hlogx_ge : (2 * (cK + 2)) ^ 2 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos _) hx1; rwa [Real.log_exp] at this
      have hL_le : (cK + 2) * L ≤ Real.log x := mul_log_le_self_of_ge (by positivity) hlogx_ge
      have h1 : Real.exp (2 * u) ≤ x :=
        (Real.exp_le_exp.mpr (by nlinarith)).trans (le_of_eq (Real.exp_log (by linarith)))
      calc (K : ℝ) ≤ cK * Real.exp u :=
            hK_le_cKu.trans (mul_le_mul_of_nonneg_left hu_exp hcK_pos.le)
        _ = cK * Real.exp (2 * u) * Real.exp (-u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ cK * x * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcK_pos.le)
              (Real.exp_pos _).le
    -- Bound S₂ (`¬ 2 ^ K ∣ σ(n)`): `R(n) < K`, weighted by `(1 / 2) ^ R(n)`
    have hS₂_le : (S₂.card : ℝ) ≤ (2 : ℝ) ^ K * (C₁ * x / Real.sqrt (Real.log x)) := by
      have hR_le : ∀ n ∈ S₂, oddPrimeOddValCount n ≤ K := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnS, hndvd⟩
        have hfac_lt : (ArithmeticFunction.sigma 1 n).factorization 2 < K := by
          by_contra hge; push Not at hge
          exact hndvd ((Nat.pow_dvd_pow 2 hge).trans (Nat.ordProj_dvd _ 2))
        exact (oddPrimeOddValCount_le_factorization_sigma_two
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).1).trans hfac_lt.le
      exact (card_filter_count_lt_le oddPrimeOddValCount x K S₂
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hR_le).trans
        (mul_le_mul_of_nonneg_left (hmean x hx3) (by positivity))
    have h2K_ub : (2 : ℝ) ^ K ≤ 2 * Real.exp (2 * u) := by
      have h1 : (K : ℝ) * Real.log 2 ≤ 2 * u + Real.log 2 := by
        have := (mul_lt_mul_of_pos_right hK_lt hlog2_pos).le
        have : (2 * u / Real.log 2 + 1) * Real.log 2 = 2 * u + Real.log 2 := by
          field_simp [hlog2_pos.ne']
        linarith
      calc (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
        _ ≤ Real.exp (2 * u + Real.log 2) := Real.exp_le_exp.mpr h1
        _ = 2 * Real.exp (2 * u) := by rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    have h6u_le : 6 * u ≤ L := by
      have h1 : Real.exp (6 ^ (1 / (1 - γ))) ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos _) hx2; rwa [Real.log_exp] at this
      have h2 : (6 : ℝ) ^ (1 / (1 - γ)) ≤ L := by
        have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      exact pow_le_exp_neg_of_rpow_ge hγ1 (by norm_num) h2
    have hS₂_bound : (S₂.card : ℝ) ≤ 2 * C₁ * x * Real.exp (-u) := by
      have hsqrt_eq : Real.sqrt (Real.log x) = Real.exp (L / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogx_pos]
        change Real.exp (L * (1 / 2)) = Real.exp (L / 2); ring_nf
      have hquot : (2 : ℝ) ^ K / Real.sqrt (Real.log x) ≤ 2 * Real.exp (-u) := by
        rw [hsqrt_eq]
        calc (2 : ℝ) ^ K / Real.exp (L / 2)
            ≤ (2 * Real.exp (2 * u)) / Real.exp (L / 2) :=
              div_le_div_of_nonneg_right h2K_ub (Real.exp_pos _).le
          _ = 2 * Real.exp (2 * u - L / 2) := by rw [mul_div_assoc, ← Real.exp_sub]
          _ ≤ 2 * Real.exp (-u) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      calc (S₂.card : ℝ) ≤ (2 : ℝ) ^ K * (C₁ * x / Real.sqrt (Real.log x)) := hS₂_le
        _ = C₁ * x * ((2 : ℝ) ^ K / Real.sqrt (Real.log x)) := by ring
        _ ≤ C₁ * x * (2 * Real.exp (-u)) := mul_le_mul_of_nonneg_left hquot (by positivity)
        _ = 2 * C₁ * x * Real.exp (-u) := by ring
    have hsplit : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast card_split_dvd_sigma (2 ^ K) S
    linarith

/-! ### 5. Theorem 1.4: all bases $g \ge 2$ -/

private lemma exists_bound_modNegOneOddValCount_lt {q e : ℕ} (hq : q.Prime) {γ α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : 0 < α) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x ≥ X₀,
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ modNegOneOddValCount q n <
        (⌈2 * (Real.log (Real.log x)) ^ γ / α⌉₊ + 1) * e)).card : ℝ) ≤
        C * (x * Real.exp (-(Real.log (Real.log x)) ^ γ)) := by
  obtain ⟨Cq, hCq, hmean_q⟩ := sum_half_pow_modNegOneOddValCount_le hq
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq.pos)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cK : ℝ := 2 / α + 2
  let Mq : ℝ := (cK * (e : ℝ) * Real.log 2 + 1) * (2 * (q.totient : ℝ))
  have hMq_pos : 0 < Mq := by positivity
  refine ⟨Cq, hCq, max (Real.exp (Real.exp 1)) (Real.exp (Real.exp (Mq ^ (1 / (1 - γ))))),
    fun x hx ↦ ?_⟩
  have hx_ee : Real.exp (Real.exp 1) ≤ x := (le_max_left _ _).trans hx
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_ee; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge_e
  set L : ℝ := Real.log (Real.log x); set u : ℝ := L ^ γ; set K : ℕ := ⌈2 * u / α⌉₊ + 1
  have hL_ge_1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e; rwa [Real.log_exp] at this
  have hu_ge_1 : 1 ≤ u := Real.one_le_rpow hL_ge_1 hγ0.le
  have hK_ub : (K : ℝ) ≤ cK * u := by
    have hlt : (⌈2 * u / α⌉₊ : ℝ) < 2 * u / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcast : (K : ℝ) = (⌈2 * u / α⌉₊ : ℝ) + 1 := by simp [K]
    have : 2 * u / α = (2 / α) * u := by ring
    rw [hcast]; dsimp [cK]; linarith
  have hfilt_le : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ modNegOneOddValCount q n < K * e)).card : ℝ) ≤
      (2 : ℝ) ^ (K * e) * (Cq * x / (Real.log x) ^ (1 / (2 * (q.totient : ℝ)))) :=
    (card_filter_count_lt_le (modNegOneOddValCount q) x (K * e) _
      (Finset.filter_subset _ _) fun _ hn ↦ (Finset.mem_filter.mp hn).2.le).trans
      (mul_le_mul_of_nonneg_left (hmean_q x (three_le_exp_exp_one.trans hx_ee)) (by positivity))
  have hMq_le : Mq * u ≤ L := by
    have h1 : Real.exp (Mq ^ (1 / (1 - γ))) ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
      rwa [Real.log_exp] at this
    have h2 : Mq ^ (1 / (1 - γ)) ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    exact pow_le_exp_neg_of_rpow_ge hγ1 hMq_pos h2
  have hquot : (2 : ℝ) ^ (K * e) / (Real.log x) ^ (1 / (2 * (q.totient : ℝ))) ≤ Real.exp (-u) := by
    have hnum : (2 : ℝ) ^ (K * e) ≤ Real.exp (cK * (e : ℝ) * Real.log 2 * u) := by
      calc (2 : ℝ) ^ (K * e) = Real.exp (((K * e : ℕ) : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
        _ ≤ Real.exp (cK * (e : ℝ) * Real.log 2 * u) := Real.exp_le_exp.mpr (by
            push_cast
            have := mul_le_mul_of_nonneg_right hK_ub (by positivity : 0 ≤ (e : ℝ) * Real.log 2)
            linarith)
    have hden : (Real.log x) ^ (1 / (2 * (q.totient : ℝ))) =
        Real.exp (L / (2 * (q.totient : ℝ))) := by
      rw [Real.rpow_def_of_pos hlogx_pos]
      change Real.exp (L * (1 / (2 * (q.totient : ℝ)))) = _; ring_nf
    rw [hden]
    calc (2 : ℝ) ^ (K * e) / Real.exp (L / (2 * (q.totient : ℝ)))
        ≤ Real.exp (cK * (e : ℝ) * Real.log 2 * u) / Real.exp (L / (2 * (q.totient : ℝ))) :=
          div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
      _ = Real.exp (cK * (e : ℝ) * Real.log 2 * u - L / (2 * (q.totient : ℝ))) :=
          (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by
          have hdiv : (cK * (e : ℝ) * Real.log 2 + 1) * u ≤ L / (2 * (q.totient : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; dsimp [Mq] at hMq_le; linarith
          linarith)
  calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ modNegOneOddValCount q n < K * e)).card : ℝ)
      ≤ (2 : ℝ) ^ (K * e) * (Cq * x / (Real.log x) ^ (1 / (2 * (q.totient : ℝ)))) := hfilt_le
    _ = Cq * x * ((2 : ℝ) ^ (K * e) / (Real.log x) ^ (1 / (2 * (q.totient : ℝ)))) := by ring
    _ ≤ Cq * x * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left hquot (by have := three_le_exp_exp_one.trans hx_ee; positivity)
    _ = Cq * (x * Real.exp (-u)) := by ring

/-- **Theorem 1.4**: for every base $g \ge 2$, every $\gamma \in (0, 1)$, and every nonempty proper
digit subset $\mathcal{D} \subsetneq \{0, \dots, g - 1\}$, the count of integers $1 \le n \le x$
whose proper-divisor sum $s(n)$ has all base-$g$ digits in $\mathcal{D}$ is
$O(x \exp(-(\log \log x)^\gamma))$ for sufficiently large $x$. -/
theorem thm_bcddt {g : ℕ} (hg : 2 ≤ g) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {D : Finset ℕ}
    (hD_ne : D.Nonempty) (hD_ssub : D ⊂ Finset.range g) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ Nat.sumProperDivisors n ∈ missingDigitsSet g D)).card : ℝ) ≤
        C * x * Real.exp (-(Real.log (Real.log x)) ^ γ) := by
  by_cases hg2 : g = 2
  · subst hg2; exact thm_bcddt_binary hγ0 hγ1 hD_ne hD_ssub
  have hD_sub : D ⊆ Finset.range g := hD_ssub.subset
  have hD_card_le : D.card ≤ g - 1 := by
    have : D.card < g := by simpa using Finset.card_lt_card hD_ssub
    omega
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  let αg : ℝ := Real.log ((g : ℝ) / ((g - 1 : ℕ) : ℝ))
  have hαg_pos : 0 < αg := Real.log_pos ((one_lt_div hg1_pos).mpr
    (by exact_mod_cast (by omega : g - 1 < g)))
  let cK : ℝ := 2 / αg + 2
  let Kfn : ℝ → ℕ := fun x ↦ ⌈2 * (Real.log (Real.log x)) ^ γ / αg⌉₊ + 1
  obtain ⟨C₂, hC₂, X₂, hS₂_bound⟩ := exists_bound_finset_sum g.primeFactors
    (fun q x ↦ (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ modNegOneOddValCount q n < Kfn x * g.factorization q)).card : ℝ))
    (fun x ↦ x * Real.exp (-(Real.log (Real.log x)) ^ γ)) (fun x hx ↦ by positivity)
    fun q hq ↦ exists_bound_modNegOneOddValCount_lt (Nat.prime_of_mem_primeFactors hq)
      hγ0 hγ1 hαg_pos
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  let A₁ : ℝ := cK * Real.log (g : ℝ) + 2
  have hA₁_pos : 0 < A₁ := by positivity
  let X₁ : ℝ := Real.exp ((2 * A₁) ^ 2)
  refine ⟨2 * (cK + 1) + C₂, by positivity, max (Real.exp (Real.exp 1)) (max X₁ X₂), fun x hx ↦ ?_⟩
  have hx_ee : Real.exp (Real.exp 1) ≤ x := (le_max_left _ _).trans hx
  have hx1 : X₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : X₂ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx3 : 3 ≤ x := three_le_exp_exp_one.trans hx_ee
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_ee; rwa [Real.log_exp] at this
  set L : ℝ := Real.log (Real.log x); set u : ℝ := L ^ γ; set K : ℕ := Kfn x
  have hL_ge_1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e; rwa [Real.log_exp] at this
  have hu_ge_1 : 1 ≤ u := Real.one_le_rpow hL_ge_1 hγ0.le
  have hu_le_L : u ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL_ge_1 hγ1.le).trans (le_of_eq (Real.rpow_one L))
  have hK_ge : 2 * u / αg ≤ (K : ℝ) := by
    have : 2 * u / αg ≤ (⌈2 * u / αg⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (K : ℝ) = (⌈2 * u / αg⌉₊ : ℝ) + 1 := by simp [K, Kfn, u, L]
    linarith
  have hK_ub : (K : ℝ) ≤ cK * u := by
    have hlt : (⌈2 * u / αg⌉₊ : ℝ) < 2 * u / αg + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcast : (K : ℝ) = (⌈2 * u / αg⌉₊ : ℝ) + 1 := by simp [K, Kfn, u, L]
    have : 2 * u / αg = (2 / αg) * u := by ring
    rw [hcast]; dsimp [cK]; linarith
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.sumProperDivisors n ∈ missingDigitsSet g D)
  set S₁ := S.filter (fun n ↦ g ^ K ∣ ArithmeticFunction.sigma 1 n)
  set S₂ := S.filter (fun n ↦ ¬ g ^ K ∣ ArithmeticFunction.sigma 1 n)
  -- Part 1: `g ^ K ∣ σ(n)`
  let Rset : Finset ℕ := missingDigitsUpTo g D (g ^ K - 1) ∪ suffixDigitsFinset g D K
  have hRcard : Rset.card ≤ (K + 1) * (g - 1) ^ K := by
    calc Rset.card ≤ (missingDigitsUpTo g D (g ^ K - 1)).card + (suffixDigitsFinset g D K).card :=
          Finset.card_union_le _ _
      _ ≤ K * D.card ^ K + D.card ^ K :=
          Nat.add_le_add (card_missingDigitsUpTo_pow_sub_one_le_mul hg hD_sub K)
            (le_of_eq (card_suffixDigitsFinset hg hD_sub K))
      _ = (K + 1) * D.card ^ K := by ring
      _ ≤ (K + 1) * (g - 1) ^ K := Nat.mul_le_mul_left (K + 1) (Nat.pow_le_pow_left hD_card_le K)
  have hS₁_sub : S₁ ⊆ Rset.biUnion (fun b ↦
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % g ^ K = (g ^ K - b) % g ^ K)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnS, hdvd⟩
    rcases Finset.mem_filter.mp hnS with ⟨hnIcc, hs_mem⟩
    have hgK_pos : 1 ≤ g ^ K := Nat.one_le_pow K g (by omega)
    refine Finset.mem_biUnion.mpr ⟨Nat.sumProperDivisors n % g ^ K, ?_,
      Finset.mem_filter.mpr ⟨hnIcc,
        mod_eq_of_dvd_sigma hgK_pos (Finset.mem_Icc.mp hnIcc).1 hdvd⟩⟩
    rcases mem_missingDigitsSet.mp hs_mem with ⟨hs1, hdig⟩
    by_cases hslt : Nat.sumProperDivisors n < g ^ K
    · apply Finset.mem_union_left
      rw [Nat.mod_eq_of_lt hslt, mem_missingDigitsUpTo]; exact ⟨hs1, by omega, hdig⟩
    · push Not at hslt; apply Finset.mem_union_right
      exact mod_pow_mem_suffixDigitsFinset_of_digits_subset hg hslt
        fun d hd ↦ hdig d (List.mem_of_mem_take hd)
  have hS₁_le : (S₁.card : ℝ) ≤
      ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K * (x / (g : ℝ) ^ K + 1) := by
    have h1 := card_biUnion_mod_le (Nat.one_le_pow K g (by omega)) (by linarith) Rset S₁ hS₁_sub
    rw [show ((g ^ K : ℕ) : ℝ) = (g : ℝ) ^ K by push_cast; rfl] at h1
    have hRcast : (Rset.card : ℝ) ≤ ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K := by
      have : (Rset.card : ℝ) ≤ (((K + 1) * (g - 1) ^ K : ℕ) : ℝ) := by exact_mod_cast hRcard
      push_cast at this; exact this
    exact h1.trans (mul_le_mul_of_nonneg_right hRcast (by positivity))
  have hratio_pow : (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ K ≤ Real.exp (-2 * u) := by
    have hlog_eq : Real.log (((g - 1 : ℕ) : ℝ) / (g : ℝ)) = -αg := by
      dsimp [αg]
      rw [Real.log_div hg1_pos.ne' hg_pos.ne', Real.log_div hg_pos.ne' hg1_pos.ne']; ring
    calc (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ K
        = Real.exp ((K : ℝ) * Real.log (((g - 1 : ℕ) : ℝ) / (g : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hg1_pos hg_pos)]; ring_nf
      _ = Real.exp ((K : ℝ) * (-αg)) := by rw [hlog_eq]
      _ ≤ Real.exp (-2 * u) :=
          Real.exp_le_exp.mpr (by have := (div_le_iff₀ hαg_pos).mp hK_ge; linarith)
  have hK1_le : (K : ℝ) + 1 ≤ (cK + 1) * u := by nlinarith
  have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hS₁_term1 : ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K * (x / (g : ℝ) ^ K) ≤
      (cK + 1) * x * Real.exp (-u) := by
    have hprod : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
    calc ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K * (x / (g : ℝ) ^ K)
        = ((K : ℝ) + 1) * x * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ K := by rw [div_pow]; ring
      _ ≤ ((cK + 1) * Real.exp u) * x * Real.exp (-2 * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hK1_le.trans
            (mul_le_mul_of_nonneg_left hu_exp (by positivity))) (by linarith)) hratio_pow
            (by positivity) (by positivity)
      _ = (cK + 1) * x * Real.exp (-u) := by rw [← hprod]; ring
  have hS₁_term2 : ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K ≤ (cK + 1) * x * Real.exp (-u) := by
    have hpow_le : ((g - 1 : ℕ) : ℝ) ^ K ≤ Real.exp (cK * Real.log (g : ℝ) * u) := by
      calc ((g - 1 : ℕ) : ℝ) ^ K ≤ (g : ℝ) ^ K :=
            pow_le_pow_left₀ hg1_pos.le (by exact_mod_cast Nat.sub_le g 1) K
        _ = Real.exp ((K : ℝ) * Real.log (g : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos]; ring_nf
        _ ≤ Real.exp (cK * Real.log (g : ℝ) * u) := Real.exp_le_exp.mpr
            (by have := mul_le_mul_of_nonneg_right hK_ub hlogg_pos.le; linarith)
    have hlogx_ge : (2 * A₁) ^ 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx1; rwa [Real.log_exp] at this
    have hexp_le_x : Real.exp (A₁ * u) ≤ x :=
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hu_le_L hA₁_pos.le).trans
        (mul_log_le_self_of_ge hA₁_pos hlogx_ge))).trans (le_of_eq (Real.exp_log (by linarith)))
    calc ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K
        ≤ ((cK + 1) * Real.exp u) * Real.exp (cK * Real.log (g : ℝ) * u) :=
          mul_le_mul (hK1_le.trans (mul_le_mul_of_nonneg_left hu_exp (by positivity)))
            hpow_le (by positivity) (by positivity)
      _ = (cK + 1) * Real.exp (A₁ * u) * Real.exp (-u) := by
          rw [mul_assoc (cK + 1), ← Real.exp_add, mul_assoc (cK + 1), ← Real.exp_add]
          dsimp [A₁]; ring_nf
      _ ≤ (cK + 1) * x * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le_x (by positivity))
            (Real.exp_pos _).le
  have hS₁_bound : (S₁.card : ℝ) ≤ 2 * (cK + 1) * x * Real.exp (-u) := by
    have : ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K * (x / (g : ℝ) ^ K + 1) =
        ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K * (x / (g : ℝ) ^ K) +
          ((K : ℝ) + 1) * ((g - 1 : ℕ) : ℝ) ^ K := by ring
    linarith
  have hS₂_sub : S₂ ⊆ g.primeFactors.biUnion (fun q ↦
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ modNegOneOddValCount q n < K * g.factorization q)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnS, hndvd⟩
    have hnIcc := (Finset.mem_filter.mp hnS).1; have hn1 := (Finset.mem_Icc.mp hnIcc).1
    have hnot_le : ¬ (g ^ K).factorization ≤ (ArithmeticFunction.sigma 1 n).factorization :=
      fun hle ↦ hndvd ((Nat.factorization_le_iff_dvd (pow_ne_zero K (by omega))
        (sigma_one_pos hn1).ne').mp hle)
    rw [Finsupp.le_def] at hnot_le; push Not at hnot_le
    obtain ⟨q, hq_lt⟩ := hnot_le
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hq_lt
    have hq_pos : 0 < g.factorization q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hq_lt; omega
    have hq_mem : q ∈ g.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hq_pos.ne'
    exact Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_filter.mpr ⟨hnIcc,
      lt_of_le_of_lt (modNegOneOddValCount_le_factorization_sigma
        (Nat.prime_of_mem_primeFactors hq_mem) hn1) hq_lt⟩⟩
  have hS₂_final : (S₂.card : ℝ) ≤ C₂ * x * Real.exp (-u) := by
    calc (S₂.card : ℝ)
        ≤ ((g.primeFactors.biUnion (fun q ↦ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ modNegOneOddValCount q n < K * g.factorization q))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS₂_sub
      _ ≤ ∑ q ∈ g.primeFactors, (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ modNegOneOddValCount q n < K * g.factorization q)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ C₂ * (x * Real.exp (-u)) := hS₂_bound x hx2
      _ = C₂ * x * Real.exp (-u) := by ring
  have hsplit : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast card_split_dvd_sigma (g ^ K) S
  linarith

end Papers.arxiv_2607_18981
