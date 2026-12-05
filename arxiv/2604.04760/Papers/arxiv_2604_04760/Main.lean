module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04760.LowerBound
public import Papers.arxiv_2604_04760.NestedUpperBound

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Non-Vacuity Witnesses (`thm:main1`, `thm:main2`, `cor:optimalNestedSize`)

This module combines the lower bounds (`LowerBound.lean`), rigidification (`CircuitSymmetry.lean`),
and matching upper bounds (`UpperBound.lean`, `NestedUpperBound.lean`) to prove the three headline
results of `arXiv:2604.04760` unconditionally under standard Lean axioms:

- `thm_main1` (`thm:main1`, `arxiv_version.tex:247`): tight `2^{Θ(n^{1/r} * log n)}` size bounds
  for arbitrary-depth `Sym_n`-symmetric `MOD_m`-circuits computing `AND_n`, matched at depth `2`.
- `thm_main2` (`thm:main2`, `arxiv_version.tex:270`): tight `2^{Θ(k_max^{1/r} * log k_max)}` size
  bounds for arbitrary-depth `Aut(T_n^k)`-symmetric `MOD_m`-circuits computing `AND_n`, matched at
  depth `2 * h`.
- `cor_optimalNestedSize` (`cor:optimalNestedSize`, `arxiv_version.tex:283`): balanced block sizes
  `k_1 = ⋯ = k_h = n^{1/h}` uniquely minimize `k_max`, achieving `2^{Θ(n^{1/(h * r)} * log n)}` at
  depth `2 * h`.
- `witness_main1_nonvacuous` and `witness_main2_nonvacuous`: unconditional non-degenerate
  joint-hypothesis non-vacuity witnesses (`m = 6, n = 9` and `m = 6, h = 2, k = (9, 9), n = 81`).
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Part 1: Elementary Binomial Asymptotic Bridge -/

section BinomialAsymptotics

/-- Elementary lower bound `n ^ k ≤ k ^ k * C(n, k)` for `1 ≤ k ≤ n`. -/
private theorem pow_le_pow_mul_choose {n k : ℕ} (hk : k ≤ n) :
    n ^ k ≤ k ^ k * Nat.choose n k := by
  have hprod : ∀ t : ℕ, t ≤ k → n ^ t * (∏ i ∈ Finset.range t, (k - i)) ≤
      k ^ t * (∏ i ∈ Finset.range t, (n - i)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [pow_succ, pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have hih := ih (by omega)
      have hstep : n * (k - t) ≤ k * (n - t) := by
        have h1 : n * k = n * (k - t) + n * t := by
          have : k - t + t = k := Nat.sub_add_cancel (by omega)
          calc n * k = n * (k - t + t) := by rw [this]
            _ = n * (k - t) + n * t := by ring
        have h2 : k * n = k * (n - t) + k * t := by
          have : n - t + t = n := Nat.sub_add_cancel (by omega)
          calc k * n = k * (n - t + t) := by rw [this]
            _ = k * (n - t) + k * t := by ring
        have h3 : k * t ≤ n * t := Nat.mul_le_mul_right t hk
        linarith
      calc n ^ t * n * ((∏ i ∈ Finset.range t, (k - i)) * (k - t))
          = (n ^ t * (∏ i ∈ Finset.range t, (k - i))) * (n * (k - t)) := by ring
        _ ≤ (k ^ t * (∏ i ∈ Finset.range t, (n - i))) * (k * (n - t)) :=
            Nat.mul_le_mul hih hstep
        _ = k ^ t * k * ((∏ i ∈ Finset.range t, (n - i)) * (n - t)) := by ring
  have hdesc_eq : ∀ a t : ℕ, ∏ i ∈ Finset.range t, (a - i) = Nat.descFactorial a t := by
    intro a t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  have hmain := hprod k le_rfl
  rw [hdesc_eq k k, hdesc_eq n k, Nat.descFactorial_self,
    Nat.descFactorial_eq_factorial_mul_choose] at hmain
  have hmain' : n ^ k * k.factorial ≤ (k ^ k * Nat.choose n k) * k.factorial := by
    linarith [show k ^ k * (k.factorial * Nat.choose n k) =
      (k ^ k * Nat.choose n k) * k.factorial by ring]
  exact Nat.le_of_mul_le_mul_right hmain' (Nat.factorial_pos k)

/-- For `1 ≤ k` and `k < n`, `n ≤ Nat.choose n k`. -/
private theorem le_choose_of_pos_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    n ≤ Nat.choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; simp
    · by_cases hk_eqn : k = n
      · subst hk_eqn; rw [Nat.choose_succ_self_right]
      · have h1 := ih (k := k - 1) (by omega) (by omega)
        have h2 := ih (k := k) (by omega) (by omega)
        have hpas : Nat.choose (n + 1) k = Nat.choose n (k - 1) + Nat.choose n k := by
          have hk_eq : (k - 1) + 1 = k := by omega
          simpa [hk_eq] using Nat.choose_succ_succ n (k - 1)
        omega

/-- Elementary exponential lower bound on `C(n, ⌈(n/m)^(1/r)⌉)` for all `m ≥ 6` (`r ≥ 2`) and
all `n > 8`: with `c_low = 1 / (4 * (m + 16) * log 2)`,
`2^(c_low * n^(1/r) * log n) ≤ C(n, ⌈(n/m)^(1/r)⌉)`. -/
private theorem choose_ceil_rpow_ge_two_pow {m n : ℕ} (hm : 6 ≤ m)
    (hr : 2 ≤ m.primeFactors.card) (hn : 8 < n) :
    (2 : ℝ) ^ ((1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
        (n : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) * Real.log (n : ℝ)) ≤
      (Nat.choose n (Nat.ceil (((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)))) : ℝ)
        := by
  set r := m.primeFactors.card
  set x : ℝ := ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
  set k : ℕ := Nat.ceil x
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_r_pos : (0 : ℝ) < (1 : ℝ) / (r : ℝ) := div_pos one_pos hr_pos_r
  have hinv_r_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) := hinv_r_pos.le
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega))) _
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hk4 : 4 * k ≤ n + 3 := by
    have hle_nm : x ≤ max 1 ((n : ℝ) / (m : ℝ)) := by
      by_cases h1 : 1 ≤ (n : ℝ) / (m : ℝ)
      · have hle1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
          rw [div_le_one hr_pos_r]; exact_mod_cast (by omega : 1 ≤ r)
        have hrp := Real.rpow_le_rpow_of_exponent_le h1 hle1
        rw [Real.rpow_one] at hrp
        exact le_trans hrp (le_max_right _ _)
      · push Not at h1
        have hrp : x ≤ 1 := Real.rpow_le_one (by positivity) (le_of_lt h1) hinv_r_nonneg
        exact le_trans hrp (le_max_left _ _)
    have hle_n4 : max 1 ((n : ℝ) / (m : ℝ)) ≤ ((n + 3) / 4 : ℕ) := by
      have hq : (n : ℝ) / 4 ≤ ((n + 3) / 4 : ℕ) := by
        have hnat : n ≤ 4 * ((n + 3) / 4) := by omega
        have hreal : (n : ℝ) ≤ 4 * (((n + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      apply max_le
      · have : 1 ≤ (n + 3) / 4 := by omega
        exact_mod_cast this
      · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm4) hq
    have hk_le : k ≤ (n + 3) / 4 := Nat.ceil_le.mpr (le_trans hle_nm hle_n4)
    omega
  have hkn : k < n := by omega
  have hrpow_eq : ∀ E : ℝ, (n : ℝ) ^ E = (2 : ℝ) ^ (E * Real.log (n : ℝ) / Real.log (2 : ℝ)) := by
    intro E
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
    congr 1; field_simp
  by_cases hsmall : n ≤ m + 16
  · have hch_ge : (n : ℝ) ≤ (Nat.choose n k : ℝ) := by
      exact_mod_cast le_choose_of_pos_of_lt hk1 hkn
    have hnr_le : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ ((m + 16 : ℕ) : ℝ) := by
      have hle1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_pos_r]; exact_mod_cast (by omega : 1 ≤ r)
      have h1 : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hle1
      rw [Real.rpow_one] at h1
      exact le_trans h1 (by exact_mod_cast hsmall)
    have hexp_le : (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
        (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) ≤
        1 * Real.log (n : ℝ) / Real.log (2 : ℝ) := by
      have hpos_m : (0 : ℝ) < ((m + 16 : ℕ) : ℝ) := by positivity
      have h1 : (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
          (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ 1 / Real.log (2 : ℝ) := by
        calc (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
              (n : ℝ) ^ ((1 : ℝ) / (r : ℝ))
            ≤ (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) * ((m + 16 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hnr_le (by positivity)
          _ = 1 / (4 * Real.log (2 : ℝ)) := by field_simp
          _ ≤ 1 / Real.log (2 : ℝ) := by
              apply div_le_div_of_nonneg_left (by norm_num) hlog2_pos (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      calc (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
            (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ)
          ≤ 1 / Real.log (2 : ℝ) * Real.log (n : ℝ) := h2
        _ = 1 * Real.log (n : ℝ) / Real.log (2 : ℝ) := by ring
    calc (2 : ℝ) ^ ((1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
            (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ))
        ≤ (2 : ℝ) ^ (1 * Real.log (n : ℝ) / Real.log (2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (n : ℝ) ^ (1 : ℝ) := (hrpow_eq 1).symm
      _ = (n : ℝ) := Real.rpow_one _
      _ ≤ (Nat.choose n k : ℝ) := hch_ge
  · push Not at hsmall
    have hn16 : 16 ≤ n := by omega
    have hnm : m < n := by omega
    have hx_gt1 : 1 < x := by
      have h1 : (1 : ℝ) < (n : ℝ) / (m : ℝ) := by
        rw [one_lt_div (by positivity : (0 : ℝ) < (m : ℝ))]
        exact_mod_cast hnm
      exact Real.one_lt_rpow h1 hinv_r_pos
    have hk_le_2x : (k : ℝ) ≤ 2 * x := by
      have hlt : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hx_le_nr : x ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      have hdiv : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) :=
        div_le_self (Nat.cast_nonneg n) (by exact_mod_cast (by omega : 1 ≤ m))
      exact Real.rpow_le_rpow (by positivity) hdiv hinv_r_nonneg
    have hnr_le_half : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
    have h2_le_q : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn16
      have h1 := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have hk_le_n34 : (k : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (k : ℝ) ≤ 2 * x := hk_le_2x
        _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (le_trans hx_le_nr hnr_le_half) (by norm_num)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2_le_q (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 2) :=
            (Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)) _ _).symm
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by congr 1; norm_num
    have hnk_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
      calc (n : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hk_le_n34 (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 4 + (3 : ℝ) / 4) :=
            (Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)) _ _).symm
        _ = (n : ℝ) ^ (1 : ℝ) := by congr 1; norm_num
        _ = (n : ℝ) := Real.rpow_one _
    have hch_ge : (n : ℝ) ^ ((k : ℝ) / 4) ≤ (Nat.choose n k : ℝ) := by
      have hpow_nat : (n : ℝ) ^ k ≤ (k : ℝ) ^ k * (Nat.choose n k : ℝ) := by
        exact_mod_cast pow_le_pow_mul_choose (le_of_lt hkn)
      have hdiv_pow : ((n : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose n k : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        linarith
      calc (n : ℝ) ^ ((k : ℝ) / 4)
          = (n : ℝ) ^ (((1 : ℝ) / 4) * (k : ℝ)) := by congr 1; ring
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (k : ℝ) :=
            Real.rpow_mul (Nat.cast_nonneg n) _ _
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ k := Real.rpow_natCast _ k
        _ ≤ ((n : ℝ) / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hnk_ge k
        _ ≤ (Nat.choose n k : ℝ) := hdiv_pow
    have hk_ge_nr : (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) / ((m + 16 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have hmr_le : (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ ((m + 16 : ℕ) : ℝ) := by
        have hle1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
          rw [div_le_one hr_pos_r]; exact_mod_cast (by omega : 1 ≤ r)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hle1
        rw [Real.rpow_one] at h1
        exact le_trans h1 (by exact_mod_cast (by omega : m ≤ m + 16))
      have hx_eq : x = (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.div_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg m) _
      calc (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) / ((m + 16 : ℕ) : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hmr_le
        _ = x := hx_eq.symm
        _ ≤ (k : ℝ) := Nat.le_ceil x
    have hexp_le : (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
        (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) ≤
        ((k : ℝ) / 4) * Real.log (n : ℝ) / Real.log (2 : ℝ) := by
      have h1 : (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
          (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ ((k : ℝ) / 4) / Real.log (2 : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hk_ge_nr
          (by positivity : (0 : ℝ) ≤ 4 * Real.log (2 : ℝ))
        calc (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
              (n : ℝ) ^ ((1 : ℝ) / (r : ℝ))
            = ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) / ((m + 16 : ℕ) : ℝ)) / (4 * Real.log (2 : ℝ)) := by
              ring
          _ ≤ (k : ℝ) / (4 * Real.log (2 : ℝ)) := hdiv
          _ = ((k : ℝ) / 4) / Real.log (2 : ℝ) := by ring
      have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      calc (1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
            (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ)
          ≤ ((k : ℝ) / 4) / Real.log (2 : ℝ) * Real.log (n : ℝ) := h2
        _ = ((k : ℝ) / 4) * Real.log (n : ℝ) / Real.log (2 : ℝ) := by ring
    calc (2 : ℝ) ^ ((1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ))) *
            (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ))
        ≤ (2 : ℝ) ^ (((k : ℝ) / 4) * Real.log (n : ℝ) / Real.log (2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (n : ℝ) ^ ((k : ℝ) / 4) := (hrpow_eq ((k : ℝ) / 4)).symm
      _ ≤ (Nat.choose n k : ℝ) := hch_ge

end BinomialAsymptotics

/-! ### Part 2: Headline Theorems (`thm:main1`, `thm:main2`, `cor:optimalNestedSize`) -/

section MainTheorems

/-- `thm:main1` (`arxiv_version.tex:247`): Fix an integer `m ≥ 6` with `r ≥ 2` distinct prime
divisors.
1. **(Lower bound)** There exists `c₁ > 0` (depending only on `m`) such that for every `n > 8`,
   every `Sym_n`-symmetric `MOD_m`-circuit `C` (of arbitrary depth, not assumed rigid) computing
   `AND_n` has size `C.size ≥ 2^(c₁ * n^(1/r) * log n)`.
2. **(Matching depth-2 upper bound)** There exists `c₂ > 0` (depending only on `m`) such that for
   every `n ≥ 2`, there exists a `Sym_n`-symmetric depth-2 `MOD_m`-circuit computing `AND_n` of
   size `≤ 2^(c₂ * n^(1/r) * log n)`. -/
theorem thm_main1 {m : ℕ} (hm : 6 ≤ m) (hr : 2 ≤ m.primeFactors.card) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 8 < n →
      ∀ C : ModCircuit m n, C.IsSymmetric ⊤ → C.Computes (andFun n) →
        (2 : ℝ) ^ (c₁ * (n : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) * Real.log (n : ℝ)) ≤
          (C.size : ℝ)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ C : ModCircuit m n, C.IsSymmetric ⊤ ∧ C.Computes (andFun n) ∧ C.depth ≤ 2 ∧
        (C.size : ℝ) ≤
          (2 : ℝ) ^ (c₂ * (n : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) * Real.log (n : ℝ))) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨⟨1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ)), by positivity,
    fun n hn C hsym hcomp ↦ ?_⟩, upperbound1 (by omega) hr⟩
  rcases rigidification C ⊤ hsym with ⟨C', hrig', hsym', heval', _, hvc', _⟩
  have hcomp' : C'.Computes (andFun n) := by
    rw [C'.computes_iff]
    intro x
    rw [C'.computes_iff.mp heval' x]
    exact C.computes_iff.mp hcomp x
  have hch := cor_sizeLowerBound (by omega) hn C' hsym' hrig' hcomp'
  have hle_sz : C'.vertexCount ≤ C.size := le_trans hvc' C.vertexCount_le_size
  exact le_trans (choose_ceil_rpow_ge_two_pow hm hr hn)
    (by exact_mod_cast le_trans hch hle_sz)

/-- `thm:main2` (`arxiv_version.tex:270`): Fix `m ≥ 6` with `r ≥ 2` distinct prime divisors and
nesting height `h ≥ 1`.
1. **(Lower bound)** There exists `c₁ > 0` (depending only on `m`) such that for every branching
   tuple `k : Fin h → ℕ` with `∀ i, 8 < k i`, every `Aut(T_n^k)`-symmetric `MOD_m`-circuit (of
   arbitrary depth, not assumed rigid) computing `AND_n` (on `n = ∏ i, k i` inputs) has size
   `≥ 2^(c₁ * k_max^(1/r) * log k_max)`.
2. **(Matching depth-`2h` upper bound)** There exists `c₂ > 0` (depending only on `m` and `h`)
   such that for every `k : Fin h → ℕ` with `∀ i, 2 ≤ k i`, there exists an `Aut(T_n^k)`-symmetric
   `MOD_m`-circuit of depth `≤ 2 * h` computing `AND_n` of size
   `≤ 2^(c₂ * k_max^(1/r) * log k_max)`. -/
theorem thm_main2 {m h : ℕ} (hm : 6 ≤ m) (hr : 2 ≤ m.primeFactors.card) (hh : 0 < h) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : Fin h → ℕ, (∀ j : Fin h, 8 < k j) →
      ∀ C : ModCircuit m (treeLeafCount k),
        C.IsSymmetric (treeAutSubgroup k) → C.Computes (andFun (treeLeafCount k)) →
        (2 : ℝ) ^ (c₁ * ((Finset.univ.sup k : ℕ) : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) *
          Real.log ((Finset.univ.sup k : ℕ) : ℝ)) ≤ (C.size : ℝ)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : Fin h → ℕ, (∀ j : Fin h, 2 ≤ k j) →
      ∃ C : ModCircuit m (treeLeafCount k),
        C.IsSymmetric (treeAutSubgroup k) ∧ C.Computes (andFun (treeLeafCount k)) ∧
        C.depth ≤ 2 * h ∧
        (C.size : ℝ) ≤
          (2 : ℝ) ^ (c₂ * ((Finset.univ.sup k : ℕ) : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) *
            Real.log ((Finset.univ.sup k : ℕ) : ℝ))) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨⟨1 / (4 * ((m + 16 : ℕ) : ℝ) * Real.log (2 : ℝ)), by positivity,
    fun k hk8 C hsym hcomp ↦ ?_⟩, upperbound2 (by omega) hr hh⟩
  rcases rigidification C (treeAutSubgroup k) hsym with ⟨C', hrig', hsym', heval', _, hvc', _⟩
  have hcomp' : C'.Computes (andFun (treeLeafCount k)) := by
    rw [C'.computes_iff]
    intro x
    rw [C'.computes_iff.mp heval' x]
    exact C.computes_iff.mp hcomp x
  have hch := cor_sizeLowerBoundNested (by omega) hh hk8 C' hsym' hrig' hcomp'
  have hkmax8 : 8 < Finset.univ.sup k :=
    lt_of_lt_of_le (hk8 ⟨0, hh⟩) (Finset.le_sup (f := k) (Finset.mem_univ (⟨0, hh⟩ : Fin h)))
  have hle_sz : C'.vertexCount ≤ C.size := le_trans hvc' C.vertexCount_le_size
  exact le_trans (choose_ceil_rpow_ge_two_pow hm hr hkmax8)
    (by exact_mod_cast le_trans hch hle_sz)

/-- `cor:optimalNestedSize` (`arxiv_version.tex:283`):
1. For every `h ≥ 1` and every `k : Fin h → ℕ` with `∀ j, 0 < k j`, letting `n = ∏ j, k j` and
   `k_max = max_j k j`, we have `n^(1/h) ≤ k_max`, with equality iff all `k j` are equal.
2. For balanced trees `k = (d, ..., d)` (`n = d^h`, `d > 8`), the optimal `Aut(T_n^k)`-symmetric
   `MOD_m`-circuit size for `AND_n` is `2^{Θ(n^{1/(h * r)} * log n)}`, achieved at depth `2 * h`. -/
theorem cor_optimalNestedSize {m h : ℕ} (hm : 6 ≤ m) (hr : 2 ≤ m.primeFactors.card) (hh : 0 < h) :
    (∀ k : Fin h → ℕ, (∀ j : Fin h, 0 < k j) →
      ((treeLeafCount k : ℝ) ^ ((1 : ℝ) / (h : ℝ)) ≤ (Finset.univ.sup k : ℕ) ∧
        (((treeLeafCount k : ℝ) ^ ((1 : ℝ) / (h : ℝ)) = (Finset.univ.sup k : ℕ)) ↔
          ∀ j : Fin h, k j = Finset.univ.sup k))) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ d : ℕ, 8 < d →
      let k : Fin h → ℕ := fun _ ↦ d
      let n : ℕ := treeLeafCount k
      (∀ C : ModCircuit m n, C.IsSymmetric (treeAutSubgroup k) → C.Computes (andFun n) →
        (2 : ℝ) ^ (c₁ * (n : ℝ) ^ ((1 : ℝ) / ((h * m.primeFactors.card : ℕ) : ℝ)) *
          Real.log (n : ℝ)) ≤ (C.size : ℝ)) ∧
      (∃ C : ModCircuit m n, C.IsSymmetric (treeAutSubgroup k) ∧ C.Computes (andFun n) ∧
        C.depth ≤ 2 * h ∧
        (C.size : ℝ) ≤
          (2 : ℝ) ^ (c₂ * (n : ℝ) ^ ((1 : ℝ) / ((h * m.primeFactors.card : ℕ) : ℝ)) *
            Real.log (n : ℝ)))) := by
  constructor
  · intro k hkpos
    set kmax := Finset.univ.sup k
    have hprod_le : treeLeafCount k ≤ kmax ^ h := by
      rw [treeLeafCount_eq_prod]
      calc ∏ j : Fin h, k j
          ≤ ∏ _j : Fin h, kmax :=
            Finset.prod_le_prod fun j _ ↦ Finset.le_sup (f := k) (Finset.mem_univ j)
        _ = kmax ^ h := by simp
    have hh_pos_r : (0 : ℝ) < (h : ℝ) := by positivity
    have hpow_le : (treeLeafCount k : ℝ) ^ ((1 : ℝ) / (h : ℝ)) ≤ (kmax : ℝ) := by
      have h1 : (treeLeafCount k : ℝ) ≤ (kmax : ℝ) ^ (h : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hprod_le
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hh_pos_r.ne', Real.rpow_one] at h2
      exact h2
    refine ⟨hpow_le, ?_⟩
    constructor
    · intro heq j
      have hprod_eq_r : (treeLeafCount k : ℝ) = (kmax : ℝ) ^ (h : ℝ) := by
        have h1 := congrArg (fun t : ℝ ↦ t ^ (h : ℝ)) heq
        rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hh_pos_r.ne',
          Real.rpow_one] at h1
        exact h1
      have hprod_eq : treeLeafCount k = kmax ^ h := by
        rw [Real.rpow_natCast] at hprod_eq_r
        exact_mod_cast hprod_eq_r
      by_contra hne
      have hle : k j ≤ kmax := Finset.le_sup (f := k) (Finset.mem_univ j)
      have hlt : k j < kmax := lt_of_le_of_ne hle hne
      have hprod_lt : treeLeafCount k < kmax ^ h := by
        rw [treeLeafCount_eq_prod]
        rw [← Finset.mul_prod_erase Finset.univ k (Finset.mem_univ j)]
        have herase_le : (∏ i ∈ Finset.univ.erase j, k i) ≤ kmax ^ (h - 1) := by
          calc ∏ i ∈ Finset.univ.erase j, k i
              ≤ ∏ _i ∈ Finset.univ.erase j, kmax :=
                Finset.prod_le_prod fun i _ ↦ Finset.le_sup (f := k) (Finset.mem_univ i)
            _ = kmax ^ (Finset.univ.erase j).card := by simp
            _ = kmax ^ (h - 1) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                  Fintype.card_fin]
        have hpos_er : 0 < ∏ i ∈ Finset.univ.erase j, k i :=
          Finset.prod_pos (fun i _ ↦ hkpos i)
        have hpow_eq : kmax ^ h = kmax * kmax ^ (h - 1) := by
          conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
        rw [hpow_eq]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos_er)
          (Nat.mul_le_mul_left kmax herase_le)
      omega
    · intro hall
      have hprod_eq : treeLeafCount k = kmax ^ h := by
        rw [treeLeafCount_eq_prod]
        rw [Finset.prod_congr rfl (fun j _ ↦ hall j)]
        simp
      rw [hprod_eq, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hh_pos_r.ne', Real.rpow_one]
  · rcases thm_main2 hm hr hh with ⟨⟨c₁, hc₁, hlb⟩, ⟨c₂, hc₂, hub⟩⟩
    refine ⟨c₁ / (h : ℝ), c₂ / (h : ℝ), by positivity, by positivity, fun d hd8 ↦ ?_⟩
    intro k n
    have hn_eq : n = d ^ h := by
      change treeLeafCount (fun _ : Fin h ↦ d) = d ^ h
      rw [treeLeafCount_eq_prod]
      simp
    have hkmax_eq : Finset.univ.sup k = d := by
      apply le_antisymm
      · exact Finset.sup_le (fun _ _ ↦ le_rfl)
      · exact Finset.le_sup (f := k) (Finset.mem_univ (⟨0, hh⟩ : Fin h))
    have hr_pos : 0 < m.primeFactors.card := by omega
    have hrpow_n : (n : ℝ) ^ ((1 : ℝ) / ((h * m.primeFactors.card : ℕ) : ℝ)) =
        (d : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) := by
      rw [hn_eq, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
      congr 1
      push_cast
      have hhne : (h : ℝ) ≠ 0 := by positivity
      field_simp
    have hlog_n : Real.log (n : ℝ) = (h : ℝ) * Real.log (d : ℝ) := by
      rw [hn_eq, Nat.cast_pow, Real.log_pow]
    have hexp_eq : ∀ c : ℝ,
        (c / (h : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / ((h * m.primeFactors.card : ℕ) : ℝ)) *
          Real.log (n : ℝ) =
        c * (d : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) * Real.log (d : ℝ) := by
      intro c
      rw [hrpow_n, hlog_n]
      have hhne : (h : ℝ) ≠ 0 := by positivity
      field_simp
    constructor
    · intro C hsym hcomp
      rw [hexp_eq c₁]
      have h1 := hlb k (fun _ ↦ hd8) C hsym hcomp
      rwa [hkmax_eq] at h1
    · rcases hub k (fun _ ↦ by dsimp only [k]; omega) with ⟨C, hsym, hcomp, hdep, hsz⟩
      rw [hkmax_eq] at hsz
      exact ⟨C, hsym, hcomp, hdep, by rwa [hexp_eq c₂]⟩

end MainTheorems

/-! ### Part 3: Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem two_le_card_primeFactors_six : 2 ≤ (6 : ℕ).primeFactors.card := by
  have h2 : 2 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have h3 : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩
  have hsub : ({2, 3} : Finset ℕ) ⊆ (6 : ℕ).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2
    · exact h3
  exact le_trans (by decide) (Finset.card_le_card hsub)

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_main1` and `cor_sizeLowerBound`
at `m = 6` (`r = 2`), `n = 9`: exhibits a rigid `Sym_9`-symmetric `MOD_6`-circuit computing
`AND_9` (inhabitants of all hypotheses simultaneously). -/
theorem witness_main1_nonvacuous :
    6 ≤ 6 ∧ 2 ≤ (6 : ℕ).primeFactors.card ∧ 8 < 9 ∧
    ∃ C : ModCircuit 6 9, C.IsSymmetric ⊤ ∧ C.IsRigid ∧ C.Computes (andFun 9) := by
  have hr6 : 2 ≤ (6 : ℕ).primeFactors.card := two_le_card_primeFactors_six
  refine ⟨le_rfl, hr6, by omega, ?_⟩
  rcases upperbound1_explicit (m := 6) (by omega) hr6 9 with ⟨C, hsym, hcomp, _, _, _, _⟩
  rcases rigidification C ⊤ hsym with ⟨C', hrig', hsym', heval', _⟩
  refine ⟨C', hsym', hrig', ?_⟩
  rw [C'.computes_iff]
  intro x
  rw [C'.computes_iff.mp heval' x]
  exact C.computes_iff.mp hcomp x

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_main2`,
`cor_sizeLowerBoundNested`, and `cor_optimalNestedSize` at `m = 6` (`r = 2`), `h = 2`,
`k = (9, 9)` (`n = 81`): exhibits a rigid `Aut(T_81^{(9,9)})`-symmetric `MOD_6`-circuit computing
`AND_81` (inhabitants of all hypotheses simultaneously). -/
theorem witness_main2_nonvacuous :
    let k : Fin 2 → ℕ := fun _ ↦ 9
    6 ≤ 6 ∧ 2 ≤ (6 : ℕ).primeFactors.card ∧ 0 < 2 ∧ (∀ j : Fin 2, 8 < k j) ∧
    treeLeafCount k = 81 ∧
    ∃ C : ModCircuit 6 (treeLeafCount k),
      C.IsSymmetric (treeAutSubgroup k) ∧ C.IsRigid ∧ C.Computes (andFun (treeLeafCount k)) := by
  intro k
  have hr6 : 2 ≤ (6 : ℕ).primeFactors.card := two_le_card_primeFactors_six
  have h81 : treeLeafCount k = 81 := by
    change ∏ _j : Fin 2, 9 = 81; decide
  refine ⟨le_rfl, hr6, by omega, fun _ ↦ by dsimp only [k]; omega, h81, ?_⟩
  rcases upperbound2 (m := 6) (h := 2) (by omega) hr6 (by omega) with ⟨_, _, hub⟩
  rcases hub k (fun _ ↦ by dsimp only [k]; omega) with ⟨C, hsym, hcomp, _, _⟩
  rcases rigidification C (treeAutSubgroup k) hsym with ⟨C', hrig', hsym', heval', _⟩
  refine ⟨C', hsym', hrig', ?_⟩
  rw [C'.computes_iff]
  intro x
  rw [C'.computes_iff.mp heval' x]
  exact C.computes_iff.mp hcomp x

end NonVacuityWitnesses

end Papers.arxiv_2604_04760

end
