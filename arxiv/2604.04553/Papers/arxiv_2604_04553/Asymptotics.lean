module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Jinxia Liang, Yaping Mao,
   Chenxu Yang, and Ayun Zhang, "On the minimum number of monochromatic solutions to the strict
   Schur inequality in 2-colored integer intervals with negative left endpoint",
   arXiv:2604.04553 (v1), https://arxiv.org/abs/2604.04553. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_04553.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2604_04553.ExactReduction
import Papers.arxiv_2604_04553.PositiveInterval

/-!
# Cubic Asymptotics for Strict Schur Multiplicity on Negative-Left-Endpoint Intervals

Quantitative quadratic remainder bounds and cubic asymptotic formulas for the Ramsey multiplicity
$M_k(n)$ of monochromatic solutions to the strict Schur inequality system $x_1 \le x_2 \le x_3$ and
$x_1 + x_2 < x_3$ in $2$-colorings of integer intervals $[k + 1, k + n]$ with fixed negative shift
$k \le -2$, following Gang Yang, Jinxia Liang, Yaping Mao, Chenxu Yang, and Ayun Zhang
(`arXiv:2604.04553v1`).

## Main declarations

- **Uniform quadratic remainder bounds for the exact reduction**:
  `Int.exists_uniform_bound_reductionObjective_sub_pos`,
  `Int.exists_bound_strictSchurMultiplicity_neg_sub_zero`,
  `Int.exists_bound_strictSchurMultiplicity_neg_sub_shifted_cubic`,
  `Int.exists_bound_strictSchurMultiplicity_sub_cubic_neg`.
- **Big-`O` cubic asymptotic formulas with `O_k(n^2)` and `O_t(N^2)` error terms**:
  `Int.strictSchurMultiplicity_sub_asymptoticConst_isBigO_neg`,
  `Int.strictSchurMultiplicity_sub_cubic_isBigO_neg`,
  `Int.strictSchurMultiplicity_nat_sub_cubic_isBigO_neg`,
  `Int.strictSchurMultiplicity_neg_sub_shifted_cubic_isBigO`,
  `Int.strictSchurMultiplicity_neg_add_sub_cubic_isBigO`.
- **Little-`o`, multiplicative `(1 + o_k(1))`, and ratio-limit asymptotic formulas**:
  `Int.strictSchurMultiplicity_sub_cubic_isLittleO_neg`,
  `Int.strictSchurMultiplicity_asymptotic_neg`,
  `Int.tendsto_strictSchurMultiplicity_div_mainTerm_neg`,
  `Int.tendsto_strictSchurMultiplicity_div_cubic_neg`,
  `Int.tendsto_nat_strictSchurMultiplicity_div_cubic_neg`.
- **Concrete negative-left-endpoint specializations and benchmarks**:
  `Int.strictSchurMultiplicity_neg_two_five`,
  `Int.strictSchurMultiplicity_neg_three_four`,
  `Int.strictSchurMultiplicity_neg_two_asymptotics`,
  `Int.strictSchurMultiplicity_neg_three_asymptotics`.

## Source correspondence

- Section 5, Eq. (5.1) (proof of Theorem 5.1):
  `Int.exists_uniform_bound_reductionObjective_sub_pos`,
  `Int.exists_bound_strictSchurMultiplicity_neg_sub_zero`,
  `Int.exists_bound_strictSchurMultiplicity_neg_sub_shifted_cubic`,
  `Int.exists_bound_strictSchurMultiplicity_sub_cubic_neg`.
- Section 1, Theorem 1.4:
  `Int.strictSchurMultiplicity_sub_asymptoticConst_isBigO_neg`,
  `Int.strictSchurMultiplicity_sub_cubic_isBigO_neg`,
  `Int.strictSchurMultiplicity_nat_sub_cubic_isBigO_neg`,
  `Int.strictSchurMultiplicity_neg_sub_shifted_cubic_isBigO`,
  `Int.strictSchurMultiplicity_neg_add_sub_cubic_isBigO`.
- Section 5, Theorem 5.1:
  `Int.strictSchurMultiplicity_sub_cubic_isLittleO_neg`,
  `Int.strictSchurMultiplicity_asymptotic_neg`,
  `Int.tendsto_strictSchurMultiplicity_div_mainTerm_neg`,
  `Int.tendsto_strictSchurMultiplicity_div_cubic_neg`,
  `Int.tendsto_nat_strictSchurMultiplicity_div_cubic_neg`.
-/

namespace Papers.arxiv_2604_04553.Int

@[expose] public section

/-! ### 1. Uniform quadratic remainder bounds for the exact reduction -/

private lemma two_mul_choose_two_int (r : ℤ) : 2 * Ring.choose r 2 = r * (r - 1) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 2
  rw [show (2 : ℕ).factorial = 2 by decide, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [← h, show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, descPochhammer_one]
  simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X]

private lemma six_mul_choose_three_int (r : ℤ) :
    6 * Ring.choose r 3 = r * (r - 1) * (r - 2) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 3
  rw [show (3 : ℕ).factorial = 6 by decide, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [← h, show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right,
    show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, descPochhammer_one]
  simp only [Nat.cast_one, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_one, Polynomial.smeval_natCast]
  ring

private lemma prod_sub_one_bounds {m B : ℤ} (hm : 0 ≤ m) (hmB : m ≤ B) :
    0 ≤ m * (m - 1) ∧ m * (m - 1) ≤ 2 * B ^ 2 := by
  constructor
  · rcases (show m = 0 ∨ 1 ≤ m by omega) with rfl | hm1 <;> nlinarith
  · nlinarith

private lemma prod_add_one_bounds {m B : ℤ} (hm : 0 ≤ m) (hmB : m ≤ B) (hB : 1 ≤ B) :
    0 ≤ (m + 1) * m ∧ (m + 1) * m ≤ 2 * B ^ 2 := by
  constructor <;> nlinarith

private lemma prod_add_two_three_bounds {m t : ℤ} (hm : 0 ≤ m) (hmt : m ≤ t) (ht : 2 ≤ t) :
    0 ≤ (m + 2) * (m + 1) * m ∧ (m + 2) * (m + 1) * m ≤ 6 * t ^ 3 := by
  have h12_nonneg : 0 ≤ (m + 2) * (m + 1) := by positivity
  have h12_ub : (m + 2) * (m + 1) ≤ 6 * t ^ 2 := by nlinarith
  constructor
  · exact mul_nonneg h12_nonneg hm
  · calc (m + 2) * (m + 1) * m
        ≤ (6 * t ^ 2) * t := mul_le_mul h12_ub hmt hm (by positivity)
      _ = 6 * t ^ 3 := by ring

private lemma six_mul_reductionObjective_eq (t N a ε q : ℤ) :
    6 * reductionObjective t N a ε q =
      6 * ((strictSchurCount 1 q : ℤ) + (strictSchurCount (q + 1) N : ℤ)) +
        3 * ((a + ε + 1) * (a + ε)) * q +
        3 * ((t - a - ε + 1) * (t - a - ε)) * (N - q) +
        3 * a * ((q + 1) * q) +
        3 * (t - 1 - a) * ((N - q + 1) * (N - q)) +
        3 * ε * (q * (q - 1)) +
        3 * (1 - ε) * ((N - q) * (N - q - 1)) +
        (a + ε + 2) * (a + ε + 1) * (a + ε) +
        (t - a - ε + 2) * (t - a - ε + 1) * (t - a - ε) - 6 := by
  rw [reductionObjective_def]
  calc 6 * ((strictSchurCount 1 q : ℤ) + (strictSchurCount (q + 1) N : ℤ) +
          Ring.choose (a + ε + 1) 2 * q + Ring.choose (t - a - ε + 1) 2 * (N - q) +
          a * Ring.choose (q + 1) 2 + (t - 1 - a) * Ring.choose (N - q + 1) 2 +
          ε * Ring.choose q 2 + (1 - ε) * Ring.choose (N - q) 2 +
          Ring.choose (a + ε + 2) 3 + Ring.choose (t - a - ε + 2) 3 - 1)
      = 6 * ((strictSchurCount 1 q : ℤ) + (strictSchurCount (q + 1) N : ℤ)) +
          3 * (2 * Ring.choose (a + ε + 1) 2) * q +
          3 * (2 * Ring.choose (t - a - ε + 1) 2) * (N - q) +
          3 * a * (2 * Ring.choose (q + 1) 2) +
          3 * (t - 1 - a) * (2 * Ring.choose (N - q + 1) 2) +
          3 * ε * (2 * Ring.choose q 2) +
          3 * (1 - ε) * (2 * Ring.choose (N - q) 2) +
          6 * Ring.choose (a + ε + 2) 3 + 6 * Ring.choose (t - a - ε + 2) 3 - 6 := by ring
    _ = _ := by
        simp only [two_mul_choose_two_int, six_mul_choose_three_int]
        ring

/-- Uniform quadratic remainder bound for the exact reduction objective: for fixed `2 ≤ t`, there
exists `C > 0` such that `|G_{t, N, a, ε}(q) - (S(1, q) + S(q + 1, N))| ≤ C * N^2` uniformly over
all `1 ≤ N`, `ε ∈ {0, 1}`, `0 ≤ a ≤ t - 1`, and `0 ≤ q ≤ ⌊N / 2⌋`. -/
theorem exists_uniform_bound_reductionObjective_sub_pos {t : ℤ} (ht : 2 ≤ t) :
    ∃ C > 0, ∀ N : ℤ, 1 ≤ N →
      ∀ ε ∈ ({0, 1} : Finset ℤ),
      ∀ a ∈ Finset.Icc 0 (t - 1),
      ∀ q ∈ Finset.Icc 0 ⌊(N : ℚ) / 2⌋,
        |(reductionObjective t N a ε q : ℝ) -
            ((strictSchurCount 1 q : ℝ) + (strictSchurCount (q + 1) N : ℝ))| ≤
          C * (N : ℝ) ^ 2 := by
  set C₀ : ℤ := 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 3
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]; nlinarith [show 0 ≤ t ^ 3 by positivity]
  refine ⟨(C₀ : ℝ), by exact_mod_cast hC₀_pos, fun N hN ε hε a ha q hq ↦ ?_⟩
  rw [Finset.mem_Icc] at ha
  rw [Finset.mem_Icc, Int.le_floor] at hq
  have h2q : 2 * q ≤ N := by exact_mod_cast (show 2 * (q : ℚ) ≤ (N : ℚ) by linarith [hq.2])
  have hε_bounds : 0 ≤ ε ∧ ε ≤ 1 := by
    rcases Finset.mem_insert.mp hε with rfl | h1
    · omega
    · rw [Finset.mem_singleton.mp h1]; omega
  set s₀ : ℤ := a + ε
  set s₁ : ℤ := t - a - ε
  set r : ℤ := N - q
  have hqN : q ≤ N := by omega
  have hr_0 : 0 ≤ r := by omega
  have hr_N : r ≤ N := by omega
  have ht1 : 1 ≤ t := by omega
  obtain ⟨hp_s0_0, hp_s0_ub⟩ :=
    prod_add_one_bounds (show 0 ≤ s₀ by omega) (show s₀ ≤ t by omega) ht1
  obtain ⟨hp_s1_0, hp_s1_ub⟩ :=
    prod_add_one_bounds (show 0 ≤ s₁ by omega) (show s₁ ≤ t by omega) ht1
  obtain ⟨hp_q1_0, hp_q1_ub⟩ := prod_add_one_bounds hq.1 hqN hN
  obtain ⟨hp_r1_0, hp_r1_ub⟩ := prod_add_one_bounds hr_0 hr_N hN
  obtain ⟨hp_q_0, hp_q_ub⟩ := prod_sub_one_bounds hq.1 hqN
  obtain ⟨hp_r_0, hp_r_ub⟩ := prod_sub_one_bounds hr_0 hr_N
  obtain ⟨hp3_s0_0, hp3_s0_ub⟩ :=
    prod_add_two_three_bounds (show 0 ≤ s₀ by omega) (show s₀ ≤ t by omega) ht
  obtain ⟨hp3_s1_0, hp3_s1_ub⟩ :=
    prod_add_two_three_bounds (show 0 ≤ s₁ by omega) (show s₁ ≤ t by omega) ht
  have hN_sq : N ≤ N ^ 2 := by nlinarith only [hN]
  have h1_sq : 1 ≤ N ^ 2 := by nlinarith only [hN]
  have ht1_ub : (s₀ + 1) * s₀ * q ≤ 2 * t ^ 2 * N ^ 2 :=
    mul_le_mul hp_s0_ub (hqN.trans hN_sq) hq.1 (by positivity)
  have ht2_ub : (s₁ + 1) * s₁ * r ≤ 2 * t ^ 2 * N ^ 2 :=
    mul_le_mul hp_s1_ub (hr_N.trans hN_sq) hr_0 (by positivity)
  have ht3_ub : a * ((q + 1) * q) ≤ t * (2 * N ^ 2) :=
    mul_le_mul (by omega) hp_q1_ub hp_q1_0 (by positivity)
  have ht4_ub : (t - 1 - a) * ((r + 1) * r) ≤ t * (2 * N ^ 2) :=
    mul_le_mul (by omega) hp_r1_ub hp_r1_0 (by positivity)
  have ht5_ub : ε * (q * (q - 1)) ≤ 1 * (2 * N ^ 2) :=
    mul_le_mul hε_bounds.2 hp_q_ub hp_q_0 zero_le_one
  have ht6_ub : (1 - ε) * (r * (r - 1)) ≤ 1 * (2 * N ^ 2) :=
    mul_le_mul (by omega) hp_r_ub hp_r_0 zero_le_one
  have ht7_ub : (s₀ + 2) * (s₀ + 1) * s₀ ≤ 6 * t ^ 3 * N ^ 2 :=
    hp3_s0_ub.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h1_sq (show 0 ≤ 6 * t ^ 3 by positivity))
  have ht8_ub : (s₁ + 2) * (s₁ + 1) * s₁ ≤ 6 * t ^ 3 * N ^ 2 :=
    hp3_s1_ub.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h1_sq (show 0 ≤ 6 * t ^ 3 by positivity))
  set D : ℤ :=
    reductionObjective t N a ε q - ((strictSchurCount 1 q : ℤ) + (strictSchurCount (q + 1) N : ℤ))
  have h6D :
      6 * D =
        3 * ((s₀ + 1) * s₀ * q) + 3 * ((s₁ + 1) * s₁ * r) +
          3 * (a * ((q + 1) * q)) + 3 * ((t - 1 - a) * ((r + 1) * r)) +
          3 * (ε * (q * (q - 1))) + 3 * ((1 - ε) * (r * (r - 1))) +
          (s₀ + 2) * (s₀ + 1) * s₀ + (s₁ + 2) * (s₁ + 1) * s₁ - 6 := by
    dsimp [D, s₀, s₁, r]
    linarith [six_mul_reductionObjective_eq t N a ε q]
  have ht1_0 : 0 ≤ (s₀ + 1) * s₀ * q := mul_nonneg hp_s0_0 hq.1
  have ht2_0 : 0 ≤ (s₁ + 1) * s₁ * r := mul_nonneg hp_s1_0 hr_0
  have ht3_0 : 0 ≤ a * ((q + 1) * q) := mul_nonneg ha.1 hp_q1_0
  have ht4_0 : 0 ≤ (t - 1 - a) * ((r + 1) * r) := mul_nonneg (by omega) hp_r1_0
  have ht5_0 : 0 ≤ ε * (q * (q - 1)) := mul_nonneg hε_bounds.1 hp_q_0
  have ht6_0 : 0 ≤ (1 - ε) * (r * (r - 1)) := mul_nonneg (by omega) hp_r_0
  have h6D_lb : -6 ≤ 6 * D := by
    linarith only [h6D, ht1_0, ht2_0, ht3_0, ht4_0, ht5_0, ht6_0, hp3_s0_0, hp3_s1_0]
  have h6D_ub : 6 * D ≤ 6 * (C₀ * N ^ 2) := by
    have hC₀_eq :
        6 * (C₀ * N ^ 2) =
          12 * t ^ 3 * N ^ 2 + 12 * (t ^ 2 * N ^ 2) + 12 * (t * N ^ 2) + 18 * N ^ 2 := by
      dsimp [C₀]; ring
    have h6N_0 : 0 ≤ N ^ 2 := by positivity
    linarith only [h6D, hC₀_eq, ht1_ub, ht2_ub, ht3_ub, ht4_ub, ht5_ub, ht6_ub, ht7_ub, ht8_ub,
      h6N_0]
  have hC₀N_ge_one : 1 ≤ C₀ * N ^ 2 := by nlinarith only [hC₀_pos, h1_sq]
  have hD_lb_r : -((C₀ : ℝ) * (N : ℝ) ^ 2) ≤ (D : ℝ) := by
    exact_mod_cast (show -(C₀ * N ^ 2) ≤ D by omega)
  have hD_ub_r : (D : ℝ) ≤ (C₀ : ℝ) * (N : ℝ) ^ 2 := by
    exact_mod_cast (show D ≤ C₀ * N ^ 2 by omega)
  have hD_cast :
      (D : ℝ) =
        (reductionObjective t N a ε q : ℝ) -
          ((strictSchurCount 1 q : ℝ) + (strictSchurCount (q + 1) N : ℝ)) := by
    dsimp [D]; push_cast; ring
  rw [← hD_cast, abs_le]
  exact ⟨hD_lb_r, hD_ub_r⟩

/-- Quantitative `O_t((n - t)^2)` comparison between `M_{-t}(n)` and the unshifted positive
multiplicity `M_0(n - t)` for `2 ≤ t` and `t + 1 ≤ n`. -/
theorem exists_bound_strictSchurMultiplicity_neg_sub_zero {t : ℤ} (ht : 2 ≤ t) :
    ∃ C > 0, ∀ n : ℤ, t + 1 ≤ n →
      |(strictSchurMultiplicity (-t) n : ℝ) - (strictSchurMultiplicity 0 (n - t) : ℝ)| ≤
        C * ((n - t : ℤ) : ℝ) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := exists_uniform_bound_reductionObjective_sub_pos ht
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  set N : ℤ := n - t
  have hN : 1 ≤ N := by omega
  rw [abs_le]
  constructor
  · obtain ⟨ε, hε, a, ha, q, hq, heq⟩ :=
      exists_reductionObjective_eq_strictSchurMultiplicity ht hn
    obtain ⟨hq0, hq_fl⟩ := Finset.mem_Icc.mp hq
    have h2q : 2 * q ≤ N := by
      have hqq : 2 * (q : ℚ) ≤ (N : ℚ) := by linarith [Int.le_floor.mp hq_fl]
      exact_mod_cast hqq
    have hM0_le_nat :
        strictSchurMultiplicity 0 N ≤ strictSchurCount 1 q + strictSchurCount (q + 1) N := by
      have hle := strictSchurMultiplicity_le 0 N (twoBlockColoring (0 + 1) (0 + N) (0 + q))
      rw [monoStrictSchurCount_twoBlockColoring hq0 (by omega)] at hle
      simpa only [zero_add] using hle
    have hM0_le :
        (strictSchurMultiplicity 0 N : ℝ) ≤
          (strictSchurCount 1 q : ℝ) + (strictSchurCount (q + 1) N : ℝ) := by
      exact_mod_cast hM0_le_nat
    have hrem := neg_abs_le
      ((reductionObjective t N a ε q : ℝ) -
        ((strictSchurCount 1 q : ℝ) + (strictSchurCount (q + 1) N : ℝ)))
    have hub := hG N hN ε hε a ha q hq
    have heq_r : (reductionObjective t N a ε q : ℝ) = (strictSchurMultiplicity (-t) n : ℝ) := by
      exact_mod_cast heq
    linarith
  · have hmem :
        (strictSchurMultiplicity 0 N : ℤ) ∈
          (Finset.Icc 0 ⌊(N : ℚ) / 2⌋).image fun m ↦
            (strictSchurCount (0 + 1) (0 + m) + strictSchurCount (0 + m + 1) (0 + N) : ℤ) := by
      rw [strictSchurMultiplicity_nonneg_eq_min (le_refl (0 : ℤ)) hN]
      exact Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨q₀, hq₀, hq₀_eq⟩
    simp only [zero_add] at hq₀_eq
    have hM0_eq :
        (strictSchurMultiplicity 0 N : ℝ) =
          (strictSchurCount 1 q₀ : ℝ) + (strictSchurCount (q₀ + 1) N : ℝ) := by
      exact_mod_cast hq₀_eq.symm
    have h0_eps : (0 : ℤ) ∈ ({0, 1} : Finset ℤ) := by simp
    have h0_a : (0 : ℤ) ∈ Finset.Icc 0 (t - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hMt_le_int := strictSchurMultiplicity_le_reductionObjective ht hn h0_eps h0_a hq₀
    have hMt_le : (strictSchurMultiplicity (-t) n : ℝ) ≤ (reductionObjective t N 0 0 q₀ : ℝ) := by
      exact_mod_cast hMt_le_int
    have hrem := le_abs_self
      ((reductionObjective t N 0 0 q₀ : ℝ) -
        ((strictSchurCount 1 q₀ : ℝ) + (strictSchurCount (q₀ + 1) N : ℝ)))
    have hub := hG N hN 0 h0_eps 0 h0_a q₀ hq₀
    linarith

/-- Quantitative shifted-cubic approximation `|M_{-t}(n) - C (n - t)^3| ≤ C_t (n - t)^2` for
`2 ≤ t` and `t + 1 ≤ n`. -/
theorem exists_bound_strictSchurMultiplicity_neg_sub_shifted_cubic {t : ℤ} (ht : 2 ≤ t) :
    ∃ C > 0, ∀ n : ℤ, t + 1 ≤ n →
      |(strictSchurMultiplicity (-t) n : ℝ) -
          strictSchurAsymptoticConst * ((n - t : ℤ) : ℝ) ^ 3| ≤
        C * ((n - t : ℤ) : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hcmp⟩ := exists_bound_strictSchurMultiplicity_neg_sub_zero ht
  obtain ⟨C₂, hC₂, hpos⟩ := exists_strictSchurMultiplicity_sub_cubic_bound (le_refl (0 : ℤ))
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  have h1 := hcmp n hn
  have h2 := hpos (n - t) (by omega)
  have hsplit :
      (strictSchurMultiplicity (-t) n : ℝ) -
          strictSchurAsymptoticConst * ((n - t : ℤ) : ℝ) ^ 3 =
        ((strictSchurMultiplicity (-t) n : ℝ) - (strictSchurMultiplicity 0 (n - t) : ℝ)) +
          ((strictSchurMultiplicity 0 (n - t) : ℝ) -
            strictSchurAsymptoticConst * ((n - t : ℤ) : ℝ) ^ 3) := by
    ring
  rw [hsplit]
  linarith [abs_add_le
    ((strictSchurMultiplicity (-t) n : ℝ) - (strictSchurMultiplicity 0 (n - t) : ℝ))
    ((strictSchurMultiplicity 0 (n - t) : ℝ) -
      strictSchurAsymptoticConst * ((n - t : ℤ) : ℝ) ^ 3)]

/-- Quantitative unshifted-cubic approximation `|M_k(n) - C n^3| ≤ C_k n^2` for `k ≤ -2` and
`1 - k ≤ n`. -/
theorem exists_bound_strictSchurMultiplicity_sub_cubic_neg {k : ℤ} (hk : k ≤ -2) :
    ∃ C > 0, ∀ n : ℤ, 1 - k ≤ n →
      |(strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3| ≤
        C * (n : ℝ) ^ 2 := by
  set t : ℤ := -k
  have ht : 2 ≤ t := by omega
  obtain ⟨C₁, hC₁, hshift⟩ := exists_bound_strictSchurMultiplicity_neg_sub_shifted_cubic ht
  have hC_pos : 0 < strictSchurAsymptoticConst := strictSchurAsymptoticConst_pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  refine ⟨C₁ + 3 * strictSchurAsymptoticConst * (t : ℝ), by nlinarith, fun n hn ↦ ?_⟩
  have h1 := hshift n (by omega)
  rw [show -t = k by omega] at h1
  set y : ℝ := ((n - t : ℤ) : ℝ)
  have hy_eq : y = (n : ℝ) - (t : ℝ) := by dsimp [y]; push_cast; ring
  have hy_nonneg : 0 ≤ y := by dsimp [y]; exact_mod_cast (show 0 ≤ n - t by omega)
  have hy_le_n : y ≤ (n : ℝ) := by linarith [hy_eq, ht_pos]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := hy_nonneg.trans hy_le_n
  have hy_sq_le : y ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hy_nonneg, hy_le_n]
  have hcube_diff_nonneg : 0 ≤ (n : ℝ) ^ 3 - y ^ 3 := by
    rw [show (n : ℝ) ^ 3 - y ^ 3 = ((n : ℝ) - y) * ((n : ℝ) ^ 2 + (n : ℝ) * y + y ^ 2) by ring]
    exact mul_nonneg (by linarith only [hy_le_n]) (by positivity)
  have hcube_diff_le : (n : ℝ) ^ 3 - y ^ 3 ≤ 3 * (t : ℝ) * (n : ℝ) ^ 2 := by
    have hsq3 : (n : ℝ) ^ 2 + (n : ℝ) * y + y ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
    calc (n : ℝ) ^ 3 - y ^ 3
        = (t : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) * y + y ^ 2) := by rw [hy_eq]; ring
      _ ≤ (t : ℝ) * (3 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq3 ht_pos.le
      _ = 3 * (t : ℝ) * (n : ℝ) ^ 2 := by ring
  have hshift_cube :
      |strictSchurAsymptoticConst * y ^ 3 - strictSchurAsymptoticConst * (n : ℝ) ^ 3| ≤
        3 * strictSchurAsymptoticConst * (t : ℝ) * (n : ℝ) ^ 2 := by
    rw [show strictSchurAsymptoticConst * y ^ 3 - strictSchurAsymptoticConst * (n : ℝ) ^ 3 =
        -(strictSchurAsymptoticConst * ((n : ℝ) ^ 3 - y ^ 3)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hC_pos.le hcube_diff_nonneg)]
    linarith [mul_le_mul_of_nonneg_left hcube_diff_le hC_pos.le]
  have hsplit :
      (strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3 =
        ((strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * y ^ 3) +
          (strictSchurAsymptoticConst * y ^ 3 - strictSchurAsymptoticConst * (n : ℝ) ^ 3) := by
    ring
  rw [hsplit]
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hy_sq_le hC₁.le)
  linarith [abs_add_le
    ((strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * y ^ 3)
    (strictSchurAsymptoticConst * y ^ 3 - strictSchurAsymptoticConst * (n : ℝ) ^ 3)]

/-! ### 2. Big-`O` cubic asymptotics for fixed negative shift -/

/-- Big-`O` error bound `M_k(n) - C n^3 = O_k(n^2)` as `n → ∞` for every fixed integer `k ≤ -2`,
stated in terms of `Int.strictSchurAsymptoticConst`. -/
theorem strictSchurMultiplicity_sub_asymptoticConst_isBigO_neg {k : ℤ} (hk : k ≤ -2) :
    (fun n : ℤ ↦
      (strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3) =O[Filter.atTop]
      (fun n : ℤ ↦ (n : ℝ) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_strictSchurMultiplicity_sub_cubic_neg hk
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1 - k, fun n hn ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact hbound n hn

/-- For every fixed integer `k ≤ -2`,
`M_k(n) = (1 / (12 * (1 + 2 * √2)^2)) * n^3 + O_k(n^2)` as `n → ∞`. -/
theorem strictSchurMultiplicity_sub_cubic_isBigO_neg {k : ℤ} (hk : k ≤ -2) :
    (fun n : ℤ ↦
      (strictSchurMultiplicity k n : ℝ) -
        1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (n : ℝ) ^ 3) =O[Filter.atTop]
      (fun n : ℤ ↦ (n : ℝ) ^ 2) := by
  simpa only [strictSchurAsymptoticConst_def] using
    strictSchurMultiplicity_sub_asymptoticConst_isBigO_neg hk

private lemma tendsto_natCast_int_atTop :
    Filter.Tendsto (Nat.cast : ℕ → ℤ) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun b ↦
    Filter.eventually_atTop.mpr ⟨b.natAbs, fun n hn ↦ by omega⟩

/-- Natural-number-indexed big-`O` asymptotic formula
`M_k(n) = (1 / (12 * (1 + 2 * √2)^2)) * n^3 + O_k(n^2)` as `n → ∞` for fixed `k ≤ -2`. -/
theorem strictSchurMultiplicity_nat_sub_cubic_isBigO_neg {k : ℤ} (hk : k ≤ -2) :
    (fun n : ℕ ↦
      (strictSchurMultiplicity k (n : ℤ) : ℝ) -
        1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (n : ℝ) ^ 3) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hcomp :=
    (strictSchurMultiplicity_sub_cubic_isBigO_neg hk).comp_tendsto tendsto_natCast_int_atTop
  simpa only [Function.comp_def, Int.cast_natCast] using hcomp

/-- Shifted-variable big-`O` asymptotic formula for `2 ≤ t` and `N = n - t`:
`M_{-t}(n) = (1 / (12 * (1 + 2 * √2)^2)) * (n - t)^3 + O_t((n - t)^2)` as `n → ∞`. -/
theorem strictSchurMultiplicity_neg_sub_shifted_cubic_isBigO {t : ℤ} (ht : 2 ≤ t) :
    (fun n : ℤ ↦
      (strictSchurMultiplicity (-t) n : ℝ) -
        1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * ((n - t : ℤ) : ℝ) ^ 3) =O[Filter.atTop]
      (fun n : ℤ ↦ ((n - t : ℤ) : ℝ) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_strictSchurMultiplicity_neg_sub_shifted_cubic ht
  rw [strictSchurAsymptoticConst_def] at hbound
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨t + 1, fun n hn ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ((n - t : ℤ) : ℝ))]
  exact hbound n hn

/-- Positive-tail-indexed big-`O` asymptotic formula for `2 ≤ t`: setting `n = N + t`,
`M_{-t}(N + t) = (1 / (12 * (1 + 2 * √2)^2)) * N^3 + O_t(N^2)` as `N → ∞`. -/
theorem strictSchurMultiplicity_neg_add_sub_cubic_isBigO {t : ℤ} (ht : 2 ≤ t) :
    (fun N : ℤ ↦
      (strictSchurMultiplicity (-t) (N + t) : ℝ) -
        1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (N : ℝ) ^ 3) =O[Filter.atTop]
      (fun N : ℤ ↦ (N : ℝ) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_strictSchurMultiplicity_neg_sub_shifted_cubic ht
  rw [strictSchurAsymptoticConst_def] at hbound
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (N : ℝ))]
  have hstep := hbound (N + t) (by omega)
  rwa [add_sub_cancel_right] at hstep

/-! ### 3. Little-`o`, multiplicative `(1 + o_k(1))`, and ratio-limit asymptotics -/

/-- Additive little-`o` asymptotic formula
`M_k(n) - n^3 / (12 * (1 + 2 * √2)^2) = o_k(n^3)` as `n → ∞` for every fixed integer `k ≤ -2`. -/
theorem strictSchurMultiplicity_sub_cubic_isLittleO_neg {k : ℤ} (hk : k ≤ -2) :
    (fun n : ℤ ↦
      (strictSchurMultiplicity k n : ℝ) -
        (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2)) =o[Filter.atTop]
      (fun n : ℤ ↦ (n : ℝ) ^ 3) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_strictSchurMultiplicity_sub_cubic_neg hk
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Filter.eventually_atTop.mpr ⟨max (1 - k) (⌈C / ε⌉ + 1), fun n hn ↦ ?_⟩
  have hnk : 1 - k ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ⌈C / ε⌉ + 1 ≤ n := (le_max_right _ _).trans hn
  have hdiv_lt : C / ε < (n : ℝ) := by
    calc C / ε ≤ (⌈C / ε⌉ : ℝ) := Int.le_ceil (C / ε)
      _ < (⌈C / ε⌉ : ℝ) + 1 := by linarith
      _ ≤ (n : ℝ) := by exact_mod_cast hn_ceil
  have hC_le : C ≤ ε * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp hdiv_lt
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn_nonneg 3)]
  have hrewrite :
      (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) =
        strictSchurAsymptoticConst * (n : ℝ) ^ 3 := by
    rw [strictSchurAsymptoticConst_def]
    ring
  rw [hrewrite]
  calc |(strictSchurMultiplicity k n : ℝ) - strictSchurAsymptoticConst * (n : ℝ) ^ 3|
      ≤ C * (n : ℝ) ^ 2 := hbound n hnk
    _ ≤ (ε * (n : ℝ)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hC_le (sq_nonneg (n : ℝ))
    _ = ε * (n : ℝ) ^ 3 := by ring

/-- Multiplicative cubic asymptotic formula for every fixed integer `k ≤ -2`: there exists a
remainder `r : ℤ → ℝ` with `r(n) = o(1)` as `n → ∞` such that for all `1 ≤ n`,
`M_k(n) = (n^3 / (12 * (1 + 2 * √2)^2)) * (1 + r(n))`. -/
theorem strictSchurMultiplicity_asymptotic_neg {k : ℤ} (hk : k ≤ -2) :
    ∃ r : ℤ → ℝ, r =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ n : ℤ, 1 ≤ n →
        (strictSchurMultiplicity k n : ℝ) =
          (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (1 + r n) := by
  have hden12_pos : (0 : ℝ) < 12 * (1 + 2 * Real.sqrt 2) ^ 2 := by positivity
  let mainTerm : ℤ → ℝ := fun n ↦ (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2)
  let r : ℤ → ℝ := fun n ↦
    if 1 ≤ n then ((strictSchurMultiplicity k n : ℝ) - mainTerm n) / mainTerm n else 0
  refine ⟨r, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hc_pos : 0 < ε / (12 * (1 + 2 * Real.sqrt 2) ^ 2) := div_pos hε hden12_pos
    have ho :=
      (Asymptotics.isLittleO_iff.mp (strictSchurMultiplicity_sub_cubic_isLittleO_neg hk)) hc_pos
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℤ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
    have hmain_pos : 0 < mainTerm n := div_pos (pow_pos hn_pos 3) hden12_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hn_pos 3)] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    simp only [r, hn1, ↓reduceIte]
    rw [abs_div, abs_of_pos hmain_pos, div_le_iff₀ hmain_pos]
    have hmul : ε * mainTerm n = ε / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (n : ℝ) ^ 3 := by
      dsimp [mainTerm]; ring
    linarith
  · intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
    have hmain_ne : mainTerm n ≠ 0 := (div_pos (pow_pos hn_pos 3) hden12_pos).ne'
    simp only [r, hn1, ↓reduceIte]
    change (strictSchurMultiplicity k n : ℝ) =
      mainTerm n * (1 + ((strictSchurMultiplicity k n : ℝ) - mainTerm n) / mainTerm n)
    field_simp; ring

/-- Ratio limit `M_k(n) / (n^3 / (12 * (1 + 2 * √2)^2)) → 1` as `n → ∞` for every fixed integer
`k ≤ -2`. -/
theorem tendsto_strictSchurMultiplicity_div_mainTerm_neg {k : ℤ} (hk : k ≤ -2) :
    Filter.Tendsto
      (fun n : ℤ ↦
        (strictSchurMultiplicity k n : ℝ) /
          ((n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2)))
      Filter.atTop (nhds 1) := by
  obtain ⟨r, hr, hreq⟩ := strictSchurMultiplicity_asymptotic_neg hk
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp hr
  have hlin : Filter.Tendsto (fun n : ℤ ↦ 1 + r n) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hr_tendsto
  rw [add_zero] at hlin
  have hden12_pos : (0 : ℝ) < 12 * (1 + 2 * Real.sqrt 2) ^ 2 := by positivity
  refine hlin.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℤ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
  have hmain_ne : (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) ≠ 0 :=
    (div_pos (pow_pos hn_pos 3) hden12_pos).ne'
  rw [hreq n hn1, mul_div_cancel_left₀ _ hmain_ne]

/-- Normalized cubic ratio convergence `M_k(n) / n^3 → 1 / (12 * (1 + 2 * √2)^2)` as `n → ∞`
for every fixed integer `k ≤ -2`. -/
theorem tendsto_strictSchurMultiplicity_div_cubic_neg {k : ℤ} (hk : k ≤ -2) :
    Filter.Tendsto
      (fun n : ℤ ↦ (strictSchurMultiplicity k n : ℝ) / (n : ℝ) ^ 3)
      Filter.atTop (nhds (1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2))) := by
  have hmul :=
    (tendsto_const_nhds (x := 1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2))).mul
      (tendsto_strictSchurMultiplicity_div_mainTerm_neg hk)
  rw [mul_one] at hmul
  have hden_ne : (12 * (1 + 2 * Real.sqrt 2) ^ 2 : ℝ) ≠ 0 := by positivity
  refine hmul.congr fun n ↦ ?_
  field_simp

/-- Natural-number-indexed cubic ratio convergence `M_k(n) / n^3 → 1 / (12 * (1 + 2 * √2)^2)` as
`n → ∞` for every fixed integer `k ≤ -2`. -/
theorem tendsto_nat_strictSchurMultiplicity_div_cubic_neg {k : ℤ} (hk : k ≤ -2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (strictSchurMultiplicity k (n : ℤ) : ℝ) / (n : ℝ) ^ 3)
      Filter.atTop (nhds (1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2))) := by
  have hcomp :=
    (tendsto_strictSchurMultiplicity_div_cubic_neg hk).comp tendsto_natCast_int_atTop
  simpa only [Function.comp_def, Int.cast_natCast] using hcomp

/-! ### 4. Concrete specializations on negative-left-endpoint intervals (`k = -2` and `k = -3`) -/

/-- Exact mixed-sign benchmark at `k = -2`, `n = 5` (interval `[-1, 3]`, where the positive tail
`[1, 3]` already contains the strict Schur triple `(1, 1, 3)`): `M_{-2}(5) = 4`, attained at
`(a, ε, q) = (1, 1, 0)` by coloring `{-1, 0}` with `0` and `{1, 2, 3}` with `1`. -/
theorem strictSchurMultiplicity_neg_two_five : strictSchurMultiplicity (-2) 5 = 4 := by
  have hs10 : strictSchurCount 1 0 = 0 := strictSchurCount_of_gt (by omega)
  have hs11 : strictSchurCount 1 1 = 0 :=
    strictSchurCount_eq_zero_of_sub_two_mul_nonpos le_rfl le_rfl (by omega)
  have hs23 : strictSchurCount 2 3 = 0 :=
    strictSchurCount_eq_zero_of_sub_two_mul_nonpos (by omega) (by omega) (by omega)
  have hs13 : strictSchurCount 1 3 = 1 := by
    have h6 := six_mul_strictSchurCount_eq_of_sub_two_mul_odd (a := 1) (b := 3) (u := 0)
      le_rfl (by omega) le_rfl (by omega)
    omega
  have hg110 : reductionObjective 2 3 1 1 0 = 4 := by
    have h6 := six_mul_reductionObjective_eq 2 3 1 1 0
    norm_num [hs10, hs13] at h6
    omega
  have hfl : ⌊((5 - 2 : ℤ) : ℚ) / 2⌋ = 1 := by norm_num
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  have hle : (strictSchurMultiplicity (-2) 5 : ℤ) ≤ 4 := by
    have h := strictSchurMultiplicity_le_reductionObjective (t := 2) (n := 5) (a := 1) (ε := 1)
      (q := 0) (by omega) (by omega) (by simp) (by decide) (by rw [hfl]; decide)
    exact hg110 ▸ h
  have hge : (4 : ℤ) ≤ (strictSchurMultiplicity (-2) 5 : ℤ) := by
    obtain ⟨ε, hε, a, ha, q, hq, heq⟩ :=
      exists_reductionObjective_eq_strictSchurMultiplicity (t := 2) (n := 5) (by omega) (by omega)
    rw [← heq]
    change 4 ≤ reductionObjective 2 3 a ε q
    have h6 := six_mul_reductionObjective_eq 2 3 a ε q
    rw [show (2 : ℤ) - 1 = 1 by omega, hIcc] at ha
    rw [hfl, hIcc] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε ha hq
    rcases hε with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hq with rfl | rfl <;>
      · norm_num [hs10, hs11, hs23, hs13] at h6
        omega
  omega

/-- Exact mixed-sign benchmark at `k = -3`, `n = 4` (interval `[-2, 1]`): `M_{-3}(4) = 5`,
attained at `(a, ε, q) = (2, 0, 0)` by coloring `{-2, -1}` with `0` and `{0, 1}` with `1`. -/
theorem strictSchurMultiplicity_neg_three_four : strictSchurMultiplicity (-3) 4 = 5 := by
  have hs10 : strictSchurCount 1 0 = 0 := strictSchurCount_of_gt (by omega)
  have hs11 : strictSchurCount 1 1 = 0 :=
    strictSchurCount_eq_zero_of_sub_two_mul_nonpos le_rfl le_rfl (by omega)
  have hg200 : reductionObjective 3 1 2 0 0 = 5 := by
    have h6 := six_mul_reductionObjective_eq 3 1 2 0 0
    norm_num [hs10, hs11] at h6
    omega
  have hfl : ⌊((4 - 3 : ℤ) : ℚ) / 2⌋ = 0 := by norm_num
  have hIcc_a : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by decide
  have hIcc_q : Finset.Icc (0 : ℤ) 0 = {0} := by decide
  have hle : (strictSchurMultiplicity (-3) 4 : ℤ) ≤ 5 := by
    have h := strictSchurMultiplicity_le_reductionObjective (t := 3) (n := 4) (a := 2) (ε := 0)
      (q := 0) (by omega) (by omega) (by simp) (by decide) (by rw [hfl]; decide)
    exact hg200 ▸ h
  have hge : (5 : ℤ) ≤ (strictSchurMultiplicity (-3) 4 : ℤ) := by
    obtain ⟨ε, hε, a, ha, q, hq, heq⟩ :=
      exists_reductionObjective_eq_strictSchurMultiplicity (t := 3) (n := 4) (by omega) (by omega)
    rw [← heq]
    change 5 ≤ reductionObjective 3 1 a ε q
    have h6 := six_mul_reductionObjective_eq 3 1 a ε q
    rw [show (3 : ℤ) - 1 = 2 by omega, hIcc_a] at ha
    rw [hfl, hIcc_q] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε ha hq
    subst hq
    rcases hε with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;>
      · norm_num [hs10, hs11] at h6
        omega
  omega

/-- Concrete specialization at `k = -2` (`t = 2`, intervals `[-1, n - 2]`): jointly witnesses the
exact mixed-sign value `M_{-2}(5) = 4`, exact finite reduction for all `3 ≤ n`, the `O(n^2)`
cubic error bound, the `(1 + o(1))` asymptotic formula, and the normalized ratio limit. -/
theorem strictSchurMultiplicity_neg_two_asymptotics :
    strictSchurMultiplicity (-2) 5 = 4 ∧
      (∀ n : ℤ, 3 ≤ n →
        ∃ ε ∈ ({0, 1} : Finset ℤ), ∃ a ∈ Finset.Icc 0 1,
          ∃ q ∈ Finset.Icc 0 ⌊((n - 2 : ℤ) : ℚ) / 2⌋,
            reductionObjective 2 (n - 2) a ε q = (strictSchurMultiplicity (-2) n : ℤ)) ∧
      ((fun n : ℤ ↦
          (strictSchurMultiplicity (-2) n : ℝ) -
            1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (n : ℝ) ^ 3) =O[Filter.atTop]
        (fun n : ℤ ↦ (n : ℝ) ^ 2)) ∧
      (∃ r : ℤ → ℝ, r =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
        ∀ n : ℤ, 1 ≤ n →
          (strictSchurMultiplicity (-2) n : ℝ) =
            (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (1 + r n)) ∧
      Filter.Tendsto
        (fun n : ℤ ↦ (strictSchurMultiplicity (-2) n : ℝ) / (n : ℝ) ^ 3)
        Filter.atTop (nhds (1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2))) := by
  refine ⟨strictSchurMultiplicity_neg_two_five, ?_,
    strictSchurMultiplicity_sub_cubic_isBigO_neg (le_refl (-2)),
    strictSchurMultiplicity_asymptotic_neg (le_refl (-2)),
    tendsto_strictSchurMultiplicity_div_cubic_neg (le_refl (-2))⟩
  intro n hn
  simpa using exists_reductionObjective_eq_strictSchurMultiplicity (t := 2) (n := n)
    (le_refl 2) (by omega)

/-- Concrete specialization at `k = -3` (`t = 3`, intervals `[-2, n - 3]`): jointly witnesses the
exact mixed-sign value `M_{-3}(4) = 5`, exact finite reduction for all `4 ≤ n`, the `O(n^2)`
cubic error bound, the `(1 + o(1))` asymptotic formula, and the normalized ratio limit. -/
theorem strictSchurMultiplicity_neg_three_asymptotics :
    strictSchurMultiplicity (-3) 4 = 5 ∧
      (∀ n : ℤ, 4 ≤ n →
        ∃ ε ∈ ({0, 1} : Finset ℤ), ∃ a ∈ Finset.Icc 0 2,
          ∃ q ∈ Finset.Icc 0 ⌊((n - 3 : ℤ) : ℚ) / 2⌋,
            reductionObjective 3 (n - 3) a ε q = (strictSchurMultiplicity (-3) n : ℤ)) ∧
      ((fun n : ℤ ↦
          (strictSchurMultiplicity (-3) n : ℝ) -
            1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (n : ℝ) ^ 3) =O[Filter.atTop]
        (fun n : ℤ ↦ (n : ℝ) ^ 2)) ∧
      (∃ r : ℤ → ℝ, r =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧
        ∀ n : ℤ, 1 ≤ n →
          (strictSchurMultiplicity (-3) n : ℝ) =
            (n : ℝ) ^ 3 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) * (1 + r n)) ∧
      Filter.Tendsto
        (fun n : ℤ ↦ (strictSchurMultiplicity (-3) n : ℝ) / (n : ℝ) ^ 3)
        Filter.atTop (nhds (1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2))) := by
  refine ⟨strictSchurMultiplicity_neg_three_four, ?_,
    strictSchurMultiplicity_sub_cubic_isBigO_neg (by omega),
    strictSchurMultiplicity_asymptotic_neg (by omega),
    tendsto_strictSchurMultiplicity_div_cubic_neg (by omega)⟩
  intro n hn
  simpa using exists_reductionObjective_eq_strictSchurMultiplicity (t := 3) (n := n)
    (by omega) (by omega)

end

end Papers.arxiv_2604_04553.Int
