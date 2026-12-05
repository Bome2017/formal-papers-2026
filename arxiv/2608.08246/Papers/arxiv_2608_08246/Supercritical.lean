module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.CliffordWordBounds
public import Papers.arxiv_2608_08246.ExactAndSubcritical
public import Papers.arxiv_2608_08246.HigherOrderDefect
public import Papers.arxiv_2608_08246.SliceSelection

/-!
# Supercritical Quantitative Lower Bound, Main Theorem A, and Higher-Order Lower Bound

This module completes the supercritical quantitative lower bound for trilinear and higher-order
Hilbertian Kahane--Salem--Zygmund constants when the number of slices exceeds the logarithmic
threshold $q_n = 2 \lceil \log_2 (8 n) \rceil$, and assembles the full three-part statement of
Main Theorem A:

1. **Supercritical quantitative lower bound**: Combining uniform $q_n$-slice extraction and polar
   approximation (`SliceSelection`) with the Hermitian-dilation Clifford $2$-group Fourier
   dimension obstruction (`CliffordWordBounds`) yields
   $K_{r, n} - 1 \ge \frac{1}{75 q_n^4} \ge \frac{c}{(1 + \log_2 n)^4}$ with explicit universal
   constant $c = (75 \cdot 8^4)^{-1} > 0$ whenever $r \ge q_n = 2 \lceil \log_2 (8 n) \rceil$,
   together with the eventual consequence along $r \ge (2 + \delta) \log_2 n$.
2. **Main Theorem A assembly**: Packages exact square extremizers and the discrete spectral gap,
   asymptotic optimality below $2 \log_2 n$, and the supercritical lower bound above
   $2 \lceil \log_2 (8 n) \rceil$.
3. **Higher-order supercritical lower bound**: Fixing coordinate basis vectors in all first
   variables except one mode $\nu_0$ restricts a unimodular $(q + 2)$-linear form to a unimodular
   trilinear form of norm at most $\|A\|$, proving
   $K_{q+2}(r_1, \dots, r_q; n) \ge K_{r_{\nu_0}, n}$ and hence
   $K_{q+2}(r_1, \dots, r_q; n) - 1 \ge \frac{c}{(1 + \log_2 n)^4}$ whenever
   $\max_{1 \le \nu \le q} r_\nu \ge 2 \lceil \log_2 (8 n) \rceil$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08246.supercriticalSliceThreshold`,
  `Papers.arxiv_2608_08246.supercriticalGapConst`: the supercritical slice threshold
  $q_n = 2 \lceil \log_2 (8 n) \rceil$ and explicit universal constant $c = (75 \cdot 8^4)^{-1}$.
* `Papers.arxiv_2608_08246.kszKDiag_sub_one_ge_of_ge_threshold`,
  `Papers.arxiv_2608_08246.exists_nat_kszKDiag_ge_of_ge_two_add_mul_logb`,
  `Papers.arxiv_2608_08246.supercritical_gap`: explicit and existential supercritical gap bounds
  for $K_{r, n}$.
* `Papers.arxiv_2608_08246.main_theorem_A_iii`,
  `Papers.arxiv_2608_08246.main_theorem_A`: Main Theorem A(iii) and the full three-part trilinear
  Hilbertian KSZ theorem.
* `Papers.arxiv_2608_08246.kszLambda_le_kszLambdaMulti_higherDims`,
  `Papers.arxiv_2608_08246.kszKDiag_le_kszKMulti`,
  `Papers.arxiv_2608_08246.kszKMulti_sub_one_ge_of_sup_ge_threshold`,
  `Papers.arxiv_2608_08246.higher_order_supercritical_lower_bound`: coordinate-fixing monotonicity
  and the higher-order supercritical lower bound.

## Source correspondence

* Introduction: full three-part statement of Main Theorem A.
* Section 4.4: quantitative
  lower bound for $K_{r, n}$ when $r \ge 2 \lceil \log_2 (8 n) \rceil$ and when
  $r \ge (2 + \delta) \log_2 n$.
* Section 6 (Corollary `A higher-order lower bound`): coordinate-restriction monotonicity
  $K_k(r_1, \dots, r_q; n) \ge K_{r_\nu, n}$ and lower bound when
  $\max_\nu r_\nu \ge 2 \lceil \log_2 (8 n) \rceil$.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2608_08246

/-! ### 1. Supercritical slice threshold and universal constant -/

section SupercriticalThreshold

/-- The supercritical slice threshold $q_n = 2 \lceil \log_2 (8 n) \rceil$. -/
noncomputable def supercriticalSliceThreshold (n : ℕ) : ℕ :=
  2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊

theorem supercriticalSliceThreshold_def (n : ℕ) :
    supercriticalSliceThreshold n = 2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ := by rfl

/-- Explicit universal constant $c = (75 \cdot 8^4)^{-1} = 1 / 307200$ in the supercritical KSZ
lower bound. -/
noncomputable def supercriticalGapConst : ℝ := (75 * (8 : ℝ) ^ 4)⁻¹

theorem supercriticalGapConst_def : supercriticalGapConst = (75 * (8 : ℝ) ^ 4)⁻¹ := by rfl

theorem supercriticalGapConst_pos : 0 < supercriticalGapConst := by
  rw [supercriticalGapConst_def]; positivity

private theorem logb_two_eight_eq_three : Real.logb 2 (8 : ℝ) = 3 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

private theorem logb_two_eight_mul {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (8 * (n : ℝ)) = 3 + Real.logb 2 (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.logb_mul (by norm_num) hn_pos.ne', logb_two_eight_eq_three]

/-- For every $n \ge 1$, the threshold $q_n = 2 \lceil \log_2 (8 n) \rceil$ is at least $6$. -/
theorem six_le_supercriticalSliceThreshold {n : ℕ} (hn : 0 < n) :
    6 ≤ supercriticalSliceThreshold n := by
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h3 : (3 : ℝ) ≤ Real.logb 2 (8 * (n : ℝ)) := by
    rw [logb_two_eight_mul hn]; linarith
  have hceil : 3 ≤ ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ := by
    exact_mod_cast h3.trans (Nat.le_ceil _)
  rw [supercriticalSliceThreshold_def]
  omega

/-- For every $n \in \mathbb{N}$, $8 n \le 2^{\lfloor q_n / 2 \rfloor}$. -/
theorem eight_mul_le_two_pow_half_supercriticalSliceThreshold (n : ℕ) :
    8 * n ≤ 2 ^ (supercriticalSliceThreshold n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [supercriticalSliceThreshold_def, Nat.mul_div_right _ (by decide : 0 < 2)]
    set m : ℕ := ⌈Real.logb 2 (8 * (n : ℝ))⌉₊
    have h8n_pos : (0 : ℝ) < 8 * (n : ℝ) := by positivity
    have hrpow : 8 * (n : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      calc 8 * (n : ℝ)
          = (2 : ℝ) ^ Real.logb 2 (8 * (n : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) h8n_pos).symm
        _ ≤ (2 : ℝ) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = ((2 ^ m : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    exact_mod_cast hrpow

/-- For every $n \ge 1$, $q_n \le 2 \log_2 n + 8 \le 8 (1 + \log_2 n)$. -/
theorem supercriticalSliceThreshold_le_eight_mul_one_add_logb {n : ℕ} (hn : 0 < n) :
    (supercriticalSliceThreshold n : ℝ) ≤ 8 * (1 + Real.logb 2 (n : ℝ)) := by
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h8n_log_pos : 0 < Real.logb 2 (8 * (n : ℝ)) := by
    rw [logb_two_eight_mul hn]; linarith
  have hceil_lt : (⌈Real.logb 2 (8 * (n : ℝ))⌉₊ : ℝ) < 4 + Real.logb 2 (n : ℝ) := by
    have h := Nat.ceil_lt_add_one h8n_log_pos.le
    have hmul := logb_two_eight_mul hn
    linarith
  have hq_le : (supercriticalSliceThreshold n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 8 := by
    rw [supercriticalSliceThreshold_def, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  linarith

private theorem two_mul_Real_logb_add_eight_ge_threshold {n : ℕ} (hn : 0 < n) :
    (supercriticalSliceThreshold n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 8 := by
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h8n_log_pos : 0 < Real.logb 2 (8 * (n : ℝ)) := by
    rw [logb_two_eight_mul hn]; linarith
  have hceil_lt := Nat.ceil_lt_add_one h8n_log_pos.le
  have hmul := logb_two_eight_mul hn
  rw [supercriticalSliceThreshold_def, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem choose_two_le_sq_div_two (q : ℕ) :
    (Nat.choose q 2 : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
  have hnat : 2 * Nat.choose q 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    have h1 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    have h2 : 2 * (q * (q - 1) / 2) ≤ q * (q - 1) := Nat.mul_div_le (q * (q - 1)) 2
    exact h2.trans h1
  have hreal : 2 * (Nat.choose q 2 : ℝ) ≤ (q : ℝ) * (q : ℝ) := by exact_mod_cast hnat
  linarith [sq (q : ℝ)]

end SupercriticalThreshold

/-! ### 2. Supercritical quantitative lower bound and Main Theorem A -/

section SupercriticalLowerBound

/-- **Supercritical quantitative lower bound** for square trilinear Hilbertian KSZ constants:
for every $n \ge 1$ and $r \ge q_n := 2 \lceil \log_2 (8 n) \rceil$,
$K_{r, n} - 1 \ge \frac{1}{75 q_n^4} \ge \frac{c}{(1 + \log_2 n)^4}$ where
$c = (75 \cdot 8^4)^{-1}$. -/
theorem kszKDiag_sub_one_ge_of_ge_threshold {r n : ℕ} (hn : 0 < n)
    (hr : supercriticalSliceThreshold n ≤ r) :
    1 / (75 * (supercriticalSliceThreshold n : ℝ) ^ 4) ≤ kszKDiag r n - 1 ∧
      supercriticalGapConst / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤
        1 / (75 * (supercriticalSliceThreshold n : ℝ) ^ 4) := by
  set q : ℕ := supercriticalSliceThreshold n
  have hq6 : 6 ≤ q := six_le_supercriticalSliceThreshold hn
  have hq2 : 2 ≤ q := by omega
  have hr6 : 6 ≤ r := hq6.trans hr
  have hr_pos : 0 < r := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hfirst : 1 / (75 * (q : ℝ) ^ 4) ≤ kszKDiag r n - 1 := by
    obtain ⟨A, hA, hAnorm⟩ := exists_isUnimodularTrilinearForm_norm_eq_kszLambda r n n
    set ε : ℝ := kszKDiag r n - 1
    have hε0 : 0 ≤ ε := by
      have h1 : 1 ≤ kszKDiag r n := by rw [kszKDiag_def]; exact one_le_kszK hr_pos hn hn
      linarith
    by_cases hε1 : ε ≤ 1
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hAε : ‖A‖ ≤ (1 + ε) * √(n : ℝ) := by
        have heq : (1 + ε) * √(n : ℝ) = kszLambda r n n := by
          dsimp [ε]
          rw [add_sub_cancel, kszKDiag_def, kszK_def,
            div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hn_pos)]
        rw [hAnorm, heq]
      obtain ⟨Q, hQ_orth, -, hQ_upper⟩ :=
        exists_orthogonal_fin_average_anticommutator_le hn hq2 hr hr6 hA hε1 hAε
      have hdim : 8 * n ≤ 2 ^ (q / 2) :=
        eight_mul_le_two_pow_half_supercriticalSliceThreshold n
      have hQ_lower := average_orthogonal_dilation_obstruction hq2 hn Q hQ_orth hdim
      rw [← one_div] at hQ_lower
      have hcomb : 4 / (Nat.choose q 2 : ℝ) ^ 2 ≤ 80 * ((1 + ε) ^ 4 - 1) :=
        hQ_lower.trans hQ_upper
      have hθ_le : (1 + ε) ^ 4 - 1 ≤ 15 * ε := by
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        have hε3 : ε ^ 3 ≤ ε := by nlinarith
        have hε4 : ε ^ 4 ≤ ε := by nlinarith
        linarith [show (1 + ε) ^ 4 - 1 = 4 * ε + 6 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 by ring]
      have hN_pos : (0 : ℝ) < Nat.choose q 2 := Nat.cast_pos.mpr (Nat.choose_pos hq2)
      have hN_bound : 4 / (Nat.choose q 2 : ℝ) ^ 2 ≤ 1200 * ε := by linarith
      have hε_ge_N : 1 / (300 * (Nat.choose q 2 : ℝ) ^ 2) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (sq_pos_of_pos hN_pos)).mp hN_bound
        linarith
      have hN_sq_le : 300 * (Nat.choose q 2 : ℝ) ^ 2 ≤ 75 * (q : ℝ) ^ 4 := by
        have hN_le := choose_two_le_sq_div_two q
        have hsq : (Nat.choose q 2 : ℝ) ^ 2 ≤ ((q : ℝ) ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ hN_pos.le hN_le 2
        linarith [show ((q : ℝ) ^ 2 / 2) ^ 2 = (q : ℝ) ^ 4 / 4 by ring]
      exact (one_div_le_one_div_of_le (by positivity) hN_sq_le).trans hε_ge_N
    · push Not at hε1
      have hq4_ge1 : (1 : ℝ) ≤ 75 * (q : ℝ) ^ 4 := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        have hp : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ hq1
        linarith
      have hinv_le1 : 1 / (75 * (q : ℝ) ^ 4) ≤ 1 := div_le_one_of_le₀ hq4_ge1 (by positivity)
      exact hinv_le1.trans hε1.le
  refine ⟨hfirst, ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hq_upper : (q : ℝ) ≤ 8 * (1 + Real.logb 2 (n : ℝ)) :=
    supercriticalSliceThreshold_le_eight_mul_one_add_logb hn
  have hpow4 : 75 * (q : ℝ) ^ 4 ≤ 75 * (8 : ℝ) ^ 4 * (1 + Real.logb 2 (n : ℝ)) ^ 4 := by
    have hp := pow_le_pow_left₀ hq_pos.le hq_upper 4
    calc 75 * (q : ℝ) ^ 4
        ≤ 75 * (8 * (1 + Real.logb 2 (n : ℝ))) ^ 4 := by linarith
      _ = 75 * (8 : ℝ) ^ 4 * (1 + Real.logb 2 (n : ℝ)) ^ 4 := by ring
  calc supercriticalGapConst / (1 + Real.logb 2 (n : ℝ)) ^ 4
      = 1 / (75 * (8 : ℝ) ^ 4 * (1 + Real.logb 2 (n : ℝ)) ^ 4) := by
        rw [supercriticalGapConst_def]; field_simp
    _ ≤ 1 / (75 * (q : ℝ) ^ 4) := one_div_le_one_div_of_le (by positivity) hpow4

/-- Eventual supercritical gap along $r \ge (2 + \delta) \log_2 n$: for every $\delta > 0$, there
exists $n_0 \ge 1$ such that whenever $n \ge n_0$ and $r \ge (2 + \delta) \log_2 n$,
$K_{r, n} \ge 1 + \frac{c}{(1 + \log_2 n)^4}$ with $c = (75 \cdot 8^4)^{-1}$. -/
theorem exists_nat_kszKDiag_ge_of_ge_two_add_mul_logb {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {r n : ℕ}, n₀ ≤ n → (2 + δ) * Real.logb 2 (n : ℝ) ≤ (r : ℝ) →
      1 + supercriticalGapConst / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤ kszKDiag r n := by
  refine ⟨max 1 ⌈(2 : ℝ) ^ (8 / δ)⌉₊, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    fun {r n} hn₀ hr_log ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn₀
  have hn_pos : 0 < n := hn1
  have hn_pow : (2 : ℝ) ^ (8 / δ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 _).trans hn₀))
  have hlog_ge : 8 / δ ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_pow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hδ_log : 8 ≤ δ * Real.logb 2 (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h
  have hthresh_real : (supercriticalSliceThreshold n : ℝ) ≤ (r : ℝ) := by
    have h1 := two_mul_Real_logb_add_eight_ge_threshold hn_pos
    linarith
  have hthresh : supercriticalSliceThreshold n ≤ r := by exact_mod_cast hthresh_real
  have ⟨h1, h2⟩ := kszKDiag_sub_one_ge_of_ge_threshold hn_pos hthresh
  linarith

/-- Full supercritical lower-bound theorem with universal constant $c > 0$: for every $n \ge 1$
and $r \ge q_n := 2 \lceil \log_2 (8 n) \rceil$,
$K_{r, n} - 1 \ge \frac{1}{75 q_n^4} \ge \frac{c}{(1 + \log_2 n)^4}$, and for every $\delta > 0$
there exists $n_\delta \ge 1$ such that $n \ge n_\delta$ and $r \ge (2 + \delta) \log_2 n$ imply
$K_{r, n} \ge 1 + \frac{c}{(1 + \log_2 n)^4}$. -/
theorem supercritical_gap :
    ∃ c : ℝ, 0 < c ∧
      (∀ {r n : ℕ}, 0 < n → 2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ ≤ r →
        1 / (75 * ((2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ : ℕ) : ℝ) ^ 4) ≤ kszKDiag r n - 1 ∧
          c / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤
            1 / (75 * ((2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ : ℕ) : ℝ) ^ 4)) ∧
      (∀ {δ : ℝ}, 0 < δ → ∃ n₀ : ℕ, 0 < n₀ ∧
        ∀ {r n : ℕ}, n₀ ≤ n → (2 + δ) * Real.logb 2 (n : ℝ) ≤ (r : ℝ) →
          1 + c / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤ kszKDiag r n) :=
  ⟨supercriticalGapConst, supercriticalGapConst_pos,
    fun hn hr ↦ kszKDiag_sub_one_ge_of_ge_threshold hn hr,
    fun hδ ↦ exists_nat_kszKDiag_ge_of_ge_two_add_mul_logb hδ⟩

/-- **Main Theorem A(iii)**: there exists a universal constant $c > 0$ such that for every
$n \ge 1$ and $r \ge 2 \lceil \log_2 (8 n) \rceil$,
$K_{r, n} \ge 1 + \frac{c}{(1 + \log_2 n)^4}$. -/
theorem main_theorem_A_iii :
    ∃ c : ℝ, 0 < c ∧ ∀ {r n : ℕ}, 0 < n → 2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ ≤ r →
      1 + c / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤ kszKDiag r n := by
  refine ⟨supercriticalGapConst, supercriticalGapConst_pos, fun {r n} hn hr ↦ ?_⟩
  have ⟨h1, h2⟩ := kszKDiag_sub_one_ge_of_ge_threshold hn hr
  linarith

/-- **Main Theorem A (Trilinear Hilbertian KSZ constants)**:
(i) For all $r, n \ge 1$, $K_{r, n} = 1$ if and only if $n$ is a Hadamard order and
$r \le \rho(n)$, and every unimodular trilinear form $A$ on
$\ell_2^r \times \ell_2^n \times \ell_2^n$ with $\|A\| > \sqrt{n}$ satisfies
$\|A\| / \sqrt{n} \ge (1 + 2 / n^3)^{1/4}$;
(ii) For every $0 < \delta < 2$ and sequences $r_n, m_n$ eventually satisfying $1 \le r_n$,
$1 \le m_n \le n$, and $r_n \le (2 - \delta) \log_2 n$, one has $K(r_n, m_n, n) \to 1$;
(iii) There exists a universal constant $c > 0$ such that for all $n \ge 1$ and
$r \ge 2 \lceil \log_2 (8 n) \rceil$, $K_{r, n} \ge 1 + \frac{c}{(1 + \log_2 n)^4}$. -/
theorem main_theorem_A :
    (∀ {r n : ℕ}, 0 < r → 0 < n →
      (kszKDiag r n = 1 ↔ IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n) ∧
        ∀ A : TrilinearForm r n n, IsUnimodularTrilinearForm A → √(n : ℝ) < ‖A‖ →
          (1 + 2 / (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) ≤ ‖A‖ / √(n : ℝ)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 2 → ∀ {r m : ℕ → ℕ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < r n) →
      (∀ᶠ n : ℕ in Filter.atTop, 0 < m n) →
      (∀ᶠ n : ℕ in Filter.atTop, m n ≤ n) →
      (∀ᶠ n : ℕ in Filter.atTop, (r n : ℝ) ≤ (2 - δ) * Real.logb 2 (n : ℝ)) →
      Filter.Tendsto (fun n : ℕ ↦ kszK (r n) (m n) n) Filter.atTop (nhds 1)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {r n : ℕ}, 0 < n → 2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ ≤ r →
      1 + c / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤ kszKDiag r n) :=
  ⟨fun hr hn ↦ main_theorem_A_i hr hn,
   @main_theorem_A_ii,
   main_theorem_A_iii⟩

end SupercriticalLowerBound

/-! ### 3. Coordinate-fixing monotonicity and higher-order supercritical lower bound -/

section HigherOrderSupercriticalLowerBound

/-- Fixing standard basis vectors in every first variable except mode $\nu_0$ restricts any
unimodular $(q + 2)$-linear form to a unimodular trilinear form of norm at most $\|A\|$, yielding
$\Lambda(r_{\nu_0}, m, n) \le \Lambda_{q+2}(r_1, \dots, r_q, m, n)$. -/
theorem kszLambda_le_kszLambdaMulti_higherDims {q m n : ℕ} {r : Fin q → ℕ}
    (hr : ∀ ν, 0 < r ν) (ν₀ : Fin q) :
    kszLambda (r ν₀) m n ≤ kszLambdaMulti (higherDims r m n) := by
  classical
  obtain ⟨A, hA, hAnorm⟩ := exists_isUnimodularForm_norm_eq_kszLambdaMulti (higherDims r m n)
  let baseIdx : ∀ ν : Fin q, Fin (r ν) := fun ν ↦ ⟨0, hr ν⟩
  let M : Fin (r ν₀) → Matrix (Fin m) (Fin n) ℝ :=
    fun i ↦ higherSliceMatrix A (Function.update baseIdx ν₀ i)
  let B : TrilinearForm (r ν₀) m n := trilinearFormOfSlices M
  have hB_uni : IsUnimodularTrilinearForm B :=
    isUnimodularTrilinearForm_trilinearFormOfSlices.mpr fun i ↦
      isSignMatrix_higherSliceMatrix hA (Function.update baseIdx ν₀ i)
  have hB_le : ‖B‖ ≤ ‖A‖ := by
    rw [norm_eq_sSup_sphere_slicePencil (hr ν₀) B]
    have hne : ((fun u : EuclideanSpace ℝ (Fin (r ν₀)) ↦ matrixOpNorm (slicePencil B u)) ''
        Metric.sphere 0 1).Nonempty :=
      ⟨_, ⟨EuclideanSpace.single (baseIdx ν₀) (1 : ℝ), by simp, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨u, hu, rfl⟩
    let xVec : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)) :=
      Function.update (fun ν ↦ EuclideanSpace.single (baseIdx ν) (1 : ℝ)) ν₀ u
    have hpencil : slicePencil B u = higherCoeffMap A xVec := by
      rw [slicePencil_def, higherCoeffMap_def]
      simp only [B, sliceMatrix_trilinearFormOfSlices]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Function.update baseIdx ν₀))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun i _ j _ hij ↦ by
          simpa [Function.update_self] using congrFun hij ν₀)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [Finset.prod_eq_single ν₀]
        · simp [xVec]
        · intro ν _ hν
          simp [xVec, Function.update_of_ne hν]
        · intro hmem; exact absurd (Finset.mem_univ ν₀) hmem
      · intro α _ hα
        have hne_base : ∃ ν ≠ ν₀, α ν ≠ baseIdx ν := by
          by_contra hall
          push Not at hall
          apply hα
          refine Finset.mem_image.mpr ⟨α ν₀, Finset.mem_univ _, ?_⟩
          ext ν
          by_cases hν : ν = ν₀
          · subst hν; simp
          · simp [hν, hall ν hν]
        obtain ⟨ν₁, hν₁_ne, hαν₁⟩ := hne_base
        have hzero : (xVec ν₁).ofLp (α ν₁) = 0 := by
          simp [xVec, Function.update_of_ne hν₁_ne, Ne.symm hαν₁]
        rw [Finset.prod_eq_zero (Finset.mem_univ ν₁) hzero, zero_smul]
    have hprod_norm : (∏ ν : Fin q, ‖xVec ν‖) = 1 := by
      refine Finset.prod_eq_one fun ν _ ↦ ?_
      by_cases hν : ν = ν₀
      · subst hν
        simpa [xVec] using mem_sphere_zero_iff_norm.mp hu
      · simp [xVec, Function.update_of_ne hν]
    dsimp only
    rw [hpencil]
    calc matrixOpNorm (higherCoeffMap A xVec)
        ≤ ‖A‖ * ∏ ν : Fin q, ‖xVec ν‖ := matrixOpNorm_higherCoeffMap_le A xVec
      _ = ‖A‖ := by rw [hprod_norm, mul_one]
  rw [← hAnorm]
  exact (kszLambda_le_norm hB_uni).trans hB_le

/-- Coordinate-fixing monotonicity for normalized square-last-variables KSZ constants: for positive
mode dimensions $r_1, \dots, r_q$ and any index $\nu_0$,
$K_{r_{\nu_0}, n} \le K_{q+2}(r_1, \dots, r_q; n)$. -/
theorem kszKDiag_le_kszKMulti {q n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν) (ν₀ : Fin q) :
    kszKDiag (r ν₀) n ≤ kszKMulti r n := by
  rw [kszKDiag_def, kszK_def, kszKMulti_def]
  exact div_le_div_of_nonneg_right (kszLambda_le_kszLambdaMulti_higherDims hr ν₀)
    (Real.sqrt_nonneg _)

/-- Explicit higher-order supercritical lower bound: for $q \ge 1$ ($k = q + 2 \ge 3$), $n \ge 1$,
and positive mode dimensions $r_1, \dots, r_q$ with
$\max_{1 \le \nu \le q} r_\nu \ge 2 \lceil \log_2 (8 n) \rceil$, one has
$K_{q+2}(r_1, \dots, r_q; n) - 1 \ge \frac{c}{(1 + \log_2 n)^4}$ with $c = (75 \cdot 8^4)^{-1}$. -/
theorem kszKMulti_sub_one_ge_of_sup_ge_threshold {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (hmax : supercriticalSliceThreshold n ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)) r) :
    supercriticalGapConst / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤ kszKMulti r n - 1 := by
  obtain ⟨ν₀, -, hν₀_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)) r
  rw [hν₀_eq] at hmax
  have ⟨h1, h2⟩ := kszKDiag_sub_one_ge_of_ge_threshold hn hmax
  have hmono := kszKDiag_le_kszKMulti (n := n) hr ν₀
  linarith

/-- **Higher-order supercritical lower bound**: there exists a universal constant $c > 0$ such that
for every $q \ge 1$ ($k = q + 2 \ge 3$), $n \ge 1$, and positive mode dimensions $r_1, \dots, r_q$
satisfying $\max_{1 \le \nu \le q} r_\nu \ge 2 \lceil \log_2 (8 n) \rceil$,
$K_{q+2}(r_1, \dots, r_q; n) - 1 \ge \frac{c}{(1 + \log_2 n)^4}$. -/
theorem higher_order_supercritical_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {q n : ℕ} (hq : 0 < q), 0 < n → ∀ {r : Fin q → ℕ}, (∀ ν, 0 < r ν) →
        2 * ⌈Real.logb 2 (8 * (n : ℝ))⌉₊ ≤
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)) r →
        c / (1 + Real.logb 2 (n : ℝ)) ^ 4 ≤ kszKMulti r n - 1 :=
  ⟨supercriticalGapConst, supercriticalGapConst_pos,
    fun {_q _n} hq hn {_r} hr hmax ↦ kszKMulti_sub_one_ge_of_sup_ge_threshold hq hn hr hmax⟩

end HigherOrderSupercriticalLowerBound

/-! ### 4. Concrete intended-domain benchmarks for the supercritical regime -/

section SupercriticalBenchmarks

/-- At $n = 2$, the supercritical slice threshold evaluates to
$q_2 = 2 \lceil \log_2 16 \rceil = 8$. -/
theorem supercriticalSliceThreshold_two : supercriticalSliceThreshold 2 = 8 := by
  rw [supercriticalSliceThreshold_def]
  have h16 : (8 : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Concrete non-degenerate trilinear supercritical benchmark at $(r, n) = (8, 2)$:
$K_{8, 2} \ge 1 + \frac{1}{75 \cdot 8^4} > 1$. -/
theorem kszKDiag_eight_two_gap :
    1 + 1 / (75 * (8 : ℝ) ^ 4) ≤ kszKDiag 8 2 ∧ 1 < kszKDiag 8 2 := by
  have hthresh : supercriticalSliceThreshold 2 ≤ 8 := supercriticalSliceThreshold_two.le
  have ⟨h1, _⟩ := kszKDiag_sub_one_ge_of_ge_threshold (by decide : 0 < 2) hthresh
  rw [supercriticalSliceThreshold_two] at h1
  have hpos : (0 : ℝ) < 1 / (75 * (8 : ℝ) ^ 4) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Concrete non-degenerate quadrilinear supercritical benchmark at $q = 2$, $r = (8, 2)$, $n = 2$:
$K_4(8, 2; 2) - 1 \ge \frac{c}{16} > 0$. -/
theorem kszKMulti_quadrilinear_eight_two_two_gap :
    supercriticalGapConst / 16 ≤ kszKMulti ![8, 2] 2 - 1 ∧ 1 < kszKMulti ![8, 2] 2 := by
  have hr : ∀ ν : Fin 2, 0 < (![8, 2] : Fin 2 → ℕ) ν := fun ν ↦ by fin_cases ν <;> decide
  have hmax : supercriticalSliceThreshold 2 ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (![8, 2] : Fin 2 → ℕ) := by
    rw [supercriticalSliceThreshold_two]
    exact le_trans (le_refl 8) (Finset.le_sup' (![8, 2] : Fin 2 → ℕ) (Finset.mem_univ (0 : Fin 2)))
  have hbound := kszKMulti_sub_one_ge_of_sup_ge_threshold (by decide : 0 < 2) (by decide : 0 < 2)
    hr hmax
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    simp
  rw [hlog2, show ((1 : ℝ) + 1) ^ 4 = 16 by norm_num] at hbound
  have hpos : 0 < supercriticalGapConst / 16 := div_pos supercriticalGapConst_pos (by norm_num)
  exact ⟨hbound, by linarith⟩

end SupercriticalBenchmarks

end Papers.arxiv_2608_08246
