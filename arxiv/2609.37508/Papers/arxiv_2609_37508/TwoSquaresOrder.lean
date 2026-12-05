module

public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
public import Papers.arxiv_2609_37508.Defs

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.Sieve.BetaSieveLemma
import PaperLib.NumberTheory.Sieve.MalleAsymptotics

/-!
# Landau's Upper and Lower Order Bounds for Sums of Two Squares

This module proves Landau's order-of-magnitude bounds `# {1 ≤ n ≤ x : n ∈ 𝒮} ≍ x / √(log x)` for
the counting function `Papers.arxiv_2609_37508.sumTwoSquaresCount x` of positive integers
representable as sums of two squares, together with unconditional helper bounds for primes in the
residue classes `1` and `3` modulo `4` (`main.tex`, `arXiv:2609.37508`):

1. **Mod-`4` prime helpers**:
   - `Papers.arxiv_2609_37508.exists_sub_le_sum_inv_primesMod_four`: lower bound
     `(1 / 2) * log (log z) - C` on the reciprocal sum of primes `p ≤ z` congruent to `1` or `3`
     modulo `4`, derived from `Nat.exists_abs_sum_inv_primesMod_gt_sub_le`.
   - `Papers.arxiv_2609_37508.exists_card_primes_mod_four_one_ge`: uniform Siegel--Walfisz lower
     bound on the number of primes `p ≡ 1 [MOD 4]` in `(√x, x / m]` for `1 ≤ m ≤ x ^ (1 / 4)`,
     derived from `Chebyshev.exists_siegel_walfisz_thetaIntMod`.
2. **Landau's upper order bound**:
   - `Papers.arxiv_2609_37508.sumTwoSquaresCount_le`: upper bound
     `Papers.arxiv_2609_37508.sumTwoSquaresCount x ≤ C * (x / √(log x))` for `x ≥ 2`, obtained by
     splitting off large `P_z`-smooth square divisors (`z = x ^ (1 / 40)`) and applying the
     Rosser--Iwaniec upper beta-sieve (`Finset.siftedSum_Icc_le_betaSieve_upper`) at `κ = 1`,
     `s = 10`, `D = x ^ (1 / 4)`.
   - `Papers.arxiv_2609_37508.card_filter_range_isSumTwoSquares_le`: extension including `n = 0`.
3. **Landau's lower order bound**:
   - `Papers.arxiv_2609_37508.le_sumTwoSquaresCount`: lower bound
     `c * (x / √(log x)) ≤ Papers.arxiv_2609_37508.sumTwoSquaresCount x` for sufficiently large
     `x`, via Rankin's method on `Nat.squarefreePrimeSet Q` (`Q` consisting of primes
     `p ≤ x ^ (1 / 28)` with `p ≡ 1 [MOD 4]`) and injection `(m, p) ↦ m * p`.

## Main declarations

* `Papers.arxiv_2609_37508.exists_sub_le_sum_inv_primesMod_four`
* `Papers.arxiv_2609_37508.exists_card_primes_mod_four_one_ge`
* `Papers.arxiv_2609_37508.sumTwoSquaresCount_le`
* `Papers.arxiv_2609_37508.card_filter_range_isSumTwoSquares_le`
* `Papers.arxiv_2609_37508.le_sumTwoSquaresCount`

## Source correspondence

Corresponds to `main.tex`:

* Section 3: Landau's upper and lower order bounds for
  `Papers.arxiv_2609_37508.sumTwoSquaresCount`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37508

/-! ### Helper Bounds for Primes in Residue Classes `1` and `3` Modulo `4` -/

private lemma primesMod_four_eq_filter_Icc {r : ℕ} (hr : r < 4) (z : ℝ) :
    Nat.primesMod 4 (r : ℤ) z =
      (Finset.Icc 1 ⌊z⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = r) := by
  ext p
  rw [Nat.mem_primesMod_iff_le_floor, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hp, hle, hmod⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp, ?_⟩,
    fun ⟨⟨_, hle⟩, hp, hmod⟩ ↦ ⟨hp, hle, ?_⟩⟩
  · have hm := Int.natCast_modEq_iff.mp hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at hm
  · exact Int.natCast_modEq_iff.mpr (by rw [Nat.ModEq, Nat.mod_eq_of_lt hr, hmod])

/-- Unconditional lower bound on the reciprocal sum of primes `p ≤ z` congruent to `1` or `3`
modulo `4`: there exists `C > 0` such that `(1 / 2) * log (log z) - C ≤ ∑_{p ≤ z, p ≡ a (4)} 1/p`
for all `z ≥ 2` and `a ∈ {1, 3}`. -/
theorem exists_sub_le_sum_inv_primesMod_four :
    ∃ C > (0 : ℝ), ∀ a : ℤ, (a = 1 ∨ a = 3) → ∀ z : ℝ, 2 ≤ z →
      (1 / 2 : ℝ) * Real.log (Real.log z) - C ≤
        ∑ p ∈ Nat.primesMod 4 a z, (1 / (p : ℝ)) := by
  obtain ⟨C₁, _, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 2 zero_lt_two
  let C : ℝ := max 1 (C₁ * (1 + Real.log 4) / 2)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a ha z hz2 ↦ ?_⟩
  have hcop : IsCoprime a (4 : ℤ) := by
    rcases ha with rfl | rfl
    · exact isCoprime_one_left
    · exact ⟨-1, 1, by norm_num⟩
  by_cases hze : Real.exp (Real.exp 1) ≤ z
  · have hlog_ge : Real.exp 1 ≤ Real.log z := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hze
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4_le : ((4 : ℕ) : ℝ) ≤ (Real.log z) ^ (2 : ℝ) := by
      have h2_log : (2 : ℝ) ≤ Real.log z := h2_le_exp1.trans hlog_ge
      rw [Real.rpow_two]; norm_num; nlinarith
    have hmain := hSW 4 (by decide) a hcop z hze h4_le
    have htot4 : ((4 : ℕ).totient : ℝ) = 2 := by
      rw [show (4 : ℕ).totient = 2 by decide]; norm_num
    rw [htot4] at hmain
    have hlo : Real.log (Real.log z) / 2 - C₁ * (1 + Real.log 4) / 2 ≤
        ∑ p ∈ (Nat.primesMod 4 a z).filter (fun p ↦ 4 < p), (1 / (p : ℝ)) := by
      have := (abs_le.mp hmain).1
      norm_num at this ⊢; linarith
    have hsub : ∑ p ∈ (Nat.primesMod 4 a z).filter (fun p ↦ 4 < p), (1 / (p : ℝ)) ≤
        ∑ p ∈ Nat.primesMod 4 a z, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    have hC_ge : C₁ * (1 + Real.log 4) / 2 ≤ C := le_max_right _ _
    linarith
  · have hzlt : z ≤ Real.exp (Real.exp 1) := (lt_of_not_ge hze).le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two hz2)
    have hlogz_le : Real.log z ≤ Real.exp 1 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) hzlt
    have hll_le : Real.log (Real.log z) ≤ 1 := by
      simpa [Real.log_exp] using Real.log_le_log hlogz_pos hlogz_le
    have hC1 : 1 ≤ C := le_max_left _ _
    have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesMod 4 a z, (1 / (p : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith

private lemma thetaIntMod_le_theta (t : ℝ) (q : ℕ) (a : ℤ) :
    Chebyshev.thetaIntMod t q a ≤ Chebyshev.theta t := by
  rw [Chebyshev.thetaIntMod_def, Chebyshev.theta_eq_sum_primesLE]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
    Real.log_natCast_nonneg p
  rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpr, _⟩
  exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hpIoc).2, hpr⟩

/-- Uniform Siegel--Walfisz lower bound on the number of primes `p ≡ 1 [MOD 4]` in
`(Real.sqrt x, x / m]` for `1 ≤ m ≤ x ^ (1 / 4 : ℝ)` and sufficiently large `x`. -/
theorem exists_card_primes_mod_four_one_ge :
    ∃ c > (0 : ℝ), ∃ x₀ : ℝ, 4 ≤ x₀ ∧
      ∀ x m : ℝ, x₀ ≤ x → 1 ≤ m → m ≤ x ^ (1 / 4 : ℝ) →
        c * (x / (m * Real.log x)) ≤
          (((Finset.Icc 1 ⌊x / m⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ Real.sqrt x < (p : ℝ) ∧ p % 4 = 1)).card : ℝ) := by
  obtain ⟨C, _, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 1 zero_lt_one
  let x₀ : ℝ := max (65536 : ℝ) (Real.exp ((4 / 3 : ℝ) * max 4 (4 * C)))
  refine ⟨1 / 8, by norm_num, x₀, le_trans (by norm_num) (le_max_left _ _),
    fun x m hx hm1 hm_le ↦ ?_⟩
  have hx65536 : (65536 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp ((4 / 3 : ℝ) * max 4 (4 * C)) ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  let y : ℝ := x / m
  have hx34_le_y : x ^ (3 / 4 : ℝ) ≤ y := by
    have hmul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [le_div_iff₀ hm_pos]
    exact (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg hx_pos.le _)).trans_eq hmul
  have hy_le_x : y ≤ x := _root_.div_le_self hx_pos.le hm1
  have hlog_ge_max : max 4 (4 * C) ≤ Real.log y := by
    have hlog_x : (4 / 3 : ℝ) * max 4 (4 * C) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
    have hlog_x34 : (3 / 4 : ℝ) * Real.log x = Real.log (x ^ (3 / 4 : ℝ)) := by
      rw [Real.log_rpow hx_pos]
    have hy_log : Real.log (x ^ (3 / 4 : ℝ)) ≤ Real.log y :=
      Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hx34_le_y
    linarith
  have h4_logy : (4 : ℝ) ≤ Real.log y := (le_max_left _ _).trans hlog_ge_max
  have h4C_logy : 4 * C ≤ Real.log y := (le_max_right _ _).trans hlog_ge_max
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hx34_le_y
  have hy3 : 3 ≤ y := by
    have h4exp : Real.exp 4 ≤ y := by
      rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr h4_logy
    have h5exp : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  have hlogy_pos : 0 < Real.log y := by linarith
  have hsw_y := hSW y hy3 4 (by decide) (by simpa using h4_logy) 1 isCoprime_one_left
  have htot4 : ((4 : ℕ).totient : ℝ) = 2 := by
    rw [show (4 : ℕ).totient = 2 by decide]; norm_num
  rw [htot4, Real.rpow_one] at hsw_y
  have hC_err : C * y / Real.log y ≤ y / 4 := by
    rw [div_le_div_iff₀ hlogy_pos (by norm_num)]; nlinarith
  have hθ_lo : y / 4 ≤ Chebyshev.thetaIntMod y 4 1 := by
    linarith [(abs_le.mp hsw_y).1, hC_err]
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_le_one]
  have h16_le_x14 : (16 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h16 : (16 : ℝ) = (65536 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num,
        ← Real.rpow_natCast 16 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16]; exact Real.rpow_le_rpow (by norm_num) hx65536 (by norm_num)
  have hsqrt_le_y : 16 * Real.sqrt x ≤ y := by
    have hmul : x ^ (1 / 4 : ℝ) * Real.sqrt x = x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    calc 16 * Real.sqrt x ≤ x ^ (1 / 4 : ℝ) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right h16_le_x14 (Real.sqrt_nonneg x)
      _ = x ^ (3 / 4 : ℝ) := hmul
      _ ≤ y := hx34_le_y
  have hθ_sqrt : Chebyshev.thetaIntMod (Real.sqrt x) 4 1 ≤ y / 8 := by
    calc Chebyshev.thetaIntMod (Real.sqrt x) 4 1
        ≤ Chebyshev.theta (Real.sqrt x) := thetaIntMod_le_theta (Real.sqrt x) 4 1
      _ ≤ Real.log 4 * Real.sqrt x := Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)
      _ ≤ 2 * Real.sqrt x := mul_le_mul_of_nonneg_right hlog4_le2 (Real.sqrt_nonneg x)
      _ ≤ y / 8 := by linarith
  have hdiff_ge : y / 8 ≤
      Chebyshev.thetaIntMod y 4 1 - Chebyshev.thetaIntMod (Real.sqrt x) 4 1 := by linarith
  let S : Finset ℕ := (Finset.Icc 1 ⌊y⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ Real.sqrt x < (p : ℝ) ∧ p % 4 = 1)
  have hfloor_le : ⌊Real.sqrt x⌋₊ ≤ ⌊y⌋₊ :=
    Nat.floor_mono (by linarith [Real.sqrt_nonneg x])
  have hθ_diff : Chebyshev.thetaIntMod y 4 1 - Chebyshev.thetaIntMod (Real.sqrt x) 4 1 =
      ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def]
    let Ay := (Finset.Ioc 0 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD 4])
    let As := (Finset.Ioc 0 ⌊Real.sqrt x⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD 4])
    have hAs_sub : As ⊆ Ay := Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfloor_le)
    change (∑ p ∈ Ay, Real.log (p : ℝ)) - ∑ p ∈ As, Real.log (p : ℝ) = ∑ p ∈ S, Real.log (p : ℝ)
    rw [← Finset.sum_sdiff_eq_sub hAs_sub]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Ay, As, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    have hmod_iff : ∀ q : ℕ, (q : ℤ) ≡ 1 [ZMOD 4] ↔ q % 4 = 1 := fun q ↦ by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
        Int.natCast_modEq_iff]
      rfl
    constructor
    · rintro ⟨⟨⟨hp0, hpy⟩, hp, hmod⟩, hnot⟩
      have hnot_fl : ¬ p ≤ ⌊Real.sqrt x⌋₊ := fun hle ↦ hnot ⟨⟨hp0, hle⟩, hp, hmod⟩
      have hgt : Real.sqrt x < (p : ℝ) := by
        rwa [Nat.le_floor_iff (Real.sqrt_nonneg x), not_le] at hnot_fl
      exact ⟨⟨hp0, hpy⟩, hp, hgt, (hmod_iff p).mp hmod⟩
    · rintro ⟨⟨hp0, hpy⟩, hp, hgt, hmod⟩
      refine ⟨⟨⟨hp0, hpy⟩, hp, (hmod_iff p).mpr hmod⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ ?_⟩
      exact not_lt_of_ge ((Nat.le_floor_iff (Real.sqrt_nonneg x)).mp hle) hgt
  have hsum_le : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * Real.log x := by
    refine (Finset.sum_le_sum (g := fun _ ↦ Real.log x) fun p hp ↦ ?_).trans (by simp)
    have hp_mem := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.1.pos
    have hpx : (p : ℝ) ≤ x :=
      ((Nat.le_floor_iff hy_pos.le).mp (Finset.mem_Icc.mp hp_mem.1).2).trans hy_le_x
    exact Real.log_le_log hp_pos hpx
  have hdiv : (1 / 8 : ℝ) * (x / (m * Real.log x)) = (y / 8) / Real.log x := by
    dsimp [y]; ring
  rw [hdiv, div_le_iff₀ hlogx_pos]
  linarith

/-! ### Landau's Upper Order Bound -/

private lemma prod_prime_div_sub_one_ratio_le :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ⦃w u : ℝ⦄, 2 ≤ w → w ≤ u →
      (∏ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime,
        ((p : ℝ) / ((p : ℝ) - 1))) ≤ K₀ * (Real.log u / Real.log w) := by
  obtain ⟨C, hC_pos, hmert⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  let E : ℝ := Real.exp Real.eulerMascheroniConstant
  have hE_pos : 0 < E := Real.exp_pos _
  let w₀ : ℝ := max 2 (Real.exp (2 * C / E))
  have hw₀_2 : 2 ≤ w₀ := le_max_left _ _
  have hlogw₀_pos : 0 < Real.log w₀ := Real.log_pos (by linarith)
  let S : ℝ → Finset ℕ := fun t ↦ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime
  let Qprod : ℝ → ℝ := fun t ↦ ∏ p ∈ S t, ((p : ℝ) / ((p : ℝ) - 1))
  let M₀ : ℝ := Qprod w₀
  let K₀ : ℝ := max (max M₀ 3) ((E + C / Real.log 2) * Real.log w₀)
  have hK₀_ge3 : 3 ≤ K₀ := (le_max_right M₀ 3).trans (le_max_left _ _)
  refine ⟨K₀, by linarith, fun w u hw2 hwu ↦ ?_⟩
  have hQ_ge1 : ∀ t : ℝ, 1 ≤ Qprod t := fun t ↦
    Finset.one_le_prod₀ fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      rw [one_le_div (by linarith)]; linarith
  have hQ_mono : ∀ {a b : ℝ}, a ≤ b → Qprod a ≤ Qprod b := fun {a b} hab ↦ by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      fun p hp _ ↦ ?_
    · simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hab)⟩, hp.2⟩
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      rw [div_nonneg_iff]; exact Or.inl ⟨by linarith, by linarith⟩
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      rw [one_le_div (by linarith)]; linarith
  have hSw_sub : S w ⊆ S u := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hwu)⟩, hp.2⟩
  have hprod_eq : (∏ p ∈ S u \ S w, ((p : ℝ) / ((p : ℝ) - 1))) = Qprod u / Qprod w := by
    have hprod_split : Qprod u = (∏ p ∈ S u \ S w, ((p : ℝ) / ((p : ℝ) - 1))) * Qprod w :=
      (Finset.prod_sdiff hSw_sub).symm
    have hQw_pos : 0 < Qprod w := lt_of_lt_of_le zero_lt_one (hQ_ge1 w)
    rw [hprod_split, mul_div_cancel_right₀ _ hQw_pos.ne']
  rw [hprod_eq]
  have hQ_upper : ∀ t : ℝ, 2 ≤ t → Qprod t ≤ (E + C / Real.log t) * Real.log t := fun t ht2 ↦ by
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hm := (abs_le.mp (hmert t ht2)).2
    rw [← div_le_iff₀ hlogt]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogu_ge_w : Real.log w ≤ Real.log u := Real.log_le_log (by linarith) hwu
  have hratio_ge1 : 1 ≤ Real.log u / Real.log w := (one_le_div hlogw_pos).mpr hlogu_ge_w
  rcases le_or_gt w w₀ with hww₀ | hw₀w
  · rcases le_or_gt u w₀ with huw₀ | _
    · have h1 : Qprod u / Qprod w ≤ Qprod u :=
        _root_.div_le_self (lt_of_lt_of_le zero_lt_one (hQ_ge1 u)).le (hQ_ge1 w)
      have h2 : Qprod u ≤ M₀ := hQ_mono huw₀
      calc Qprod u / Qprod w ≤ M₀ := h1.trans h2
        _ ≤ M₀ * (Real.log u / Real.log w) :=
            le_mul_of_one_le_right (lt_of_lt_of_le zero_lt_one (hQ_ge1 w₀)).le hratio_ge1
        _ ≤ K₀ * (Real.log u / Real.log w) := by
            gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
    · have h1 : Qprod u / Qprod w ≤ Qprod u :=
        _root_.div_le_self (lt_of_lt_of_le zero_lt_one (hQ_ge1 u)).le (hQ_ge1 w)
      have h2 : Qprod u ≤ (E + C / Real.log u) * Real.log u := hQ_upper u (hw2.trans hwu)
      have h3 : E + C / Real.log u ≤ E + C / Real.log 2 := by
        gcongr; exact hw2.trans hwu
      have h4 : (E + C / Real.log 2) * Real.log u ≤
          ((E + C / Real.log 2) * Real.log w₀) * (Real.log u / Real.log w) := by
        have hlogw_le : Real.log w ≤ Real.log w₀ := Real.log_le_log (by linarith) hww₀
        calc (E + C / Real.log 2) * Real.log u
            = ((E + C / Real.log 2) * Real.log w) * (Real.log u / Real.log w) := by
              field_simp [hlogw_pos.ne']
          _ ≤ ((E + C / Real.log 2) * Real.log w₀) * (Real.log u / Real.log w) := by gcongr
      calc Qprod u / Qprod w ≤ (E + C / Real.log u) * Real.log u := h1.trans h2
        _ ≤ (E + C / Real.log 2) * Real.log u := by
            gcongr; exact (hlogw_pos.trans_le hlogu_ge_w).le
        _ ≤ ((E + C / Real.log 2) * Real.log w₀) * (Real.log u / Real.log w) := h4
        _ ≤ K₀ * (Real.log u / Real.log w) := by gcongr; exact le_max_right _ _
  · have hlogw_ge : 2 * C / E ≤ Real.log w := by
      have h1 : Real.exp (2 * C / E) ≤ w₀ := le_max_right _ _
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (h1.trans hw₀w.le)
    have hC_logw : C / Real.log w ≤ E / 2 := by
      rw [div_le_iff₀ hlogw_pos]
      have := mul_le_mul_of_nonneg_left hlogw_ge (by positivity : 0 ≤ E / 2)
      linarith [show (E / 2) * (2 * C / E) = C by field_simp [hE_pos.ne']]
    have hC_logu : C / Real.log u ≤ E / 2 :=
      (div_le_div_of_nonneg_left hC_pos.le hlogw_pos hlogu_ge_w).trans hC_logw
    have hQw_lo : (E / 2) * Real.log w ≤ Qprod w := by
      have hm := (abs_le.mp (hmert w hw2)).1
      rw [← le_div_iff₀ hlogw_pos]; linarith
    have hQu_hi : Qprod u ≤ (3 * E / 2) * Real.log u := by
      have h1 := hQ_upper u (hw2.trans hwu)
      have h2 : E + C / Real.log u ≤ 3 * E / 2 := by linarith
      calc Qprod u ≤ (E + C / Real.log u) * Real.log u := h1
        _ ≤ (3 * E / 2) * Real.log u := by gcongr; exact (hlogw_pos.trans_le hlogu_ge_w).le
    have hQw_lo_pos : 0 < (E / 2) * Real.log w := by positivity
    have hQu_nn : 0 ≤ (3 * E / 2) * Real.log u :=
      mul_nonneg (by positivity) (hlogw_pos.trans_le hlogu_ge_w).le
    calc Qprod u / Qprod w
        ≤ ((3 * E / 2) * Real.log u) / ((E / 2) * Real.log w) :=
          div_le_div₀ hQu_nn hQu_hi hQw_lo_pos hQw_lo
      _ = 3 * (Real.log u / Real.log w) := by field_simp [hE_pos.ne', hlogw_pos.ne']
      _ ≤ K₀ * (Real.log u / Real.log w) := by gcongr

private lemma exists_isOneSidedSieveDimension_inv :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ P : ℕ, Nat.IsOneSidedSieveDimension P (fun k ↦ (k : ℝ)⁻¹) 1 K := by
  obtain ⟨K₀, hK₀, hratio⟩ := prod_prime_div_sub_one_ratio_le
  refine ⟨2 * K₀, by linarith, fun P ↦ ?_⟩
  rw [Nat.isOneSidedSieveDimension_iff]
  refine ⟨zero_lt_one, by linarith, ⟨by simp, fun a b _ _ _ ↦ by push_cast; rw [mul_inv]⟩,
    fun p hp ↦ ?_, fun w u hw2 hwu ↦ ?_⟩
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
  · rw [Real.rpow_one]
    let F := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < u)
    let Feq := F.filter (fun p : ℕ ↦ (p : ℝ) = w)
    let Fgt := F.filter (fun p : ℕ ↦ ¬ (p : ℝ) = w)
    have hsplit : (∏ p ∈ F, (1 - (p : ℝ)⁻¹)⁻¹) =
        (∏ p ∈ Feq, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Fgt, (1 - (p : ℝ)⁻¹)⁻¹) :=
      (Finset.prod_filter_mul_prod_filter_not F (fun p : ℕ ↦ (p : ℝ) = w)
        (fun p ↦ (1 - (p : ℝ)⁻¹)⁻¹)).symm
    have hFeq_le : (∏ p ∈ Feq, (1 - (p : ℝ)⁻¹)⁻¹) ≤ 2 := by
      rcases Feq.eq_empty_or_nonempty with hemp | ⟨p, hp⟩
      · rw [hemp, Finset.prod_empty]; norm_num
      · have hcard1 : Feq.card ≤ 1 := Finset.card_le_one.mpr fun p₁ h₁ p₂ h₂ ↦
          Nat.cast_injective
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        have hsing : Feq = {p} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hp, fun q hq ↦ Finset.card_le_one.mp hcard1 q hq p hp⟩
        rw [hsing, Finset.prod_singleton]
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
        rw [inv_le_comm₀ hpos zero_lt_two]
        have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
        linarith
    have hFgt_sub : Fgt ⊆
        (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime :=
      fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpF, hne⟩
        rcases Finset.mem_filter.mp hpF with ⟨hpP, hwp, hpu⟩
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpP
        have hlt : w < (p : ℝ) := lt_of_le_of_ne hwp (Ne.symm hne)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le,
          Nat.le_floor hpu.le⟩, hp_prime⟩, fun hmem ↦ ?_⟩
        have hpw : p ≤ ⌊w⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
        linarith [(Nat.le_floor_iff (by linarith)).mp hpw]
    have hFgt_eq : (∏ p ∈ Fgt, (1 - (p : ℝ)⁻¹)⁻¹) =
        ∏ p ∈ Fgt, ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      field_simp
    have hFgt_le : (∏ p ∈ Fgt, (1 - (p : ℝ)⁻¹)⁻¹) ≤ K₀ * (Real.log u / Real.log w) := by
      rw [hFgt_eq]
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ hFgt_sub (fun p hp ↦ ?_)
        (fun p hp _ ↦ ?_)).trans (hratio hw2 hwu)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).two_le
        rw [div_nonneg_iff]; exact Or.inl ⟨by linarith, by linarith⟩
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        rw [one_le_div (by linarith)]; linarith
    have hFgt_nn : 0 ≤ ∏ p ∈ Fgt, (1 - (p : ℝ)⁻¹)⁻¹ :=
      Finset.prod_nonneg fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).two_le
        exact inv_nonneg.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))).le
    calc (∏ p ∈ F, (1 - (p : ℝ)⁻¹)⁻¹)
        = (∏ p ∈ Feq, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Fgt, (1 - (p : ℝ)⁻¹)⁻¹) := hsplit
      _ ≤ 2 * (K₀ * (Real.log u / Real.log w)) := mul_le_mul hFeq_le hFgt_le hFgt_nn (by norm_num)
      _ = (2 * K₀) * (Real.log u / Real.log w) := by ring

private lemma sum_Ioc_inv_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Ioc M N, (1 / (k : ℝ) ^ 2)) ≤ 1 / (M : ℝ) := by
  by_cases hMN : M ≤ N
  · have htel : (∑ k ∈ Finset.Ioc M N, (1 / (k : ℝ) ^ 2)) ≤ 1 / (M : ℝ) - 1 / (N : ℝ) := by
      induction N, hMN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ioc_succ_top (by omega)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hsub : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
              1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
          rw [hsub]
          refine one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) ?_
          push_cast; nlinarith
        linarith
    linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma rpow_nine_tenths_le_div_sqrt_log {x : ℝ} (hx : 2 ≤ x) :
    x ^ (9 / 10 : ℝ) ≤ Real.sqrt 5 * (x / Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx_pos
  have hlog_le : Real.log x ≤ 5 * (x ^ (1 / 10 : ℝ)) ^ 2 := by
    have hlog_rpow : Real.log x = 5 * Real.log (x ^ (1 / 5 : ℝ)) := by
      rw [Real.log_rpow hx_pos]; ring
    have hx15_pos : 0 < x ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hle1 : Real.log (x ^ (1 / 5 : ℝ)) ≤ x ^ (1 / 5 : ℝ) :=
      (Real.log_le_sub_one_of_pos hx15_pos).trans (by linarith)
    have hsq : (x ^ (1 / 10 : ℝ)) ^ 2 = x ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hsq, hlog_rpow]; linarith
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt 5 * x ^ (1 / 10 : ℝ) := by
    calc Real.sqrt (Real.log x)
        ≤ Real.sqrt (5 * (x ^ (1 / 10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt 5 * Real.sqrt ((x ^ (1 / 10 : ℝ)) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 5 * x ^ (1 / 10 : ℝ) := by
          rw [Real.sqrt_sq (Real.rpow_nonneg hx_pos.le _)]
  have hmul : x ^ (9 / 10 : ℝ) * Real.sqrt (Real.log x) ≤ Real.sqrt 5 * x := by
    calc x ^ (9 / 10 : ℝ) * Real.sqrt (Real.log x)
        ≤ x ^ (9 / 10 : ℝ) * (Real.sqrt 5 * x ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hx_pos.le _)
      _ = Real.sqrt 5 * (x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ)) := by ring
      _ = Real.sqrt 5 * x := by rw [← Real.rpow_add hx_pos]; norm_num
  rw [← mul_div_assoc, le_div_iff₀ hsqrt_log_pos]
  exact hmul

private lemma card_filter_Icc_dvd_eq {N k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 N).filter (fun m ↦ k ∣ m)).card = N / k := by
  have heq : (Finset.Icc 1 N).filter (fun m ↦ k ∣ m) =
      (Finset.Icc 1 (N / k)).image (k * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, j, rfl⟩
      refine ⟨j, ⟨?_, (Nat.le_div_iff_mul_le hk).mpr (by linarith)⟩, rfl⟩
      by_contra hj0
      have : j = 0 := by omega
      subst this; omega
    · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk hj1, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hjN⟩, dvd_mul_right k j⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma abs_card_filter_dvd_sub_le {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 1 ≤ k) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter (fun m ↦ k ∣ m)).card : ℝ) - (k : ℝ)⁻¹ * X| ≤ 1 := by
  rw [card_filter_Icc_dvd_eq hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((⌊X⌋₊ / k : ℕ) : ℝ) ≤ (k : ℝ)⁻¹ * X := by
    rw [inv_mul_eq_div, le_div_iff₀ hk_pos]
    have hnat : ((⌊X⌋₊ / k * k : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) :=
      by exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ k
    rw [Nat.cast_mul] at hnat
    exact hnat.trans (Nat.floor_le hX)
  have h2 : (k : ℝ)⁻¹ * X < ((⌊X⌋₊ / k : ℕ) : ℝ) + 1 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hk_pos]
    have hlt_nat : ⌊X⌋₊ + 1 ≤ (⌊X⌋₊ / k + 1) * k := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ ⌊X⌋₊ hk
    have hlt_real : ((⌊X⌋₊ : ℝ) + 1) ≤ (((⌊X⌋₊ / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
      exact_mod_cast hlt_nat
    linarith [Nat.lt_floor_add_one X]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma decomp_isSumTwoSquares_of_mem_Icc {Pz : Finset ℕ}
    (hPz_prime : ∀ p ∈ Pz, p.Prime) (hPz_mod : ∀ p ∈ Pz, p % 4 = 3)
    {x : ℝ} (hx_pos : 0 ≤ x) {n : ℕ}
    (hn : n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares) :
    let d := ∏ p ∈ Pz, p ^ (n.factorization p / 2)
    let m := n / d ^ 2
    1 ≤ d ∧ d ^ 2 ∣ n ∧ 1 ≤ m ∧ d ^ 2 * m = n ∧ Nat.Coprime m (∏ p ∈ Pz, p) ∧
      d ≤ ⌊x⌋₊ ∧ (m : ℝ) ≤ x / (d : ℝ) ^ 2 := by
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hn_sum⟩
  rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnx⟩
  have hn0 : n ≠ 0 := by omega
  let d : ℕ := ∏ p ∈ Pz, p ^ (n.factorization p / 2)
  let m : ℕ := n / d ^ 2
  have hd_pos : 1 ≤ d := Finset.prod_pos fun p hp ↦ pow_pos (hPz_prime p hp).pos _
  have heven_eq : ∀ p ∈ Pz, 2 * (n.factorization p / 2) = n.factorization p := fun p hp ↦ by
    by_cases hpf : p ∈ n.primeFactors
    · obtain ⟨k, hk⟩ := isSumTwoSquares_iff_factorization.mp hn_sum p hpf (hPz_mod p hp)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd fun hdn ↦
        hpf (Nat.mem_primeFactors.mpr ⟨hPz_prime p hp, hdn, hn0⟩)]
  have hdsq_eq : d ^ 2 = ∏ p ∈ Pz, p ^ n.factorization p := by
    dsimp [d]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← pow_mul, mul_comm (n.factorization p / 2) 2, heven_eq p hp]
  have hdvd : d ^ 2 ∣ n := by
    rw [hdsq_eq]
    have hinter : (∏ p ∈ Pz, p ^ n.factorization p) =
        ∏ p ∈ Pz ∩ n.primeFactors, p ^ n.factorization p := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot ↦ ?_
      have hnpf : p ∉ n.primeFactors := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
      have hfz : n.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdn ↦
          hnpf (Nat.mem_primeFactors.mpr ⟨hPz_prime p hp, hdn, hn0⟩)
      rw [hfz, pow_zero]
    rw [hinter]
    calc (∏ p ∈ Pz ∩ n.primeFactors, p ^ n.factorization p)
        ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
      _ = n := Nat.prod_factorization_pow_eq_self hn0
  have hmul : d ^ 2 * m = n := Nat.mul_div_cancel' hdvd
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hm0, mul_zero] at hmul
    exact hn0 hmul.symm
  have hcop : Nat.Coprime m (∏ p ∈ Pz, p) := Nat.coprime_of_dvd fun q hq hqm hqP ↦ by
    obtain ⟨p, hpPz, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqP
    have hq_eq : q = p := (((hPz_prime p hpPz).dvd_iff_eq hq.ne_one).mp hqp).symm
    have hqPz : q ∈ Pz := hq_eq ▸ hpPz
    have hqpow : q ^ n.factorization q ∣ d ^ 2 := by
      rw [hdsq_eq]; exact Finset.dvd_prod_of_mem (fun r ↦ r ^ n.factorization r) hqPz
    have hqsucc : q ^ (n.factorization q + 1) ∣ d ^ 2 * m := by
      rw [pow_succ]; exact mul_dvd_mul hqpow hqm
    rw [hmul] at hqsucc
    have hle := (hq.pow_dvd_iff_le_factorization hn0).mp hqsucc
    omega
  have hd_le : d ≤ ⌊x⌋₊ := by
    have hd_le_sq : d ≤ d ^ 2 := by nlinarith
    have hsq_le_n : d ^ 2 ≤ n := Nat.le_of_dvd hn1 hdvd
    exact (hd_le_sq.trans hsq_le_n).trans hnx
  have hm_le : (m : ℝ) ≤ x / (d : ℝ) ^ 2 := by
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx_pos)
    have hmulR : (d : ℝ) ^ 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast hmul
    rw [le_div_iff₀ (sq_pos_of_pos hd_posR), mul_comm]; linarith
  exact ⟨hd_pos, hdvd, hm1, hmul, hcop, hd_le, hm_le⟩

private lemma card_large_square_twoSquares_le {Pz : Finset ℕ}
    (hPz_prime : ∀ p ∈ Pz, p.Prime) (hPz_mod : ∀ p ∈ Pz, p % 4 = 3)
    {x : ℝ} (hx2 : 2 ≤ x) (hx10 : (16 : ℝ) ≤ x ^ (1 / 10 : ℝ)) :
    let dOf : ℕ → ℕ := fun n ↦ ∏ p ∈ Pz, p ^ (n.factorization p / 2)
    let Shi := ((Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares).filter
      (fun n ↦ x ^ (1 / 10 : ℝ) < (dOf n : ℝ))
    (Shi.card : ℝ) ≤ (2 * Real.sqrt 5) * (x / Real.sqrt (Real.log x)) := by
  intro dOf Shi
  have hx_pos : 0 < x := by linarith
  let mOf : ℕ → ℕ := fun n ↦ n / (dOf n) ^ 2
  let Thi := (Finset.Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x⌋₊).sigma
    (fun d ↦ Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊)
  have hShi_le : Shi.card ≤ Thi.card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ ⟨dOf n, mOf n⟩) (fun n hn ↦ ?_)
      (fun n₁ h₁ n₂ h₂ heq ↦ ?_)
    · rcases Finset.mem_filter.mp hn with ⟨hn_mem, hgt⟩
      obtain ⟨_, _, hm1, _, _, hd_le, hm_le⟩ :=
        decomp_isSumTwoSquares_of_mem_Icc hPz_prime hPz_mod hx_pos.le hn_mem
      have hfl_lt : ⌊x ^ (1 / 10 : ℝ)⌋₊ < dOf n :=
        (Nat.floor_lt (Real.rpow_nonneg hx_pos.le _)).mpr hgt
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hfl_lt, hd_le⟩, Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm_le⟩⟩)
    · dsimp only at heq
      have hd_eq : dOf n₁ = dOf n₂ := congrArg Sigma.fst heq
      have hm_eq : mOf n₁ = mOf n₂ := congrArg Sigma.snd heq
      have h_eq : dOf n₁ ^ 2 * mOf n₁ = dOf n₂ ^ 2 * mOf n₂ := by rw [hd_eq, hm_eq]
      dsimp only [dOf, mOf] at h_eq
      have hmul1 := (decomp_isSumTwoSquares_of_mem_Icc hPz_prime hPz_mod hx_pos.le
        (Finset.mem_filter.mp h₁).1).2.2.2.1
      have hmul2 := (decomp_isSumTwoSquares_of_mem_Icc hPz_prime hPz_mod hx_pos.le
        (Finset.mem_filter.mp h₂).1).2.2.2.1
      rw [← hmul1, ← hmul2, h_eq]
  have hfl110_ge1 : 1 ≤ ⌊x ^ (1 / 10 : ℝ)⌋₊ := Nat.le_floor (by linarith)
  have hThi_card : (Thi.card : ℝ) ≤
      x * ∑ d ∈ Finset.Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x⌋₊, (1 / (d : ℝ) ^ 2) := by
    dsimp [Thi]
    rw [Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    calc (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) ≤ x / (d : ℝ) ^ 2 :=
          Nat.floor_le (div_nonneg hx_pos.le (sq_nonneg _))
      _ = x * (1 / (d : ℝ) ^ 2) := by ring
  have hinv_fl : 1 / (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ 2 / x ^ (1 / 10 : ℝ) := by
    have hfl_pos : (0 : ℝ) < (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl110_ge1
    have hfl_ge1 : (1 : ℝ) ≤ (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl110_ge1
    have hlt := Nat.lt_floor_add_one (x ^ (1 / 10 : ℝ))
    have hx_le_2fl : x ^ (1 / 10 : ℝ) ≤ 2 * (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by linarith
    calc 1 / (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ)
        = 2 / (2 * (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ)) := by field_simp [hfl_pos.ne']
      _ ≤ 2 / x ^ (1 / 10 : ℝ) := div_le_div_of_nonneg_left zero_le_two (by positivity) hx_le_2fl
  have h910 : x * (2 / x ^ (1 / 10 : ℝ)) = 2 * x ^ (9 / 10 : ℝ) := by
    have hx10_ne : x ^ (1 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    conv_lhs => lhs; rw [show x = x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) by
      rw [← Real.rpow_add hx_pos]; norm_num]
    field_simp [hx10_ne]
  calc (Shi.card : ℝ)
      ≤ (Thi.card : ℝ) := by exact_mod_cast hShi_le
    _ ≤ x * ∑ d ∈ Finset.Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x⌋₊, (1 / (d : ℝ) ^ 2) := hThi_card
    _ ≤ x * (1 / (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hfl110_ge1) hx_pos.le
    _ ≤ x * (2 / x ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hinv_fl hx_pos.le
    _ = 2 * x ^ (9 / 10 : ℝ) := h910
    _ ≤ (2 * Real.sqrt 5) * (x / Real.sqrt (Real.log x)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_nine_tenths_le_div_sqrt_log hx2) zero_le_two

private lemma prod_one_sub_inv_mod_four_three_le {Cp x : ℝ} (hx2 : 2 ≤ x)
    (hp_bd : (1 / 2 : ℝ) * Real.log (Real.log (x ^ (1 / 40 : ℝ))) - Cp ≤
      ∑ p ∈ Nat.primesMod 4 3 (x ^ (1 / 40 : ℝ)), (1 / (p : ℝ))) :
    let Pz := (Nat.primesMod 4 3 (x ^ (1 / 40 : ℝ))).filter
      (fun p : ℕ ↦ (p : ℝ) < x ^ (1 / 40 : ℝ))
    (∏ p ∈ Pz, (1 - (p : ℝ)⁻¹)) ≤
      Real.sqrt 40 * Real.exp (Cp + 1) / Real.sqrt (Real.log x) := by
  intro Pz
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let z : ℝ := x ^ (1 / 40 : ℝ)
  have hPz_prime : ∀ p ∈ Pz, p.Prime := fun p hp ↦
    (Nat.mem_primesMod_iff.mp (Finset.mem_filter.mp hp).1).1
  have hexp_prod : (∏ p ∈ Pz, (1 - (p : ℝ)⁻¹)) ≤ Real.exp (-∑ p ∈ Pz, (p : ℝ)⁻¹) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ ?_
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPz_prime p hp).two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    · rw [sub_eq_neg_add]
      exact Real.add_one_le_exp (-(p : ℝ)⁻¹)
  have hdiff_one : (∑ p ∈ Nat.primesMod 4 3 z, (1 / (p : ℝ))) - (∑ p ∈ Pz, (p : ℝ)⁻¹) ≤ 1 := by
    have hsub : Pz ⊆ Nat.primesMod 4 3 z := Finset.filter_subset _ _
    have hsdiff : (Nat.primesMod 4 3 z \ Pz).card ≤ 1 := Finset.card_le_one.mpr fun p₁ h₁ p₂ h₂ ↦ by
      have hp₁ := Finset.mem_sdiff.mp h₁
      have hp₂ := Finset.mem_sdiff.mp h₂
      have heq1 : (p₁ : ℝ) = z := le_antisymm (Nat.mem_primesMod_iff.mp hp₁.1).2.1
        (not_lt.mp fun hlt ↦ hp₁.2 (Finset.mem_filter.mpr ⟨hp₁.1, hlt⟩))
      have heq2 : (p₂ : ℝ) = z := le_antisymm (Nat.mem_primesMod_iff.mp hp₂.1).2.1
        (not_lt.mp fun hlt ↦ hp₂.2 (Finset.mem_filter.mpr ⟨hp₂.1, hlt⟩))
      exact Nat.cast_injective (heq1.trans heq2.symm)
    have h_eq : ∑ p ∈ Pz, (p : ℝ)⁻¹ = ∑ p ∈ Pz, (1 / (p : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [one_div]
    have hsum_split := Finset.sum_sdiff hsub (f := fun p : ℕ ↦ (1 / (p : ℝ)))
    have hsing : ∑ p ∈ Nat.primesMod 4 3 z \ Pz, (1 / (p : ℝ)) ≤ 1 := by
      rcases (Nat.primesMod 4 3 z \ Pz).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
      · rw [hemp, Finset.sum_empty]; norm_num
      · have hsing' : Nat.primesMod 4 3 z \ Pz = {p} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hp, fun q hq ↦ Finset.card_le_one.mp hsdiff q hq p hp⟩
        rw [hsing', Finset.sum_singleton]
        have hp_prime := (Nat.mem_primesMod_iff.mp (Finset.mem_sdiff.mp hp).1).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        exact (one_div_le_one_div_of_le zero_lt_two hp2).trans (by norm_num)
    linarith
  have hsum_lo : (1 / 2 : ℝ) * Real.log (Real.log z) - Cp - 1 ≤ ∑ p ∈ Pz, (p : ℝ)⁻¹ := by
    linarith
  have hlogz : Real.log z = (1 / 40 : ℝ) * Real.log x := by
    dsimp [z]; rw [Real.log_rpow hx_pos]
  have hllz : Real.log (Real.log z) = Real.log (Real.log x) - Real.log 40 := by
    rw [hlogz, one_div, inv_mul_eq_div, Real.log_div hlogx_pos.ne' (by norm_num)]
  have hpow_exp : -(∑ p ∈ Pz, (p : ℝ)⁻¹) ≤
      -(1 / 2 : ℝ) * Real.log (Real.log x) + ((1 / 2 : ℝ) * Real.log 40 + Cp + 1) := by
    rw [hllz] at hsum_lo; linarith
  have hexp_log_sqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (Real.log x)) =
      (Real.sqrt (Real.log x))⁻¹ := by
    rw [mul_comm, ← Real.rpow_def_of_pos hlogx_pos, Real.rpow_neg hlogx_pos.le, Real.sqrt_eq_rpow]
  have hexp_log_40 : Real.exp ((1 / 2 : ℝ) * Real.log 40) = Real.sqrt 40 := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 40), Real.sqrt_eq_rpow]
  calc (∏ p ∈ Pz, (1 - (p : ℝ)⁻¹))
      ≤ Real.exp (-∑ p ∈ Pz, (p : ℝ)⁻¹) := hexp_prod
    _ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (Real.log x) +
          ((1 / 2 : ℝ) * Real.log 40 + Cp + 1)) := Real.exp_le_exp.mpr hpow_exp
    _ = Real.exp (-(1 / 2 : ℝ) * Real.log (Real.log x)) *
          (Real.exp ((1 / 2 : ℝ) * Real.log 40) * Real.exp (Cp + 1)) := by
        rw [show -(1 / 2 : ℝ) * Real.log (Real.log x) + ((1 / 2 : ℝ) * Real.log 40 + Cp + 1) =
            -(1 / 2 : ℝ) * Real.log (Real.log x) + ((1 / 2 : ℝ) * Real.log 40 + (Cp + 1)) by ring,
          Real.exp_add, Real.exp_add]
    _ = (Real.sqrt (Real.log x))⁻¹ * (Real.sqrt 40 * Real.exp (Cp + 1)) := by
        rw [hexp_log_sqrt, hexp_log_40]
    _ = Real.sqrt 40 * Real.exp (Cp + 1) / Real.sqrt (Real.log x) := by
        rw [div_eq_mul_inv, mul_comm]

private lemma card_sifted_twoSquares_le {K Cp x : ℝ}
    (hx2 : 2 ≤ x) (hz2 : 2 ≤ x ^ (1 / 40 : ℝ))
    (hdim : Nat.IsOneSidedSieveDimension
      (∏ p ∈ (Nat.primesMod 4 3 (x ^ (1 / 40 : ℝ))).filter
        (fun p : ℕ ↦ (p : ℝ) < x ^ (1 / 40 : ℝ)), p)
      (fun k ↦ (k : ℝ)⁻¹) 1 K)
    (hp_bd : (1 / 2 : ℝ) * Real.log (Real.log (x ^ (1 / 40 : ℝ))) - Cp ≤
      ∑ p ∈ Nat.primesMod 4 3 (x ^ (1 / 40 : ℝ)), (1 / (p : ℝ))) :
    let Pz := (Nat.primesMod 4 3 (x ^ (1 / 40 : ℝ))).filter
      (fun p : ℕ ↦ (p : ℝ) < x ^ (1 / 40 : ℝ))
    let dOf : ℕ → ℕ := fun n ↦ ∏ p ∈ Pz, p ^ (n.factorization p / 2)
    let Slo := ((Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares).filter
      (fun n ↦ (dOf n : ℝ) ≤ x ^ (1 / 10 : ℝ))
    (Slo.card : ℝ) ≤
      (2 * (1 + Real.exp (-1) * K ^ 10) * (Real.sqrt 40 * Real.exp (Cp + 1)) + Real.sqrt 5) *
        (x / Real.sqrt (Real.log x)) := by
  intro Pz dOf Slo
  have hx_pos : 0 < x := by linarith
  let z : ℝ := x ^ (1 / 40 : ℝ)
  let D : ℝ := z ^ (10 : ℝ)
  have hD_eq : D = x ^ (1 / 4 : ℝ) := by
    dsimp [D, z]; rw [← Real.rpow_mul hx_pos.le]; norm_num
  let P : ℕ := ∏ p ∈ Pz, p
  have hPz_prime : ∀ p ∈ Pz, p.Prime := fun p hp ↦
    (Nat.mem_primesMod_iff.mp (Finset.mem_filter.mp hp).1).1
  have hPz_mod : ∀ p ∈ Pz, p % 4 = 3 := fun p hp ↦ by
    have hp' := (Finset.mem_filter.mp hp).1
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, primesMod_four_eq_filter_Icc (by decide)] at hp'
    exact (Finset.mem_filter.mp hp').2.2
  have hP_sq : Squarefree P :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hPz_prime p hp) (hPz_prime q hq)).mpr hpq))
      (fun p hp ↦ (hPz_prime p hp).squarefree)
  have hP_pf : P.primeFactors = Pz := Nat.primeFactors_prod hPz_prime
  have hP_pz : ∀ p ∈ P.primeFactors, (p : ℝ) < z := fun p hp ↦ by
    rw [hP_pf] at hp; exact (Finset.mem_filter.mp hp).2
  let mOf : ℕ → ℕ := fun n ↦ n / (dOf n) ^ 2
  let Tlo := (Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊).sigma
    (fun d ↦ (Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊).filter (fun m ↦ Nat.Coprime m P))
  have hSlo_le : Slo.card ≤ Tlo.card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ ⟨dOf n, mOf n⟩) (fun n hn ↦ ?_)
      (fun n₁ h₁ n₂ h₂ heq ↦ ?_)
    · rcases Finset.mem_filter.mp hn with ⟨hn_mem, hle⟩
      obtain ⟨hd1, _, hm1, _, hcop, _, hm_le⟩ :=
        decomp_isSumTwoSquares_of_mem_Icc hPz_prime hPz_mod hx_pos.le hn_mem
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm_le⟩, hcop⟩⟩)
    · dsimp only at heq
      have hd_eq : dOf n₁ = dOf n₂ := congrArg Sigma.fst heq
      have hm_eq : mOf n₁ = mOf n₂ := congrArg Sigma.snd heq
      have h_eq : dOf n₁ ^ 2 * mOf n₁ = dOf n₂ ^ 2 * mOf n₂ := by rw [hd_eq, hm_eq]
      dsimp only [dOf, mOf] at h_eq
      have hmul1 := (decomp_isSumTwoSquares_of_mem_Icc hPz_prime hPz_mod hx_pos.le
        (Finset.mem_filter.mp h₁).1).2.2.2.1
      have hmul2 := (decomp_isSumTwoSquares_of_mem_Icc hPz_prime hPz_mod hx_pos.le
        (Finset.mem_filter.mp h₂).1).2.2.2.1
      rw [← hmul1, ← hmul2, h_eq]
  have hrem_card : ((P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D)).card : ℝ) ≤ D := by
    have hsub : P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D) ⊆ Finset.Icc 1 ⌊D⌋₊ := fun k hk ↦ by
      rcases Finset.mem_filter.mp hk with ⟨hkP, hkD⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hkP, Nat.le_floor hkD⟩
    calc ((P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D)).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊D⌋₊ : ℝ) := by simp
      _ ≤ D := Nat.floor_le (by rw [hD_eq]; positivity)
  have hSlo_bd_d : ∀ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊,
      (((Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊).filter (fun m ↦ Nat.Coprime m P)).card : ℝ) ≤
        (x / (d : ℝ) ^ 2) * (1 + Real.exp (-1) * K ^ 10) *
          (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) + D := fun d _ ↦ by
    have hX_nn : 0 ≤ x / (d : ℝ) ^ 2 := div_nonneg hx_pos.le (sq_nonneg _)
    have hsieve := Finset.siftedSum_Icc_le_betaSieve_upper hP_sq (N := ⌊x / (d : ℝ) ^ 2⌋₊)
      (a := fun _ ↦ (1 : ℝ)) (g := fun k ↦ (k : ℝ)⁻¹)
      (fun _ _ ↦ zero_le_one) hX_nn hdim hz2 hP_pz (by norm_num) (rfl : z ^ (10 : ℝ) = D)
    have hlhs : (((Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊).filter (fun m ↦ Nat.Coprime m P)).card : ℝ) =
        (Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊).siftedSum (fun _ ↦ 1) (Nat.gcd · P) := by
      rw [Finset.siftedSum_one]
    have hrem_sum : ∑ k ∈ P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D),
        |(∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊ with k ∣ m, (1 : ℝ)) -
          (k : ℝ)⁻¹ * (x / (d : ℝ) ^ 2)| ≤ D := by
      calc ∑ k ∈ P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D),
            |(∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊ with k ∣ m, (1 : ℝ)) -
              (k : ℝ)⁻¹ * (x / (d : ℝ) ^ 2)|
          ≤ ∑ _k ∈ P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1
            simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
              abs_card_filter_dvd_sub_le hX_nn hk1
        _ = ((P.divisors.filter (fun k : ℕ ↦ (k : ℝ) ≤ D)).card : ℝ) := by simp
        _ ≤ D := hrem_card
    rw [show (9 : ℝ) * 1 - 10 = -1 by norm_num, ← hlhs] at hsieve
    linarith
  have hTlo_sum : (Tlo.card : ℝ) ≤
      (1 + Real.exp (-1) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) * x *
        (∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊, (1 / (d : ℝ) ^ 2)) +
      (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) * D := by
    dsimp [Tlo]; rw [Finset.card_sigma, Nat.cast_sum]
    calc ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊,
          (((Finset.Icc 1 ⌊x / (d : ℝ) ^ 2⌋₊).filter (fun m ↦ Nat.Coprime m P)).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊,
            ((x / (d : ℝ) ^ 2) * (1 + Real.exp (-1) * K ^ 10) *
              (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) + D) :=
          Finset.sum_le_sum hSlo_bd_d
      _ = (1 + Real.exp (-1) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) * x *
            (∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊, (1 / (d : ℝ) ^ 2)) +
            (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) * D := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
          congr 1; refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hprod_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by linarith))
      linarith
  have hprod_le : (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) ≤
      Real.sqrt 40 * Real.exp (Cp + 1) / Real.sqrt (Real.log x) := by
    rw [hP_pf]; exact prod_one_sub_inv_mod_four_three_le hx2 hp_bd
  have hmain_part :
      (1 + Real.exp (-1) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) * x *
        (∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊, (1 / (d : ℝ) ^ 2)) ≤
      (2 * (1 + Real.exp (-1) * K ^ 10) * (Real.sqrt 40 * Real.exp (Cp + 1))) *
        (x / Real.sqrt (Real.log x)) := by
    calc (1 + Real.exp (-1) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) * x *
          (∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 10 : ℝ)⌋₊, (1 / (d : ℝ) ^ 2))
        ≤ (1 + Real.exp (-1) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - (p : ℝ)⁻¹)) * x * 2 :=
          mul_le_mul_of_nonneg_left (Nat.sum_inv_sq_Icc_le_two _) (by positivity)
      _ ≤ (1 + Real.exp (-1) * K ^ 10) *
            (Real.sqrt 40 * Real.exp (Cp + 1) / Real.sqrt (Real.log x)) * x * 2 := by gcongr
      _ = (2 * (1 + Real.exp (-1) * K ^ 10) * (Real.sqrt 40 * Real.exp (Cp + 1))) *
            (x / Real.sqrt (Real.log x)) := by ring
  have herr_part : (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) * D ≤ Real.sqrt 5 * (x / Real.sqrt (Real.log x)) := by
    have hfl_le : (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
    calc (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) * D
        ≤ x ^ (1 / 10 : ℝ) * x ^ (1 / 4 : ℝ) := by rw [hD_eq]; gcongr
      _ = x ^ (7 / 20 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ x ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ Real.sqrt 5 * (x / Real.sqrt (Real.log x)) := rpow_nine_tenths_le_div_sqrt_log hx2
  calc (Slo.card : ℝ)
      ≤ (Tlo.card : ℝ) := by exact_mod_cast hSlo_le
    _ ≤ (2 * (1 + Real.exp (-1) * K ^ 10) * (Real.sqrt 40 * Real.exp (Cp + 1)) + Real.sqrt 5) *
          (x / Real.sqrt (Real.log x)) := by linarith

/-- Landau's upper order bound: there exists `C > 0` such that
`(Papers.arxiv_2609_37508.sumTwoSquaresCount x : ℝ) ≤ C * (x / Real.sqrt (Real.log x))` for all
`x ≥ 2`. -/
theorem sumTwoSquaresCount_le :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      (sumTwoSquaresCount x : ℝ) ≤ C * (x / Real.sqrt (Real.log x)) := by
  obtain ⟨K, _, hdim_all⟩ := exists_isOneSidedSieveDimension_inv
  obtain ⟨Cp, _, hp_bd⟩ := exists_sub_le_sum_inv_primesMod_four
  let x₀ : ℝ := (2 : ℝ) ^ (40 : ℕ)
  let C_main : ℝ := 2 * (1 + Real.exp (-1) * K ^ 10) * (Real.sqrt 40 * Real.exp (Cp + 1))
  let C : ℝ := max (Real.sqrt (Real.log x₀)) (2 * Real.sqrt 5 + C_main + Real.sqrt 5)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx_pos
  by_cases hsmall : x < x₀
  · have hlog_le : Real.log x ≤ Real.log x₀ := Real.log_le_log (by linarith) hsmall.le
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x₀) := Real.sqrt_le_sqrt hlog_le
    calc (sumTwoSquaresCount x : ℝ)
        ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by
          rw [sumTwoSquaresCount_def]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (⌊x⌋₊ : ℝ) := by simp
      _ ≤ x := Nat.floor_le (by linarith)
      _ = Real.sqrt (Real.log x) * (x / Real.sqrt (Real.log x)) := by
          field_simp [hsqrt_pos.ne']
      _ ≤ Real.sqrt (Real.log x₀) * (x / Real.sqrt (Real.log x)) := by gcongr
      _ ≤ C * (x / Real.sqrt (Real.log x)) := by gcongr; exact le_max_left _ _
  · have hx₀ : x₀ ≤ x := le_of_not_gt hsmall
    have hz2 : 2 ≤ x ^ (1 / 40 : ℝ) := by
      have hz₀ : (2 : ℝ) = x₀ ^ (1 / 40 : ℝ) := by
        dsimp [x₀]; rw [← Real.rpow_natCast 2 40, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hz₀]; exact Real.rpow_le_rpow (by norm_num) hx₀ (by norm_num)
    have hx10 : (16 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
      have h16 : (16 : ℝ) = x₀ ^ (1 / 10 : ℝ) := by
        dsimp [x₀]; rw [← Real.rpow_natCast 2 40, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h16]; exact Real.rpow_le_rpow (by norm_num) hx₀ (by norm_num)
    let Pz : Finset ℕ := (Nat.primesMod 4 3 (x ^ (1 / 40 : ℝ))).filter
      (fun p : ℕ ↦ (p : ℝ) < x ^ (1 / 40 : ℝ))
    have hPz_prime : ∀ p ∈ Pz, p.Prime := fun p hp ↦
      (Nat.mem_primesMod_iff.mp (Finset.mem_filter.mp hp).1).1
    have hPz_mod : ∀ p ∈ Pz, p % 4 = 3 := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).1
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, primesMod_four_eq_filter_Icc (by decide)] at hp'
      exact (Finset.mem_filter.mp hp').2.2
    let dOf : ℕ → ℕ := fun n ↦ ∏ p ∈ Pz, p ^ (n.factorization p / 2)
    let Shi := ((Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares).filter
      (fun n ↦ x ^ (1 / 10 : ℝ) < (dOf n : ℝ))
    let Slo := ((Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares).filter
      (fun n ↦ (dOf n : ℝ) ≤ x ^ (1 / 10 : ℝ))
    have hpart_card : sumTwoSquaresCount x ≤ Shi.card + Slo.card := by
      rw [sumTwoSquaresCount_def, ← Finset.card_filter_add_card_filter_not
        (p := fun n ↦ x ^ (1 / 10 : ℝ) < (dOf n : ℝ))]
      refine Nat.add_le_add_left (Finset.card_le_card fun n hn ↦ ?_) _
      simp only [Slo, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, not_lt.mp hn.2⟩
    have hhi := card_large_square_twoSquares_le hPz_prime hPz_mod hx2 hx10
    have hlo := card_sifted_twoSquares_le hx2 hz2 (hdim_all (∏ p ∈ Pz, p))
      (hp_bd 3 (Or.inr rfl) (x ^ (1 / 40 : ℝ)) hz2)
    have hcast : (sumTwoSquaresCount x : ℝ) ≤ (Shi.card : ℝ) + (Slo.card : ℝ) := by
      exact_mod_cast hpart_card
    calc (sumTwoSquaresCount x : ℝ)
        ≤ (Shi.card : ℝ) + (Slo.card : ℝ) := hcast
      _ ≤ (2 * Real.sqrt 5 + C_main + Real.sqrt 5) * (x / Real.sqrt (Real.log x)) := by
          dsimp [C_main]; linarith
      _ ≤ C * (x / Real.sqrt (Real.log x)) := by gcongr; exact le_max_right _ _

/-- Landau's upper order bound including `n = 0`: there exists `C > 0` such that
`# {0 ≤ n ≤ x : n ∈ 𝒮} ≤ C * (x / Real.sqrt (Real.log x))` for all `x ≥ 2`. -/
theorem card_filter_range_isSumTwoSquares_le :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      (((Finset.range (⌊x⌋₊ + 1)).filter IsSumTwoSquares).card : ℝ) ≤
        C * (x / Real.sqrt (Real.log x)) := by
  obtain ⟨C, hC_pos, hbd⟩ := sumTwoSquaresCount_le
  refine ⟨C + 1, by positivity, fun x hx2 ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlog_pos
  have hrange : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hcard : ((Finset.range (⌊x⌋₊ + 1)).filter IsSumTwoSquares).card ≤
      sumTwoSquaresCount x + 1 := by
    rw [hrange, Finset.filter_insert, sumTwoSquaresCount_def]
    split_ifs
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  have h1_le : 1 ≤ x / Real.sqrt (Real.log x) := by
    rw [one_le_div hsqrt_pos]
    have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc Real.sqrt (Real.log x) ≤ Real.sqrt x := Real.sqrt_le_sqrt hlog_le
      _ ≤ x := by
          conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ x)]
          exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 := hbd x hx2
  have hcast : (((Finset.range (⌊x⌋₊ + 1)).filter IsSumTwoSquares).card : ℝ) ≤
      (sumTwoSquaresCount x : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-! ### Landau's Lower Order Bound -/

private lemma prod_rpow_eq_natCast_rpow (S : Finset ℕ) (a : ℝ) :
    (∏ p ∈ S, (p : ℝ) ^ a) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps, ih, Finset.prod_insert hps, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _)]

private lemma squarefreeSmoothWeight_rpow_eq_of_mem {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    {m : ℕ} (hm : m ∈ Nat.squarefreePrimeSet Q) (a : ℝ) :
    Nat.squarefreeSmoothWeight Q (fun p ↦ (p : ℝ) ^ a) m = (m : ℝ) ^ a := by
  rw [Nat.squarefreeSmoothWeight_of_mem hm, prod_rpow_eq_natCast_rpow]
  have hsq : Squarefree m := ((Nat.mem_squarefreePrimeSet_iff hQ).mp hm).2.1
  rw [Nat.prod_primeFactors_of_squarefree hsq]

private lemma sub_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) : u - u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv, inv_eq_one_div, div_sub_one h1u.ne'] at hlog
  have hneg : u / (1 + u) ≤ Real.log (1 + u) := by
    have : 1 - (1 + u) = -u := by ring
    rw [this, neg_div] at hlog
    linarith
  have hle : u - u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ h1u]; nlinarith [sq_nonneg u]
  exact hle.trans hneg

private lemma card_sigma_mul_le_sumTwoSquaresCount {x : ℝ} (hx : 4 ≤ x) :
    let z := x ^ (1 / 28 : ℝ)
    let Q := Nat.primesMod 4 1 z
    let Mfin := (Nat.squarefreePrimeSet Q).filter (fun m : ℕ ↦ (m : ℝ) ≤ x ^ (1 / 4 : ℝ))
    let Pfin : ℕ → Finset ℕ := fun m ↦
      (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ Real.sqrt x < (p : ℝ) ∧ p % 4 = 1)
    ∑ m ∈ Mfin, (Pfin m).card ≤ sumTwoSquaresCount x := by
  intro z Q Mfin Pfin
  have hx_pos : 0 < x := by linarith
  have hQ_eq : Q = (Finset.Icc 1 ⌊z⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1) := by
    dsimp only [Q]
    simpa only [Nat.cast_one] using primesMod_four_eq_filter_Icc (r := 1) (by decide) z
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp ↦ (Nat.mem_primesMod_iff.mp hp).1
  have hQ_mod : ∀ p ∈ Q, p % 4 = 1 := fun p hp ↦ by
    rw [hQ_eq] at hp; exact (Finset.mem_filter.mp hp).2.2
  have hz_lt_sqrt : z < Real.sqrt x := by
    dsimp [z]; rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  rw [sumTwoSquaresCount_def, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun mp ↦ mp.1 * mp.2) (fun mp hmp ↦ ?_)
    (fun mp₁ h₁ mp₂ h₂ heq ↦ ?_)
  · rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hmp) with ⟨hm_mem, hp_mem⟩
    rcases Finset.mem_filter.mp hm_mem with ⟨hm_sf, _⟩
    rcases (Nat.mem_squarefreePrimeSet_iff hQ_prime).mp hm_sf with ⟨hm_ne, _, hm_sub⟩
    rcases Finset.mem_filter.mp hp_mem with ⟨hpIcc, hp_pr, _, _⟩
    rcases Finset.mem_Icc.mp hpIcc with ⟨hp1, hpx⟩
    have hm1 : 1 ≤ mp.1 := Nat.pos_of_ne_zero hm_ne
    have hm_pos : (0 : ℝ) < (mp.1 : ℝ) := by exact_mod_cast hm1
    have hmul_le : (mp.1 * mp.2 : ℕ) ≤ ⌊x⌋₊ := by
      refine Nat.le_floor ?_
      have hp_le_div : (mp.2 : ℝ) ≤ x / (mp.1 : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hx_pos.le hm_pos.le)).mp hpx
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hp_le_div hm_pos.le).trans_eq
        (mul_div_cancel₀ x hm_pos.ne')
    have hm_sum : IsSumTwoSquares mp.1 :=
      isSumTwoSquares_iff_factorization.mpr fun q hq _ ↦
        absurd (hQ_mod q (hm_sub q hq)) (by omega)
    have hp_sum : IsSumTwoSquares mp.2 := IsSumTwoSquares.of_prime hp_pr (by omega)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hp1, hmul_le⟩, hm_sum.mul hp_sum⟩)
  · rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₁) with ⟨_, hp₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₂) with ⟨hm₂, hp₂⟩
    have hm₂_sf := (Finset.mem_filter.mp hm₂).1
    rcases (Nat.mem_squarefreePrimeSet_iff hQ_prime).mp hm₂_sf with ⟨hm₂_ne, _, hm₂_sub⟩
    rcases (Finset.mem_filter.mp hp₁).2 with ⟨hp₁_pr, hp₁_gt, _⟩
    rcases (Finset.mem_filter.mp hp₂).2 with ⟨hp₂_pr, _, _⟩
    dsimp only at heq
    have hp₁_ndvd : ¬ mp₁.2 ∣ mp₂.1 := fun hdvd ↦ by
      have hmemQ : mp₁.2 ∈ Q := hm₂_sub mp₁.2 (Nat.mem_primeFactors.mpr ⟨hp₁_pr, hdvd, hm₂_ne⟩)
      linarith [(Nat.mem_primesMod_iff.mp hmemQ).2.1]
    have hp₁_dvd_p₂ : mp₁.2 ∣ mp₂.2 :=
      (hp₁_pr.dvd_mul.mp (heq ▸ dvd_mul_left mp₁.2 mp₁.1)).resolve_left hp₁_ndvd
    have hp_eq : mp₁.2 = mp₂.2 :=
      ((Nat.dvd_prime hp₂_pr).mp hp₁_dvd_p₂).resolve_left hp₁_pr.ne_one
    have hm_eq : mp₁.1 = mp₂.1 := by
      have := heq; rw [hp_eq] at this; exact mul_right_cancel₀ hp₂_pr.ne_zero this
    exact Sigma.ext hm_eq (heq_of_eq hp_eq)

private lemma sum_squarefreePrimeSet_filter_inv_ge {y : ℝ} (hy_pos : 0 < y)
    (hlogz_ge7 : 7 ≤ Real.log (y ^ (1 / 7 : ℝ))) :
    let z := y ^ (1 / 7 : ℝ)
    let Q := Nat.primesMod 4 1 z
    (1 / 2 : ℝ) * ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) ≤
      ∑ m ∈ (Nat.squarefreePrimeSet Q).filter (fun m : ℕ ↦ (m : ℝ) ≤ y), (m : ℝ)⁻¹ := by
  intro z Q
  have hlogz_pos : 0 < Real.log z := by linarith
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hy_pos _
  have hz_exp7 : Real.exp 7 ≤ z := by
    rw [← Real.exp_log hz_pos]; exact Real.exp_le_exp.mpr hlogz_ge7
  have hz2 : 2 ≤ z := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hlogy_eq : Real.log y = 7 * Real.log z := by
    dsimp [z]; rw [Real.log_rpow hy_pos]; ring
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp ↦ (Nat.mem_primesMod_iff.mp hp).1
  let δ : ℝ := 1 / Real.log z
  have hδ_pos : 0 < δ := one_div_pos.mpr hlogz_pos
  have hsum_inv_eq : (∑ m ∈ Nat.squarefreePrimeSet Q, (m : ℝ)⁻¹) =
      ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := by
    have h1 := Nat.sum_squarefreeSmoothWeight hQ_prime (fun p ↦ (p : ℝ) ^ (-1 : ℝ))
    have hcongr : ∑ m ∈ Nat.squarefreePrimeSet Q,
        Nat.squarefreeSmoothWeight Q (fun p ↦ (p : ℝ) ^ (-1 : ℝ)) m =
        ∑ m ∈ Nat.squarefreePrimeSet Q, (m : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [squarefreeSmoothWeight_rpow_eq_of_mem hQ_prime hm (-1), Real.rpow_neg_one]
    have hprod : ∏ p ∈ Q, (1 + (p : ℝ) ^ (-1 : ℝ)) = ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) :=
      Finset.prod_congr rfl fun p _ ↦ by rw [Real.rpow_neg_one]
    linarith
  have hsum_δ_eq : (∑ m ∈ Nat.squarefreePrimeSet Q, (m : ℝ) ^ (δ - 1)) =
      ∏ p ∈ Q, (1 + (p : ℝ) ^ (δ - 1)) := by
    have h1 := Nat.sum_squarefreeSmoothWeight hQ_prime (fun p ↦ (p : ℝ) ^ (δ - 1))
    have hcongr : ∑ m ∈ Nat.squarefreePrimeSet Q,
        Nat.squarefreeSmoothWeight Q (fun p ↦ (p : ℝ) ^ (δ - 1)) m =
        ∑ m ∈ Nat.squarefreePrimeSet Q, (m : ℝ) ^ (δ - 1) :=
      Finset.sum_congr rfl fun m hm ↦ squarefreeSmoothWeight_rpow_eq_of_mem hQ_prime hm (δ - 1)
    linarith
  have hprod_δ_le : ∏ p ∈ Q, (1 + (p : ℝ) ^ (δ - 1)) ≤
      (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) * Real.exp 4 := by
    have hstep : ∀ p ∈ Q, (1 + (p : ℝ) ^ (δ - 1)) ≤
        (1 + (p : ℝ)⁻¹) * Real.exp (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) := fun p hp ↦ by
      have hp_pr := hQ_prime p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpz : (p : ℝ) ≤ z := (Nat.mem_primesMod_iff.mp hp).2.1
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have ht_nn : 0 ≤ δ * Real.log (p : ℝ) := mul_nonneg hδ_pos.le hlogp_nn
      have ht_le1 : δ * Real.log (p : ℝ) ≤ 1 := by
        dsimp [δ]; rw [one_div_mul_eq_div, div_le_one hlogz_pos]; exact Real.log_le_log hp_pos hpz
      have hexp_bd : (p : ℝ) ^ δ - 1 ≤ 2 * (δ * Real.log (p : ℝ)) := by
        have h1 := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, ht_le1⟩)
        have hrw : Real.exp (δ * Real.log (p : ℝ)) = (p : ℝ) ^ δ := by
          rw [mul_comm, Real.rpow_def_of_pos hp_pos]
        rw [hrw, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by linarith) hδ_pos.le)),
          abs_of_nonneg ht_nn] at h1
        exact h1
      have hpδ_sub : (p : ℝ) ^ (δ - 1) = (p : ℝ)⁻¹ + ((p : ℝ) ^ δ - 1) * (p : ℝ)⁻¹ := by
        rw [sub_mul, one_mul, add_sub_cancel, Real.rpow_sub hp_pos, Real.rpow_one, div_eq_mul_inv]
      have hprod_le : 1 + (p : ℝ) ^ (δ - 1) ≤
          (1 + (p : ℝ)⁻¹) * (1 + 2 * δ * (Real.log (p : ℝ) / (p : ℝ))) := by
        have hadd_pos : 0 ≤ 1 + (p : ℝ)⁻¹ := by positivity
        have hlin : (1 + (p : ℝ)⁻¹) + ((p : ℝ) ^ δ - 1) * (p : ℝ)⁻¹ ≤
            (1 + (p : ℝ)⁻¹) + (1 + (p : ℝ)⁻¹) * (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) := by
          have hterm : ((p : ℝ) ^ δ - 1) * (p : ℝ)⁻¹ ≤
              (1 + (p : ℝ)⁻¹) * (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) :=
            calc ((p : ℝ) ^ δ - 1) * (p : ℝ)⁻¹
                ≤ (2 * (δ * Real.log (p : ℝ))) * (p : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right hexp_bd (by positivity)
              _ = 1 * (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) := by ring
              _ ≤ (1 + (p : ℝ)⁻¹) * (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) :=
                  mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity])
                    (by positivity)
          linarith
        linarith [hpδ_sub]
      exact hprod_le.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (2 * δ * (Real.log (p : ℝ) / (p : ℝ)))]) (by positivity))
    have hprod1 : ∏ p ∈ Q, (1 + (p : ℝ) ^ (δ - 1)) ≤
        ∏ p ∈ Q, ((1 + (p : ℝ)⁻¹) * Real.exp (2 * δ * (Real.log (p : ℝ) / (p : ℝ)))) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hstep
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod1
    have hsum_log_le : (∑ p ∈ Q, 2 * δ * (Real.log (p : ℝ) / (p : ℝ))) ≤ 4 := by
      rw [← Finset.mul_sum]
      have hQ_sub : Q ⊆ Nat.primesLE ⌊z⌋₊ := fun p hp ↦
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesMod_iff_le_floor.mp hp).2.1, hQ_prime p hp⟩
      have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hz2)).2
      have hsum_le : ∑ p ∈ Q, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log z + 7 := by
        calc ∑ p ∈ Q, Real.log (p : ℝ) / (p : ℝ)
            ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun p _ _ ↦
                div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
          _ ≤ Real.log z + 7 := by linarith
      calc 2 * δ * ∑ p ∈ Q, Real.log (p : ℝ) / (p : ℝ)
          ≤ 2 * δ * (Real.log z + 7) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ 2 * δ * (Real.log z + Real.log z) := by gcongr
        _ = 4 := by dsimp [δ]; field_simp [hlogz_pos.ne']; ring
    exact hprod1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_log_le)
      (Finset.prod_nonneg fun _ _ ↦ by positivity))
  let Mtail := (Nat.squarefreePrimeSet Q).filter (fun m : ℕ ↦ y < (m : ℝ))
  have htail_le : ∑ m ∈ Mtail, (m : ℝ)⁻¹ ≤ Real.exp (-3) * ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := by
    have hy_neg_δ : y ^ (-δ) = Real.exp (-7) := by
      rw [Real.rpow_def_of_pos hy_pos, hlogy_eq]
      congr 1; dsimp [δ]; field_simp [hlogz_pos.ne']
    have hterm_le : ∀ m ∈ Mtail, (m : ℝ)⁻¹ ≤ Real.exp (-7) * (m : ℝ) ^ (δ - 1) := fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨hm_sf, hmy⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero ((Nat.mem_squarefreePrimeSet_iff hQ_prime).mp hm_sf).1
      have hm_neg_δ : (m : ℝ) ^ (-δ) ≤ y ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos hy_pos hmy.le (by linarith)
      rw [← Real.rpow_neg_one (m : ℝ), show (-1 : ℝ) = -δ + (δ - 1) by ring, Real.rpow_add hm_pos]
      exact (mul_le_mul_of_nonneg_right hm_neg_δ (Real.rpow_nonneg hm_pos.le _)).trans_eq
        (by rw [hy_neg_δ])
    calc ∑ m ∈ Mtail, (m : ℝ)⁻¹
        ≤ ∑ m ∈ Mtail, Real.exp (-7) * (m : ℝ) ^ (δ - 1) := Finset.sum_le_sum hterm_le
      _ = Real.exp (-7) * ∑ m ∈ Mtail, (m : ℝ) ^ (δ - 1) := (Finset.mul_sum ..).symm
      _ ≤ Real.exp (-7) * ∑ m ∈ Nat.squarefreePrimeSet Q, (m : ℝ) ^ (δ - 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun m _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
            (Real.exp_pos _).le
      _ ≤ Real.exp (-7) * ((∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) * Real.exp 4) := by
          rw [hsum_δ_eq]; exact mul_le_mul_of_nonneg_left hprod_δ_le (Real.exp_pos _).le
      _ = Real.exp (-3) * ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := by
          rw [mul_comm _ (Real.exp 4), ← mul_assoc, ← Real.exp_add]; norm_num
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 2 := by
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have := pow_le_pow_left₀ zero_le_two h2_le_exp1 3
      rw [← Real.exp_nat_mul] at this; norm_num at this ⊢; exact this
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by norm_num) h8_le_exp3).trans (by norm_num)
  have hsplit_sum : (∑ m ∈ (Nat.squarefreePrimeSet Q).filter (fun m : ℕ ↦ (m : ℝ) ≤ y),
      (m : ℝ)⁻¹) + (∑ m ∈ Mtail, (m : ℝ)⁻¹) = ∑ m ∈ Nat.squarefreePrimeSet Q, (m : ℝ)⁻¹ := by
    simpa only [Mtail, not_le] using Finset.sum_filter_add_sum_filter_not
      (Nat.squarefreePrimeSet Q) (fun m : ℕ ↦ (m : ℝ) ≤ y) (fun m : ℕ ↦ (m : ℝ)⁻¹)
  have hprod_nn : 0 ≤ ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := Finset.prod_nonneg fun _ _ ↦ by positivity
  have htail_half : ∑ m ∈ Mtail, (m : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) :=
    htail_le.trans (mul_le_mul_of_nonneg_right hexp_neg3 hprod_nn)
  linarith [hsum_inv_eq]

private lemma prod_one_add_inv_primesMod_four_one_ge {Cp x : ℝ} (hx1 : 1 < x)
    (hp_bd : (1 / 2 : ℝ) * Real.log (Real.log (x ^ (1 / 28 : ℝ))) - Cp ≤
      ∑ p ∈ Nat.primesMod 4 1 (x ^ (1 / 28 : ℝ)), (1 / (p : ℝ))) :
    Real.exp (-(Cp + 2 + (1 / 2 : ℝ) * Real.log 28)) * Real.sqrt (Real.log x) ≤
      ∏ p ∈ Nat.primesMod 4 1 (x ^ (1 / 28 : ℝ)), (1 + (p : ℝ)⁻¹) := by
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  let z := x ^ (1 / 28 : ℝ)
  let Q := Nat.primesMod 4 1 z
  have hQ_eq : Q = (Finset.Icc 1 ⌊z⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1) := by
    dsimp only [Q]
    simpa only [Nat.cast_one] using primesMod_four_eq_filter_Icc (r := 1) (by decide) z
  have hprod_pos : 0 < ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := Finset.prod_pos fun _ _ ↦ by positivity
  have hlog_prod : (∑ p ∈ Q, (p : ℝ)⁻¹) - (∑ p ∈ Q, (p : ℝ)⁻¹ ^ 2) ≤
      Real.log (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) := by
    rw [Real.log_prod (fun _ _ ↦ by positivity), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p _ ↦ sub_sq_le_log_one_add (by positivity)
  have hsq_sum_le : ∑ p ∈ Q, (p : ℝ)⁻¹ ^ 2 ≤ 2 := by
    have hQ_sub : Q ⊆ Finset.Icc 1 ⌊z⌋₊ := by rw [hQ_eq]; exact Finset.filter_subset _ _
    have hcongr : ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (k : ℝ)⁻¹ ^ 2 =
        ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (1 / (k : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [one_div, inv_pow]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity).trans
      (hcongr ▸ Nat.sum_inv_sq_Icc_le_two ⌊z⌋₊)
  have hp1_bd : (1 / 2 : ℝ) * Real.log (Real.log z) - Cp ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ := by
    dsimp only [Q, z]
    simpa only [one_div] using hp_bd
  have hllz : Real.log (Real.log z) = Real.log (Real.log x) - Real.log 28 := by
    dsimp [z]
    rw [Real.log_rpow hx_pos, one_div, inv_mul_eq_div, Real.log_div hlogx_pos.ne' (by norm_num)]
  have hlog_lo : (1 / 2 : ℝ) * Real.log (Real.log x) - (Cp + 2 + (1 / 2 : ℝ) * Real.log 28) ≤
      Real.log (∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) := by
    rw [hllz] at hp1_bd; linarith
  rw [← Real.exp_log hprod_pos]
  refine (le_of_eq ?_).trans (Real.exp_le_exp.mpr hlog_lo)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogx_pos, ← Real.exp_add]
  congr 1; ring

/-- Landau's lower order bound: there exist `c > 0` and `x₀ ≥ 2` such that
`c * (x / Real.sqrt (Real.log x)) ≤ (Papers.arxiv_2609_37508.sumTwoSquaresCount x : ℝ)` for all
`x ≥ x₀`. -/
theorem le_sumTwoSquaresCount :
    ∃ c > (0 : ℝ), ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c * (x / Real.sqrt (Real.log x)) ≤ (sumTwoSquaresCount x : ℝ) := by
  obtain ⟨c₁, _, x₀_SW, hx₀_SW, hcard_ge⟩ := exists_card_primes_mod_four_one_ge
  obtain ⟨Cp, _, hp_bd⟩ := exists_sub_le_sum_inv_primesMod_four
  let x₀ : ℝ := max x₀_SW (Real.exp 196)
  let c₂ : ℝ := Real.exp (-(Cp + 2 + (1 / 2 : ℝ) * Real.log 28))
  let c : ℝ := c₁ * c₂ / 2
  have hx₀2 : 2 ≤ x₀ := le_trans (by norm_num) (hx₀_SW.trans (le_max_left _ _))
  refine ⟨c, by positivity, x₀, hx₀2, fun x hx ↦ ?_⟩
  have hx_SW : x₀_SW ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp 196 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : 196 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hlogx_pos : 0 < Real.log x := by linarith
  let y : ℝ := x ^ (1 / 4 : ℝ)
  let z : ℝ := y ^ (1 / 7 : ℝ)
  have hz_eq : z = x ^ (1 / 28 : ℝ) := by
    dsimp [z, y]; rw [← Real.rpow_mul hx_pos.le]; norm_num
  have hlogz_ge7 : 7 ≤ Real.log z := by
    rw [hz_eq, Real.log_rpow hx_pos]; linarith
  have hz2 : 2 ≤ z := by
    have hz_pos : 0 < z := by rw [hz_eq]; exact Real.rpow_pos_of_pos hx_pos _
    have hexp7 : Real.exp 7 ≤ z := by
      rw [← Real.exp_log hz_pos]; exact Real.exp_le_exp.mpr hlogz_ge7
    linarith [Real.add_one_le_exp (7 : ℝ)]
  let Q : Finset ℕ := Nat.primesMod 4 1 z
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp ↦ (Nat.mem_primesMod_iff.mp hp).1
  let Mfin := (Nat.squarefreePrimeSet Q).filter (fun m : ℕ ↦ (m : ℝ) ≤ y)
  let Pfin : ℕ → Finset ℕ := fun m ↦
    (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ Real.sqrt x < (p : ℝ) ∧ p % 4 = 1)
  have hcard_inj : ∑ m ∈ Mfin, (Pfin m).card ≤ sumTwoSquaresCount x := by
    dsimp only [Mfin, Pfin, Q, y]
    rw [hz_eq]
    exact card_sigma_mul_le_sumTwoSquaresCount (hx₀_SW.trans hx_SW)
  have hsum_card_ge : c₁ * (x / Real.log x) * (∑ m ∈ Mfin, (m : ℝ)⁻¹) ≤
      (sumTwoSquaresCount x : ℝ) := by
    have h_each : ∀ m ∈ Mfin, c₁ * (x / ((m : ℝ) * Real.log x)) ≤ ((Pfin m).card : ℝ) :=
      fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hm_sf, hm_le⟩
        have hm_ne := ((Nat.mem_squarefreePrimeSet_iff hQ_prime).mp hm_sf).1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
        exact hcard_ge x (m : ℝ) hx_SW hm1 hm_le
    calc c₁ * (x / Real.log x) * (∑ m ∈ Mfin, (m : ℝ)⁻¹)
        = ∑ m ∈ Mfin, c₁ * (x / ((m : ℝ) * Real.log x)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ m ∈ Mfin, ((Pfin m).card : ℝ) := Finset.sum_le_sum h_each
      _ ≤ (sumTwoSquaresCount x : ℝ) := by exact_mod_cast hcard_inj
  have hMfin_half : (1 / 2 : ℝ) * ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) ≤ ∑ m ∈ Mfin, (m : ℝ)⁻¹ :=
    sum_squarefreePrimeSet_filter_inv_ge (Real.rpow_pos_of_pos hx_pos _) hlogz_ge7
  have hprod_lo : c₂ * Real.sqrt (Real.log x) ≤ ∏ p ∈ Q, (1 + (p : ℝ)⁻¹) := by
    dsimp only [c₂, Q]
    rw [hz_eq]
    exact prod_one_add_inv_primesMod_four_one_ge (by linarith)
      (hp_bd 1 (Or.inl rfl) (x ^ (1 / 28 : ℝ)) (hz_eq ▸ hz2))
  have hsqrt_div : (x / Real.log x) * Real.sqrt (Real.log x) = x / Real.sqrt (Real.log x) := by
    have hne : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr hlogx_pos).ne'
    field_simp [hne, hlogx_pos.ne']
    exact Real.sq_sqrt hlogx_pos.le
  calc c * (x / Real.sqrt (Real.log x))
      = c₁ * (x / Real.log x) * ((1 / 2 : ℝ) * (c₂ * Real.sqrt (Real.log x))) := by
        dsimp [c]; rw [← hsqrt_div]; ring
    _ ≤ c₁ * (x / Real.log x) * ((1 / 2 : ℝ) * ∏ p ∈ Q, (1 + (p : ℝ)⁻¹)) := by gcongr
    _ ≤ c₁ * (x / Real.log x) * (∑ m ∈ Mfin, (m : ℝ)⁻¹) := by gcongr
    _ ≤ (sumTwoSquaresCount x : ℝ) := hsum_card_ge

end Papers.arxiv_2609_37508
