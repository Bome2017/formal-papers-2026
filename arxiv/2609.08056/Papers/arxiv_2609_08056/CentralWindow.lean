module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Dissociation
public import Papers.arxiv_2609_08056.Defs
public import Papers.arxiv_2609_08056.LowerBound
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Central-Window Binomial Estimates and Section 1.2 Fourier Context

Section 1.1 (`intro.tex` lines 161--163) and Section 1.2 (`\label{sec:fourier-context}`,
`intro.tex` lines 180--227) of `arXiv:2609.08056v1`: central-window binomial asymptotics
`|S_w| ≍_C N n^{-1/2}`, unit-orbit Parseval bounds on `‖sliceFourier n w t‖`, additive
dissociation of `{2^j : 0 ≤ j < n - 1}` and its unit dilates, and the max-coefficient ternary
error bound comparing `M_w` against the `n^{-1}` lower bound at `-1`.

## Main declarations

* `card_hammingSlice_centralWindow_asymp`, `sliceDensity_centralWindow_asymp`:
  `|S_w| ≍_C N n^{-1/2}` and `δ_w ≍_C n^{-1/2}` for `|w - n / 2| ≤ C √n`.
* `mul_norm_sliceFourier_sq_le_sliceDensity`, `norm_sliceFourier_le_sqrt_sliceDensity_div`,
  `norm_sliceFourier_le_centralWindow_parseval`: unit-orbit Parseval bounds (`O_C(n^{-3/4})`).
* `IsDissociated`, `isDissociated_def`, `isDissociated_iff`, `sum_two_pow_range_eq_zero`,
  `not_isDissociated_fullOrbit`, `isDissociated_twoPowRange`, `isDissociated_unit_mul_twoPowRange`,
  `addDissociated_twoPowRange`, `addDissociated_unit_mul_twoPowRange`: additive dissociation.
* `maxNonzeroSliceFourier`, `maxNonzeroSliceFourier_def`, `maxNonzeroSliceFourier_nonneg`,
  `norm_sliceFourier_le_maxNonzeroSliceFourier`, `abs_repCount_sub_le_maxNonzeroSliceFourier`,
  `norm_sliceFourier_optimalWeight_neg_one_lower`, `maxNonzeroSliceFourier_optimalWeight_lower`,
  `optimalWeight_mem_centralWindow`, `maxNonzeroSliceFourier_mul_sliceDensity_optimalWeight_lower`.

## Source correspondence

* `intro.tex` (lines 161--163, 180--227).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

/-! ### 1. Central-window binomial asymptotics -/

private lemma sqrt_rpow_neg_half {n : ℕ} : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma central_choose_lower {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt m) ≤ ((2 * m).choose m : ℝ) := by
  have hnat : 2 ^ (4 * m) ≤ 4 * m * ((2 * m).choose m) ^ 2 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hrec := congrArg (· ^ 2) (Nat.succ_mul_centralBinom_succ m)
      simp only [Nat.centralBinom_eq_two_mul_choose] at hrec
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
      nlinarith [Nat.mul_le_mul_left (16 * (m + 1)) ih]
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have : (2 : ℝ) ^ (4 * m) ≤ 4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

private lemma central_choose_upper_strong (m : ℕ) :
    ((2 * m).choose m : ℝ) ≤ (2 : ℝ) ^ (2 * m) / Real.sqrt (3 * (m : ℝ) + 1) := by
  have hnat : (3 * m + 1) * ((2 * m).choose m) ^ 2 ≤ 2 ^ (4 * m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec := congrArg (· ^ 2) (Nat.succ_mul_centralBinom_succ m)
      simp only [Nat.centralBinom_eq_two_mul_choose] at hrec
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (m + 1) ^ 2 by positivity)
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
      nlinarith [Nat.mul_le_mul_left (16 * (m + 1) ^ 2) ih]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, show 2 * m * 2 = 4 * m by omega]
  have : (3 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * m) := by
    exact_mod_cast hnat
  linarith

private lemma choose_le_two_pow_div_sqrt {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    (n.choose w : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
  refine (Nat.cast_le.mpr (Nat.choose_le_middle w n)).trans ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right m (by omega : 0 < 2)]
    exact (central_choose_upper_strong m).trans (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])))
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hp : (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m) m
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      simpa [show 2 * m + 1 - (m + 1) = m by omega] using
        (Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)).symm
    have hle : (2 * m).choose (m + 1) ≤ (2 * m).choose m := by
      simpa using Nat.choose_le_middle (m + 1) (2 * m)
    calc ((2 * m + 1).choose m : ℝ) ≤ 2 * ((2 * m).choose m : ℝ) := by exact_mod_cast (by omega)
      _ ≤ (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (3 * (m : ℝ) + 1) := by
          simpa [pow_succ', mul_div_assoc] using
            mul_le_mul_of_nonneg_left (central_choose_upper_strong m) (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ (2 : ℝ) ^ (2 * m + 1) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))

private lemma shifted_central_choose_lower {m i : ℕ} (hm : 1 ≤ m) (hi : 4 * i ≤ m) :
    ((2 * m).choose m : ℝ) * Real.exp (-4 * (i : ℝ) ^ 2 / (m : ℝ)) ≤
      ((2 * m).choose (m + i) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hprod : ∀ k : ℕ, 4 * k ≤ m →
      ((2 * m).choose m : ℝ) * Real.exp (-2 * (k : ℝ) * ((k : ℝ) + 1) / (m : ℝ)) ≤
        ((2 * m).choose (m + k) : ℝ) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1; have hrec := Nat.choose_succ_right_eq (2 * m) (m + k)
      rw [show 2 * m - (m + k) = m - k by omega] at hrec
      have hcast : ((2 * m).choose (m + (k + 1)) : ℝ) * ((m : ℝ) + (k : ℝ) + 1) =
          ((2 * m).choose (m + k) : ℝ) * ((m : ℝ) - (k : ℝ)) := by
        simpa [Nat.add_assoc, Nat.cast_sub (show k ≤ m by omega), add_assoc] using
          congrArg (Nat.cast (R := ℝ)) hrec
      set u : ℝ := 2 * ((k : ℝ) + 1) / (m : ℝ)
      have hu_half : u ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr
        (by linarith [show (4 : ℝ) * ((k : ℝ) + 1) ≤ m by exact_mod_cast hk1])
      have hexp_u : Real.exp (-2 * u) ≤ 1 - u := Real.exp_log (by linarith : 0 < 1 - u) ▸
        Real.exp_le_exp.mpr (by nlinarith [Real.neg_log_one_sub_le_add_two_mul_sq hu_half,
          (show 0 ≤ u by positivity)])
      have hrat : (1 - u) * ((m : ℝ) + (k : ℝ) + 1) ≤ (m : ℝ) - (k : ℝ) := by
        refine le_of_mul_le_mul_right ?_ hm_pos
        have : (1 - u) * (m : ℝ) = (m : ℝ) - 2 * ((k : ℝ) + 1) := by dsimp [u]; field_simp
        nlinarith [show (1 - u) * ((m : ℝ) + (k : ℝ) + 1) * (m : ℝ) =
          ((1 - u) * (m : ℝ)) * ((m : ℝ) + (k : ℝ) + 1) by ring]
      have hexp_c : Real.exp (-2 * (k : ℝ) * ((k : ℝ) + 1) / (m : ℝ)) * Real.exp (-2 * u) =
          Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [u]; push_cast; field_simp; ring
      have hden : (0 : ℝ) < (m : ℝ) + (k : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ hden
      calc ((2 * m).choose m : ℝ) *
            Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / (m : ℝ)) *
            ((m : ℝ) + (k : ℝ) + 1)
          = (((2 * m).choose m : ℝ) * Real.exp (-2 * (k : ℝ) * ((k : ℝ) + 1) / (m : ℝ))) *
              (Real.exp (-2 * u) * ((m : ℝ) + (k : ℝ) + 1)) := by rw [← hexp_c]; ring
        _ ≤ ((2 * m).choose (m + k) : ℝ) * ((1 - u) * ((m : ℝ) + (k : ℝ) + 1)) :=
              mul_le_mul (ih (by omega)) (mul_le_mul_of_nonneg_right hexp_u hden.le)
                (by positivity) (by positivity)
        _ ≤ ((2 * m).choose (m + (k + 1)) : ℝ) * ((m : ℝ) + (k : ℝ) + 1) :=
              hcast.symm ▸ mul_le_mul_of_nonneg_left hrat (by positivity)
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans (hprod i hi)
  rw [div_le_div_iff_of_pos_right hm_pos]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · nlinarith [show (1 : ℝ) ≤ i from Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hi0)]

private lemma centralWindow_choose_tail {n m i w : ℕ} {C : ℝ} (hm : 1 ≤ m)
    (hn_le : n ≤ 2 * m + 1) (hm_le : 2 * m ≤ n) (hi4 : 4 * i ≤ m)
    (hi_exp : 4 * (i : ℝ) ^ 2 / (m : ℝ) ≤ 12 * C ^ 2)
    (hch : (2 * m).choose (m + i) ≤ n.choose w) :
    (Real.exp (-12 * C ^ 2) / 4) * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (n.choose w : ℝ) := by
  have hexp : Real.exp (-12 * C ^ 2) ≤ Real.exp (-4 * (i : ℝ) ^ 2 / (m : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_; have : -4 * (i : ℝ) ^ 2 / m = -(4 * (i : ℝ) ^ 2 / m) := by ring
    linarith
  have hmod_le : (modulus n : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * m) := (modulus_cast_lt_two_pow n).le.trans
    (by simpa [pow_succ'] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_le)
  have hinv : (Real.sqrt n)⁻¹ ≤ (Real.sqrt m)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ n)))
  calc (Real.exp (-12 * C ^ 2) / 4) * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (Real.exp (-12 * C ^ 2) / 4) * (2 * (2 : ℝ) ^ (2 * m)) * (Real.sqrt m)⁻¹ := by
        rw [← sqrt_rpow_neg_half]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le (by positivity))
          (by positivity)).trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    _ = ((2 : ℝ) ^ (2 * m) / (2 * Real.sqrt m)) * Real.exp (-12 * C ^ 2) := by ring
    _ ≤ ((2 * m).choose m : ℝ) * Real.exp (-4 * (i : ℝ) ^ 2 / (m : ℝ)) :=
        mul_le_mul (central_choose_lower hm) hexp (by positivity) (by positivity)
    _ ≤ (n.choose w : ℝ) := (shifted_central_choose_lower hm hi4).trans (by exact_mod_cast hch)

/-- Central-window binomial asymptotic (`intro.tex` line 162, generalized to all `C : ℝ`): for
every `n ≥ 3` and `w ∈ W` with `|w - n / 2| ≤ C √n`, `|S_w| ≍_C N n^{-1/2}`. -/
theorem card_hammingSlice_centralWindow_asymp (C : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n →
      c₁ * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((hammingSlice n w).card : ℝ) ∧
      ((hammingSlice n w).card : ℝ) ≤ c₂ * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let N₀ : ℕ := Nat.ceil (100 * C ^ 2) + 100
  let c₁ : ℝ := min (Real.exp (-12 * C ^ 2) / 4) ((2 : ℝ) ^ (-(N₀ : ℤ)))
  refine ⟨c₁, by positivity, 8 / 7, by positivity, fun n hn w hw hwin ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hwn : w < n := mem_weightRange.mp hw
  rw [card_hammingSlice hw]; refine ⟨?_, ?_⟩
  · by_cases hn_lt : n < N₀
    · have h1 : (1 : ℝ) ≤ (n.choose w : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos hwn.le)
      have hmod : (modulus n : ℝ) ≤ (2 : ℝ) ^ N₀ := (modulus_cast_lt_two_pow n).le.trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_lt.le)
      have hrpow := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have h2N : (2 : ℝ) ^ (-(N₀ : ℤ)) * (2 : ℝ) ^ N₀ = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      exact (mul_le_mul (mul_le_mul (min_le_right _ _) hmod (by positivity) (by positivity))
        hrpow (by positivity) (by positivity)).trans (by linarith)
    · push Not at hn_lt
      have hN₀ : 100 * C ^ 2 + 99 < (n : ℝ) := by
        have hceil := Nat.le_ceil (100 * C ^ 2)
        have hcast : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lt
        dsimp [N₀] at hcast; push_cast at hcast; linarith
      set m := n / 2
      have hm_ge : 49 ≤ m := by
        have hn100 : 100 ≤ n := by exact_mod_cast (by linarith [sq_nonneg C] : (99 : ℝ) < n)
        omega
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hn_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
      set w' : ℕ := if n ≤ 2 * w then w else n - w
      have hch_eq : n.choose w' = n.choose w := by
        by_cases h : n ≤ 2 * w <;> simp [w', h, (Nat.choose_symm hwn.le).symm]
      have hwin' : |(w' : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n := by
        by_cases h : n ≤ 2 * w
        · simpa [w', h] using hwin
        · have heq : (w' : ℝ) - (n : ℝ) / 2 = -((w : ℝ) - (n : ℝ) / 2) := by
            simp [w', h, Nat.cast_sub hwn.le]; ring
          rw [heq, abs_neg]; exact hwin
      have hw'_ge : (n + 1) / 2 ≤ w' := by by_cases h : n ≤ 2 * w <;> simp [w', h] <;> omega
      set i : ℕ := w' - (n + 1) / 2
      have hi_le : (i : ℝ) ≤ C * Real.sqrt n := by
        have hr : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
        have hi_r : (i : ℝ) ≤ (w' : ℝ) - (n : ℝ) / 2 := by rw [Nat.cast_sub hw'_ge]; linarith
        exact hi_r.trans ((le_abs_self _).trans hwin')
      have hi_sq : (i : ℝ) ^ 2 ≤ 3 * C ^ 2 * (m : ℝ) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg i) hi_le 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; nlinarith [sq_nonneg C]
      have hi4 : 4 * i ≤ m := by
        have h48 : 48 * C ^ 2 ≤ (m : ℝ) := by
          have : (49 : ℝ) ≤ m := by exact_mod_cast hm_ge
          have : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * m + 1)
          linarith
        have hsq : (4 * (i : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        exact_mod_cast (by nlinarith [le_of_pow_le_pow_left₀ (by norm_num) hm_pos.le hsq] :
          (4 * i : ℝ) ≤ m)
      have hch_step : (2 * m).choose (m + i) ≤ n.choose w := by
        rw [← hch_eq]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show m = k by omega, show k + i = w' by dsimp [i]; omega]
        · rw [show m = k by omega, show w' = (k + i) + 1 by dsimp [i]; omega,
            Nat.choose_succ_succ]; exact Nat.le_add_right _ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (by positivity)) (by positivity)).trans (centralWindow_choose_tail hm1 (by omega)
        (by omega) hi4 ((div_le_iff₀ hm_pos).mpr (by nlinarith)) hch_step)
  · calc (n.choose w : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          simpa [div_eq_mul_inv, sqrt_rpow_neg_half] using choose_le_two_pow_div_sqrt hn1 w
      _ ≤ (8 / 7 : ℝ) * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (two_pow_le_eight_div_seven_mul_modulus hn) (by positivity)

/-- Density form of the central-window estimate (`intro.tex` line 162): `δ_w ≍_C n^{-1/2}`. -/
theorem sliceDensity_centralWindow_asymp (C : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n →
      c₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ sliceDensity n w ∧
      sliceDensity n w ≤ c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hcard⟩ := card_hammingSlice_centralWindow_asymp C
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn w hw hwin ↦ ?_⟩
  have hN : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
  have hb := hcard n hn w hw hwin; rw [sliceDensity_def, setDensity_def]
  exact ⟨(le_div_iff₀ hN).mpr (by linarith [hb.1]), (div_le_iff₀ hN).mpr (by linarith [hb.2])⟩

/-! ### 2. Unit-orbit Parseval bounds (`intro.tex` lines 192--198, 211) -/

private lemma sliceFourier_mul_two_pow {n w : ℕ} (hw : w ∈ weightRange n)
    (t : ResidueRing n) (j : ℕ) :
    sliceFourier n w (t * (2 : ResidueRing n) ^ j) = sliceFourier n w t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', show t * (2 * (2 : ResidueRing n) ^ j) = 2 * (t * (2 : ResidueRing n) ^ j) by
      ring, sliceFourier_mul_two hw, ih]

private lemma two_pow_lt_modulus {n j : ℕ} (hn : 2 ≤ n) (hj : j < n) : 2 ^ j < modulus n := by
  have h1 := Nat.pow_le_pow_right (by omega : 0 < 2) (show j ≤ n - 1 by omega)
  have h2 : 2 ≤ 2 ^ (n - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ n - 1 by omega)
  have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  rw [modulus_def]; omega

private lemma two_pow_injOn {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Set.InjOn (fun j : ℕ ↦ (2 : ResidueRing n) ^ j) (Finset.range k) := by
  intro j hj m hm hjm; rw [Finset.mem_coe, Finset.mem_range] at hj hm
  by_cases hn1 : n = 1
  · omega
  · have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
    have hv := congrArg ZMod.val (show ((2 ^ j : ℕ) : ResidueRing n) =
      ((2 ^ m : ℕ) : ResidueRing n) by simpa using hjm)
    rw [ZMod.val_natCast_of_lt (two_pow_lt_modulus (by omega) (by omega)),
      ZMod.val_natCast_of_lt (two_pow_lt_modulus (by omega) (by omega))] at hv
    exact Nat.pow_right_injective (by omega) hv

/-- Unit-orbit Parseval bound (`intro.tex` line 195): `n * ‖Ŝ_w(t)‖^2 ≤ δ_w` for `t ∈ Rˣ`. -/
theorem mul_norm_sliceFourier_sq_le_sliceDensity {n w : ℕ} (hw : w ∈ weightRange n)
    (t : (ResidueRing n)ˣ) :
    (n : ℝ) * ‖sliceFourier n w (t : ResidueRing n)‖ ^ 2 ≤ sliceDensity n w := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  let orb : Finset (ResidueRing n) :=
    (Finset.range n).image (fun j ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j)
  have hinj : Set.InjOn (fun j : ℕ ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j)
      (Finset.range n) := fun j hj k hk hjk ↦
    two_pow_injOn hn le_rfl hj hk ((Units.mul_right_inj t).mp hjk)
  calc (n : ℝ) * ‖sliceFourier n w (t : ResidueRing n)‖ ^ 2
      = ∑ j ∈ Finset.range n,
          ‖sliceFourier n w ((t : ResidueRing n) * (2 : ResidueRing n) ^ j)‖ ^ 2 := by
        simp_rw [sliceFourier_mul_two_pow hw]; simp
    _ = ∑ s ∈ orb, ‖sliceFourier n w s‖ ^ 2 :=
        (Finset.sum_image (f := fun s ↦ ‖sliceFourier n w s‖ ^ 2) hinj).symm
    _ ≤ ∑ s ∈ residueUniv n, ‖sliceFourier n w s‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun s _ ↦ mem_residueUniv hn s) fun _ _ _ ↦ by
          positivity
    _ = sliceDensity n w := by
        simp_rw [sliceFourier_apply]; rw [sum_norm_setFourier_sq hn, sliceDensity_def]

/-- Pointwise unit-orbit Parseval bound (`intro.tex` line 197): `‖Ŝ_w(t)‖ ≤ √(δ_w / n)`. -/
theorem norm_sliceFourier_le_sqrt_sliceDensity_div {n w : ℕ} (hw : w ∈ weightRange n)
    (t : (ResidueRing n)ˣ) :
    ‖sliceFourier n w (t : ResidueRing n)‖ ≤ Real.sqrt (sliceDensity n w / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.one_le_of_lt (mem_weightRange.mp hw))
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hn_pos).mpr
    (by linarith [mul_norm_sliceFourier_sq_le_sliceDensity hw t]))

/-- Central-window unit-orbit Parseval bound (`intro.tex` line 211): `‖Ŝ_w(t)‖ ≪_C n^{-3/4}`. -/
theorem norm_sliceFourier_le_centralWindow_parseval (C : ℝ) :
    ∃ c > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n →
      ∀ t : (ResidueRing n)ˣ,
        ‖sliceFourier n w (t : ResidueRing n)‖ ≤ c * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨_, _, c₂, hc₂, hdens⟩ := sliceDensity_centralWindow_asymp C
  refine ⟨Real.sqrt c₂, Real.sqrt_pos.mpr hc₂, fun n hn w hw hwin t ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv : sliceDensity n w / (n : ℝ) ≤ c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [div_le_iff₀ hn_pos]
    calc sliceDensity n w ≤ c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := (hdens n hn w hw hwin).2
      _ = c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne']; norm_num
  have hsqrt : Real.sqrt (c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      Real.sqrt c₂ * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [Real.sqrt_mul hc₂.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(3 / 2 : ℝ))),
      ← Real.rpow_mul hn_pos.le]; norm_num
  exact (norm_sliceFourier_le_sqrt_sliceDensity_div hw t).trans
    ((Real.sqrt_le_sqrt hdiv).trans_eq hsqrt)

/-! ### 3. Additive dissociation (`intro.tex` lines 200--202) -/

/-- A finite subset `Λ` of an additive commutative group is *dissociated* if all its subsets
have distinct sums, equivalently if every `{-1, 0, 1}`-relation `∑ x ∈ Λ, ε x • x = 0` is
trivial (`intro.tex` line 200). Defined directly via Mathlib's `AddDissociated`. -/
def IsDissociated {α : Type*} [AddCommGroup α] (Λ : Finset α) : Prop :=
  AddDissociated (Λ : Set α)

theorem isDissociated_def {α : Type*} [AddCommGroup α] (Λ : Finset α) :
    IsDissociated Λ = AddDissociated (Λ : Set α) := by rfl

/-- Characterization of `IsDissociated Λ` via vanishing of `{-1, 0, 1}`-relations (`intro.tex`
line 200; Tao--Vu Definition 4.32). -/
theorem isDissociated_iff {α : Type*} [AddCommGroup α] (Λ : Finset α) :
    IsDissociated Λ ↔
      ∀ ε : α → ℤ, (∀ x ∈ Λ, ε x = -1 ∨ ε x = 0 ∨ ε x = 1) →
        ∑ x ∈ Λ, ε x • x = 0 → ∀ x ∈ Λ, ε x = 0 := by
  classical
  rw [isDissociated_def]; constructor
  · intro h ε hε hsum x hx
    let sPos := Λ.filter (fun y ↦ ε y = 1)
    let sNeg := Λ.filter (fun y ↦ ε y = -1)
    have hsplit : ∑ y ∈ Λ, ε y • y = (∑ y ∈ sPos, y) - ∑ y ∈ sNeg, y := by
      dsimp [sPos, sNeg]; rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_; rcases hε y hy with h | h | h <;> simp [h]
    have hset_eq : sPos = sNeg := h (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      (Finset.coe_subset.mpr (Finset.filter_subset _ _)) (sub_eq_zero.mp (hsplit.symm.trans hsum))
    rcases hε x hx with h | h | h
    · have : x ∈ sPos := by rw [hset_eq]; exact Finset.mem_filter.mpr ⟨hx, h⟩
      have := (Finset.mem_filter.mp this).2; omega
    · exact h
    · have : x ∈ sNeg := by rw [← hset_eq]; exact Finset.mem_filter.mpr ⟨hx, h⟩
      have := (Finset.mem_filter.mp this).2; omega
  · intro h t ht u hu heq; dsimp only at heq
    let ε : α → ℤ := fun x ↦ (if x ∈ t then 1 else 0) - (if x ∈ u then 1 else 0)
    have ht_sub : t ⊆ Λ := Finset.coe_subset.mp ht
    have hu_sub : u ⊆ Λ := Finset.coe_subset.mp hu
    have hsum : ∑ x ∈ Λ, ε x • x = 0 := by
      have hterm : ∀ x ∈ Λ, ε x • x = (if x ∈ t then x else 0) - (if x ∈ u then x else 0) :=
        fun x _ ↦ by dsimp [ε]; by_cases h1 : x ∈ t <;> by_cases h2 : x ∈ u <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem Λ t _,
        Finset.sum_ite_mem Λ u _, Finset.inter_eq_right.mpr ht_sub,
        Finset.inter_eq_right.mpr hu_sub, heq, sub_self]
    have h0 := h ε (fun x _ ↦ by
      dsimp [ε]; by_cases h1 : x ∈ t <;> by_cases h2 : x ∈ u <;> simp [h1, h2]) hsum
    ext x; constructor
    · intro hxt; have := h0 x (ht_sub hxt); dsimp [ε] at this
      by_contra hxu; simp [hxt, hxu] at this
    · intro hxu; have := h0 x (hu_sub hxu); dsimp [ε] at this
      by_contra hxt; simp [hxt, hxu] at this

/-- Full-orbit identity `1 + 2 + ... + 2^{n-1} = 0` in `ResidueRing n` (`intro.tex` line 201). -/
theorem sum_two_pow_range_eq_zero (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ResidueRing n) ^ j = 0 := by
  have hnat : ∑ j ∈ Finset.range n, 2 ^ j = modulus n := by
    have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, 2 ^ j + 1 = 2 ^ k := fun k ↦ by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
    have h1 := hgeom n; rw [modulus_def]; omega
  calc ∑ j ∈ Finset.range n, (2 : ResidueRing n) ^ j
      = (((∑ j ∈ Finset.range n, 2 ^ j : ℕ) : ResidueRing n)) := by push_cast; rfl
    _ = (modulus n : ResidueRing n) := by rw [hnat]
    _ = 0 := ZMod.natCast_self (modulus n)

/-- For every `1 ≤ n`, the full orbit `{2^j : 0 ≤ j < n}` fails to be dissociated (`intro.tex`
line 201). -/
theorem not_isDissociated_fullOrbit {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDissociated ((Finset.range n).image (fun j ↦ (2 : ResidueRing n) ^ j)) := by
  rw [isDissociated_iff]; push Not
  refine ⟨fun _ ↦ 1, fun _ _ ↦ Or.inr (Or.inr rfl), ?_,
    ⟨(1 : ResidueRing n), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, by simp⟩, by norm_num⟩⟩
  simp_rw [one_zsmul]
  rw [Finset.sum_image (fun j hj k hk hjk ↦ two_pow_injOn hn le_rfl hj hk hjk)]
  exact sum_two_pow_range_eq_zero n

private lemma signed_two_pow_sum_abs_le (k : ℕ) (δ : ℕ → ℤ)
    (hδ : ∀ j < k, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) :
    |∑ j ∈ Finset.range k, δ j * (2 : ℤ) ^ j| ≤ (2 : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hprev := ih (fun j hj ↦ hδ j (by omega))
    have hstep : |δ k * (2 : ℤ) ^ k| ≤ (2 : ℤ) ^ k := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) k)]
      rcases hδ k (Nat.lt_succ_self k) with h | h | h <;> simp [h]
    exact (abs_add_le _ _).trans (by linarith)

private lemma eq_zero_of_signed_two_pow_sum_eq_zero (k : ℕ) (δ : ℕ → ℤ)
    (hδ : ∀ j < k, δ j = -1 ∨ δ j = 0 ∨ δ j = 1)
    (hsum : ∑ j ∈ Finset.range k, δ j * (2 : ℤ) ^ j = 0) : ∀ j < k, δ j = 0 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [Finset.sum_range_succ] at hsum
    have hprev_le := signed_two_pow_sum_abs_le k δ (fun j hj ↦ hδ j (by omega))
    have hk0 : δ k = 0 := by
      rcases hδ k (Nat.lt_succ_self k) with h | h | h
      · have := (le_abs_self _).trans hprev_le; rw [h] at hsum; linarith
      · exact h
      · have := neg_abs_le (∑ j ∈ Finset.range k, δ j * (2 : ℤ) ^ j); rw [h] at hsum; linarith
    rw [hk0, zero_mul, add_zero] at hsum
    intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
    · exact ih (fun m hm ↦ hδ m (by omega)) hsum j hj_lt
    · exact hk0

/-- The `(n - 1)`-element set `{2^j : 0 ≤ j < n - 1}` is dissociated in `ResidueRing n`
(`intro.tex` line 201). -/
theorem isDissociated_twoPowRange {n : ℕ} (hn : 1 ≤ n) :
    IsDissociated ((Finset.range (n - 1)).image (fun j ↦ (2 : ResidueRing n) ^ j)) := by
  rw [isDissociated_iff]; intro ε hε hsum x hx
  rcases Finset.mem_image.mp hx with ⟨j₀, hj₀, rfl⟩
  by_cases hn1 : n = 1
  · subst hn1; simp at hj₀
  · have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
    let δ : ℕ → ℤ := fun j ↦ ε ((2 : ResidueRing n) ^ j)
    have hδ : ∀ j < n - 1, δ j = -1 ∨ δ j = 0 ∨ δ j = 1 := fun j hj ↦
      hε _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    let S : ℤ := ∑ j ∈ Finset.range (n - 1), δ j * (2 : ℤ) ^ j
    have hS_mod : (S : ResidueRing n) = 0 := by
      calc (S : ResidueRing n)
          = ∑ j ∈ Finset.range (n - 1),
              ε ((2 : ResidueRing n) ^ j) • ((2 : ResidueRing n) ^ j) := by
            dsimp [S, δ]; push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [zsmul_eq_mul]
        _ = ∑ y ∈ (Finset.range (n - 1)).image (fun j ↦ (2 : ResidueRing n) ^ j), ε y • y :=
            (Finset.sum_image (f := fun y ↦ ε y • y)
              (fun j hj k hk hjk ↦ two_pow_injOn hn (by omega) hj hk hjk)).symm
        _ = 0 := hsum
    have hlt_mod : |S| < (modulus n : ℤ) := by
      have h1 := signed_two_pow_sum_abs_le (n - 1) δ hδ
      have h2pow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show 1 ≤ n - 1 by omega)
      have hm_cast : (modulus n : ℤ) = (2 : ℤ) ^ n - 1 := by
        rw [modulus_def, Int.ofNat_sub (Nat.one_le_pow n 2 (by omega))]; norm_cast
      linarith
    have hS0 := Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd S (modulus n)).mp hS_mod) hlt_mod
    exact eq_zero_of_signed_two_pow_sum_eq_zero (n - 1) δ hδ hS0 j₀ (Finset.mem_range.mp hj₀)

/-- Every unit dilate `t * {2^j : 0 ≤ j < n - 1}` is dissociated (`intro.tex` line 202). -/
theorem isDissociated_unit_mul_twoPowRange {n : ℕ} (hn : 1 ≤ n) (t : (ResidueRing n)ˣ) :
    IsDissociated
      ((Finset.range (n - 1)).image (fun j ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j)) := by
  let e : ResidueRing n ≃+ ResidueRing n :=
    { toFun := fun x ↦ ((t⁻¹ : (ResidueRing n)ˣ) : ResidueRing n) * x
      invFun := fun x ↦ (t : ResidueRing n) * x
      left_inv := fun x ↦ Units.mul_inv_cancel_left t x
      right_inv := fun x ↦ Units.inv_mul_cancel_left t x
      map_add' := fun x y ↦ mul_add _ x y }
  have hpre : e ⁻¹' (((Finset.range (n - 1)).image (fun j ↦ (2 : ResidueRing n) ^ j) :
      Finset (ResidueRing n)) : Set (ResidueRing n)) =
      (((Finset.range (n - 1)).image (fun j ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j) :
        Finset (ResidueRing n)) : Set (ResidueRing n)) := by
    ext x; simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, e,
      AddEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, by rw [hxj, Units.mul_inv_cancel_left t x]⟩,
      fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, by rw [← hxj, Units.inv_mul_cancel_left t _]⟩⟩
  rw [isDissociated_def, ← hpre]
  exact (AddEquiv.addDissociated_preimage e).mpr
    ((isDissociated_def _).mp (isDissociated_twoPowRange hn))

/-- Mathlib `AddDissociated` version of `isDissociated_twoPowRange`. -/
theorem addDissociated_twoPowRange {n : ℕ} (hn : 1 ≤ n) :
    AddDissociated (((Finset.range (n - 1)).image (fun j ↦ (2 : ResidueRing n) ^ j) :
      Finset (ResidueRing n)) : Set (ResidueRing n)) :=
  (isDissociated_def _).mp (isDissociated_twoPowRange hn)

/-- Mathlib `AddDissociated` version of `isDissociated_unit_mul_twoPowRange`. -/
theorem addDissociated_unit_mul_twoPowRange {n : ℕ} (hn : 1 ≤ n) (t : (ResidueRing n)ˣ) :
    AddDissociated
      (((Finset.range (n - 1)).image (fun j ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j) :
        Finset (ResidueRing n)) : Set (ResidueRing n)) :=
  (isDissociated_def _).mp (isDissociated_unit_mul_twoPowRange hn t)

/-! ### 4. Max-coefficient ternary error bound and `-1` lower bound (`intro.tex` 218--226) -/

/-- Maximum nonzero Fourier coefficient `M_w = max_{t ≠ 0} ‖Ŝ_w(t)‖` (`intro.tex` line 218). -/
noncomputable def maxNonzeroSliceFourier (n w : ℕ) : ℝ :=
  if h : (nonzeroResidues n).Nonempty then
    (nonzeroResidues n).sup' h (fun t ↦ ‖sliceFourier n w t‖)
  else 0

theorem maxNonzeroSliceFourier_def (n w : ℕ) :
    maxNonzeroSliceFourier n w = if h : (nonzeroResidues n).Nonempty then
      (nonzeroResidues n).sup' h (fun t ↦ ‖sliceFourier n w t‖) else 0 := by rfl

/-- Nonnegativity `0 ≤ M_w`. -/
theorem maxNonzeroSliceFourier_nonneg (n w : ℕ) : 0 ≤ maxNonzeroSliceFourier n w := by
  rw [maxNonzeroSliceFourier_def]; split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact (norm_nonneg _).trans (Finset.le_sup' (fun s ↦ ‖sliceFourier n w s‖) ht)
  · exact le_rfl

/-- Pointwise bound `‖Ŝ_w(t)‖ ≤ M_w` for `t ∈ nonzeroResidues n`. -/
theorem norm_sliceFourier_le_maxNonzeroSliceFourier {n w : ℕ} {t : ResidueRing n}
    (ht : t ∈ nonzeroResidues n) : ‖sliceFourier n w t‖ ≤ maxNonzeroSliceFourier n w := by
  rw [maxNonzeroSliceFourier_def]; split_ifs with h
  · exact Finset.le_sup' (fun s ↦ ‖sliceFourier n w s‖) ht
  · exact absurd ⟨t, ht⟩ h

/-- Max-coefficient ternary representation error bound (`intro.tex` lines 220--223):
`|r_{a_0 S_w + a_1 S_w + a_2 S_w}(x) - N^2 δ_w^3| ≤ N^2 M_w δ_w`. -/
theorem abs_repCount_sub_le_maxNonzeroSliceFourier {n w : ℕ} (hw : w ∈ weightRange n)
    (a : Fin 3 → (ResidueRing n)ˣ) (x : ResidueRing n) :
    |(repCount (fun j ↦ unitDilate (a j) (hammingSlice n w)) x : ℝ) -
      (modulus n : ℝ) ^ 2 * (sliceDensity n w) ^ 3| ≤
      (modulus n : ℝ) ^ 2 * maxNonzeroSliceFourier n w * sliceDensity n w := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  let A : Fin 3 → Finset (ResidueRing n) := fun j ↦ unitDilate (a j) (hammingSlice n w)
  have hrep := repCount_eq_fourier_sum hn (by omega : 1 ≤ 3) A x
  have hprod : ∀ t : ResidueRing n, (∏ j : Fin 3, setFourier (A j) t) =
      sliceFourier n w ((a 0 : ResidueRing n) * t) * sliceFourier n w ((a 1 : ResidueRing n) * t) *
      sliceFourier n w ((a 2 : ResidueRing n) * t) := fun t ↦ by
    simp only [Fin.prod_univ_three, A, setFourier_unitDilate hn, ← sliceFourier_apply]
  simp_rw [hprod] at hrep
  rw [show (3 - 1 : ℕ) = 2 by rfl, sum_residueUniv_eq_add_sum_nonzeroResidues hn] at hrep
  simp_rw [mul_zero, addCharN_zero, mul_one, sliceFourier_zero hn w] at hrep
  rw [mul_add] at hrep
  have hsub : (((repCount A x : ℝ) - (modulus n : ℝ) ^ 2 * (sliceDensity n w) ^ 3 : ℝ) : ℂ) =
      (modulus n : ℂ) ^ 2 * ∑ t ∈ nonzeroResidues n, sliceFourier n w ((a 0 : ResidueRing n) * t) *
        sliceFourier n w ((a 1 : ResidueRing n) * t) *
        sliceFourier n w ((a 2 : ResidueRing n) * t) * addCharN (x * t) := by
    push_cast; rw [hrep]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub, norm_mul, norm_pow, Complex.norm_natCast]
  have hparseval : ∀ j : Fin 3,
      ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w ((a j : ResidueRing n) * t)‖ ^ 2 ≤
        sliceDensity n w := fun j ↦ by
    rw [sum_nonzeroResidues_unitMul hn (a j) (fun s ↦ ‖sliceFourier n w s‖ ^ 2)]
    calc ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 2
        ≤ ∑ t ∈ residueUniv n, ‖sliceFourier n w t‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          rw [nonzeroResidues_def]; exact Finset.erase_subset 0 (residueUniv n)
      _ = sliceDensity n w := by
          simp_rw [sliceFourier_apply]; rw [sum_norm_setFourier_sq hn, sliceDensity_def]
  have hsum_le :
      ‖∑ t ∈ nonzeroResidues n, sliceFourier n w ((a 0 : ResidueRing n) * t) *
        sliceFourier n w ((a 1 : ResidueRing n) * t) *
        sliceFourier n w ((a 2 : ResidueRing n) * t) * addCharN (x * t)‖ ≤
      maxNonzeroSliceFourier n w * sliceDensity n w := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w ((a 0 : ResidueRing n) * t) *
            sliceFourier n w ((a 1 : ResidueRing n) * t) *
            sliceFourier n w ((a 2 : ResidueRing n) * t) * addCharN (x * t)‖
        ≤ ∑ t ∈ nonzeroResidues n, maxNonzeroSliceFourier n w *
            ((‖sliceFourier n w ((a 1 : ResidueRing n) * t)‖ ^ 2 +
              ‖sliceFourier n w ((a 2 : ResidueRing n) * t)‖ ^ 2) * (1 / 2)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [norm_mul, norm_mul, norm_mul, norm_addCharN hn, mul_one, mul_assoc]
          have ht0 : (a 0 : ResidueRing n) * t ∈ nonzeroResidues n :=
            (mem_nonzeroResidues_iff hn).mpr
              ((Units.mul_right_eq_zero (a 0)).not.mpr ((mem_nonzeroResidues_iff hn).mp ht))
          have ham : ‖sliceFourier n w ((a 1 : ResidueRing n) * t)‖ *
              ‖sliceFourier n w ((a 2 : ResidueRing n) * t)‖ ≤
              (‖sliceFourier n w ((a 1 : ResidueRing n) * t)‖ ^ 2 +
                ‖sliceFourier n w ((a 2 : ResidueRing n) * t)‖ ^ 2) * (1 / 2) := by
            linarith [two_mul_le_add_sq ‖sliceFourier n w ((a 1 : ResidueRing n) * t)‖
              ‖sliceFourier n w ((a 2 : ResidueRing n) * t)‖]
          exact mul_le_mul (norm_sliceFourier_le_maxNonzeroSliceFourier ht0) ham
            (by positivity) (maxNonzeroSliceFourier_nonneg n w)
      _ = maxNonzeroSliceFourier n w *
            (((∑ t ∈ nonzeroResidues n, ‖sliceFourier n w ((a 1 : ResidueRing n) * t)‖ ^ 2) +
              (∑ t ∈ nonzeroResidues n, ‖sliceFourier n w ((a 2 : ResidueRing n) * t)‖ ^ 2)) *
              (1 / 2)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ maxNonzeroSliceFourier n w * ((sliceDensity n w + sliceDensity n w) * (1 / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (add_le_add (hparseval 1) (hparseval 2)) (by positivity))
            (maxNonzeroSliceFourier_nonneg n w)
      _ = maxNonzeroSliceFourier n w * sliceDensity n w := by ring
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- Pointwise lower bound at `-1` (`intro.tex` line 225): for sufficiently large `n`,
`‖Ŝ_{w_n}(-1)‖ ≫ n^{-1}`. -/
theorem norm_sliceFourier_optimalWeight_neg_one_lower :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ (-1 : ℝ) ≤ ‖sliceFourier n (optimalWeight n) (-1)‖ := by
  obtain ⟨_, _, cb, hcb, hbinom⟩ := binom_optimalWeight_asymp
  obtain ⟨ce, hce, N₀, hN₀⟩ := hypergeom_expectation_lower
  refine ⟨cb * ce, by positivity, max 5 N₀, fun n hn ↦ ?_⟩
  have hn5 : 5 ≤ n := (le_max_left 5 N₀).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw := optimalWeight_mem_weightRange hn5
  have hd_lb : cb * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (n.choose (optimalWeight n) : ℝ) / (modulus n : ℝ) :=
    (le_div_iff₀ (modulus_cast_pos (by omega))).mpr (by linarith [(hbinom n hn5).2.1])
  rw [sliceFourier_neg_one_eq hw, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc cb * ce * (n : ℝ) ^ (-1 : ℝ)
      = (cb * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (ce * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [← hrpow]; ring
    _ ≤ ((n.choose (optimalWeight n) : ℝ) / (modulus n : ℝ)) *
          ‖sliceExpectationChar n (optimalWeight n)‖ :=
        mul_le_mul hd_lb (hN₀ n ((le_max_right 5 N₀).trans hn)) (by positivity) (by positivity)

/-- Lower bound `M_{w_n} ≫ n^{-1}` (`intro.tex` lines 224--225). -/
theorem maxNonzeroSliceFourier_optimalWeight_lower :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ (-1 : ℝ) ≤ maxNonzeroSliceFourier n (optimalWeight n) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := norm_sliceFourier_optimalWeight_neg_one_lower
  refine ⟨c, hc, max 3 N₀, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
  have h7 := seven_le_modulus hn3
  have hneg1 : (-1 : ResidueRing n) ∈ nonzeroResidues n := by
    rw [mem_nonzeroResidues_iff (by omega), neg_ne_zero]
    have : NeZero (modulus n) := ⟨modulus_ne_zero (by omega)⟩
    intro h1; have hv := congrArg ZMod.val h1
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  exact (hN₀ n ((le_max_right 3 N₀).trans hn)).trans
    (norm_sliceFourier_le_maxNonzeroSliceFourier hneg1)

/-- The shifted-central weight `w_n = ⌊n / 2 + √n⌋₊` lies in the central window with `C = 1`. -/
theorem optimalWeight_mem_centralWindow {n : ℕ} (hn : 1 ≤ n) :
    |(optimalWeight n : ℝ) - (n : ℝ) / 2| ≤ 1 * Real.sqrt n := by
  have hfl := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) / 2 + Real.sqrt n)
  have hlt := Nat.lt_floor_add_one ((n : ℝ) / 2 + Real.sqrt n)
  have hs1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  rw [← optimalWeight_def] at hfl hlt
  rw [one_mul, abs_le]; constructor <;> linarith

/-- Obstruction remark (`intro.tex` lines 224--226): `M_{w_n} δ_{w_n} ≫ δ_{w_n}^3`, so the
max-coefficient ternary bound `N^2 M_{w_n} δ_{w_n}` is not `o(N^2 δ_{w_n}^3)`. -/
theorem maxNonzeroSliceFourier_mul_sliceDensity_optimalWeight_lower :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (sliceDensity n (optimalWeight n)) ^ 3 ≤
        maxNonzeroSliceFourier n (optimalWeight n) * sliceDensity n (optimalWeight n) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := maxNonzeroSliceFourier_optimalWeight_lower
  obtain ⟨_, _, _, _, hbinom⟩ := binom_optimalWeight_asymp
  refine ⟨c / 4, by positivity, max 5 N₀, fun n hn ↦ ?_⟩
  have hn5 : 5 ≤ n := (le_max_left 5 N₀).trans hn
  have hN : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
  have hdens_nn : 0 ≤ sliceDensity n (optimalWeight n) := by
    rw [sliceDensity_def, setDensity_def]; positivity
  have hdens_le : sliceDensity n (optimalWeight n) ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [sliceDensity_def, setDensity_def, card_hammingSlice (optimalWeight_mem_weightRange hn5),
      div_le_iff₀ hN]
    linarith [(hbinom n hn5).2.2]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : (sliceDensity n (optimalWeight n)) ^ 2 ≤ 4 * (n : ℝ) ^ (-1 : ℝ) := by
    calc (sliceDensity n (optimalWeight n)) ^ 2
        ≤ (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ hdens_nn hdens_le 2
      _ = 4 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 4 * (n : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hcomb : (c / 4) * (sliceDensity n (optimalWeight n)) ^ 2 ≤
      maxNonzeroSliceFourier n (optimalWeight n) := by
    calc (c / 4) * (sliceDensity n (optimalWeight n)) ^ 2
        ≤ (c / 4) * (4 * (n : ℝ) ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = c * (n : ℝ) ^ (-1 : ℝ) := by ring
      _ ≤ maxNonzeroSliceFourier n (optimalWeight n) := hN₀ n ((le_max_right 5 N₀).trans hn)
  calc (c / 4) * (sliceDensity n (optimalWeight n)) ^ 3
      = (c / 4) * (sliceDensity n (optimalWeight n)) ^ 2 * sliceDensity n (optimalWeight n) := by
        ring
    _ ≤ maxNonzeroSliceFourier n (optimalWeight n) * sliceDensity n (optimalWeight n) :=
        mul_le_mul_of_nonneg_right hcomb hdens_nn

end Papers.arxiv_2609_08056
