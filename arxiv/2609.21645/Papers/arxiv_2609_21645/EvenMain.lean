module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_21645.AppendixCDF
public import Papers.arxiv_2609_21645.CameronDezaFrankl
public import Papers.arxiv_2609_21645.EvenWreathAndHoffman
public import Papers.arxiv_2609_21645.OddConstructions
public import Papers.arxiv_2609_21645.OptimizationBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorems and Parity Summary for Even-Intersecting Permutations

Combines the weighted Hoffman / LP optimization upper bound, the wreath-product lower bound,
the Cameron--Deza--Frankl asymptotic comparison, and the odd-`n` constructions to prove the
headline results of *Even-Intersecting Families of Permutations* (`arXiv:2609.21645`):

* `Papers.arxiv_2609_21645.evenWreathFamilyFin`,
  `Papers.arxiv_2609_21645.isEvenIntersecting_evenWreathFamilyFin`,
  `Papers.arxiv_2609_21645.card_evenWreathFamilyFin`: `S_2 ≀ S_{n/2}` embedded in `S_n` for
  even `n`, proving `n!! ≤ M(n)` with an explicit extremal family.
* `Papers.arxiv_2609_21645.even_upper_bound`, `Papers.arxiv_2609_21645.even_main_result`,
  `Papers.arxiv_2609_21645.even_upper_bound_little_o`: Theorem 1 (`thm:main_result`) and its
  `e^{n/2 + o(n)} n!!` form (`M(n) ≤ exp(n/2 + C n^{3/4} log n) n!!` and `n!! ≤ M(n)`).
* `Papers.arxiv_2609_21645.even_cdf_full_bound`,
  `Papers.arxiv_2609_21645.even_improvement_over_cdf`: Eq. `eq:CDF-even-bound` and the
  exponential `(8/e)^{n/2 - o(n)}` improvement over the Cameron--Deza--Frankl character sum.
* `Papers.arxiv_2609_21645.maxEvenIntersecting_one_eq`,
  `Papers.arxiv_2609_21645.maxEvenIntersecting_two_eq`,
  `Papers.arxiv_2609_21645.eight_le_maxEvenIntersecting_four`,
  `Papers.arxiv_2609_21645.odd_tight_bound_seventeen_witness`,
  `Papers.arxiv_2609_21645.even_odd_bounds_summary`: concrete non-vacuity checks and unified
  even/odd theorem summary.

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):
* `L191-L200` (`eq:CDF-even-bound`): `even_cdf_full_bound`.
* `L221-L234` (`thm:main_result`) and `L1267-L1308`: `even_upper_bound`, `even_main_result`,
  `even_upper_bound_little_o`, `even_improvement_over_cdf`.
* `L240-L264` (`Thm:loose lower bound`, `Thm:tight lower bound`): `even_odd_bounds_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open scoped Nat
open Finset Equiv

/-! ### Part 1: Wreath-Product Family on `Fin n` and Even Main Theorem -/

section EvenMainTheorem

private theorem card_permInter_permCongr {m n : ℕ} (e : Fin m ≃ Fin n)
    (σ π : Perm (Fin m)) :
    #(permInter (Equiv.permCongr e σ) (Equiv.permCongr e π)) = #(permInter σ π) := by
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [mem_permInter_iff, Equiv.permCongr_apply, Equiv.permCongr_apply,
      e.apply_eq_iff_eq] at hy
    exact mem_permInter_iff.mpr hy
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    rw [mem_permInter_iff] at hx
    exact ⟨e x, mem_permInter_iff.mpr (by simp [Equiv.permCongr_apply, hx]),
      e.symm_apply_apply x⟩

/-- The wreath-product family `S_2 ≀ S_{n/2}` embedded inside `S_n` for even `n`. -/
noncomputable def evenWreathFamilyFin {n : ℕ} (hn : Even n) : Finset (Perm (Fin n)) :=
  (evenWreathFamily (n / 2)).image
    (Equiv.permCongr (finCongr (by rcases hn with ⟨m, rfl⟩; omega)))

/-- Definitional unfolding of `evenWreathFamilyFin`. -/
theorem evenWreathFamilyFin_def {n : ℕ} (hn : Even n) :
    evenWreathFamilyFin hn =
      (evenWreathFamily (n / 2)).image
        (Equiv.permCongr (finCongr (by rcases hn with ⟨m, rfl⟩; omega))) := (rfl)

/-- For every even `n`, `evenWreathFamilyFin hn` is an even-intersecting family in `S_n`. -/
theorem isEvenIntersecting_evenWreathFamilyFin {n : ℕ} (hn : Even n) :
    IsEvenIntersecting (evenWreathFamilyFin hn) := by
  rw [evenWreathFamilyFin_def, isEvenIntersecting_iff]
  rintro _ hσ _ hτ hne
  rcases Finset.mem_image.mp hσ with ⟨σ, hσF, rfl⟩
  rcases Finset.mem_image.mp hτ with ⟨τ, hτF, rfl⟩
  have hne' : σ ≠ τ := fun h ↦ hne (congrArg (Equiv.permCongr _) h)
  rw [card_permInter_permCongr]
  exact isEvenIntersecting_iff.mp (isEvenIntersecting_evenWreathFamily (n / 2)) σ hσF τ hτF hne'

/-- For every even `n`, `#(evenWreathFamilyFin hn) = n!!`. -/
theorem card_evenWreathFamilyFin {n : ℕ} (hn : Even n) :
    #(evenWreathFamilyFin hn) = n‼ := by
  rw [evenWreathFamilyFin_def, Finset.card_image_of_injective _ (Equiv.permCongr _).injective,
    card_evenWreathFamily]
  congr 1
  rcases hn with ⟨m, rfl⟩
  omega

private theorem factorial_div_pred_doubleFactorial_real {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) / (((n - 1)‼ : ℕ) : ℝ) = (n‼ : ℝ) := by
  have hnat : n ! = n‼ * (n - 1)‼ := by
    have h := Nat.factorial_eq_mul_doubleFactorial (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have hne : (((n - 1)‼ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (n - 1)).ne'
  rw [hnat, Nat.cast_mul, mul_div_cancel_right₀ _ hne]

/-- **Upper bound of Theorem 1 (`thm:main_result`)**: there exist `C > 0` and `n₀` such that for
every even `n ≥ n₀`, `M(n) ≤ exp(n / 2 + C n^{3/4} log n) * n!!`. -/
theorem even_upper_bound :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ {n : ℕ}, Even n → n₀ ≤ n →
        (maxEvenIntersecting n : ℝ) ≤
          Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
            (n‼ : ℝ) := by
  obtain ⟨C, n₁, hC_pos, hdual⟩ := dual_opt_bound_even
  refine ⟨C, max n₁ 4, hC_pos, fun {n} hn hn_le ↦ ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left n₁ 4).trans hn_le
  have hn₄ : 4 ≤ n := (le_max_right n₁ 4).trans hn_le
  let E : ℝ := Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ))
  let B : ℝ := E / (((n - 1)‼ : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hfac := maxEvenIntersecting_le_factorial_mul_of_dual_bound hn hn₄ B hB_nn
    fun x z hx_nn hx_sum hz ↦ hdual hn hn₁ x z hx_nn hx_sum hz
  refine hfac.trans_eq ?_
  calc (n ! : ℝ) * B
      = E * ((n ! : ℝ) / (((n - 1)‼ : ℕ) : ℝ)) := by dsimp [B]; ring
    _ = E * (n‼ : ℝ) := by rw [factorial_div_pred_doubleFactorial_real (by omega)]

/-- **Main Theorem (`thm:main_result`, `eq:main-even-intro`)**: there exist absolute constants
`C > 0` and `n₀ ∈ ℕ` such that for every even `n ≥ n₀`,
`n!! ≤ M(n) ≤ exp(n / 2 + C n^{3/4} log n) * n!!`,
with the lower bound attained by `evenWreathFamilyFin hn` (`S_2 ≀ S_{n/2}`). -/
theorem even_main_result :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ {n : ℕ} (hn : Even n), n₀ ≤ n →
        (n‼ : ℝ) ≤ (maxEvenIntersecting n : ℝ) ∧
        (maxEvenIntersecting n : ℝ) ≤
          Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
            (n‼ : ℝ) ∧
        IsEvenIntersecting (evenWreathFamilyFin hn) ∧
        #(evenWreathFamilyFin hn) = n‼ := by
  obtain ⟨C, n₀, hC_pos, hupp⟩ := even_upper_bound
  refine ⟨C, n₀, hC_pos, fun {n} hn hn₀ ↦ ?_⟩
  refine ⟨?_, hupp hn hn₀, isEvenIntersecting_evenWreathFamilyFin hn, card_evenWreathFamilyFin hn⟩
  exact_mod_cast doubleFactorial_le_maxEvenIntersecting hn

/-- **Little-`o` asymptotic form of Theorem 1 (`main.tex` L104, L1300--1303)**:
for every `ε > 0`, for all sufficiently large even `n`,
`M(n) ≤ exp(n / 2 + ε n) * n!!`. -/
theorem even_upper_bound_little_o :
    ∀ ε > 0, ∃ n₀ : ℕ,
      ∀ {n : ℕ}, Even n → n₀ ≤ n →
        (maxEvenIntersecting n : ℝ) ≤
          Real.exp ((n : ℝ) / 2 + ε * (n : ℝ)) * (n‼ : ℝ) := by
  intro ε hε
  obtain ⟨n₁, hdual⟩ := dual_opt_bound_little_o ε hε
  refine ⟨max n₁ 4, fun {n} hn hn_le ↦ ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left n₁ 4).trans hn_le
  have hn₄ : 4 ≤ n := (le_max_right n₁ 4).trans hn_le
  let E : ℝ := Real.exp ((n : ℝ) / 2 + ε * (n : ℝ))
  let B : ℝ := E / (((n - 1)‼ : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hfac := maxEvenIntersecting_le_factorial_mul_of_dual_bound hn hn₄ B hB_nn
    fun x z hx_nn hx_sum hz ↦ hdual hn hn₁ x z hx_nn hx_sum hz
  refine hfac.trans_eq ?_
  calc (n ! : ℝ) * B
      = E * ((n ! : ℝ) / (((n - 1)‼ : ℕ) : ℝ)) := by dsimp [B]; ring
    _ = E * (n‼ : ℝ) := by rw [factorial_div_pred_doubleFactorial_real (by omega)]

end EvenMainTheorem

/-! ### Part 2: Cameron--Deza--Frankl Comparison and Exponential Improvement -/

section CDFComparison

/-- **Full Cameron--Deza--Frankl bound for even `n` (`eq:CDF-even-bound`)**:
`M(n) ≤ S(n) = 8^{n/2 + O(log n)} n!!` for every even `n ≥ 4`. -/
theorem even_cdf_full_bound :
    ∃ C > 0, ∀ {n : ℕ}, Even n → 4 ≤ n →
      (maxEvenIntersecting n : ℝ) ≤ (cdfCharSum n : ℝ) ∧
      (8 : ℝ) ^ ((n : ℝ) / 2 - C * Real.log n) * (n‼ : ℝ) ≤ (cdfCharSum n : ℝ) ∧
      (cdfCharSum n : ℝ) ≤ (8 : ℝ) ^ ((n : ℝ) / 2 + C * Real.log n) * (n‼ : ℝ) := by
  obtain ⟨C, hC_pos, hS⟩ := cdfCharSum_asymptotic
  refine ⟨C, hC_pos, fun {n} hn hn4 ↦ ?_⟩
  have hM : (maxEvenIntersecting n : ℝ) ≤ (cdfCharSum n : ℝ) := by
    exact_mod_cast maxEvenIntersecting_le_cdfCharSum hn
  exact ⟨hM, (hS n hn hn4).1, (hS n hn hn4).2⟩

/-- **Exponential `(8/e)^{n/2 - o(n)}` improvement over Cameron--Deza--Frankl (`main.tex`
L233--234)**: for the constant `C > 0` in `even_upper_bound` and every `ε > 0`, all sufficiently
large even `n` satisfy both the upper bound `M(n) ≤ U(n)` and
`(8 / e)^{n/2 - ε n} * U(n) ≤ S(n)`. -/
theorem even_improvement_over_cdf :
    ∃ C > 0, ∀ ε > 0, ∃ n₀ : ℕ,
      ∀ {n : ℕ}, Even n → n₀ ≤ n →
        (maxEvenIntersecting n : ℝ) ≤
          Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
            (n‼ : ℝ) ∧
        (8 / Real.exp 1) ^ ((n : ℝ) / 2 - ε * (n : ℝ)) *
          (Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
            (n‼ : ℝ)) ≤ (cdfCharSum n : ℝ) := by
  obtain ⟨C₁, n₁, hC₁_pos, hupp⟩ := even_upper_bound
  obtain ⟨C₂, hC₂_pos, hcdf⟩ := even_cdf_full_bound
  have hexp_lt8 : Real.exp 1 < 8 := Real.exp_one_lt_three.trans (by norm_num)
  have hlog8_sub_pos : 0 < Real.log 8 - 1 := by
    have hlog_eq : Real.log (8 / Real.exp 1) = Real.log 8 - 1 := by
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    rw [← hlog_eq]
    exact Real.log_pos ((one_lt_div (Real.exp_pos 1)).mpr hexp_lt8)
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨C₁, hC₁_pos, fun ε hε ↦ ?_⟩
  let K : ℝ := C₂ * Real.log 8 + C₁
  have hK_pos : 0 < K := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge ((8 * K / (ε * (Real.log 8 - 1))) ^ 8)
  refine ⟨max n₁ (max 4 M), fun {n} hn hn_le ↦ ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans hn_le
  have hn₄ : 4 ≤ n := (le_max_left 4 M).trans ((le_max_right _ _).trans hn_le)
  have hnM : M ≤ n := (le_max_right 4 M).trans ((le_max_right _ _).trans hn_le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨hupp hn hn₁, ?_⟩
  have hS_low := (hcdf hn hn₄).2.1
  have h8e_pos : 0 < 8 / Real.exp 1 := div_pos (by norm_num) (Real.exp_pos 1)
  have hlog_8e : Real.log (8 / Real.exp 1) = Real.log 8 - 1 := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_le : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have h := Real.log_rpow hn_pos ((1 : ℝ) / 8)
    linarith [Real.log_le_self (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 8)).le]
  have hrpow34_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow hn1 (by norm_num)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have h8K_le : 8 * K ≤ ε * (Real.log 8 - 1) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : (8 * K / (ε * (Real.log 8 - 1))) ^ 8 ≤ (n : ℝ) :=
      hM.trans (by exact_mod_cast hnM)
    have h2 : ((8 * K / (ε * (Real.log 8 - 1))) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) ≤
        (n : ℝ) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) (by simpa using h1) (by norm_num)
    rw [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
    have hdenom : 0 < ε * (Real.log 8 - 1) := mul_pos hε hlog8_sub_pos
    exact ((div_le_iff₀ hdenom).mp h2).trans_eq (by ring)
  have hsum_le : C₂ * Real.log 8 * Real.log (n : ℝ) +
      C₁ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ) ≤
      ε * (Real.log 8 - 1) * (n : ℝ) := by
    have h1 : C₂ * Real.log 8 * Real.log (n : ℝ) ≤
        C₂ * Real.log 8 * ((n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) := by
      have hc : 0 ≤ C₂ * Real.log 8 := by positivity
      calc C₂ * Real.log 8 * Real.log (n : ℝ)
          = C₂ * Real.log 8 * (1 * Real.log (n : ℝ)) := by ring
        _ ≤ C₂ * Real.log 8 * ((n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow34_ge1 hlog_nn) hc
    have hadd : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8) =
        (n : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc C₂ * Real.log 8 * Real.log (n : ℝ) +
          C₁ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)
        ≤ K * ((n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) := by
          dsimp [K]; linarith
      _ ≤ K * ((n : ℝ) ^ ((3 : ℝ) / 4) * (8 * (n : ℝ) ^ ((1 : ℝ) / 8))) := by gcongr
      _ = (8 * K) * (n : ℝ) ^ ((7 : ℝ) / 8) := by rw [← hadd]; ring
      _ ≤ (ε * (Real.log 8 - 1) * (n : ℝ) ^ ((1 : ℝ) / 8)) * (n : ℝ) ^ ((7 : ℝ) / 8) := by
          gcongr
      _ = ε * (Real.log 8 - 1) * (n : ℝ) := by
          rw [mul_assoc (ε * (Real.log 8 - 1)), ← Real.rpow_add hn_pos,
            show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]
  have hexp_cmp :
      (8 / Real.exp 1) ^ ((n : ℝ) / 2 - ε * (n : ℝ)) *
        Real.exp ((n : ℝ) / 2 + C₁ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) ≤
      (8 : ℝ) ^ ((n : ℝ) / 2 - C₂ * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos h8e_pos, hlog_8e, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8),
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (8 / Real.exp 1) ^ ((n : ℝ) / 2 - ε * (n : ℝ)) *
        (Real.exp ((n : ℝ) / 2 + C₁ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
          (n‼ : ℝ))
      = ((8 / Real.exp 1) ^ ((n : ℝ) / 2 - ε * (n : ℝ)) *
          Real.exp ((n : ℝ) / 2 + C₁ * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ))) *
          (n‼ : ℝ) := by ring
    _ ≤ (8 : ℝ) ^ ((n : ℝ) / 2 - C₂ * Real.log (n : ℝ)) * (n‼ : ℝ) := by gcongr
    _ ≤ (cdfCharSum n : ℝ) := hS_low

end CDFComparison

/-! ### Part 3: Concrete Benchmarks, Non-Vacuity, and Parity Summary -/

section ParitySummary

/-- Exact base value `M(1) = 1`. -/
theorem maxEvenIntersecting_one_eq : maxEvenIntersecting 1 = 1 := by
  refine le_antisymm ?_ (maxEvenIntersecting_pos 1)
  exact (maxEvenIntersecting_le_odd odd_one).trans_eq (by decide)

/-- Exact base value `M(2) = 2` (attained by `S_2 = S_2 ≀ S_1`). -/
theorem maxEvenIntersecting_two_eq : maxEvenIntersecting 2 = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, _, hcard⟩ := exists_isEvenIntersecting_card_eq_maxEvenIntersecting 2
    rw [← hcard]
    have hle := Finset.card_le_univ F
    rw [Fintype.card_perm, Fintype.card_fin] at hle
    exact hle.trans_eq (by decide)
  · exact (doubleFactorial_le_maxEvenIntersecting (by decide : Even 2)).trans_eq' (by decide)

/-- Concrete even-`n` non-vacuity at `n = 4`: `evenWreathFamilyFin` gives an even-intersecting
family of size `8 = 4!!` inside `S_4`, so `8 ≤ M(4)`. -/
theorem eight_le_maxEvenIntersecting_four :
    8 ≤ maxEvenIntersecting 4 ∧
      IsEvenIntersecting (evenWreathFamilyFin (by decide : Even 4)) ∧
      #(evenWreathFamilyFin (by decide : Even 4)) = 8 := by
  have hev : Even 4 := by decide
  refine ⟨(doubleFactorial_le_maxEvenIntersecting hev).trans_eq' (by decide),
    isEvenIntersecting_evenWreathFamilyFin hev,
    (card_evenWreathFamilyFin hev).trans (by decide)⟩

/-- Concrete odd-`n` joint non-vacuity at `n = 17` (`q = 3`): the tight lower bound (`M(17) ≥ 169`)
and Cameron--Deza--Frankl odd upper bound (`M(17) ≤ 257`) hold jointly. -/
theorem odd_tight_bound_seventeen_witness :
    ((17 : ℝ) - Real.sqrt ((17 : ℝ) - 1)) ^ 2 ≤ (maxEvenIntersecting 17 : ℝ) ∧
      (maxEvenIntersecting 17 : ℝ) ≤ ((17 - 1) ^ 2 + 1 : ℝ) ∧
      ((17 : ℝ) - Real.sqrt ((17 : ℝ) - 1)) ^ 2 = 169 ∧
      ((17 - 1 : ℝ) ^ 2 + 1 : ℝ) = 257 := by
  have hlow : ((17 : ℝ) - Real.sqrt ((17 : ℝ) - 1)) ^ 2 ≤ (maxEvenIntersecting 17 : ℝ) := by
    simpa using tight_lower_bound Nat.prime_three.isPrimePow (by decide : Odd 3)
  have hupp : (maxEvenIntersecting 17 : ℝ) ≤ ((17 - 1) ^ 2 + 1 : ℝ) := by
    exact (Nat.cast_le.mpr (maxEvenIntersecting_le_odd (by decide : Odd 17))).trans_eq
      (by norm_num)
  have heq : ((17 : ℝ) - Real.sqrt ((17 : ℝ) - 1)) ^ 2 = 169 := by
    have hs : Real.sqrt ((17 : ℝ) - 1) = 4 := by
      rw [show (17 : ℝ) - 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num
  exact ⟨hlow, hupp, heq, by norm_num⟩

/-- Unified parity summary combining all main even-`n` and odd-`n` bounds of `arXiv:2609.21645`:
* Even `n`: `n!! ≤ M(n) ≤ exp(n / 2 + C n^{3/4} log n) n!!` for `n ≥ n₀` (`thm:main_result`), and
  `M(n) ≤ S(n) ≤ 8^{n/2 + C' log n} n!!` (`eq:CDF-even-bound`).
* Odd `n`: `(n + 1)^2 / 4 - (1 if n ≡ 3 mod 4 else 0) ≤ M(n) ≤ (n - 1)^2 + 1`
  (`Thm:loose lower bound`), and `M(n) ≥ (n - √(n - 1))^2` when `n = (q + 1)^2 + 1` for an odd
  prime power `q` (`Thm:tight lower bound`). -/
theorem even_odd_bounds_summary :
    (∃ (C C' : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < C' ∧
      ∀ {n : ℕ}, Even n →
        (n‼ ≤ maxEvenIntersecting n) ∧
        (n₀ ≤ n → (maxEvenIntersecting n : ℝ) ≤
          Real.exp ((n : ℝ) / 2 + C * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)) *
            (n‼ : ℝ)) ∧
        (4 ≤ n → (maxEvenIntersecting n : ℝ) ≤ (cdfCharSum n : ℝ) ∧
          (cdfCharSum n : ℝ) ≤ (8 : ℝ) ^ ((n : ℝ) / 2 + C' * Real.log n) * (n‼ : ℝ))) ∧
    (∀ {n : ℕ}, Odd n →
      (if n % 4 = 1 then (n + 1) ^ 2 / 4 else (n + 1) ^ 2 / 4 - 1) ≤ maxEvenIntersecting n ∧
      maxEvenIntersecting n ≤ (n - 1) ^ 2 + 1) ∧
    (∀ {q : ℕ}, IsPrimePow q → Odd q →
      let n : ℕ := (q + 1) ^ 2 + 1
      ((n : ℝ) - Real.sqrt ((n : ℝ) - 1)) ^ 2 ≤ (maxEvenIntersecting n : ℝ) ∧
      maxEvenIntersecting n ≤ (n - 1) ^ 2 + 1) := by
  obtain ⟨C, n₀, hC, hupp⟩ := even_upper_bound
  obtain ⟨C', hC', hcdf⟩ := even_cdf_full_bound
  refine ⟨⟨C, C', n₀, hC, hC', fun hn ↦ ⟨doubleFactorial_le_maxEvenIntersecting hn,
    fun hn₀ ↦ hupp hn hn₀, fun hn₄ ↦ ⟨(hcdf hn hn₄).1, (hcdf hn hn₄).2.2⟩⟩⟩,
    fun hn ↦ ⟨loose_lower_bound hn, maxEvenIntersecting_le_odd hn⟩,
    fun hq hq_odd ↦ ⟨tight_lower_bound hq hq_odd,
      maxEvenIntersecting_le_odd (by
        obtain ⟨k, rfl⟩ := hq_odd
        exact ⟨2 * k ^ 2 + 4 * k + 2, by ring⟩)⟩⟩

end ParitySummary

end Papers.arxiv_2609_21645
