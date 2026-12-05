module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Basic
public import Papers.arxiv_2610_07214.Numerics
public import Papers.arxiv_2610_07214.Structure
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Papers.arxiv_2610_07214.IntegerDensityBase
import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
import PaperLib.NumberTheory.RomanoffSumset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer-Argument Squarefree Densities for `arXiv:2610.07214`

This module formalizes Section 4 (`thm:integer`, `rem:abcrole`, and density comparisons) of Shen
Harman and Dana Paquin, *"The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$"*
(`arXiv:2610.07214`). Standard Lean axioms only (zero `megatheorem`, zero `sorry`).

## Main declarations

- `tendsto_integer_subset_squarefree_density_div_six`,
  `tendsto_integer_subset_squarefree_density`, `tendsto_integer_subset_squarefree_density_nat`:
  relative density `dFactor T.card` of `x ≡ 1 [MOD 6]` where forms in `T` are squarefree.
- `hasAsymptoticDensity_integer_subset_squarefree`,
  `hasAsymptoticDensity_integer_subset_squarefree_nat`: `HasAsymptoticDensity` in `k`
  (`x = 6 * k + 1`).
- `tendsto_integer_complete_failure_density`, `tendsto_integer_complete_failure_density_nat`,
  `hasAsymptoticDensity_integer_complete_failure`,
  `hasAsymptoticDensity_integer_complete_failure_nat`: complete-failure density `rhoZ4`.
- `dFactor_one_eq_nine_div_pi_sq`, `integer_vs_prime_density_comparisons`: `d_1 = 9 / π^2` and
  comparisons among `rhoZ4`, `rhoFactor 4`, `(1 - eFactor 1)^4`, and `(1 - dFactor 1)^4`.
- `linearForm_dvd_resultant_of_dvd_both`, `linearForm_sq_dvd_card_le_one_of_large_prime`:
  resultant separation bound (`rem:abcrole`).
-/

namespace Papers.arxiv_2610_07214

public section

private lemma card_filter_congr' {α : Type*} (s : Finset α) (p q : α → Prop)
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card := by
  refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
  · rw [@Finset.mem_filter] at hx; exact (@Finset.mem_filter α q dq s x).mpr
      ⟨hx.1, (h x hx.1).mp hx.2⟩
  · rw [@Finset.mem_filter] at hx; exact ⟨x, (@Finset.mem_filter α p dp s x).mpr
      ⟨hx.1, (h x hx.1).mpr hx.2⟩, rfl⟩

private lemma ncard_Icc_filter_eq {P : ℕ → Prop} [DecidablePred P] (n : ℕ) :
    {x : ℕ | 1 ≤ x ∧ x ≤ n ∧ P x}.ncard = ((Finset.Icc 1 n).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [Finset.mem_Icc, and_assoc]

/-! ### 1. Integer-Argument Subset Squarefree Density (`thm:integer`) -/

/-- Theorem `thm:integer` (count `N_T(X) / (X / 6) → d_{|T|}`): for every `T : Finset (Fin 4)`,
the positive integers `x ≤ X` with `x ≡ 1 [MOD 6]` where all forms in `T` are squarefree have
count asymptotic to `(X / 6) * dFactor T.card`. -/
theorem tendsto_integer_subset_squarefree_density_div_six (T : Finset (Fin 4)) :
    Filter.Tendsto
      (fun X : ℝ ↦
        ({x : ℕ | 1 ≤ x ∧ x ≤ ⌊X⌋₊ ∧ x ≡ 1 [MOD 6] ∧
            ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i)}.ncard : ℝ) /
        (X / 6))
      Filter.atTop (nhds (dFactor T.card)) := by
  classical
  simp_rw [ncard_Icc_filter_eq]
  let z : ℝ → ℝ := fun X ↦ (1 / 4 : ℝ) * Real.log X
  let P : ℝ → Finset ℕ := fun X ↦ (Nat.primesLE ⌊z X⌋₊).filter (5 ≤ ·)
  let N_T : ℝ → ℕ := fun X ↦ ((Finset.Icc 1 ⌊X⌋₊).filter
    (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i))).card
  let A_z : ℝ → ℕ := fun X ↦ ((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦
    x ≡ 1 [MOD 6] ∧ ∀ q ∈ P X, ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card
  let E_prod : ℝ → ℝ := fun X ↦ ∏ q ∈ P X, (1 - (T.card : ℝ) / (q : ℝ) ^ 2)
  have hz_atTop : Filter.Tendsto z Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) Real.tendsto_log_atTop
  have hE_lim : Filter.Tendsto E_prod Filter.atTop (nhds (dFactor T.card)) :=
    (tendsto_prod_primesLE_dFactor T.card).comp hz_atTop
  have hsqrt_lim : Filter.Tendsto (fun X : ℝ ↦ Real.sqrt (6 * X) / X) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun X : ℝ ↦ Real.sqrt 6 * X ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt 6)
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
    rw [Real.sqrt_mul (by norm_num), mul_div_assoc]; congr 1
    rw [Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow X, inv_eq_one_div,
      div_eq_div_iff (Real.sqrt_ne_zero'.mpr hX) hX.ne', one_mul, Real.mul_self_sqrt hX.le]
  have hrpow_lim : Filter.Tendsto (fun X : ℝ ↦ X ^ (Real.log 2 - 1)) Filter.atTop (nhds 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop
      (sub_pos.mpr (lt_trans Real.log_two_lt_d9 (by norm_num) : Real.log 2 < 1))
  have herr_lim : Filter.Tendsto (fun X : ℝ ↦
      12 * X ^ (Real.log 2 - 1) +
        24 * (1 / (⌊z X⌋₊ : ℝ) + Real.sqrt (6 * X) / X)) Filter.atTop (nhds 0) := by
    simpa [z] using (hrpow_lim.const_mul 12).add
      ((tendsto_one_div_floor_quarter_log.add hsqrt_lim).const_mul 24)
  have hdiff_lim : Filter.Tendsto (fun X : ℝ ↦ |(N_T X : ℝ) / (X / 6) - E_prod X|)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hz_atTop (Filter.eventually_ge_atTop (1 : ℝ))] with X hX hz1
    have hsieve := sieve_count_approx T (by linarith : 0 ≤ X) (z := z X)
    have hQ := prod_primes_sq_le_rpow_log_two hX
    have htail := sieve_tail_sub_le T hX (Nat.le_floor (by simpa using hz1))
    have hA_eq : ∀ d₁, (@Finset.filter ℕ (fun x : ℕ ↦ x ≡ 1 [MOD 6] ∧
        ∀ q ∈ P X, ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i) d₁ (Finset.Icc 1 ⌊X⌋₊)).card =
        A_z X := fun _ ↦ card_filter_congr' _ _ _ fun _ _ ↦ Iff.rfl
    have hN_eq : ∀ d₁, (@Finset.filter ℕ (fun x : ℕ ↦ x ≡ 1 [MOD 6] ∧
        ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i).natAbs) d₁ (Finset.Icc 1 ⌊X⌋₊)).card =
        N_T X := fun _ ↦ card_filter_congr' _ _ _ fun _ _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ Int.squarefree_natAbs
    dsimp only at hsieve htail; rw [hA_eq] at hsieve htail; rw [hN_eq] at htail
    have hcomb : |(N_T X : ℝ) - (X / 6) * E_prod X| ≤
        2 * X ^ Real.log 2 + 4 * (X / (⌊z X⌋₊ : ℝ) + Real.sqrt (6 * X)) := by
      have hNA : |(N_T X : ℝ) - (A_z X : ℝ)| ≤ 4 * (X / (⌊z X⌋₊ : ℝ) + Real.sqrt (6 * X)) := by
        rw [abs_sub_comm, abs_of_nonneg htail.1]; exact htail.2
      exact (abs_sub_le (N_T X : ℝ) (A_z X : ℝ) ((X / 6) * E_prod X)).trans (by linarith)
    have hX6 : (0 : ℝ) < X / 6 := by linarith
    rw [show (N_T X : ℝ) / (X / 6) - E_prod X = ((N_T X : ℝ) - (X / 6) * E_prod X) / (X / 6) by
      field_simp, abs_div, abs_of_pos hX6]
    calc |(N_T X : ℝ) - (X / 6) * E_prod X| / (X / 6)
        ≤ (2 * X ^ Real.log 2 + 4 * (X / (⌊z X⌋₊ : ℝ) + Real.sqrt (6 * X))) / (X / 6) :=
          div_le_div_of_nonneg_right hcomb hX6.le
      _ = 12 * X ^ (Real.log 2 - 1) + 24 * (1 / (⌊z X⌋₊ : ℝ) + Real.sqrt (6 * X) / X) := by
          rw [Real.rpow_sub (by linarith : 0 < X), Real.rpow_one]; field_simp; ring
  simp_rw [← Real.norm_eq_abs] at hdiff_lim
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_lim).add hE_lim

/-- Theorem `thm:integer` (part 1): for every `T : Finset (Fin 4)`, the set of positive integers
`x ≤ X` with `x ≡ 1 [MOD 6]` at which all forms `fourFormZ x i` (`i ∈ T`) are squarefree has
relative density `dFactor T.card = ∏_{q ≥ 5} (1 - |T| / q^2)`. -/
theorem tendsto_integer_subset_squarefree_density (T : Finset (Fin 4)) :
    Filter.Tendsto
      (fun X : ℝ ↦
        ({x : ℕ | 1 ≤ x ∧ x ≤ ⌊X⌋₊ ∧ x ≡ 1 [MOD 6] ∧
            ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i)}.ncard : ℝ) /
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ))
      Filter.atTop (nhds (dFactor T.card)) := by
  classical
  simp_rw [ncard_Icc_filter_eq]
  let B : ℝ → ℕ := fun X ↦ ((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card
  have hB_lim : Filter.Tendsto (fun X : ℝ ↦ (X / 6) / (B X : ℝ)) Filter.atTop (nhds 1) := by
    have hdiff : Filter.Tendsto (fun X : ℝ ↦ |(B X : ℝ) / (X / 6) - 1|) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 12)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
      have hX6 : 0 < X / 6 := by linarith
      rw [show (B X : ℝ) / (X / 6) - 1 = ((B X : ℝ) - X / 6) / (X / 6) by field_simp,
        abs_div, abs_of_pos hX6]
      calc |(B X : ℝ) - X / 6| / (X / 6)
          ≤ 2 / (X / 6) := div_le_div_of_nonneg_right (card_base_mod_six_approx (by linarith))
            hX6.le
        _ = 12 * X⁻¹ := by ring
    simp_rw [← Real.norm_eq_abs] at hdiff
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.mpr hdiff).add_const 1).inv₀ (by norm_num)
  have hdiv6 := tendsto_integer_subset_squarefree_density_div_six T
  simp_rw [ncard_Icc_filter_eq] at hdiv6
  have hmul := hdiv6.mul hB_lim
  rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp [B]; field_simp [(by linarith : X / 6 ≠ 0)]

private lemma squarefree_fourFormZ_iff_nat {x : ℕ} (hx : 2 ≤ x) (i : Fin 4) :
    Squarefree (fourFormZ (x : ℤ) i) ↔ Squarefree (fourFormNat x i) := by
  have hcast : ((fourFormNat x i : ℕ) : ℤ) = fourFormZ (x : ℤ) i := by
    fin_cases i <;> simp [Int.ofNat_sub (by omega : 1 ≤ 6 * x),
      Int.ofNat_sub (by omega : 1 ≤ 2 * x), Int.ofNat_sub (by omega : 7 ≤ 6 * x)]
  rw [← hcast, Int.squarefree_natCast]

private lemma squarefree_fourFormZ_six_add_one_iff_nat {k : ℕ} (hk : k ≠ 0) (i : Fin 4) :
    Squarefree (fourFormZ (6 * (k : ℤ) + 1) i) ↔ Squarefree (fourFormNat (6 * k + 1) i) := by
  exact_mod_cast squarefree_fourFormZ_iff_nat (by omega : 2 ≤ 6 * k + 1) i

private lemma card_le_add_one_of_erase_eq {A B : Finset ℕ} (a : ℕ) (h : A.erase a = B.erase a) :
    A.card ≤ B.card + 1 := by
  have hcard : (A.erase a).card = (B.erase a).card := congrArg Finset.card h
  have hB : (B.erase a).card ≤ B.card := Finset.card_erase_le
  by_cases ha : a ∈ A
  · have := Finset.card_erase_add_one ha; omega
  · have := congrArg Finset.card (Finset.erase_eq_self.mpr ha); omega

/-- Natural-number (`fourFormNat`) counterpart of `tendsto_integer_subset_squarefree_density`. -/
theorem tendsto_integer_subset_squarefree_density_nat (T : Finset (Fin 4)) :
    Filter.Tendsto
      (fun X : ℝ ↦
        (((Finset.Icc 1 ⌊X⌋₊).filter
          (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormNat x i))).card : ℝ) /
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ))
      Filter.atTop (nhds (dFactor T.card)) := by
  classical
  let S_Z := fun X : ℝ ↦ (Finset.Icc 1 ⌊X⌋₊).filter
    (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i))
  let S_N := fun X : ℝ ↦ (Finset.Icc 1 ⌊X⌋₊).filter
    (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormNat x i))
  let B := fun X : ℝ ↦ ((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card
  have habs : Filter.Tendsto
      (fun X : ℝ ↦ |((S_N X).card : ℝ) / (B X : ℝ) - ((S_Z X).card : ℝ) / (B X : ℝ)|)
      Filter.atTop (nhds 0) := by
    have hB_atTop : Filter.Tendsto (fun X : ℝ ↦ (B X : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      refine ⟨6 * (max b 0 + 2), fun X hX ↦ ?_⟩
      linarith [(abs_le.mp (card_base_mod_six_approx (by linarith [le_max_right b 0]))).1,
        le_max_left b 0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hB_atTop)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X _
    have herase : (S_Z X).erase 1 = (S_N X).erase 1 := by
      ext x; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, S_Z, S_N]
      exact and_congr_right fun hx1 ↦ and_congr_right fun hxI ↦ and_congr_right fun _ ↦
        forall₂_congr fun i _ ↦ squarefree_fourFormZ_iff_nat (by omega) i
    have hle1 : ((S_N X).card : ℝ) ≤ ((S_Z X).card : ℝ) + 1 :=
      by exact_mod_cast card_le_add_one_of_erase_eq 1 herase.symm
    have hle2 : ((S_Z X).card : ℝ) ≤ ((S_N X).card : ℝ) + 1 :=
      by exact_mod_cast card_le_add_one_of_erase_eq 1 herase
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (B X)), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (Nat.cast_nonneg _)
  have hZ' : Filter.Tendsto (fun X : ℝ ↦ ((S_Z X).card : ℝ) / (B X : ℝ))
      Filter.atTop (nhds (dFactor T.card)) := by
    have hZ := tendsto_integer_subset_squarefree_density T
    simp_rw [ncard_Icc_filter_eq] at hZ
    exact hZ
  simp_rw [← Real.norm_eq_abs] at habs
  simpa using ((tendsto_zero_iff_norm_tendsto_zero.mpr habs).add hZ').congr
    fun X ↦ sub_add_cancel _ _

/-- Asymptotic natural density `ProbabilityTheory.HasAsymptoticDensity` in the parameter `k`
(`x = 6 * k + 1`) for the subset squarefree event on `fourFormZ`. -/
theorem hasAsymptoticDensity_integer_subset_squarefree (T : Finset (Fin 4)) :
    ProbabilityTheory.HasAsymptoticDensity
      {k : ℕ | ∀ i ∈ T, Squarefree (fourFormZ (6 * (k : ℤ) + 1) i)} (dFactor T.card) := by
  classical
  let S : Set ℕ := {k : ℕ | ∀ i ∈ T, Squarefree (fourFormZ (6 * (k : ℤ) + 1) i)}
  let F : ℕ → ℕ := fun M ↦ ((Finset.Icc 1 (6 * M + 1)).filter
    (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i))).card
  let B : ℕ → ℕ := fun M ↦ ((Finset.Icc 1 (6 * M + 1)).filter (fun x ↦ x ≡ 1 [MOD 6])).card
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div]
  let g : ℝ → ℝ := fun Y ↦ 6 * (⌊Y⌋₊ : ℝ) + 1
  have hg_atTop : Filter.Tendsto g Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    refine ⟨max ((b - 1) / 6 + 1) 0, fun Y hY ↦ ?_⟩
    linarith [sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one Y), le_max_left ((b - 1) / 6 + 1) 0]
  have hbase_eq : ∀ M : ℕ, B M = M + 1 := fun M ↦ by
    refine (Finset.card_bij (fun k _ ↦ 6 * k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_).symm.trans
      (Finset.card_range (M + 1))
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Nat.ModEq]; omega⟩
    · intro x hx; rw [Finset.mem_filter, Finset.mem_Icc] at hx
      have : x % 6 = 1 := by have := hx.2; rw [Nat.ModEq] at this; omega
      exact ⟨x / 6, Finset.mem_range.mpr (by omega), by omega⟩
  have hnum_diff : ∀ M : ℕ, F M ≤ Dynamics.prefixCardIcc S M + 1 ∧
      Dynamics.prefixCardIcc S M ≤ F M := fun M ↦ by
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    let A := (Finset.Icc 1 (6 * M + 1)).filter
      (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i))
    let K := (Finset.Icc 1 M).filter (fun k ↦ k ∈ S)
    have hK_eq : K.card = (A.erase 1).card := Finset.card_bij (fun k _ ↦ 6 * k + 1)
      (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Nat.ModEq]; omega, hk.2⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hx
        have : x % 6 = 1 := by have := hx.2.2.1; rw [Nat.ModEq] at this; omega
        refine ⟨x / 6, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
          by omega⟩
        change ∀ i ∈ T, Squarefree (fourFormZ (6 * ((x / 6 : ℕ) : ℤ) + 1) i)
        rw [show (6 * ((x / 6 : ℕ) : ℤ) + 1 : ℤ) = x from
          by exact_mod_cast (by omega : 6 * (x / 6) + 1 = x)]
        exact hx.2.2.2)
    have hAc : A.card ≤ K.card + 1 := by
      by_cases h1A : 1 ∈ A
      · have := Finset.card_erase_add_one h1A; omega
      · rw [Finset.erase_eq_self.mpr h1A] at hK_eq; omega
    exact ⟨hAc, hK_eq ▸ Finset.card_erase_le⟩
  have h1_div : Filter.Tendsto (fun Y : ℝ ↦ (1 : ℝ) / Y) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id
  have hratio_floor : Filter.Tendsto (fun Y : ℝ ↦ ((⌊Y⌋₊ : ℝ) + 1) / Y) Filter.atTop (nhds 1) := by
    have hdiff : Filter.Tendsto (fun Y : ℝ ↦ |((⌊Y⌋₊ : ℝ) + 1) / Y - 1|) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_div
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Y hY
      rw [show ((⌊Y⌋₊ : ℝ) + 1) / Y - 1 = ((⌊Y⌋₊ : ℝ) + 1 - Y) / Y by field_simp,
        abs_div, abs_of_pos (by linarith : (0 : ℝ) < Y)]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by linarith) <;>
        linarith [Nat.floor_le (by linarith : 0 ≤ Y), Nat.lt_floor_add_one Y]
    simp_rw [← Real.norm_eq_abs] at hdiff
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff).add_const 1
  have hmul' : Filter.Tendsto
      (fun Y : ℝ ↦ ((F ⌊Y⌋₊ : ℝ) / (B ⌊Y⌋₊ : ℝ)) * (((⌊Y⌋₊ : ℝ) + 1) / Y))
      Filter.atTop (nhds (dFactor T.card)) := by
    have hZ := tendsto_integer_subset_squarefree_density T
    simp_rw [ncard_Icc_filter_eq] at hZ
    have hmul := (hZ.comp hg_atTop).mul hratio_floor
    rw [mul_one] at hmul; refine hmul.congr fun Y ↦ ?_
    have hfl : ⌊g Y⌋₊ = 6 * ⌊Y⌋₊ + 1 := by
      dsimp only [g]
      rw [show 6 * (⌊Y⌋₊ : ℝ) + 1 = ((6 * ⌊Y⌋₊ + 1 : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    dsimp only [Function.comp_def, F, B]; rw [hfl]
  have hdiff_lim : Filter.Tendsto (fun Y : ℝ ↦
      |(Dynamics.prefixCardIcc S ⌊Y⌋₊ : ℝ) / Y -
        ((F ⌊Y⌋₊ : ℝ) / (B ⌊Y⌋₊ : ℝ)) * (((⌊Y⌋₊ : ℝ) + 1) / Y)|) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_div
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Y hY
    have hprod : ((F ⌊Y⌋₊ : ℝ) / (B ⌊Y⌋₊ : ℝ)) * (((⌊Y⌋₊ : ℝ) + 1) / Y) =
        (F ⌊Y⌋₊ : ℝ) / Y := by
      rw [hbase_eq ⌊Y⌋₊, Nat.cast_add, Nat.cast_one]
      have : (⌊Y⌋₊ : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hprod, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Y)]
    obtain ⟨hA_le, hK_le⟩ := hnum_diff ⌊Y⌋₊
    have h1 : (F ⌊Y⌋₊ : ℝ) ≤ (Dynamics.prefixCardIcc S ⌊Y⌋₊ : ℝ) + 1 := by exact_mod_cast hA_le
    have h2 : (Dynamics.prefixCardIcc S ⌊Y⌋₊ : ℝ) ≤ (F ⌊Y⌋₊ : ℝ) := by exact_mod_cast hK_le
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  simp_rw [← Real.norm_eq_abs] at hdiff_lim
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_lim).add hmul'

/-- Natural-number (`fourFormNat`) counterpart of `hasAsymptoticDensity_integer_subset_squarefree`.
-/
theorem hasAsymptoticDensity_integer_subset_squarefree_nat (T : Finset (Fin 4)) :
    ProbabilityTheory.HasAsymptoticDensity
      {k : ℕ | ∀ i ∈ T, Squarefree (fourFormNat (6 * k + 1) i)} (dFactor T.card) := by
  refine (hasAsymptoticDensity_integer_subset_squarefree T).congr_symmDiff
    ((Set.finite_singleton 0).subset fun k hk ↦ ?_)
  rw [Set.mem_singleton_iff]; by_contra hk0
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 fun i hi ↦ (squarefree_fourFormZ_six_add_one_iff_nat hk0 i).mp (h1 i hi)
  · exact h2 fun i hi ↦ (squarefree_fourFormZ_six_add_one_iff_nat hk0 i).mpr (h1 i hi)

/-! ### 2. Complete-Failure Density `rhoZ4` via Inclusion--Exclusion (`thm:integer`) -/

private lemma indicator_forall_not_eq_sum_powerset (P : Fin 4 → Prop)
    [dAll : Decidable (∀ i : Fin 4, ¬ P i)]
    [dT : ∀ T : Finset (Fin 4), Decidable (∀ i ∈ T, P i)] :
    (if (∀ i : Fin 4, ¬ P i) then (1 : ℝ) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1 : ℝ) ^ T.card * (if (∀ i ∈ T, P i) then (1 : ℝ) else 0) := by
  classical
  have hprod : (if (∀ i : Fin 4, ¬ P i) then (1 : ℝ) else 0) =
      ∏ i ∈ (Finset.univ : Finset (Fin 4)), (1 + (-(if P i then (1 : ℝ) else 0))) := by
    by_cases h : ∀ i : Fin 4, ¬ P i
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      exact (Finset.prod_eq_one fun i _ ↦ by simp [h i]).symm
    · push Not at h; obtain ⟨i₀, hi₀⟩ := h
      rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h' i₀ hi₀)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp_rw [show ∀ i : Fin 4, -(if P i then (1 : ℝ) else 0) =
      (-1 : ℝ) * (if P i then (1 : ℝ) else 0) by intro i; split_ifs <;> norm_num]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  by_cases hT : ∀ i ∈ T, P i
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hT hc]
    exact Finset.prod_eq_one fun i hi ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (hT i hi) hc
  · push Not at hT; obtain ⟨i₀, hi₀, hnot⟩ := hT
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hnot (h' i₀ hi₀))]
    exact Finset.prod_eq_zero hi₀ (by simp [hnot])

private lemma card_filter_and_forall_not_div_eq {α : Type*} (B : Finset α)
    (Q : α → Prop) (P : α → Fin 4 → Prop)
    [dAll : DecidablePred (fun x ↦ Q x ∧ ∀ i : Fin 4, ¬ P x i)]
    [dT : ∀ T : Finset (Fin 4), DecidablePred (fun x ↦ Q x ∧ ∀ i ∈ T, P x i)] (d : ℝ) :
    ((@Finset.filter α _ dAll B).card : ℝ) / d =
      ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℝ) ^ T.card *
        (((@Finset.filter α _ (dT T) B).card : ℝ) / d) := by
  classical
  have hsum_card : ∀ (R : α → Prop) [dR : DecidablePred R]
      {dQR : DecidablePred (fun x ↦ Q x ∧ R x)},
      ((@Finset.filter α _ dQR B).card : ℝ) =
        ∑ x ∈ B, (if Q x then (1 : ℝ) else 0) * (@ite ℝ (R x) (dR x) 1 0) := by
    intro R dR dQR; rw [@Finset.card_filter _ _ dQR B, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hQ : Q x <;> by_cases hR : R x <;> simp [hQ, hR]
  rw [hsum_card (fun x ↦ ∀ i : Fin 4, ¬ P x i)]
  rw [show (∑ x ∈ B, (if Q x then (1 : ℝ) else 0) * _) =
      ∑ x ∈ B, ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset, (if Q x then (1 : ℝ) else 0) *
        ((-1 : ℝ) ^ T.card * (if (∀ i ∈ T, P x i) then (1 : ℝ) else 0)) from
    Finset.sum_congr rfl fun x _ ↦ by
      rw [indicator_forall_not_eq_sum_powerset (P x), Finset.mul_sum]]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hsum_card (fun x ↦ ∀ i ∈ T, P x i), Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hQ : Q x <;> by_cases hT : ∀ i ∈ T, P x i <;> split_ifs <;> ring

private lemma sum_powerset_neg_one_dFactor :
    ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℝ) ^ T.card * dFactor T.card = rhoZ4 := by
  rw [Finset.sum_powerset_apply_card (fun k ↦ (-1 : ℝ) ^ k * dFactor k), rhoZ4_def]
  simp only [Finset.card_fin, nsmul_eq_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tendsto_integer_complete_failure_of_subset (P : ℕ → Fin 4 → Prop)
    [dT : ∀ T : Finset (Fin 4), DecidablePred (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, P x i)]
    [dAll : DecidablePred (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i : Fin 4, ¬ P x i)]
    (hP : ∀ T : Finset (Fin 4), Filter.Tendsto (fun X : ℝ ↦
      (((@Finset.filter ℕ _ (dT T) (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) /
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ)))
      Filter.atTop (nhds (dFactor T.card))) :
    Filter.Tendsto (fun X : ℝ ↦
      (((@Finset.filter ℕ _ dAll (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) /
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ)))
      Filter.atTop (nhds rhoZ4) := by
  classical
  have hie : ∀ X : ℝ,
      ((@Finset.filter ℕ _ dAll (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) /
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ) =
      ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℝ) ^ T.card *
        (((@Finset.filter ℕ _ (dT T) (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) /
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ)) := fun X ↦
    card_filter_and_forall_not_div_eq (Finset.Icc 1 ⌊X⌋₊) (fun x ↦ x ≡ 1 [MOD 6]) P _
  simp_rw [hie]; rw [← sum_powerset_neg_one_dFactor]
  exact tendsto_finsetSum _ fun T _ ↦ (hP T).const_mul ((-1 : ℝ) ^ T.card)

/-- Theorem `thm:integer` (part 2): the set of positive integers `x ≤ X` with `x ≡ 1 [MOD 6]` at
which all four forms `fourFormZ x i` are non-squarefree has relative density `rhoZ4`. -/
theorem tendsto_integer_complete_failure_density :
    Filter.Tendsto
      (fun X : ℝ ↦
        ({x : ℕ | 1 ≤ x ∧ x ≤ ⌊X⌋₊ ∧ x ≡ 1 [MOD 6] ∧
            ∀ i : Fin 4, ¬ Squarefree (fourFormZ (x : ℤ) i)}.ncard : ℝ) /
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ))
      Filter.atTop (nhds rhoZ4) := by
  classical
  simp_rw [ncard_Icc_filter_eq]
  refine tendsto_integer_complete_failure_of_subset (fun x i ↦ Squarefree (fourFormZ (x : ℤ) i))
    fun T ↦ ?_
  have hZ := tendsto_integer_subset_squarefree_density T
  simp_rw [ncard_Icc_filter_eq] at hZ
  exact hZ

/-- Natural-number (`fourFormNat`) counterpart of `tendsto_integer_complete_failure_density`. -/
theorem tendsto_integer_complete_failure_density_nat :
    Filter.Tendsto
      (fun X : ℝ ↦
        (((Finset.Icc 1 ⌊X⌋₊).filter
          (fun x ↦ x ≡ 1 [MOD 6] ∧ ∀ i : Fin 4, ¬ Squarefree (fourFormNat x i))).card : ℝ) /
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun x ↦ x ≡ 1 [MOD 6])).card : ℝ))
      Filter.atTop (nhds rhoZ4) :=
  tendsto_integer_complete_failure_of_subset _ tendsto_integer_subset_squarefree_density_nat

/-- Asymptotic natural density `ProbabilityTheory.HasAsymptoticDensity` in the parameter `k`
(`x = 6 * k + 1`) for the complete-failure event on `fourFormZ`. -/
theorem hasAsymptoticDensity_integer_complete_failure :
    ProbabilityTheory.HasAsymptoticDensity
      {k : ℕ | ∀ i : Fin 4, ¬ Squarefree (fourFormZ (6 * (k : ℤ) + 1) i)} rhoZ4 := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div]
  have hie : ∀ X : ℝ,
      (Dynamics.prefixCardIcc
        {k : ℕ | ∀ i : Fin 4, ¬ Squarefree (fourFormZ (6 * (k : ℤ) + 1) i)} ⌊X⌋₊ : ℝ) / X =
      ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset, (-1 : ℝ) ^ T.card *
        ((Dynamics.prefixCardIcc
          {k : ℕ | ∀ i ∈ T, Squarefree (fourFormZ (6 * (k : ℤ) + 1) i)} ⌊X⌋₊ : ℝ) / X) := by
    intro X; simp only [Dynamics.prefixCardIcc_eq_card_filter, Set.mem_ofPred_eq]
    calc ((Finset.Icc 1 ⌊X⌋₊).filter (fun k : ℕ ↦
            ∀ i : Fin 4, ¬ Squarefree (fourFormZ (6 * (k : ℤ) + 1) i))).card / X
        = ((Finset.Icc 1 ⌊X⌋₊).filter (fun k : ℕ ↦
            True ∧ ∀ i : Fin 4, ¬ Squarefree (fourFormZ (6 * (k : ℤ) + 1) i))).card / X := by
          congr 2
      _ = _ := (card_filter_and_forall_not_div_eq (Finset.Icc 1 ⌊X⌋₊) (fun _ : ℕ ↦ True)
          (fun k i ↦ Squarefree (fourFormZ (6 * (k : ℤ) + 1) i)) X).trans
          (Finset.sum_congr rfl fun T _ ↦ by congr 3)
  simp_rw [hie]; rw [← sum_powerset_neg_one_dFactor]
  exact tendsto_finsetSum _ fun T _ ↦
    (ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div.mp
      (hasAsymptoticDensity_integer_subset_squarefree T)).const_mul ((-1 : ℝ) ^ T.card)

/-- Natural-number (`fourFormNat`) counterpart of `hasAsymptoticDensity_integer_complete_failure`.
-/
theorem hasAsymptoticDensity_integer_complete_failure_nat :
    ProbabilityTheory.HasAsymptoticDensity
      {k : ℕ | ∀ i : Fin 4, ¬ Squarefree (fourFormNat (6 * k + 1) i)} rhoZ4 := by
  refine hasAsymptoticDensity_integer_complete_failure.congr_symmDiff
    ((Set.finite_singleton 0).subset fun k hk ↦ ?_)
  rw [Set.mem_singleton_iff]; by_contra hk0
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 fun i ↦ mt (squarefree_fourFormZ_six_add_one_iff_nat hk0 i).mpr (h1 i)
  · exact h2 fun i ↦ mt (squarefree_fourFormZ_six_add_one_iff_nat hk0 i).mp (h1 i)

/-! ### 3. Exact Identity `d_1 = 9 / \pi^2` and Density Comparisons -/

/-- Exact closed form `d_1 = \prod_{q \ge 5} (1 - 1 / q^2) = 9 / \pi^2` (`thm:integer`). -/
theorem dFactor_one_eq_nine_div_pi_sq : dFactor 1 = 9 / Real.pi ^ 2 := dFactor_one_eq

/-- Numerical comparisons among `\rho_4^{\mathbb{Z}}`, `\rho_4`, `(1 - e_1)^4`, and
`(1 - d_1)^4`: `\rho_4^{\mathbb{Z}} < \rho_4`, `(3 / 2) \cdot \rho_4^{\mathbb{Z}} < \rho_4`,
`\rho_4 < (1 - e_1)^4`, and `\rho_4^{\mathbb{Z}} < (1 - d_1)^4`. -/
theorem integer_vs_prime_density_comparisons :
    rhoZ4 < rhoFactor 4 ∧ (3 / 2 : ℝ) * rhoZ4 < rhoFactor 4 ∧
      rhoFactor 4 < (1 - eFactor 1) ^ 4 ∧ rhoZ4 < (1 - dFactor 1) ^ 4 := by
  have hd := dFactor_and_rhoZ4_bounds; have he := eFactor_bounds; have hr := rhoFactor_bounds
  have hrz_lt : rhoZ4 < 1.2019e-5 := by linarith [(abs_lt.mp hd.2.2.2.2).2]
  have hr4_gt : 1.8637e-5 < rhoFactor 4 := by linarith [(abs_lt.mp hr.2.2.2.1).1]
  have hr4_lt : rhoFactor 4 < 1.8638e-5 := by linarith [(abs_lt.mp hr.2.2.2.1).2]
  refine ⟨by linarith [rhoZ4_pos], by linarith [rhoZ4_pos], ?_, ?_⟩
  · calc rhoFactor 4 < (0.102506 : ℝ) ^ 4 := lt_trans hr4_lt (by norm_num)
      _ < (1 - eFactor 1) ^ 4 := by gcongr; linarith [(abs_lt.mp he.1).2]
  · calc rhoZ4 < (0.088109 : ℝ) ^ 4 := lt_trans hrz_lt (by norm_num)
      _ < (1 - dFactor 1) ^ 4 := by gcongr; linarith [(abs_lt.mp hd.1).2]

/-! ### 4. Role of Separation and Linear-Form Resultants (`rem:abcrole`) -/

/-- If `d` divides both `a₁ * x + b₁` and `a₂ * x + b₂`, then `d` divides `a₁ * b₂ - a₂ * b₁`
(`rem:abcrole`). -/
theorem linearForm_dvd_resultant_of_dvd_both {a₁ b₁ a₂ b₂ x d : ℤ}
    (h₁ : d ∣ a₁ * x + b₁) (h₂ : d ∣ a₂ * x + b₂) : d ∣ a₁ * b₂ - a₂ * b₁ := by
  rw [show a₁ * b₂ - a₂ * b₁ = a₁ * (a₂ * x + b₂) - a₂ * (a₁ * x + b₁) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ a₁) (dvd_mul_of_dvd_right h₁ a₂)

/-- General resultant collapse (`rem:abcrole`): for any finite family `a i * x + b i` (`i ∈ s`)
with nonvanishing pairwise resultants `a i * b j - a j * b i ≠ 0` (`i ≠ j`), all sufficiently
large primes `q` satisfy `q ^ 2 ∣ a i * x + b i` for at most one index `i ∈ s`. -/
theorem linearForm_sq_dvd_card_le_one_of_large_prime {ι : Type*}
    (s : Finset ι) (a b : ι → ℤ)
    (hres : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j - a j * b i ≠ 0) :
    ∃ B : ℕ, ∀ (q : ℕ), q.Prime → B < q → ∀ x : ℤ,
      (s.filter fun i ↦ (q : ℤ) ^ 2 ∣ a i * x + b i).card ≤ 1 := by
  refine ⟨s.sup fun i ↦ s.sup fun j ↦ (a i * b j - a j * b i).natAbs, fun q _ hBq x ↦ ?_⟩
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  rw [Finset.mem_filter] at hi hj; by_contra hij
  have hdvd : (q : ℤ) ∣ a i * b j - a j * b i := linearForm_dvd_resultant_of_dvd_both
    (dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hi.2)
    (dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hj.2)
  have hle : q ≤ s.sup fun u ↦ s.sup fun v ↦ (a u * b v - a v * b u).natAbs := le_trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (hres i hi.1 j hj.1 hij)) (Int.natCast_dvd.mp hdvd))
    (le_trans (Finset.le_sup (f := fun v ↦ (a i * b v - a v * b i).natAbs) hj.1)
      (Finset.le_sup (f := fun u ↦ s.sup fun v ↦ (a u * b v - a v * b u).natAbs) hi.1))
  omega

end

end Papers.arxiv_2610_07214
