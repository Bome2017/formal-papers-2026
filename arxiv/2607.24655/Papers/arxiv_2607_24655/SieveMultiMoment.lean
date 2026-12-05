module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fornal, Yu-Chen Sun, "On the problem of
   large gcd for disjoint residue classes", arXiv:2607.24655, https://arxiv.org/abs/2607.24655.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.NumberTheory.SmoothNumbers

/-!
# Multiscale Sieve Partition and Multi-Moment Estimate

Formalizes the Section 3 multiscale prime-box decomposition, partition class count bound,
Rankin's trick multi-moment bound (`lem:multi-moment`), and supporting elementary prime tail
estimates, proved strictly under standard Lean axioms.

## Main declarations

- `etaParam`, `u0Param`, `boxCount`, `boxScale`, `primeBox`, `log_le_boxScale_boxCount`,
  `primeBox_pairwise_disjoint`, `mem_primeBox_iff_of_gt`
- `smallPrimePart`, `boxOmega`, `boxCardDistinct`, `boxClassKey`, `sieveClass`,
  `sievePartition`, `isPartition_sievePartition`, `card_sievePartition_le`,
  `exists_tendsto_card_sievePartition_lt`
- `boxSupportedCount`, `primeBoxRecipSum`, `primeBoxRecipSqSum`, `multi_moment_bound`
- `sum_prime_inv_mul_log_tail_le`, `sum_prime_rpow_neg_le`, `prod_prime_div_sub_one_le`
-/

public section

namespace Papers.arxiv_2607_24655

open Finset Filter
open scoped Topology

private lemma log_pos_of_log_log_pos {d : ℕ} (hd : 0 < Real.log (Real.log d)) :
    0 < Real.log d := by
  by_contra hle
  have h0 : Real.log (d : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Real.log_natCast_nonneg d)
  rw [h0, Real.log_zero] at hd; linarith

/-! ### Multiscale parameters and prime boxes -/

/-- Step-width parameter `η(d) = (log log d) ^ (-1 / 2)`. -/
noncomputable def etaParam (d : ℕ) : ℝ := (Real.sqrt (Real.log (Real.log d)))⁻¹
/-- Definitional equality for `etaParam`. -/
lemma etaParam_def : etaParam = fun d : ℕ ↦ (Real.sqrt (Real.log (Real.log d)))⁻¹ := (rfl)
/-- Applied definitional equality for `etaParam`. -/
@[simp, grind =] lemma etaParam_apply (d : ℕ) :
    etaParam d = (Real.sqrt (Real.log (Real.log d)))⁻¹ := (rfl)
/-- `etaParam d` is nonnegative. -/
lemma etaParam_nonneg (d : ℕ) : 0 ≤ etaParam d := by simp [etaParam_apply]

/-- Initial logarithmic threshold `U₀(d) = ⌊log log log d⌋₊`. -/
noncomputable def u0Param (d : ℕ) : ℕ := ⌊Real.log (Real.log (Real.log d))⌋₊
/-- Definitional equality for `u0Param`. -/
lemma u0Param_def : u0Param = fun d : ℕ ↦ ⌊Real.log (Real.log (Real.log d))⌋₊ := (rfl)
/-- Applied definitional equality for `u0Param`. -/
@[simp, grind =] lemma u0Param_apply (d : ℕ) :
    u0Param d = ⌊Real.log (Real.log (Real.log d))⌋₊ := (rfl)

/-- Number of multiscale prime boxes `J(d) = ⌈(log log d) ^ (3 / 2) + (2 / 3) log log d⌉₊`. -/
noncomputable def boxCount (d : ℕ) : ℕ :=
  ⌈(Real.log (Real.log d)) ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * Real.log (Real.log d)⌉₊
/-- Definitional equality for `boxCount`. -/
lemma boxCount_def : boxCount = fun d : ℕ ↦
    ⌈(Real.log (Real.log d)) ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * Real.log (Real.log d)⌉₊ := (rfl)
/-- Applied definitional equality for `boxCount`. -/
@[simp, grind =] lemma boxCount_apply (d : ℕ) : boxCount d =
    ⌈(Real.log (Real.log d)) ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * Real.log (Real.log d)⌉₊ := (rfl)

/-- Box boundary scale `U_j(d) = U₀(d) * (1 + η(d)) ^ j`. -/
noncomputable def boxScale (d j : ℕ) : ℝ := (u0Param d : ℝ) * (1 + etaParam d) ^ j
/-- Definitional equality for `boxScale`. -/
lemma boxScale_def : boxScale = fun d j : ℕ ↦ (u0Param d : ℝ) * (1 + etaParam d) ^ j := (rfl)
/-- Applied definitional equality for `boxScale`. -/
@[simp, grind =] lemma boxScale_apply (d j : ℕ) :
    boxScale d j = (u0Param d : ℝ) * (1 + etaParam d) ^ j := (rfl)
/-- At `j = 0`, `boxScale d 0 = u0Param d`. -/
lemma boxScale_zero (d : ℕ) : boxScale d 0 = (u0Param d : ℝ) := by simp [boxScale_apply]
/-- Successor recurrence `boxScale d (j + 1) = (1 + etaParam d) * boxScale d j`. -/
lemma boxScale_succ (d j : ℕ) : boxScale d (j + 1) = (1 + etaParam d) * boxScale d j := by
  simp only [boxScale_apply, pow_succ]; ring
/-- `boxScale d j` is nonnegative. -/
lemma boxScale_nonneg (d j : ℕ) : 0 ≤ boxScale d j :=
  boxScale_apply d j ▸ mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by linarith [etaParam_nonneg d]) _)

/-- Prime box `P_j(d) = {p prime : exp(U_j) < p ≤ exp(U_{j+1})}`. -/
noncomputable def primeBox (d j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (boxScale d (j + 1))⌋₊).filter fun p : ℕ ↦
    p.Prime ∧ Real.exp (boxScale d j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (boxScale d (j + 1))
/-- Definitional equality for `primeBox`. -/
lemma primeBox_def : primeBox = fun d j : ℕ ↦
    (Finset.Icc 1 ⌊Real.exp (boxScale d (j + 1))⌋₊).filter fun p : ℕ ↦ p.Prime ∧
      Real.exp (boxScale d j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (boxScale d (j + 1)) := (rfl)
/-- Applied definitional equality for `primeBox`. -/
lemma primeBox_apply (d j : ℕ) : primeBox d j =
    (Finset.Icc 1 ⌊Real.exp (boxScale d (j + 1))⌋₊).filter fun p : ℕ ↦ p.Prime ∧
      Real.exp (boxScale d j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (boxScale d (j + 1)) := (rfl)
/-- Membership characterization for `primeBox d j`. -/
@[simp, grind =] theorem mem_primeBox_iff {d j p : ℕ} : p ∈ primeBox d j ↔
    p.Prime ∧ Real.exp (boxScale d j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (boxScale d (j + 1)) := by
  rw [primeBox_apply, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.one_le, Nat.le_floor h.2.2⟩, h⟩⟩
/-- Every element of `primeBox d j` is prime. -/
lemma prime_of_mem_primeBox {d j p : ℕ} (hp : p ∈ primeBox d j) : p.Prime :=
  (mem_primeBox_iff.mp hp).1

/-- When `1 ≤ u0Param d`, `etaParam d > 0`. -/
lemma etaParam_pos_of_one_le_u0Param {d : ℕ} (hu : 1 ≤ u0Param d) : 0 < etaParam d := by
  have h1 : (1 : ℝ) ≤ Real.log (Real.log (Real.log d)) := by
    by_contra hlt
    have h0 : u0Param d = 0 := by rw [u0Param_apply]; exact Nat.floor_eq_zero.mpr (not_le.mp hlt)
    omega
  have hd3 : 3 ≤ d := by
    by_contra hdlt; rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · norm_num at h1
    · norm_num at h1
    · have h2e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hexp2 : Real.exp (-1 : ℝ) < Real.log 2 := by
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
        linarith [Real.log_two_gt_d9]
      have hlt0 : Real.log (Real.log 2) < 0 := (Real.log_neg_iff (Real.log_pos (by norm_num))).mpr
        ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h2e)
      have hlt1 : Real.log (Real.log (Real.log 2)) < 0 := by
        rw [← Real.log_abs, Real.log_neg_iff (abs_pos.mpr hlt0.ne)]
        exact abs_lt.mpr ⟨(Real.lt_log_iff_exp_lt (by positivity)).mpr hexp2, by linarith⟩
      norm_num at h1; linarith
  have hgt1 : 1 < Real.log (d : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hd3))
  rw [etaParam_apply]; exact inv_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos hgt1))

/-- When `1 ≤ u0Param d`, `boxScale d` is strictly monotone in `j`. -/
lemma boxScale_strictMono_of_one_le_u0Param {d : ℕ} (hu : 1 ≤ u0Param d) :
    StrictMono (boxScale d) := fun _ _ hab ↦ by
  have hη : 1 < 1 + etaParam d := by linarith [etaParam_pos_of_one_le_u0Param hu]
  have hu0 : (0 : ℝ) < (u0Param d : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hu
  simp only [boxScale_apply]; exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hη hab) hu0

/-- The prime boxes `primeBox d j` are pairwise disjoint across `j : ℕ`. -/
theorem primeBox_pairwise_disjoint (d : ℕ) :
    Pairwise fun j₁ j₂ ↦ Disjoint (primeBox d j₁) (primeBox d j₂) := by
  intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro p hp₁ hp₂; rw [mem_primeBox_iff] at hp₁ hp₂
  rcases eq_or_ne (u0Param d) 0 with hu0 | hu0
  · have h0 : boxScale d j₁ = 0 ∧ boxScale d (j₁ + 1) = 0 :=
      ⟨by rw [boxScale_apply, hu0]; simp, by rw [boxScale_apply, hu0]; simp⟩
    rw [h0.1, h0.2] at hp₁; linarith [hp₁.2.1, hp₁.2.2]
  · have hmono := boxScale_strictMono_of_one_le_u0Param (Nat.one_le_iff_ne_zero.mpr hu0)
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      have := Real.exp_le_exp.mpr (hmono.monotone (Nat.succ_le_of_lt hlt)) <;>
      linarith [hp₁.2.1, hp₁.2.2, hp₂.2.1, hp₂.2.2]

/-- For `4 ≤ log log d`, `1 ≤ u0Param d`. -/
lemma one_le_u0Param_of_four_le {d : ℕ} (hd : 4 ≤ Real.log (Real.log d)) : 1 ≤ u0Param d := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_three]
  rw [u0Param_apply]; exact (Nat.one_le_floor_iff _).mpr
    (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he.le.trans hd))

/-- For `4 ≤ log log d`, `boxScale d (boxCount d) ≥ log d`. -/
theorem log_le_boxScale_boxCount {d : ℕ} (hd : 4 ≤ Real.log (Real.log d)) :
    Real.log d ≤ boxScale d (boxCount d) := by
  set u := Real.log (Real.log d); have hu_pos : 0 < u := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt u := by linarith
  set η := etaParam d; have hη : η = (Real.sqrt u)⁻¹ := rfl
  have hlog_add : η - η ^ 2 / 2 ≤ Real.log (1 + η) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (etaParam_nonneg d))
    rw [le_div_iff₀ (by linarith [etaParam_nonneg d])]
    nlinarith [pow_nonneg (etaParam_nonneg d) 3]
  have hη_lb : 0 < η - η ^ 2 / 2 := by
    have hle : η ≤ 1 / 2 := by rw [hη, inv_le_comm₀ hsqrt_pos (by norm_num)]; linarith
    nlinarith [etaParam_pos_of_one_le_u0Param (one_le_u0Param_of_four_le hd)]
  have hu32 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hJ : u * Real.sqrt u + (2 / 3 : ℝ) * u ≤ (boxCount d : ℝ) := by
    rw [← hu32, boxCount_apply]; exact Nat.le_ceil _
  have hη_sq : η ^ 2 = u⁻¹ := by rw [hη, inv_pow, Real.sq_sqrt hu_pos.le]
  have hprod : u ≤ (boxCount d : ℝ) * (η - η ^ 2 / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hJ hη_lb.le
    have h1 : u * Real.sqrt u * η = u := by
      rw [hη, mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
    have h2 : u * η = Real.sqrt u := by
      calc u * η = Real.sqrt u * Real.sqrt u * (Real.sqrt u)⁻¹ := by
            rw [Real.mul_self_sqrt hu_pos.le, hη]
        _ = Real.sqrt u := by field_simp
    have h3 : u * (η ^ 2 / 2) = 1 / 2 := by
      rw [hη_sq, ← mul_div_assoc, mul_inv_cancel₀ hu_pos.ne']
    have h4 : u * Real.sqrt u * (η ^ 2 / 2) = Real.sqrt u / 2 := by
      rw [hη_sq]; field_simp [hu_pos.ne']
    linarith
  have hJ_log := hprod.trans (mul_le_mul_of_nonneg_left hlog_add (Nat.cast_nonneg _))
  have hlog_u0 : 0 ≤ Real.log (u0Param d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_u0Param_of_four_le hd)
  have hu0_pos : (0 : ℝ) < (u0Param d : ℝ) := by exact_mod_cast one_le_u0Param_of_four_le hd
  rw [← Real.exp_log (log_pos_of_log_log_pos (by linarith)), boxScale_apply,
    show (u0Param d : ℝ) * (1 + η) ^ boxCount d =
      Real.exp (Real.log (u0Param d : ℝ) + (boxCount d : ℝ) * Real.log (1 + η)) by
      rw [Real.exp_add, Real.exp_log hu0_pos, Real.exp_nat_mul,
        Real.exp_log (by linarith [etaParam_nonneg d])]]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Eventually in `d`, `Real.log d ≤ boxScale d (boxCount d)`. -/
theorem eventually_log_le_boxScale_boxCount :
    ∀ᶠ d : ℕ in atTop, Real.log d ≤ boxScale d (boxCount d) :=
  ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop (4 : ℝ))).mono
    fun _ hd ↦ log_le_boxScale_boxCount hd

/-- Every prime `p ≤ d` above `exp (u0Param d)` belongs to a unique `primeBox d j` with
`j < boxCount d` (for `4 ≤ log log d`). -/
theorem mem_primeBox_iff_of_gt {d p : ℕ} (hd : 4 ≤ Real.log (Real.log d)) (hp : p.Prime)
    (hpd : p ≤ d) (hpgt : Real.exp (u0Param d : ℝ) < (p : ℝ)) :
    ∃! j : Fin (boxCount d), p ∈ primeBox d j.1 := by
  have hJ_pos : 0 < boxCount d := by
    rw [boxCount_apply]
    exact Nat.ceil_pos.mpr (add_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))
  let S := (Finset.range (boxCount d)).filter fun j ↦ Real.exp (boxScale d j) < (p : ℝ)
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range, boxScale_zero]; exact ⟨hJ_pos, hpgt⟩
  let j := S.max' ⟨0, h0_mem⟩; have hj_mem := Finset.max'_mem S ⟨0, h0_mem⟩
  have hj_lt : j < boxCount d := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have hj_gt : Real.exp (boxScale d j) < (p : ℝ) := (Finset.mem_filter.mp hj_mem).2
  have hj_le : (p : ℝ) ≤ Real.exp (boxScale d (j + 1)) := by
    by_cases hlast : j + 1 = boxCount d
    · rw [hlast]; have hd_pos : 0 < d := hp.pos.trans_le hpd
      calc (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpd
        _ = Real.exp (Real.log d) := (Real.exp_log (by exact_mod_cast hd_pos)).symm
        _ ≤ Real.exp (boxScale d (boxCount d)) :=
          Real.exp_le_exp.mpr (log_le_boxScale_boxCount hd)
    · by_contra hnot; have hmax := Finset.le_max' S (j + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_ne hj_lt hlast), not_le.mp hnot⟩); omega
  refine ⟨⟨j, hj_lt⟩, mem_primeBox_iff.mpr ⟨hp, hj_gt, hj_le⟩, fun j' hj' ↦ ?_⟩
  ext; by_contra hne; exact (Finset.disjoint_left.mp (primeBox_pairwise_disjoint d hne) hj'
    (mem_primeBox_iff.mpr ⟨hp, hj_gt, hj_le⟩)).elim

/-! ### Small-prime part, box prime counts, and partition classes -/

/-- The very-small-prime part `a(n) = ∏_{p ≤ exp(U₀(d))} p ^ v_p(n)`. -/
noncomputable def smallPrimePart (d n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 ⌊Real.exp (u0Param d : ℝ)⌋₊).filter Nat.Prime, p ^ padicValNat p n
/-- Definitional equality for `smallPrimePart`. -/
lemma smallPrimePart_def : smallPrimePart = fun d n : ℕ ↦
    ∏ p ∈ (Finset.Icc 1 ⌊Real.exp (u0Param d : ℝ)⌋₊).filter Nat.Prime, p ^ padicValNat p n :=
  (rfl)
/-- Applied definitional equality for `smallPrimePart`. -/
@[simp, grind =] lemma smallPrimePart_apply (d n : ℕ) : smallPrimePart d n =
    ∏ p ∈ (Finset.Icc 1 ⌊Real.exp (u0Param d : ℝ)⌋₊).filter Nat.Prime, p ^ padicValNat p n :=
  (rfl)

/-- Total number of prime factors of `n` (with multiplicity) lying in `primeBox d j`. -/
noncomputable def boxOmega (d j n : ℕ) : ℕ := ∑ p ∈ primeBox d j, padicValNat p n
/-- Definitional equality for `boxOmega`. -/
lemma boxOmega_def : boxOmega = fun d j n : ℕ ↦ ∑ p ∈ primeBox d j, padicValNat p n := (rfl)
/-- Applied definitional equality for `boxOmega`. -/
@[simp, grind =] lemma boxOmega_apply (d j n : ℕ) :
    boxOmega d j n = ∑ p ∈ primeBox d j, padicValNat p n := (rfl)

/-- Number of distinct primes in `primeBox d j` dividing `n`, i.e., `ω_j(n)`. -/
noncomputable def boxCardDistinct (d j n : ℕ) : ℕ := ((primeBox d j).filter (· ∣ n)).card
/-- Definitional equality for `boxCardDistinct`. -/
lemma boxCardDistinct_def :
    boxCardDistinct = fun d j n : ℕ ↦ ((primeBox d j).filter (· ∣ n)).card := (rfl)
/-- Applied definitional equality for `boxCardDistinct`. -/
@[simp, grind =] lemma boxCardDistinct_apply (d j n : ℕ) :
    boxCardDistinct d j n = ((primeBox d j).filter (· ∣ n)).card := (rfl)

/-- Classification key `(smallPrimePart d n, (boxOmega d j n)_{j < J})` for `n ∈ [1, d]`. -/
noncomputable def boxClassKey (d n : ℕ) : ℕ × (Fin (boxCount d) → ℕ) :=
  (smallPrimePart d n, fun j ↦ boxOmega d j.1 n)
/-- Definitional equality for `boxClassKey`. -/
lemma boxClassKey_def :
    boxClassKey = fun d n : ℕ ↦ (smallPrimePart d n, fun j ↦ boxOmega d j.1 n) := (rfl)
/-- Applied definitional equality for `boxClassKey`. -/
@[simp, grind =] lemma boxClassKey_apply (d n : ℕ) :
    boxClassKey d n = (smallPrimePart d n, fun j ↦ boxOmega d j.1 n) := (rfl)

/-- Sieve partition class `C(a, r) = {n ∈ [1, d] : boxClassKey d n = (a, r)}`. -/
noncomputable def sieveClass (d : ℕ) (key : ℕ × (Fin (boxCount d) → ℕ)) : Finset ℕ :=
  (Finset.Icc 1 d).filter fun n ↦ boxClassKey d n = key
/-- Definitional equality for `sieveClass`. -/
lemma sieveClass_def : sieveClass = fun (d : ℕ) (key : ℕ × (Fin (boxCount d) → ℕ)) ↦
    (Finset.Icc 1 d).filter fun n ↦ boxClassKey d n = key := (rfl)
/-- Applied definitional equality for `sieveClass`. -/
lemma sieveClass_apply (d : ℕ) (key : ℕ × (Fin (boxCount d) → ℕ)) :
    sieveClass d key = (Finset.Icc 1 d).filter fun n ↦ boxClassKey d n = key := (rfl)
/-- Membership characterization for `sieveClass d key`. -/
@[simp, grind =] lemma mem_sieveClass_iff {d : ℕ} {key : ℕ × (Fin (boxCount d) → ℕ)} {n : ℕ} :
    n ∈ sieveClass d key ↔ n ∈ Finset.Icc 1 d ∧ boxClassKey d n = key := by
  rw [sieveClass_apply, Finset.mem_filter]

/-- The multiscale partition of `Finset.Icc 1 d` into nonempty classes. -/
noncomputable def sievePartition (d : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 d).image (boxClassKey d)).image (sieveClass d)
/-- Definitional equality for `sievePartition`. -/
lemma sievePartition_def : sievePartition = fun d : ℕ ↦
    ((Finset.Icc 1 d).image (boxClassKey d)).image (sieveClass d) := (rfl)
/-- Applied definitional equality for `sievePartition`. -/
lemma sievePartition_apply (d : ℕ) :
    sievePartition d = ((Finset.Icc 1 d).image (boxClassKey d)).image (sieveClass d) := (rfl)

/-- Every class in `sievePartition d` is nonempty. -/
theorem nonempty_of_mem_sievePartition {d : ℕ} {C : Finset ℕ} (hC : C ∈ sievePartition d) :
    C.Nonempty := by
  rw [sievePartition_apply, Finset.mem_image] at hC; rcases hC with ⟨_, hkey, rfl⟩
  rcases Finset.mem_image.mp hkey with ⟨n, hn, rfl⟩; exact ⟨n, mem_sieveClass_iff.mpr ⟨hn, rfl⟩⟩

/-- Distinct classes in `sievePartition d` are disjoint. -/
theorem pairwiseDisjoint_sievePartition (d : ℕ) :
    (sievePartition d : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne; change Disjoint C₁ C₂; rw [Finset.disjoint_left]; intro n hn₁ hn₂
  rw [Finset.mem_coe, sievePartition_apply, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨_, _, rfl⟩; rcases hC₂ with ⟨_, _, rfl⟩
  rw [mem_sieveClass_iff] at hn₁ hn₂; exact hne (by rw [← hn₁.2, hn₂.2])

/-- The union of all classes in `sievePartition d` is `Finset.Icc 1 d`. -/
theorem biUnion_sievePartition (d : ℕ) : (sievePartition d).biUnion id = Finset.Icc 1 d := by
  ext n; rw [Finset.mem_biUnion]; constructor
  · rintro ⟨C, hC, hn⟩; rw [sievePartition_apply, Finset.mem_image] at hC
    rcases hC with ⟨_, _, rfl⟩; exact (mem_sieveClass_iff.mp hn).1
  · intro hn; refine ⟨sieveClass d (boxClassKey d n), ?_, mem_sieveClass_iff.mpr ⟨hn, rfl⟩⟩
    rw [sievePartition_apply, Finset.mem_image]
    exact ⟨boxClassKey d n, Finset.mem_image_of_mem _ hn, rfl⟩

/-- `sievePartition d` forms a partition of `Finset.Icc 1 d` into nonempty disjoint classes. -/
theorem isPartition_sievePartition (d : ℕ) :
    (∀ C ∈ sievePartition d, C.Nonempty) ∧
      (sievePartition d : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (sievePartition d).biUnion id = Finset.Icc 1 d :=
  ⟨fun _ hC ↦ nonempty_of_mem_sievePartition hC,
    pairwiseDisjoint_sievePartition d, biUnion_sievePartition d⟩

private lemma prod_pow_padicValNat_dvd_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n ≠ 0) : (∏ p ∈ S, p ^ padicValNat p n) ∣ n := by
  calc ∏ p ∈ S, p ^ padicValNat p n
      = ∏ p ∈ S, p ^ n.factorization p := Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.padicValNat_def, Nat.factorization_def n (hS p hp)]
    _ = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
        symm; refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot ↦ ?_
        have hnot' : p ∉ n.primeFactors := fun hp' ↦ hnot (Finset.mem_inter.mpr ⟨hp, hp'⟩)
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot'),
          pow_zero]
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma sum_boxOmega_le_natLog {d n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    ∑ j : Fin (boxCount d), boxOmega d j.1 n ≤ Nat.log 2 d := by
  let S := (Finset.univ : Finset (Fin (boxCount d))).biUnion (fun j ↦ primeBox d j.1)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpj⟩; exact prime_of_mem_primeBox hpj
  have hsum : ∑ j : Fin (boxCount d), boxOmega d j.1 n = ∑ p ∈ S, padicValNat p n := by
    simp only [boxOmega_apply]
    exact (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦
      primeBox_pairwise_disjoint d (Fin.val_ne_of_ne hne)).symm
  have hpow : 2 ^ (∑ p ∈ S, padicValNat p n) ≤ d := calc
    2 ^ (∑ p ∈ S, padicValNat p n) = ∏ p ∈ S, 2 ^ padicValNat p n :=
        (Finset.prod_pow_eq_pow_sum S (fun p ↦ padicValNat p n) 2).symm
    _ ≤ ∏ p ∈ S, p ^ padicValNat p n :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hS_prime p hp).two_le _
    _ ≤ d := (Nat.le_of_dvd (by omega) (prod_pow_padicValNat_dvd_of_prime hS_prime
        (by omega : n ≠ 0))).trans hnd
  rw [hsum]; exact Nat.le_log_of_pow_le (by norm_num) hpow

private lemma card_image_smallPrimePart_le (d : ℕ) :
    ((Finset.Icc 1 d).image (smallPrimePart d)).card ≤
      (⌊Real.log d / Real.log 2⌋₊ + 1) ^ Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ := by
  let P₀ := (Finset.Icc 1 ⌊Real.exp (u0Param d : ℝ)⌋₊).filter Nat.Prime
  let M := ⌊Real.log d / Real.log 2⌋₊
  let ψ : (∀ p ∈ P₀, ℕ) → ℕ := fun f ↦ ∏ p : P₀, p.1 ^ f p.1 p.2
  have hsub : (Finset.Icc 1 d).image (smallPrimePart d) ⊆
      (P₀.pi (fun _ ↦ Finset.range (M + 1))).image ψ := by
    intro _ ha; rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
    refine Finset.mem_image.mpr ⟨fun p _ ↦ padicValNat p n, Finset.mem_pi.mpr fun p _ ↦ ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]; rw [Finset.mem_Icc] at hn
      exact Nat.le_floor ((TauCeti.padicValNat_le_log_div_log_two p n).trans
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))
          (Real.log_pos (by norm_num)).le))
    · simp only [ψ, smallPrimePart_apply, P₀]
      exact Finset.prod_coe_sort P₀ (fun p ↦ p ^ padicValNat p n)
  calc ((Finset.Icc 1 d).image (smallPrimePart d)).card
      ≤ ((P₀.pi (fun _ ↦ Finset.range (M + 1))).image ψ).card := Finset.card_le_card hsub
    _ ≤ (P₀.pi (fun _ ↦ Finset.range (M + 1))).card := Finset.card_image_le
    _ = (M + 1) ^ Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ := by
        rw [Finset.card_pi]; simp [P₀, ← Nat.primesLE_card_eq_primeCounting,
          Nat.primesLE_eq_filter_Icc_one]

private lemma card_image_boxOmega_le (d : ℕ) :
    ((Finset.Icc 1 d).image (fun n (j : Fin (boxCount d)) ↦ boxOmega d j.1 n)).card ≤
      (boxCount d + Nat.log 2 d).choose (boxCount d) := by
  let J := boxCount d; let K := Nat.log 2 d
  let R := (Finset.Icc 1 d).image (fun n (j : Fin J) ↦ boxOmega d j.1 n)
  let enc : (Fin J → ℕ) → (Fin (J + 1) →₀ ℕ) :=
    fun r ↦ (Finsupp.equivFunOnFinite).symm (Fin.cons (K - ∑ j : Fin J, r j) r)
  have henc_inj : Function.Injective enc := fun _ _ h ↦ by
    simpa [Fin.tail_cons] using congr_arg Fin.tail ((Finsupp.equivFunOnFinite).symm.injective h)
  have hsub : R.image enc ⊆ (Finset.univ : Finset (Fin (J + 1))).finsuppAntidiag K := by
    intro _ hf; rcases Finset.mem_image.mp hf with ⟨_, hr, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩; rw [Finset.mem_Icc] at hn
    have hle : ∑ j : Fin J, boxOmega d j.1 n ≤ K := sum_boxOmega_le_natLog hn.1 hn.2
    rw [Finset.mem_finsuppAntidiag]; refine ⟨?_, fun x _ ↦ Finset.mem_univ x⟩
    change ∑ a : Fin (J + 1), Fin.cons (K - ∑ j : Fin J, boxOmega d j.1 n)
      (fun j ↦ boxOmega d j.1 n) a = K
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
  calc R.card = (R.image enc).card := (Finset.card_image_of_injective R henc_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin (J + 1))).finsuppAntidiag K).card := Finset.card_le_card hsub
    _ = (J + K).choose J := by
        rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_fin,
          show J + 1 + K - 1 = J + K by omega, Nat.choose_symm_add]

/-- Quantitative upper bound on the number of classes in `sievePartition d`: eventually
`≤ exp((log log d) ^ 2) * exp((log log d) ^ (5 / 2))`. -/
theorem card_sievePartition_le :
    ∀ᶠ d : ℕ in atTop, ((sievePartition d).card : ℝ) ≤
      Real.exp ((Real.log (Real.log d)) ^ 2) *
        Real.exp ((Real.log (Real.log d)) ^ (5 / 2 : ℝ)) := by
  have hu_atTop : Tendsto (fun d : ℕ ↦ Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hU0_atTop : Tendsto (fun d : ℕ ↦ (u0Param d : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ by
      rcases ((Real.tendsto_log_atTop.comp hu_atTop).eventually
        (eventually_ge_atTop (max b 0 + 1))).exists_forall_of_atTop with ⟨N, hN⟩
      exact ⟨N, fun d hd ↦ by
        have h1 := hN d hd; dsimp only [Function.comp_apply] at h1
        have hlt := Nat.lt_floor_add_one (Real.log (Real.log (Real.log d)))
        change Real.log (Real.log (Real.log d)) < (u0Param d : ℝ) + 1 at hlt
        linarith [le_max_left b 0]⟩
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hcheb : ∀ᶠ d : ℕ in atTop, (Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ : ℝ) ≤
      2 * Real.exp (u0Param d : ℝ) / (u0Param d : ℝ) := by
    have hlog4 : Real.log 4 < 2 := by
      rw [← Real.log_exp 2]; refine Real.log_lt_log (by norm_num) ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
    filter_upwards [(Real.tendsto_exp_atTop.comp hU0_atTop).eventually
      (Chebyshev.eventually_primeCounting_le (by linarith : 0 < 2 - Real.log 4))] with d hd
    dsimp only [Function.comp_apply] at hd
    rwa [Real.log_exp, show Real.log 4 + (2 - Real.log 4) = 2 by ring] at hd
  have hsmall_exp := hu_atTop.eventually
    ((isLittleO_rpow_exp_atTop 2).bound (by norm_num : (0 : ℝ) < 1 / 10))
  filter_upwards [hu_atTop.eventually (eventually_ge_atTop (Real.exp 20)), hcheb, hsmall_exp,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 : ℝ))] with d hu hpi hsm hd4
  set u := Real.log (Real.log d)
  have hu_gt_1000 : 1000 < u := by
    have : (1000 : ℝ) < Real.exp 20 := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      linarith [pow_lt_pow_left₀ h2e (by norm_num) (by norm_num : 20 ≠ 0),
        show (2 : ℝ) ^ 20 = 1048576 by norm_num]
    linarith
  have hlogd_pos : 0 < Real.log d := log_pos_of_log_log_pos (by linarith)
  have hexp_u : Real.exp u = Real.log d := Real.exp_log hlogd_pos
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_u_ge : 20 ≤ Real.log u := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hu
  have hpart_le : (sievePartition d).card ≤ ((Finset.Icc 1 d).image (smallPrimePart d)).card *
      ((Finset.Icc 1 d).image (fun n (j : Fin (boxCount d)) ↦ boxOmega d j.1 n)).card := by
    have hsub : (Finset.Icc 1 d).image (boxClassKey d) ⊆
        ((Finset.Icc 1 d).image (smallPrimePart d)) ×ˢ
          ((Finset.Icc 1 d).image (fun n (j : Fin (boxCount d)) ↦ boxOmega d j.1 n)) :=
      fun _ hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hn, Finset.mem_image_of_mem _ hn⟩
    exact ((by rw [sievePartition_apply]; exact Finset.card_image_le : (sievePartition d).card ≤
      ((Finset.Icc 1 d).image (boxClassKey d)).card).trans (Finset.card_le_card hsub)).trans_eq
      (Finset.card_product _ _)
  have hsmall_le : (((Finset.Icc 1 d).image (smallPrimePart d)).card : ℝ) ≤
      Real.exp ((1 / 4 : ℝ) * u ^ 2) := by
    have hM_le : ((⌊Real.log d / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.exp u := by
      have h1 := Nat.floor_le (div_nonneg hlogd_pos.le (by linarith : 0 ≤ Real.log 2))
      have h2 : Real.log d / Real.log 2 ≤ 1.5 * Real.exp u := by
        rw [hexp_u, div_le_iff₀ (by linarith)]; nlinarith [hlogd_pos.le]
      have h3 : 4 ≤ Real.log d := by
        rw [← hexp_u]
        have : (4 : ℝ) < Real.exp 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
        exact this.le.trans (Real.exp_le_exp.mpr (by linarith))
      push_cast; linarith
    have hpi_le : (Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ : ℝ) ≤ 4 * u / Real.log u := by
      have h3 : Real.exp (u0Param d : ℝ) ≤ u :=
        (Real.exp_le_exp.mpr (Nat.floor_le (by linarith))).trans_eq (Real.exp_log (by linarith))
      have h4 : Real.log u / 2 ≤ (u0Param d : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.log u)
        change Real.log u < (u0Param d : ℝ) + 1 at hlt; linarith
      calc (Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ : ℝ)
          ≤ 2 * Real.exp (u0Param d : ℝ) / (u0Param d : ℝ) := hpi
        _ ≤ 2 * u / (Real.log u / 2) := div_le_div₀ (by linarith) (by linarith) (by linarith) h4
        _ = 4 * u / Real.log u := by ring
    have hbase : ((⌊Real.log d / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp (u + 1) := by
      refine hM_le.trans ?_; rw [Real.exp_add]; nlinarith [Real.exp_pos u]
    have hpi_mul : (4 * u / Real.log u) * (u + 1) ≤ (1 / 4 : ℝ) * u ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have : 20 * u ^ 2 ≤ Real.log u * u ^ 2 := mul_le_mul_of_nonneg_right hlog_u_ge (sq_nonneg u)
      nlinarith
    calc (((Finset.Icc 1 d).image (smallPrimePart d)).card : ℝ)
        ≤ ((⌊Real.log d / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ^
            Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ := by
          exact_mod_cast card_image_smallPrimePart_le d
      _ ≤ (Real.exp (u + 1)) ^ Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((Nat.primeCounting ⌊Real.exp (u0Param d : ℝ)⌋₊ : ℝ) * (u + 1)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((4 * u / Real.log u) * (u + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpi_le (by linarith))
      _ ≤ Real.exp ((1 / 4 : ℝ) * u ^ 2) := Real.exp_le_exp.mpr hpi_mul
  have hbox_le : (((Finset.Icc 1 d).image (fun n (j : Fin (boxCount d)) ↦
      boxOmega d j.1 n)).card : ℝ) ≤ Real.exp (u ^ (5 / 2 : ℝ) + (3 / 4 : ℝ) * u ^ 2) := by
    have hJ_le : (boxCount d : ℝ) ≤ u ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * u + 1 := by
      rw [boxCount_apply]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hJK_le : (boxCount d + Nat.log 2 d : ℝ) ≤ 2 * Real.exp u := by
      have hd_ne : d ≠ 0 := by intro h0; subst h0; norm_num at hd4
      have hlogK : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log d := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hd_ne)
      rw [← hexp_u, ← le_div_iff₀ (by linarith)] at hlogK
      have hK_le : (Nat.log 2 d : ℝ) ≤ 1.5 * Real.exp u :=
        hlogK.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos u])
      have hsm' : u ^ 2 ≤ (1 / 10 : ℝ) * Real.exp u := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), abs_of_pos (Real.exp_pos u),
          Real.rpow_two] using hsm
      have hu32_le : u ^ (3 / 2 : ℝ) ≤ u ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_two u)
      have hu_sq : u ≤ u ^ 2 := by nlinarith
      linarith
    have hbase : ((boxCount d + Nat.log 2 d : ℕ) : ℝ) ≤ Real.exp (u + 1) := by
      push_cast; refine hJK_le.trans ?_; rw [Real.exp_add]; nlinarith [Real.exp_pos u]
    have hu32_u : u ^ (3 / 2 : ℝ) * u = u ^ (5 / 2 : ℝ) := by
      conv_rhs => rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one]
    have hu32_bound : u ^ (3 / 2 : ℝ) ≤ (1 / 30 : ℝ) * u ^ 2 := by
      have hsq : 30 ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]; exact Real.sqrt_le_sqrt (by linarith)
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      have : u * Real.sqrt u ≤ u * (u / 30) := mul_le_mul_of_nonneg_left (by
        rw [le_div_iff₀ (by norm_num)]
        nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ u), Real.sqrt_nonneg u]) (by linarith)
      linarith
    have hexp_alg : (u ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * u + 1) * (u + 1) =
        u ^ (3 / 2 : ℝ) * u + u ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * u ^ 2 + (5 / 3 : ℝ) * u + 1 := by
      ring
    calc (((Finset.Icc 1 d).image (fun n (j : Fin (boxCount d)) ↦
            boxOmega d j.1 n)).card : ℝ)
        ≤ ((boxCount d + Nat.log 2 d : ℕ) : ℝ) ^ boxCount d := by
          exact_mod_cast (card_image_boxOmega_le d).trans (Nat.choose_le_pow _ _)
      _ ≤ (Real.exp (u + 1)) ^ boxCount d := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((boxCount d : ℝ) * (u + 1)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((u ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * u + 1) * (u + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ_le (by linarith))
      _ ≤ Real.exp (u ^ (5 / 2 : ℝ) + (3 / 4 : ℝ) * u ^ 2) :=
          Real.exp_le_exp.mpr (by rw [hexp_alg, hu32_u]; nlinarith [hu32_bound])
  calc ((sievePartition d).card : ℝ)
      ≤ (((Finset.Icc 1 d).image (smallPrimePart d)).card : ℝ) *
          (((Finset.Icc 1 d).image (fun n (j : Fin (boxCount d)) ↦
            boxOmega d j.1 n)).card : ℝ) := by exact_mod_cast hpart_le
    _ ≤ Real.exp ((1 / 4 : ℝ) * u ^ 2) * Real.exp (u ^ (5 / 2 : ℝ) + (3 / 4 : ℝ) * u ^ 2) :=
        mul_le_mul hsmall_le hbox_le (by positivity) (by positivity)
    _ = Real.exp (u ^ 2) * Real.exp (u ^ (5 / 2 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Little-o asymptotic upper bound on the number of classes in `sievePartition d`: eventually
strictly less than `exp(o(sqrt(log d / log log d)))`. -/
theorem exists_tendsto_card_sievePartition_lt :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ((sievePartition d).card : ℝ) <
        Real.exp (ε d * Real.sqrt (Real.log d / Real.log (Real.log d))) := by
  let ε : ℕ → ℝ := fun d ↦
    ((Real.log (Real.log d)) ^ 2 + (Real.log (Real.log d)) ^ (5 / 2 : ℝ) + 1) /
      Real.sqrt (Real.log d / Real.log (Real.log d))
  have hu_atTop : Tendsto (fun d : ℕ ↦ Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨ε, ?_, ?_⟩
  · have h_expr : ∀ᶠ u : ℝ in atTop,
        u ^ (5 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) +
          u ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) +
          u ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) =
        (u ^ 2 + u ^ (5 / 2 : ℝ) + 1) / Real.sqrt (Real.exp u / u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsqrt_exp : Real.sqrt (Real.exp u) = Real.exp ((1 / 2 : ℝ) * u) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [Real.sqrt_div (Real.exp_pos u).le, hsqrt_exp, Real.sqrt_eq_rpow, div_div_eq_mul_div,
        eq_div_iff (Real.exp_pos _).ne']
      have h1 : u ^ (5 / 2 : ℝ) = u ^ 2 * u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_two u, ← Real.rpow_add hu]; norm_num
      have h2 : u ^ (3 : ℝ) = u ^ (5 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hu]; norm_num
      have hexp1 : Real.exp (-(1 / 2 : ℝ) * u) * Real.exp ((1 / 2 : ℝ) * u) = 1 := by
        rw [← Real.exp_add]; simp
      calc (u ^ (5 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) +
            u ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) +
            u ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) * Real.exp ((1 / 2 : ℝ) * u)
          = (u ^ (5 / 2 : ℝ) + u ^ (3 : ℝ) + u ^ (1 / 2 : ℝ)) *
              (Real.exp (-(1 / 2 : ℝ) * u) * Real.exp ((1 / 2 : ℝ) * u)) := by ring
        _ = (u ^ 2 * u ^ (1 / 2 : ℝ) + u ^ (5 / 2 : ℝ) * u ^ (1 / 2 : ℝ) +
              u ^ (1 / 2 : ℝ)) * 1 := by rw [hexp1]; conv_lhs => rw [h1, h2]
        _ = (u ^ 2 + u ^ (5 / 2 : ℝ) + 1) * u ^ (1 / 2 : ℝ) := by ring
    have hlim : Tendsto (fun u : ℝ ↦ (u ^ 2 + u ^ (5 / 2 : ℝ) + 1) /
        Real.sqrt (Real.exp u / u)) atTop (𝓝 0) := by
      refine Tendsto.congr' h_expr ?_
      have t1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2 : ℝ) (1 / 2) (by norm_num)
      have t2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (1 / 2) (by norm_num)
      have t3 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (1 / 2) (by norm_num)
      simpa using (t1.add t2).add t3
    refine (hlim.comp hu_atTop).congr' ?_
    filter_upwards [hu_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with d hd
    simp only [ε, Function.comp_apply, Real.exp_log (log_pos_of_log_log_pos hd)]
  · filter_upwards [card_sievePartition_le, hu_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with d hcard hd
    have hsqrt_pos : 0 < Real.sqrt (Real.log d / Real.log (Real.log d)) :=
      Real.sqrt_pos.mpr (div_pos (log_pos_of_log_log_pos hd) hd)
    have hmul : ε d * Real.sqrt (Real.log d / Real.log (Real.log d)) =
        (Real.log (Real.log d)) ^ 2 + (Real.log (Real.log d)) ^ (5 / 2 : ℝ) + 1 := by
      dsimp [ε]; exact div_mul_cancel₀ _ hsqrt_pos.ne'
    rw [hmul]
    exact (hcard.trans_eq (Real.exp_add _ _).symm).trans_lt (Real.exp_lt_exp.mpr (by linarith))

/-! ### Multi-moment Rankin's trick (`lem:multi-moment`) -/

/-- Count `A(X, t)` of integers `1 ≤ q ≤ X` whose prime factors lie in `⋃ j, primeBox d j` and
satisfying `boxOmega d j q = t j` for every `j`. -/
noncomputable def boxSupportedCount (d : ℕ) (X : ℝ) (t : Fin (boxCount d) → ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
    (∀ p ∈ q.primeFactors, ∃ j : Fin (boxCount d), p ∈ primeBox d j.1) ∧
      ∀ j : Fin (boxCount d), boxOmega d j.1 q = t j).card
/-- Definitional equality for `boxSupportedCount`. -/
lemma boxSupportedCount_def :
    boxSupportedCount = fun (d : ℕ) (X : ℝ) (t : Fin (boxCount d) → ℕ) ↦
      ((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        (∀ p ∈ q.primeFactors, ∃ j : Fin (boxCount d), p ∈ primeBox d j.1) ∧
          ∀ j : Fin (boxCount d), boxOmega d j.1 q = t j).card := (rfl)
/-- Applied definitional equality for `boxSupportedCount`. -/
@[simp, grind =] lemma boxSupportedCount_apply (d : ℕ) (X : ℝ) (t : Fin (boxCount d) → ℕ) :
    boxSupportedCount d X t =
      ((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        (∀ p ∈ q.primeFactors, ∃ j : Fin (boxCount d), p ∈ primeBox d j.1) ∧
          ∀ j : Fin (boxCount d), boxOmega d j.1 q = t j).card := (rfl)

/-- Prime reciprocal sum `H_j = ∑_{p ∈ P_j} 1 / p` over box `primeBox d j`. -/
noncomputable def primeBoxRecipSum (d j : ℕ) : ℝ := ∑ p ∈ primeBox d j, (1 / (p : ℝ))
/-- Definitional equality for `primeBoxRecipSum`. -/
lemma primeBoxRecipSum_def :
    primeBoxRecipSum = fun d j : ℕ ↦ ∑ p ∈ primeBox d j, (1 / (p : ℝ)) := (rfl)
/-- Applied definitional equality for `primeBoxRecipSum`. -/
@[simp, grind =] lemma primeBoxRecipSum_apply (d j : ℕ) :
    primeBoxRecipSum d j = ∑ p ∈ primeBox d j, (1 / (p : ℝ)) := (rfl)

/-- Prime reciprocal square sum `Q_j = ∑_{p ∈ P_j} 1 / p ^ 2` over box `primeBox d j`. -/
noncomputable def primeBoxRecipSqSum (d j : ℕ) : ℝ := ∑ p ∈ primeBox d j, (1 / (p : ℝ) ^ 2)
/-- Definitional equality for `primeBoxRecipSqSum`. -/
lemma primeBoxRecipSqSum_def :
    primeBoxRecipSqSum = fun d j : ℕ ↦ ∑ p ∈ primeBox d j, (1 / (p : ℝ) ^ 2) := (rfl)
/-- Applied definitional equality for `primeBoxRecipSqSum`. -/
@[simp, grind =] lemma primeBoxRecipSqSum_apply (d j : ℕ) :
    primeBoxRecipSqSum d j = ∑ p ∈ primeBox d j, (1 / (p : ℝ) ^ 2) := (rfl)

/-- Rankin's trick multi-moment bound for `boxSupportedCount d X t` when
`2 ≤ z j ≤ exp (boxScale d j) / 2` for every box `j`. -/
theorem multi_moment_bound {d : ℕ} {X : ℝ} (hX : 0 ≤ X)
    {t : Fin (boxCount d) → ℕ} {z : Fin (boxCount d) → ℝ}
    (hz_ge : ∀ j : Fin (boxCount d), 2 ≤ z j)
    (hz_le : ∀ j : Fin (boxCount d), z j ≤ Real.exp (boxScale d j.1) / 2) :
    (boxSupportedCount d X t : ℝ) ≤
      X * (∏ j : Fin (boxCount d), (z j) ^ (-(t j : ℤ))) *
        Real.exp (∑ j : Fin (boxCount d), z j * primeBoxRecipSum d j.1 +
          2 * ∑ j : Fin (boxCount d), (z j) ^ 2 * primeBoxRecipSqSum d j.1) := by
  let S := (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
    (∀ p ∈ q.primeFactors, ∃ j : Fin (boxCount d), p ∈ primeBox d j.1) ∧
      ∀ j : Fin (boxCount d), boxOmega d j.1 q = t j
  let P : ℝ := ∏ j : Fin (boxCount d), (z j) ^ (t j)
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ pow_pos (by linarith [hz_ge j]) _
  have hP_inv : P⁻¹ = ∏ j : Fin (boxCount d), (z j) ^ (-(t j : ℤ)) := by
    dsimp [P]; rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast]
  let Sbox := (Finset.univ : Finset (Fin (boxCount d))).biUnion (fun j ↦ primeBox d j.1)
  let U := (Finset.univ : Finset (Fin (boxCount d))).sigma (fun j ↦ primeBox d j.1)
  have hq_prod : ∀ q ∈ S, (∏ x ∈ U, x.2 ^ padicValNat x.2 q) = q := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp hq; have hq_ge1 : 1 ≤ q := (Finset.mem_Icc.mp hq'.1).1
    have hfact : q ∈ Nat.factoredNumbers Sbox := by
      rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]; refine ⟨by omega, fun p hp ↦ ?_⟩
      obtain ⟨j, hj⟩ := hq'.2.1 p hp; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hSbox_prime : ∀ p ∈ Sbox, p.Prime := fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨_, _, hj⟩; exact prime_of_mem_primeBox hj
    rw [Finset.prod_sigma]; dsimp only
    rw [← Finset.prod_biUnion fun j₁ _ j₂ _ hne ↦
      primeBox_pairwise_disjoint d (Fin.val_ne_of_ne hne)]
    exact TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hSbox_prime hfact
  have hPq_eq : ∀ q ∈ S, P / (q : ℝ) = ∏ x ∈ U, (z x.1 / (x.2 : ℝ)) ^ padicValNat x.2 q := by
    intro q hq; have hq' := Finset.mem_filter.mp hq
    have hnum : P = ∏ x ∈ U, (z x.1) ^ padicValNat x.2 q := by
      rw [Finset.prod_sigma]; dsimp only; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← hq'.2.2 j, boxOmega_apply, Finset.prod_pow_eq_pow_sum]
    have hden : (q : ℝ) = ∏ x ∈ U, (x.2 : ℝ) ^ padicValNat x.2 q := by
      exact_mod_cast (hq_prod q hq).symm
    rw [hnum, hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun x _ ↦ (div_pow _ _ _).symm
  let N := ⌊X⌋₊; let T := U.pi (fun _ ↦ Finset.range (N + 1))
  let φ : ℕ → (∀ x ∈ U, ℕ) := fun q x _ ↦ padicValNat x.2 q
  let G : (∀ x ∈ U, ℕ) → ℝ := fun g ↦ ∏ x ∈ U.attach, (z x.1.1 / (x.1.2 : ℝ)) ^ g x.1 x.2
  have hsum_inj : ∑ q ∈ S, P / (q : ℝ) ≤ ∑ g ∈ T, G g := by
    have hφ_mem : ∀ q ∈ S, φ q ∈ T := fun q hq ↦ Finset.mem_pi.mpr fun x _ ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]; dsimp only [φ]; rw [Nat.padicValNat_def]
      exact (Nat.multiplicity_le_self q).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hφ_inj : Set.InjOn φ S := fun q₁ hq₁ q₂ hq₂ hfeq ↦ by
      rw [← hq_prod q₁ hq₁, ← hq_prod q₂ hq₂]
      exact Finset.prod_congr rfl fun x hx ↦ by
        have := congr_fun (congr_fun hfeq x) hx; dsimp [φ] at this; rw [this]
    have h1 : ∑ q ∈ S, P / (q : ℝ) = ∑ q ∈ S, G (φ q) := Finset.sum_congr rfl fun q hq ↦ by
      rw [hPq_eq q hq]
      exact (Finset.prod_coe_sort U (fun x ↦ (z x.1 / (x.2 : ℝ)) ^ padicValNat x.2 q)).symm
    rw [h1, ← Finset.sum_image hφ_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem)
      fun _ _ _ ↦ Finset.prod_nonneg fun x _ ↦
        pow_nonneg (div_nonneg (by linarith [hz_ge x.1.1]) (Nat.cast_nonneg _)) _
  have hgeom_box : ∀ (j : Fin (boxCount d)) (p : ℕ), p ∈ primeBox d j.1 →
      ∑ k ∈ Finset.range (N + 1), (z j / (p : ℝ)) ^ k ≤
        Real.exp (z j * (1 / (p : ℝ)) + 2 * (z j) ^ 2 * (1 / (p : ℝ) ^ 2)) := by
    intro j p hp; have hp_mem := mem_primeBox_iff.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.1.pos
    have hzu_nonneg : 0 ≤ z j / (p : ℝ) := div_nonneg (by linarith [hz_ge j]) hp_pos.le
    have hzu_le : z j / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp_pos]; linarith [hz_le j, hp_mem.2.1]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (z j / (p : ℝ)) ^ k ≤ (1 - z j / (p : ℝ))⁻¹ := by
      rw [geom_sum_eq (by linarith) (N + 1), show ((z j / (p : ℝ)) ^ (N + 1) - 1) /
          (z j / (p : ℝ) - 1) = (1 - (z j / (p : ℝ)) ^ (N + 1)) / (1 - z j / (p : ℝ)) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
        (by linarith [pow_nonneg hzu_nonneg (N + 1)])
    have htaylor : -Real.log (1 - z j / (p : ℝ)) ≤
        z j * (1 / (p : ℝ)) + 2 * (z j) ^ 2 * (1 / (p : ℝ) ^ 2) := by
      have := Real.neg_log_one_sub_le_add_two_mul_sq hzu_le
      linarith [show z j / (p : ℝ) + 2 * (z j / (p : ℝ)) ^ 2 =
        z j * (1 / (p : ℝ)) + 2 * (z j) ^ 2 * (1 / (p : ℝ) ^ 2) by ring]
    exact hgeom.trans ((by rw [Real.exp_neg, Real.exp_log (by linarith)] :
      (1 - z j / (p : ℝ))⁻¹ = Real.exp (-Real.log (1 - z j / (p : ℝ)))) ▸
      Real.exp_le_exp.mpr htaylor)
  have hprod_bound : ∑ g ∈ T, G g ≤
      Real.exp (∑ j : Fin (boxCount d), z j * primeBoxRecipSum d j.1 +
        2 * ∑ j : Fin (boxCount d), (z j) ^ 2 * primeBoxRecipSqSum d j.1) := by
    have hT_eq : ∑ g ∈ T, G g = ∏ j : Fin (boxCount d), ∏ p ∈ primeBox d j.1,
        ∑ k ∈ Finset.range (N + 1), (z j / (p : ℝ)) ^ k := by
      have hps := Finset.prod_sum U (fun _ ↦ Finset.range (N + 1))
        (fun x k ↦ (z x.1 / (x.2 : ℝ)) ^ k)
      rw [Finset.prod_sigma] at hps; exact hps.symm
    rw [hT_eq]
    calc ∏ j : Fin (boxCount d), ∏ p ∈ primeBox d j.1,
            ∑ k ∈ Finset.range (N + 1), (z j / (p : ℝ)) ^ k
        ≤ ∏ j : Fin (boxCount d), ∏ p ∈ primeBox d j.1,
            Real.exp (z j * (1 / (p : ℝ)) + 2 * (z j) ^ 2 * (1 / (p : ℝ) ^ 2)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (by linarith [hz_ge j])
              (Nat.cast_nonneg _)) _) (fun j _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (by linarith [hz_ge j])
              (Nat.cast_nonneg _)) _) (fun p hp ↦ hgeom_box j p hp))
      _ = Real.exp (∑ j : Fin (boxCount d), ∑ p ∈ primeBox d j.1,
            (z j * (1 / (p : ℝ)) + 2 * (z j) ^ 2 * (1 / (p : ℝ) ^ 2))) := by
          simp only [Real.exp_sum]
      _ = _ := by
          congr 1; simp only [primeBoxRecipSum_apply, primeBoxRecipSqSum_apply, Finset.mul_sum,
            ← Finset.sum_add_distrib]; ring_nf
  have hcard_mul : (S.card : ℝ) * P ≤ X * ∑ q ∈ S, P / (q : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hqIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqIcc.1
    have hq_le_X : (q : ℝ) ≤ X :=
      (by exact_mod_cast hqIcc.2 : (q : ℝ) ≤ ⌊X⌋₊).trans (Nat.floor_le hX)
    calc P = (q : ℝ) * (P / (q : ℝ)) := by field_simp [hq_pos.ne']
      _ ≤ X * (P / (q : ℝ)) := mul_le_mul_of_nonneg_right hq_le_X (div_nonneg hP_pos.le hq_pos.le)
  have hdiv := div_le_div_of_nonneg_right
    (hcard_mul.trans (mul_le_mul_of_nonneg_left (hsum_inj.trans hprod_bound) hX)) hP_pos.le
  rw [mul_div_cancel_right₀ _ hP_pos.ne'] at hdiv
  calc (boxSupportedCount d X t : ℝ) = (S.card : ℝ) := by simp [S, boxSupportedCount_apply]
    _ ≤ _ := hdiv.trans_eq (by rw [div_eq_mul_inv, hP_inv]; ring)

/-! ### Elementary prime tail and Euler product helpers -/

/-- Tail bound for `∑_{y < p ≤ Y} 1 / (p * log p)` via Abel summation and Mertens' second
theorem. -/
theorem sum_prime_inv_mul_log_tail_le {y Y : ℝ} (hy : 2 ≤ y) (hyY : y ≤ Y) :
    ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ)),
      (1 / ((p : ℝ) * Real.log (p : ℝ))) ≤ 1 / Real.log y + 38 / (Real.log y) ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime then 1 / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  let B := EulerProduct.meisselMertensConstant; let M := EulerProduct.mertensSecondSum
  let E : ℝ → ℝ := fun t ↦ M t - Real.log (Real.log t) - B
  have hIcc_gt1 : ∀ t ∈ Set.Icc y Y, 1 < t := fun _ ht ↦ one_lt_two.trans_le (hy.trans ht.1)
  have hf_deriv : ∀ t ∈ Set.Icc y Y, HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := fun t ht ↦
    Real.hasDerivAt_inv_log (by linarith [hIcc_gt1 t ht]) (by linarith [hIcc_gt1 t ht])
      (by linarith [hIcc_gt1 t ht])
  have hcont2 : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc y Y) :=
    (TauCeti.Real.continuousOn_inv_div_log_pow 2).mono fun t ht ↦ hIcc_gt1 t ht
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc y Y) :=
    hcont2.integrableOn_Icc.neg.congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]; ring) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (c := c) (by linarith : 0 ≤ y) hyY
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = M t := by
    simp only [c, M, EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero,
      Finset.sum_filter]
  have hlhs : ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Y⌋₊, f k * c k =
      ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ)),
        (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
    have hset : (Finset.Icc 1 ⌊Y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ)) =
        (Finset.Ioc ⌊y⌋₊ ⌊Y⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨_, hpY⟩, hp, hpy⟩ ↦ ⟨⟨(Nat.floor_lt (by linarith)).mpr hpy, hpY⟩, hp⟩,
        fun ⟨⟨hpy, hpY⟩, hp⟩ ↦ ⟨⟨hp.one_le, hpY⟩, hp, (Nat.floor_lt (by linarith)).mp hpy⟩⟩
    rw [hset, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]; split_ifs
    · rw [mul_one_div, inv_eq_one_div, div_div, mul_comm]
    · ring
  let mainInt : ℝ → ℝ := fun t ↦ (Real.log (Real.log t) + B) * (t⁻¹ / Real.log t ^ 2)
  let errInt : ℝ → ℝ := fun t ↦ E t * (t⁻¹ / Real.log t ^ 2)
  have hG_deriv : ∀ t ∈ Set.uIcc y Y,
      HasDerivAt (fun u : ℝ ↦ -(Real.log (Real.log u) + B + 1) / Real.log u) (mainInt t) t := by
    rw [Set.uIcc_of_le hyY]; intro t ht
    have ht1 := hIcc_gt1 t ht; have hlog_pos := Real.log_pos ht1
    have h1 : HasDerivAt (fun u ↦ -(Real.log (Real.log u) + B + 1)) (-(t⁻¹ / Real.log t)) t :=
      ((((Real.hasDerivAt_log (x := t) (by linarith)).log
        hlog_pos.ne').add_const B).add_const 1).neg
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-t⁻¹ / Real.log t ^ 2) t :=
      Real.hasDerivAt_inv_log (by linarith) (by linarith) (by linarith)
    rw [show (fun u : ℝ ↦ -(Real.log (Real.log u) + B + 1) / Real.log u) =
      fun u : ℝ ↦ -(Real.log (Real.log u) + B + 1) * (Real.log u)⁻¹ from
      funext fun u ↦ div_eq_mul_inv _ _]
    convert h1.mul h2 using 1; dsimp [mainInt]; field_simp [hlog_pos.ne']; ring
  have hmain_cont : ContinuousOn mainInt (Set.Icc y Y) :=
    ContinuousOn.mul (ContinuousOn.add (Real.continuousOn_log.comp (Real.continuousOn_log.mono
      fun t ht ↦ (by linarith [hIcc_gt1 t ht] : t ≠ 0))
      (fun t ht ↦ (Real.log_pos (hIcc_gt1 t ht)).ne')) continuousOn_const) hcont2
  have hE_bound : ∀ t ∈ Set.Icc y Y, |E t| ≤ 15 / Real.log t := fun t ht ↦
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le (hy.trans ht.1)
  have hdom_cont : ContinuousOn (fun t : ℝ ↦ 15 * (t⁻¹ / Real.log t ^ 3)) (Set.Icc y Y) :=
    continuousOn_const.mul
      ((TauCeti.Real.continuousOn_inv_div_log_pow 3).mono fun t ht ↦ hIcc_gt1 t ht)
  have herr_int : MeasureTheory.IntegrableOn errInt (Set.Ioc y Y) := by
    have hE_meas : Measurable E := (EulerProduct.mertensSecondSum_mono.measurable.sub
      (Real.measurable_log.comp Real.measurable_log)).sub measurable_const
    refine (hdom_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono'
      ((hE_meas.mul (measurable_inv.div
        (Real.measurable_log.pow_const 2))).aestronglyMeasurable.restrict) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hm := Set.Ioc_subset_Icc_self ht
    have hpos : 0 ≤ t⁻¹ / Real.log t ^ 2 :=
      div_nonneg (inv_nonneg.mpr (by linarith [hm.1])) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_right (hE_bound t hm) hpos).trans_eq (by ring)
  have hint_eq : -∫ t in Set.Ioc y Y, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (∫ t in Set.Ioc y Y, mainInt t) + ∫ t in Set.Ioc y Y, errInt t := by
    rw [← MeasureTheory.integral_add
      (hmain_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) herr_int,
      ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]; dsimp [mainInt, errInt, E]; ring
  have hmain_val : ∫ t in Set.Ioc y Y, mainInt t =
      -(Real.log (Real.log Y) + B + 1) / Real.log Y -
        -(Real.log (Real.log y) + B + 1) / Real.log y := by
    rw [← intervalIntegral.integral_of_le hyY]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (Set.uIcc_of_le hyY ▸ hmain_cont).intervalIntegrable
  have herr_val : ∫ t in Set.Ioc y Y, errInt t ≤ 15 / 2 / Real.log y ^ 2 := by
    have hH : ∀ t ∈ Set.uIcc y Y,
        HasDerivAt (fun u : ℝ ↦ -(15 / 2 : ℝ) * (Real.log u ^ 2)⁻¹)
          (15 * (t⁻¹ / Real.log t ^ 3)) t := by
      rw [Set.uIcc_of_le hyY]; intro t ht
      have ht1 := hIcc_gt1 t ht; have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hpow : HasDerivAt (fun u : ℝ ↦ Real.log u ^ 2) (2 * Real.log t * t⁻¹) t := by
        convert (Real.hasDerivAt_log (x := t) (by linarith)).pow 2 using 1; simp
      convert (hpow.inv (pow_ne_zero 2 hlogt)).const_mul (-(15 / 2 : ℝ)) using 1
      field_simp [hlogt]
    have h1 : ∫ t in Set.Ioc y Y, errInt t ≤ ∫ t in Set.Ioc y Y, 15 * (t⁻¹ / Real.log t ^ 3) := by
      refine MeasureTheory.setIntegral_mono_on herr_int
        (hdom_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
        fun t ht ↦ ?_
      have hm := Set.Ioc_subset_Icc_self ht
      have hpos : 0 ≤ t⁻¹ / Real.log t ^ 2 :=
        div_nonneg (inv_nonneg.mpr (by linarith [hm.1])) (sq_nonneg _)
      exact ((mul_le_mul_of_nonneg_right (le_abs_self _) hpos).trans
        (mul_le_mul_of_nonneg_right (hE_bound t hm) hpos)).trans_eq (by ring)
    have h2 : ∫ t in Set.Ioc y Y, 15 * (t⁻¹ / Real.log t ^ 3) =
        (15 / 2 : ℝ) * (Real.log y ^ 2)⁻¹ - (15 / 2 : ℝ) * (Real.log Y ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_of_le hyY, intervalIntegral.integral_eq_sub_of_hasDerivAt hH
        (Set.uIcc_of_le hyY ▸ hdom_cont).intervalIntegrable]; ring
    have hnonneg : 0 ≤ (15 / 2 : ℝ) * (Real.log Y ^ 2)⁻¹ := by positivity
    linarith [h1, h2, show (15 / 2 : ℝ) * (Real.log y ^ 2)⁻¹ = 15 / 2 / Real.log y ^ 2 by ring]
  have hlogy_pos : 0 < Real.log y := Real.log_pos (one_lt_two.trans_le hy)
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (one_lt_two.trans_le (hy.trans hyY))
  have hEY : E Y / Real.log Y ≤ 15 / Real.log y ^ 2 := calc
    E Y / Real.log Y ≤ |E Y| / Real.log Y :=
        div_le_div_of_nonneg_right (le_abs_self _) hlogY_pos.le
    _ ≤ (15 / Real.log Y) / Real.log Y :=
        div_le_div_of_nonneg_right (hE_bound Y ⟨hyY, le_rfl⟩) hlogY_pos.le
    _ = 15 / Real.log Y ^ 2 := by ring
    _ ≤ 15 / Real.log y ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlogy_pos)
        (pow_le_pow_left₀ hlogy_pos.le (Real.log_le_log (by linarith) hyY) 2)
  have hEy : -(E y / Real.log y) ≤ 15 / Real.log y ^ 2 := by
    rw [← neg_div]
    exact ((div_le_div_of_nonneg_right (neg_le_abs _) hlogy_pos.le).trans
      (div_le_div_of_nonneg_right (hE_bound y ⟨le_rfl, hyY⟩) hlogy_pos.le)).trans_eq (by ring)
  have hid : f Y * M Y - f y * M y + (-(Real.log (Real.log Y) + B + 1) / Real.log Y -
      -(Real.log (Real.log y) + B + 1) / Real.log y) =
      1 / Real.log y - 1 / Real.log Y + E Y / Real.log Y - E y / Real.log y := by
    have hMY : M Y = Real.log (Real.log Y) + B + E Y := by dsimp [E]; ring
    have hMy : M y = Real.log (Real.log y) + B + E y := by dsimp [E]; ring
    simp only [f, hMY, hMy]; field_simp [hlogy_pos.ne', hlogY_pos.ne']; ring
  rw [hlhs, hc_sum, hc_sum] at habel
  have hinvY : 0 ≤ 1 / Real.log Y := div_nonneg zero_le_one hlogY_pos.le
  have herr_sum : 15 / Real.log y ^ 2 + 15 / Real.log y ^ 2 + 15 / 2 / Real.log y ^ 2 ≤
      38 / Real.log y ^ 2 := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

/-- Upper bound for `∑_{p ≤ X} p ^ (-α)` when `1 ≤ X` and `0 < α < 1`. -/
theorem sum_prime_rpow_neg_le {X α : ℝ} (hX : 1 ≤ X) (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (p : ℝ) ^ (-α) ≤ X ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hfl : ⌊X⌋₊ < 2
  · have hemp : (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp hpr; rw [Finset.mem_Icc] at hp
      have := hpr.two_le; omega
    rw [hemp, Finset.sum_empty]; exact div_nonneg (Real.rpow_nonneg (by linarith) _) h1α.le
  · have hsub : (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime ⊆ Finset.Icc 2 ⌊X⌋₊ := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp; exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1.2⟩
    have hsum1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ (n : ℝ) ^ (-α))
      hsub fun n _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsum2 : ∑ n ∈ Finset.Icc 2 ⌊X⌋₊, (n : ℝ) ^ (-α) =
        ∑ i ∈ Finset.Ico 1 ⌊X⌋₊, ((i + 1 : ℕ) : ℝ) ^ (-α) := by
      have himg : Finset.Icc 2 ⌊X⌋₊ = (Finset.Ico 1 ⌊X⌋₊).image (· + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨n - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨_, ⟨_, _⟩, _⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc ((1 : ℕ) : ℝ) (⌊X⌋₊ : ℝ)) :=
      fun a ha _ _ hab ↦ by
        have ha1 : (1 : ℝ) ≤ a := by simpa using ha.1
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
    have hint := hanti.sum_le_integral_Ico ((Nat.one_le_floor_iff _).mpr hX)
    have hint_val : ∫ x in ((1 : ℕ) : ℝ)..(⌊X⌋₊ : ℝ), x ^ (-α) =
        ((⌊X⌋₊ : ℝ) ^ (1 - α) - 1) / (1 - α) := by
      rw [Nat.cast_one, integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
        Real.one_rpow]
    calc ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (p : ℝ) ^ (-α)
        ≤ ∑ i ∈ Finset.Ico 1 ⌊X⌋₊, ((i + 1 : ℕ) : ℝ) ^ (-α) := hsum2 ▸ hsum1
      _ ≤ ((⌊X⌋₊ : ℝ) ^ (1 - α) - 1) / (1 - α) := hint_val ▸ hint
      _ ≤ (⌊X⌋₊ : ℝ) ^ (1 - α) / (1 - α) := div_le_div_of_nonneg_right (by linarith) h1α.le
      _ ≤ X ^ (1 - α) / (1 - α) := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) h1α.le) h1α.le

/-- Mertens' third theorem upper bound: `∏_{p ≤ x} p / (p - 1) ≤ C * log x` for `x ≥ 2`. -/
theorem prod_prime_div_sub_one_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ≤
        C * Real.log x := by
  obtain ⟨C₀, hC₀, hbound⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  refine ⟨Real.exp Real.eulerMascheroniConstant + C₀ / Real.log 2, by positivity, fun x hx ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := (le_abs_self _).trans (hbound x hx)
  have hdiv : C₀ / Real.log x ≤ C₀ / Real.log 2 :=
    div_le_div_of_nonneg_left hC₀.le hlog2 (Real.log_le_log (by norm_num) hx)
  exact (div_le_iff₀ hlogx).mp (by linarith)

end Papers.arxiv_2607_24655
