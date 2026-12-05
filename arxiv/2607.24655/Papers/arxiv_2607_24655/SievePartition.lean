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

public import Papers.arxiv_2607_24655.Defs
public import Papers.arxiv_2607_24655.SieveMultiMoment

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.SmoothNumbers

/-!
# Sieve-Theoretic Partition Divisor-Sum Bound

Uniform divisor-sum bound across all classes in `sievePartition`, factoring `[1, d]` into small
and active-box prime parts and applying `multi_moment_bound` with Rankin weights `optZ`.
-/

public section

namespace Papers.arxiv_2607_24655

open Finset Filter EulerProduct
open Real (exp log sqrt exp_nonneg exp_pos exp_le_exp exp_add exp_mul exp_neg exp_log
  sqrt_nonneg sqrt_le_sqrt sq_sqrt sqrt_sq sqrt_mul log_pos log_nonneg log_le_log add_one_le_exp
  tendsto_log_atTop tendsto_sqrt_atTop)
open scoped Topology

local notation "Hbox" => primeBoxRecipSum
local notation "Qbox" => primeBoxRecipSqSum
local notation "ωbox" => boxCardDistinct
local notation "pBox" => primeBox
local notation "bScale" => boxScale
local notation "bCnt" => boxCount
local notation "bOm" => boxOmega
local notation "u0P" => u0Param
local notation "ηP" => etaParam
local notation "aPart" => smallPrimePart

private lemma pBox_disj {d : ℕ} {s : Finset (Fin (bCnt d))} :
    (s : Set (Fin (bCnt d))).PairwiseDisjoint (pBox d ·.1) :=
  fun _ _ _ _ hne ↦ primeBox_pairwise_disjoint d (Fin.val_ne_of_ne hne)
private lemma pBox_filter_disj (d b : ℕ) :
    ((univ : Finset (Fin (bCnt d))) : Set (Fin (bCnt d))).PairwiseDisjoint
      (fun j ↦ (pBox d j.1).filter (· ∣ b)) :=
  fun _ _ _ _ h ↦ (primeBox_pairwise_disjoint d (Fin.val_ne_of_ne h)).mono
    (filter_subset _ _) (filter_subset _ _)
private lemma log_pos_of_llog_pos {d : ℕ} (hd : 0 < log (log d)) : 0 < log d := by
  by_contra h; rw [le_antisymm (not_lt.mp h) (Real.log_natCast_nonneg d), Real.log_zero] at hd
  linarith
private lemma padic_eq_fact {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n = n.factorization p := by rw [Nat.padicValNat_def, Nat.factorization_def n hp]
private lemma Hbox_nn (d j : ℕ) : 0 ≤ Hbox d j := by rw [primeBoxRecipSum_apply]; positivity
private lemma Qbox_nn (d j : ℕ) : 0 ≤ Qbox d j := by rw [primeBoxRecipSqSum_apply]; positivity
private lemma ωbox_le_card (d j b : ℕ) : (ωbox d j b : ℝ) ≤ ((pBox d j).card : ℝ) := by
  rw [boxCardDistinct_apply]; exact_mod_cast card_filter_le _ _
private lemma eta_mul_llog {d : ℕ} (hd : 0 < log (log d)) :
    ηP d * log (log d) = sqrt (log (log d)) := by
  conv_lhs => rhs; rw [← Real.mul_self_sqrt hd.le]
  rw [etaParam_apply, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hd).ne']
private lemma log_u0P_le {d : ℕ} (hd : 4 ≤ log (log d)) : log (u0P d : ℝ) ≤ log (log d) :=
  have h1 := u0Param_apply d ▸ Nat.floor_le (log_nonneg (by linarith : 1 ≤ log (log d)))
  (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (one_le_u0Param_of_four_le hd))).trans
    (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < log (log d))])
private lemma sqrt_log_eq_exp {d : ℕ} (hd : 0 < log (log d)) :
    sqrt (log d) = exp (log (log d) / 2) := by
  conv_lhs => rw [← exp_log (log_pos_of_llog_pos hd)]
  rw [Real.sqrt_eq_rpow, ← exp_mul]; congr 1; ring
private lemma bCnt_le {d : ℕ} (hd : 4 ≤ log (log d)) :
    (bCnt d : ℝ) ≤ 2 * (sqrt (log (log d))) ^ 3 := by
  have h : (log (log d)) ^ (3 / 2 : ℝ) = (sqrt (log (log d))) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hs : 2 ≤ sqrt (log (log d)) :=
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ sqrt_le_sqrt (by linarith)
  have hc : (bCnt d : ℝ) ≤ (log (log d)) ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * log (log d) + 1 :=
    boxCount_apply d ▸ (Nat.ceil_lt_add_one (by positivity)).le
  rw [h] at hc; nlinarith [sq_nonneg (sqrt (log (log d))),
    sq_sqrt (by linarith : 0 ≤ log (log d))]
/-- Prime-power component `b_j(n) = ∏_{p ∈ P_j(d)} p ^ v_p(n)` supported on `primeBox d j`. -/
noncomputable def boxPart (d j n : ℕ) : ℕ := ∏ p ∈ primeBox d j, p ^ padicValNat p n
/-- Definitional equality for `boxPart`. -/
lemma boxPart_def : boxPart = fun d j n : ℕ ↦ ∏ p ∈ primeBox d j, p ^ padicValNat p n := (rfl)
/-- Applied definitional equality for `boxPart`. -/
@[simp, grind =] lemma boxPart_apply (d j n : ℕ) :
    boxPart d j n = ∏ p ∈ primeBox d j, p ^ padicValNat p n := (rfl)
/-- Combined active-box prime-power component `b(n) = ∏_{j < J(d)} b_j(n)`. -/
noncomputable def largePrimePart (d n : ℕ) : ℕ := ∏ j : Fin (boxCount d), boxPart d j.1 n
/-- Definitional equality for `largePrimePart`. -/
lemma largePrimePart_def :
    largePrimePart = fun d n : ℕ ↦ ∏ j : Fin (boxCount d), boxPart d j.1 n := (rfl)
/-- Applied definitional equality for `largePrimePart`. -/
@[simp, grind =] lemma largePrimePart_apply (d n : ℕ) :
    largePrimePart d n = ∏ j : Fin (boxCount d), boxPart d j.1 n := (rfl)
local notation "bPart" => largePrimePart
private noncomputable def actPrimes (d : ℕ) : Finset ℕ :=
  univ.biUnion fun j : Fin (bCnt d) ↦ pBox d j.1
private lemma prime_of_actPrimes {d p : ℕ} (hp : p ∈ actPrimes d) : p.Prime :=
  let ⟨_, _, hj⟩ := mem_biUnion.mp hp; prime_of_mem_primeBox hj
private lemma bPart_eq_actPrimes (d n : ℕ) :
    bPart d n = ∏ p ∈ actPrimes d, p ^ padicValNat p n := by
  rw [largePrimePart_apply, actPrimes, prod_biUnion pBox_disj]; simp only [boxPart_apply]
private lemma fact_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n q : ℕ) :
    (∏ p ∈ S, p ^ padicValNat p n).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod fun p hp ↦ (pow_pos (hS p hp).pos _).ne', sum_apply']
  refine (sum_congr rfl fun p hp ↦ ?_).trans (sum_ite_eq' S q _)
  rw [(hS p hp).factorization_pow, Finsupp.single_apply, padic_eq_fact (hS p hp)]
private lemma mem_of_pf_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n p : ℕ}
    (hp : p ∈ (∏ q ∈ S, q ^ padicValNat q n).primeFactors) : p ∈ S := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fact_prod_pow hS] at hp
  by_contra hnot; exact hp (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
private lemma bScale_ge_u0P (d j : ℕ) : (u0P d : ℝ) ≤ bScale d j := boxScale_apply d j ▸
  le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [etaParam_nonneg d]))
private lemma notMem_small_of_pBox {d j p : ℕ} (hp : p ∈ pBox d j) :
    p ∉ (Icc 1 ⌊exp (u0P d : ℝ)⌋₊).filter Nat.Prime := fun hp0 ↦ by
  linarith [(mem_primeBox_iff.mp hp).2.1, exp_le_exp.mpr (bScale_ge_u0P d j),
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp0).1).2).trans (Nat.floor_le (exp_nonneg _))]
/-- `smallPrimePart d n` is always positive. -/
theorem smallPrimePart_pos (d n : ℕ) : 0 < smallPrimePart d n := by
  rw [smallPrimePart_apply]; exact prod_pos fun _ hp ↦ pow_pos (mem_filter.mp hp).2.pos _
/-- `largePrimePart d n` is always positive. -/
theorem largePrimePart_pos (d n : ℕ) : 0 < largePrimePart d n := by
  rw [bPart_eq_actPrimes]; exact prod_pos fun _ hp ↦ pow_pos (prime_of_actPrimes hp).pos _
private lemma not_dvd_aPart_of_pBox {d j n p : ℕ} (hp : p ∈ pBox d j) : ¬ p ∣ aPart d n :=
  fun hd ↦ notMem_small_of_pBox hp <| mem_of_pf_prod_pow (fun _ h ↦ (mem_filter.mp h).2)
    (smallPrimePart_apply d n ▸ Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_primeBox hp, hd, (smallPrimePart_pos d n).ne'⟩)
/-- Every prime factor of `largePrimePart d n` belongs to one of the boxes `primeBox d j`. -/
theorem mem_primeBox_of_mem_primeFactors_largePrimePart {d n p : ℕ}
    (hp : p ∈ (largePrimePart d n).primeFactors) :
    ∃ j : Fin (boxCount d), p ∈ primeBox d j.1 := by
  rw [bPart_eq_actPrimes] at hp; rcases mem_biUnion.mp
    (mem_of_pf_prod_pow (fun _ ↦ prime_of_actPrimes) hp) with ⟨j, _, hj⟩; exact ⟨j, hj⟩
/-- `smallPrimePart d n` is coprime to `largePrimePart d m`. -/
theorem coprime_smallPrimePart_largePrimePart (d n m : ℕ) :
    Nat.Coprime (smallPrimePart d n) (largePrimePart d m) := by
  rw [← Nat.disjoint_primeFactors (smallPrimePart_pos d n).ne' (largePrimePart_pos d m).ne',
    disjoint_right]; intro p hp
  obtain ⟨j, hj⟩ := mem_primeBox_of_mem_primeFactors_largePrimePart hp
  exact fun h0 ↦ not_dvd_aPart_of_pBox hj (Nat.dvd_of_mem_primeFactors h0)
/-- Exact factorization `n = smallPrimePart d n * largePrimePart d n` for `1 ≤ n ≤ d`. -/
theorem eq_smallPrimePart_mul_largePrimePart {d n : ℕ} (hd : 4 ≤ log (log d))
    (hn1 : 1 ≤ n) (hnd : n ≤ d) : n = smallPrimePart d n * largePrimePart d n := by
  have ha0 := (smallPrimePart_pos d n).ne'; have hb0 := (largePrimePart_pos d n).ne'
  refine Nat.factorization_inj (Nat.ne_of_gt hn1) (mul_ne_zero ha0 hb0) (Finsupp.ext fun q ↦ ?_)
  rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, smallPrimePart_apply,
    fact_prod_pow (fun _ h ↦ (mem_filter.mp h).2), bPart_eq_actPrimes,
    fact_prod_pow (fun _ ↦ prime_of_actPrimes)]
  by_cases hfq : n.factorization q = 0
  · split_ifs <;> omega
  · split_ifs with h0 h1 h2
    · obtain ⟨_, _, hj⟩ := mem_biUnion.mp h1; exact (notMem_small_of_pBox hj h0).elim
    · omega
    · omega
    · have hqm := Finsupp.mem_support_iff.mpr hfq; rw [Nat.support_factorization] at hqm
      have hqp := Nat.prime_of_mem_primeFactors hqm
      have hgt : exp (u0P d : ℝ) < q := not_le.mp fun hle ↦
        h0 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le, Nat.le_floor hle⟩, hqp⟩)
      obtain ⟨j, hj, _⟩ := mem_primeBox_iff_of_gt hd hqp
        ((Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hqm)).trans hnd) hgt
      exact (h2 (mem_biUnion.mpr ⟨j, mem_univ j, hj⟩)).elim
/-- `boxOmega` is unchanged when passing from `n` to `largePrimePart d n` on active boxes. -/
theorem boxOmega_largePrimePart (d n : ℕ) (j : Fin (boxCount d)) :
    boxOmega d j.1 (largePrimePart d n) = boxOmega d j.1 n := by
  simp only [boxOmega_apply]; refine sum_congr rfl fun p hp ↦ ?_
  have hpr := prime_of_mem_primeBox hp; rw [padic_eq_fact hpr, padic_eq_fact hpr,
    bPart_eq_actPrimes, fact_prod_pow (fun _ ↦ prime_of_actPrimes)]
  exact ite_eq_left_iff.mpr (absurd (mem_biUnion.mpr ⟨j, mem_univ j, hp⟩))
/-- `boxCardDistinct` agrees on `n` and `largePrimePart d n` for `1 ≤ n ≤ d`. -/
theorem boxCardDistinct_eq_largePrimePart {d j n : ℕ} (hd : 4 ≤ log (log d)) (hn1 : 1 ≤ n)
    (hnd : n ≤ d) : boxCardDistinct d j n = boxCardDistinct d j (largePrimePart d n) := by
  simp only [boxCardDistinct_apply]; congr 1; ext p; simp only [mem_filter]
  have hfac := eq_smallPrimePart_mul_largePrimePart hd hn1 hnd
  exact and_congr_right fun hp ↦ ⟨fun hpn ↦ ((prime_of_mem_primeBox hp).dvd_mul.mp
    (hfac ▸ hpn)).resolve_left (not_dvd_aPart_of_pBox hp),
    fun h ↦ hfac ▸ dvd_mul_of_dvd_right h _⟩
private lemma bOm_mul (d j : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bOm d j (x * y) = bOm d j x + bOm d j y := by
  simp only [boxOmega_apply, ← sum_add_distrib]; refine sum_congr rfl fun p hp ↦ ?_
  have hpr := prime_of_mem_primeBox hp
  rw [padic_eq_fact hpr, padic_eq_fact hpr, padic_eq_fact hpr, Nat.factorization_mul hx hy,
    Finsupp.add_apply]
/-- Divisor-counting reduction inside `sieveClass d (a, r)` to `boxSupportedCount`. -/
theorem sum_divisors_sieveClass_le {d a : ℕ} {r : Fin (boxCount d) → ℕ}
    (hd : 4 ≤ log (log d)) {m : ℕ} (hm : m ∈ sieveClass d (a, r)) :
    ∑ e ∈ m.divisors, ∑ n ∈ sieveClass d (a, r) with e ∣ n, e ≤
      ∑ e₀ ∈ a.divisors, ∑ e' ∈ (largePrimePart d m).divisors,
        e₀ * e' * boxSupportedCount d ((d : ℝ) / ((a * e' : ℕ) : ℝ))
          (fun j ↦ r j - boxOmega d j.1 e') := by
  rcases mem_sieveClass_iff.mp hm with ⟨hmIcc, hmkey⟩; rcases mem_Icc.mp hmIcc with ⟨hm1, hmd⟩
  have hma : aPart d m = a := congrArg Prod.fst (boxClassKey_apply d m ▸ hmkey)
  set b := bPart d m; have ha0 : a ≠ 0 := hma ▸ (smallPrimePart_pos d m).ne'
  have hm_eq : m = a * b := hma ▸ eq_smallPrimePart_mul_largePrimePart hd hm1 hmd
  have hcop_ab : Nat.Coprime a b := hma ▸ coprime_smallPrimePart_largePrimePart d m m
  have hsub_div : m.divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p ↦ p.1 * p.2) := fun e he ↦ by
    obtain ⟨e₀, e', ha, hb, rfl⟩ := Nat.dvd_mul.mp (hm_eq ▸ Nat.dvd_of_mem_divisors he)
    exact mem_image.mpr ⟨(e₀, e'), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, ha0⟩,
      Nat.mem_divisors.mpr ⟨hb, (largePrimePart_pos d m).ne'⟩⟩, rfl⟩
  refine ((sum_le_sum_of_subset hsub_div).trans_eq ((sum_image hcop_ab.mul_injOn_divisors).trans
    (sum_product _ _ _))).trans (sum_le_sum fun e₀ _ ↦ sum_le_sum fun e' he' ↦ ?_)
  rw [sum_const, smul_eq_mul, mul_comm _ (e₀ * e')]; refine Nat.mul_le_mul_left (e₀ * e') ?_
  have he'0 := (Nat.pos_of_mem_divisors he').ne'
  have hcop_e'a := (hcop_ab.coprime_dvd_right (Nat.dvd_of_mem_divisors he')).symm
  let S_n := {n ∈ sieveClass d (a, r) | e₀ * e' ∣ n}; let φ : ℕ → ℕ := fun n ↦ bPart d n / e'
  have hφ_eq : ∀ n ∈ S_n, a * e' * φ n = n ∧ e' * φ n = bPart d n ∧ n ≤ d ∧
      ∀ j, bOm d j.1 n = r j := fun n hn ↦ by
    rcases mem_sieveClass_iff.mp (mem_filter.mp hn).1 with ⟨hnIcc, hnkey⟩
    have hna : aPart d n = a := congrArg Prod.fst (boxClassKey_apply d n ▸ hnkey)
    have hn_eq := hna ▸ eq_smallPrimePart_mul_largePrimePart hd (mem_Icc.mp hnIcc).1
      (mem_Icc.mp hnIcc).2
    have hc := Nat.mul_div_cancel' (hcop_e'a.dvd_of_dvd_mul_left
      (hn_eq ▸ dvd_trans (dvd_mul_left e' e₀) (mem_filter.mp hn).2))
    exact ⟨by rw [mul_assoc, hc, ← hn_eq], hc, (mem_Icc.mp hnIcc).2,
      congr_fun (congrArg Prod.snd (boxClassKey_apply d n ▸ hnkey))⟩
  have hφ_inj : Set.InjOn φ S_n := fun _ h₁ _ h₂ h ↦ by rw [← (hφ_eq _ h₁).1, ← (hφ_eq _ h₂).1, h]
  rw [boxSupportedCount_apply, ← card_image_of_injOn hφ_inj]; refine card_le_card fun q hq ↦ ?_
  rcases mem_image.mp hq with ⟨n, hn, rfl⟩; obtain ⟨hn_prod, hc_prod, hnd, hnr⟩ := hφ_eq n hn
  have hq0 : φ n ≠ 0 := fun h0 ↦ by
    have := (mem_Icc.mp (mem_sieveClass_iff.mp (mem_filter.mp hn).1).1).1
    rw [h0, mul_zero] at hn_prod; omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hq0, Nat.le_floor
    ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero ha0 he'0)))).mpr
      (by rw [mul_comm]; exact_mod_cast hn_prod.le.trans hnd))⟩,
    fun p hp ↦ mem_primeBox_of_mem_primeFactors_largePrimePart (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp)
        ⟨e', by rw [mul_comm, hc_prod]⟩, (largePrimePart_pos d n).ne'⟩), fun j ↦ ?_⟩
  have hadd := bOm_mul d j.1 he'0 hq0; rw [hc_prod, boxOmega_largePrimePart, hnr j] at hadd; omega
/-- Optimal Rankin box weight `z_j = max 2 (sqrt (ω_j(b) / H_j))`. -/
noncomputable def optZ (d b : ℕ) (j : Fin (boxCount d)) : ℝ :=
  max 2 (sqrt ((boxCardDistinct d j.1 b : ℝ) / primeBoxRecipSum d j.1))
/-- Definitional equality for `optZ`. -/
lemma optZ_def : optZ = fun (d b : ℕ) (j : Fin (boxCount d)) ↦
    max 2 (sqrt ((boxCardDistinct d j.1 b : ℝ) / primeBoxRecipSum d j.1)) := (rfl)
/-- Applied definitional equality for `optZ`. -/
@[simp, grind =] lemma optZ_apply (d b : ℕ) (j : Fin (boxCount d)) :
    optZ d b j = max 2 (sqrt ((boxCardDistinct d j.1 b : ℝ) / primeBoxRecipSum d j.1)) := (rfl)
/-- Lower bound `2 ≤ optZ d b j`. -/
theorem two_le_optZ (d b : ℕ) (j : Fin (boxCount d)) : 2 ≤ optZ d b j :=
  optZ_apply d b j ▸ le_max_left _ _
/-- Upper bound `optZ d b j ≤ exp(U_j) / 2` when `8 ≤ u0Param d` and `etaParam d ≤ 1 / 2`. -/
theorem optZ_le_exp_div_two {d : ℕ} (hu0 : 8 ≤ u0Param d) (hη : etaParam d ≤ 1 / 2)
    (b : ℕ) (j : Fin (boxCount d)) : optZ d b j ≤ exp (boxScale d j.1) / 2 := by
  rw [optZ_apply]
  have hU8 := (by exact_mod_cast hu0 : (8 : ℝ) ≤ u0P d).trans (bScale_ge_u0P d j.1)
  refine max_le (by linarith [add_one_le_exp (bScale d j.1)]) ?_
  by_cases hω : ωbox d j.1 b = 0
  · rw [hω, Nat.cast_zero, zero_div, Real.sqrt_zero]; positivity
  · have hcp : 0 < ((pBox d j.1).card : ℝ) := by
      linarith [ωbox_le_card d j.1 b,
        show (0 : ℝ) < ωbox d j.1 b by exact_mod_cast Nat.pos_of_ne_zero hω]
    have hH_lb : ((pBox d j.1).card : ℝ) * exp (-bScale d (j.1 + 1)) ≤ Hbox d j.1 := by
      rw [primeBoxRecipSum_apply, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun p hp ↦ ?_
      have hp_mem := mem_primeBox_iff.mp hp; rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hp_mem.1.pos) hp_mem.2.2
    have hquot : (ωbox d j.1 b : ℝ) / Hbox d j.1 ≤ exp (bScale d (j.1 + 1)) :=
      (div_le_div₀ (Nat.cast_nonneg _) (ωbox_le_card d j.1 b) (mul_pos hcp (exp_pos _))
        hH_lb).trans_eq (by rw [div_mul_eq_div_div, div_self hcp.ne', exp_neg, one_div, inv_inv])
    refine (((sqrt_le_sqrt hquot).trans_eq (by rw [Real.sqrt_eq_rpow, ← exp_mul])).trans
      (exp_le_exp.mpr (show _ ≤ bScale d j.1 - 2 by rw [boxScale_succ]; nlinarith))).trans
      ((Real.exp_sub _ _).trans_le (div_le_div_of_nonneg_left (exp_nonneg _) (by norm_num)
        (by linarith [add_one_le_exp (2 : ℝ)])))
private lemma ωbox_zero_of_Hbox_zero {d j : ℕ} (b : ℕ) (hH : Hbox d j = 0) : ωbox d j b = 0 := by
  rw [primeBoxRecipSum_apply] at hH; have hemp : pBox d j = ∅ := eq_empty_iff_forall_notMem.mpr
    fun p hp ↦ one_div_ne_zero (by exact_mod_cast (prime_of_mem_primeBox hp).ne_zero)
      ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hH p hp)
  simp [boxCardDistinct_apply, hemp]
private lemma optZ_bds (d b : ℕ) (j : Fin (bCnt d)) :
    (optZ d b j * Hbox d j.1 + (ωbox d j.1 b : ℝ) / optZ d b j ≤
      2 * sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ)) + 2 * Hbox d j.1) ∧
    (ωbox d j.1 b : ℝ) / (optZ d b j) ^ 2 ≤ Hbox d j.1 := by
  let H := Hbox d j.1; let ω := (ωbox d j.1 b : ℝ)
  change (optZ d b j * H + ω / optZ d b j ≤ 2 * sqrt (H * ω) + 2 * H) ∧ ω / (optZ d b j) ^ 2 ≤ H
  by_cases hH0 : H = 0
  · have hω0 : ω = 0 := Nat.cast_eq_zero.mpr (ωbox_zero_of_Hbox_zero b hH0); simp [hH0, hω0]
  · have hH_pos : 0 < H := lt_of_le_of_ne (Hbox_nn d j.1) (Ne.symm hH0)
    have h1 : sqrt (ω / H) * H = sqrt (H * ω) := by
      conv_lhs => rhs; rw [← sqrt_sq hH_pos.le]
      rw [← sqrt_mul (by positivity)]; congr 1
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hH_pos.ne', mul_comm]
    have hz_ub : optZ d b j ≤ 2 + sqrt (ω / H) :=
      optZ_apply d b j ▸ max_le (by linarith [sqrt_nonneg (ω / H)]) (by linarith)
    have h2 : ω / optZ d b j ≤ sqrt (H * ω) := (div_le_iff₀ (by linarith [two_le_optZ d b j])).mpr
      ((by symm; rw [← h1, mul_right_comm, ← sq, sq_sqrt (by positivity),
          div_mul_cancel₀ _ hH_pos.ne'] : ω = sqrt (H * ω) * sqrt (ω / H)).trans_le
        (mul_le_mul_of_nonneg_left (optZ_apply d b j ▸ le_max_right 2 _) (sqrt_nonneg _)))
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _)
      (optZ_apply d b j ▸ le_max_right 2 (sqrt (ω / H))) 2
    rw [sq_sqrt (div_nonneg (Nat.cast_nonneg _) hH_pos.le), div_le_iff₀ hH_pos] at hsq
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hz_ub hH_pos.le],
      (div_le_iff₀ (pow_pos (by linarith [two_le_optZ d b j]) 2)).mpr (by linarith)⟩
private lemma mem_fact_of_div {S : Finset ℕ} {n f : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) (hf : f ∈ n.divisors) : f ∈ Nat.factoredNumbers S := by
  rcases Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hn with ⟨hn0, hn_sub⟩
  exact Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨(Nat.pos_of_mem_divisors hf).ne',
    fun _ hp ↦ hn_sub (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_divisors hf), hn0⟩)⟩
private lemma sum_div_prod_pow_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) {w : ℕ → ℝ} (hw0 : ∀ p ∈ S, 0 ≤ w p)
    (hw1 : ∀ p ∈ S, w p < 1) :
    ∑ f ∈ n.divisors, ∏ p ∈ S, (w p) ^ padicValNat p f ≤ ∏ p ∈ S, (1 - w p)⁻¹ := by
  have hn0 := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hn).1
  let φ : ℕ → (∀ p ∈ S, ℕ) := fun f p _ ↦ padicValNat p f
  let G : (∀ p ∈ S, ℕ) → ℝ := fun g ↦ ∏ p ∈ S.attach, (w p.1) ^ g p.1 p.2
  have hmem : ∀ f ∈ n.divisors, φ f ∈ S.pi fun p ↦ range (padicValNat p n + 1) :=
    fun f hf ↦ mem_pi.mpr fun p hp ↦ mem_range.mpr <| Nat.lt_succ_iff.mpr <| by
      dsimp only [φ]; rw [padic_eq_fact (hS p hp), padic_eq_fact (hS p hp)]
      exact (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hf).ne' hn0).mpr
        (Nat.dvd_of_mem_divisors hf) p
  have hinj : Set.InjOn φ n.divisors := fun f₁ h₁ f₂ h₂ heq ↦ by
    rw [← TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS (mem_fact_of_div hn h₁),
      ← TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS (mem_fact_of_div hn h₂)]
    exact prod_congr rfl fun p hp ↦ congrArg (p ^ ·) (congr_fun (congr_fun heq p) hp)
  have hle_T : ∑ f ∈ n.divisors, ∏ p ∈ S, (w p) ^ padicValNat p f ≤
      ∑ g ∈ S.pi (fun p ↦ range (padicValNat p n + 1)), G g := by
    have h1 : ∑ f ∈ n.divisors, ∏ p ∈ S, (w p) ^ padicValNat p f = ∑ f ∈ n.divisors, G (φ f) :=
      sum_congr rfl fun f _ ↦ (prod_coe_sort S (fun p ↦ (w p) ^ padicValNat p f)).symm
    rw [h1, ← sum_image hinj]; exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem)
      fun _ _ _ ↦ prod_nonneg fun p _ ↦ pow_nonneg (hw0 p.1 p.2) _
  refine (hle_T.trans_eq (prod_sum S (fun p ↦ range (padicValNat p n + 1))
    (fun p k ↦ (w p) ^ k)).symm).trans (prod_le_prod₀
      (fun p hp ↦ sum_nonneg fun _ _ ↦ pow_nonneg (hw0 p hp) _) fun p hp ↦ ?_)
  rw [geom_sum_eq (hw1 p hp).ne _, show ((w p) ^ (padicValNat p n + 1) - 1) / (w p - 1) =
      (1 - (w p) ^ (padicValNat p n + 1)) / (1 - w p) by rw [← neg_div_neg_eq]; congr 1 <;> ring,
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith [hw1 p hp]))
    (by linarith [pow_nonneg (hw0 p hp) (padicValNat p n + 1)])
private lemma sum_div_bPart_zpow_le {d a : ℕ} {r : Fin (bCnt d) → ℕ} {m : ℕ}
    (hm : m ∈ sieveClass d (a, r)) {z : Fin (bCnt d) → ℝ} (hz : ∀ j, 2 ≤ z j) :
    ∑ e' ∈ (bPart d m).divisors,
      (∏ j : Fin (bCnt d), (z j) ^ (-(((r j - bOm d j.1 e' : ℕ) : ℤ)))) ≤ exp (∑ j : Fin (bCnt d),
        ((ωbox d j.1 (bPart d m) : ℝ) / z j + 2 * (ωbox d j.1 (bPart d m) : ℝ) / (z j) ^ 2)) := by
  set b := bPart d m; have hb0 : b ≠ 0 := (largePrimePart_pos d m).ne'
  let S := univ.biUnion fun j : Fin (bCnt d) ↦ (pBox d j.1).filter (· ∣ b)
  have hS_pr : ∀ p ∈ S, p.Prime := fun _ hp ↦
    let ⟨_, _, hj⟩ := mem_biUnion.mp hp; prime_of_mem_primeBox (mem_filter.mp hj).1
  have hb_S : b ∈ Nat.factoredNumbers S := Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
    ⟨hb0, fun _ hp ↦ let ⟨j, hj⟩ := mem_primeBox_of_mem_primeFactors_largePrimePart hp
      mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hj, Nat.dvd_of_mem_primeFactors hp⟩⟩⟩
  let w : ℕ → ℝ := fun p ↦ ∑ j ∈ univ.filter (fun j : Fin (bCnt d) ↦ p ∈ pBox d j.1), (z j)⁻¹
  have hw_eq (j : Fin (bCnt d)) {p : ℕ} (hp : p ∈ pBox d j.1) : w p = (z j)⁻¹ :=
    sum_eq_single j (fun _ hj' hne ↦ absurd hp (disjoint_left.mp
      (primeBox_pairwise_disjoint d (Fin.val_ne_of_ne hne)) (mem_filter.mp hj').2))
      fun hnot ↦ absurd (mem_filter.mpr ⟨mem_univ j, hp⟩) hnot
  have hcomp : ∑ e' ∈ b.divisors,
      (∏ j : Fin (bCnt d), (z j) ^ (-(((r j - bOm d j.1 e' : ℕ) : ℤ)))) =
      ∑ f ∈ b.divisors, ∏ j : Fin (bCnt d), (z j) ^ (-(bOm d j.1 f : ℤ)) := by
    rw [← Nat.sum_div_divisors b (fun f ↦ ∏ j, (z j) ^ (-(bOm d j.1 f : ℤ)))]
    refine sum_congr rfl fun e' he' ↦ prod_congr rfl fun j _ ↦ ?_
    have hdvd := Nat.dvd_of_mem_divisors he'
    have hadd := bOm_mul d j.1 (Nat.pos_of_mem_divisors he').ne'
      (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hb0⟩)).ne'
    have hmr : bOm d j.1 m = r j :=
      congr_fun (congrArg Prod.snd (boxClassKey_apply d m ▸ (mem_sieveClass_iff.mp hm).2)) j
    rw [Nat.mul_div_cancel' hdvd, boxOmega_largePrimePart, hmr] at hadd
    rw [show r j - bOm d j.1 e' = bOm d j.1 (b / e') by omega]
  have hlhs : ∑ f ∈ b.divisors, ∏ j : Fin (bCnt d), (z j) ^ (-(bOm d j.1 f : ℤ)) =
      ∑ f ∈ b.divisors, ∏ p ∈ S, (w p) ^ padicValNat p f :=
    sum_congr rfl fun f hf ↦ by
      rw [prod_biUnion (pBox_filter_disj d b)]; refine prod_congr rfl fun j _ ↦ ?_
      have hf_om : bOm d j.1 f = ∑ p ∈ (pBox d j.1).filter (· ∣ b), padicValNat p f := by
        rw [boxOmega_apply]; symm; refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
        rw [padic_eq_fact (prime_of_mem_primeBox hp)]; exact Nat.factorization_eq_zero_of_not_dvd
          fun hpf ↦ hnot (mem_filter.mpr ⟨hp, dvd_trans hpf (Nat.dvd_of_mem_divisors hf)⟩)
      rw [hf_om, zpow_neg, zpow_natCast, ← inv_pow, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun p hp ↦ by rw [hw_eq j (mem_filter.mp hp).1]
  have hwb : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1 / 2 := fun p hp ↦
    let ⟨j, _, hj⟩ := mem_biUnion.mp hp
    hw_eq j (mem_filter.mp hj).1 ▸ ⟨inv_nonneg.mpr (by linarith [hz j]),
      inv_eq_one_div (z j) ▸ one_div_le_one_div_of_le (by norm_num) (hz j)⟩
  rw [hcomp, hlhs]; refine ((sum_div_prod_pow_le hS_pr hb_S (fun p hp ↦ (hwb p hp).1)
    (fun p hp ↦ (hwb p hp).2.trans_lt (by norm_num))).trans (prod_le_prod₀
      (fun p hp ↦ inv_nonneg.mpr (by linarith [(hwb p hp).2])) fun p hp ↦
        show _ ≤ exp (w p + 2 * (w p) ^ 2) from ?_)).trans_eq ?_
  · rw [← exp_log (by linarith [(hwb p hp).2] : 0 < 1 - w p), ← exp_neg]
    exact exp_le_exp.mpr (Real.neg_log_one_sub_le_add_two_mul_sq (hwb p hp).2)
  · rw [prod_biUnion (pBox_filter_disj d b)]; simp only [← Real.exp_sum]; congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_congr rfl fun p hp ↦ by rw [hw_eq j (mem_filter.mp hp).1],
      sum_const, nsmul_eq_mul, ← boxCardDistinct_apply]; ring
private lemma sum_div_aPart_div_le {d m : ℕ} {C_M : ℝ} (hu0 : 1 ≤ u0P d) (hM : ∀ x : ℝ, 2 ≤ x →
    ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C_M * log x) :
    (∑ e₀ ∈ (aPart d m).divisors, (e₀ : ℝ) / (aPart d m : ℝ)) ≤ C_M * (u0P d : ℝ) := by
  set a := aPart d m with ha_def; have ha0 : a ≠ 0 := (smallPrimePart_pos d m).ne'
  let P₀ := (Icc 1 ⌊exp (u0P d : ℝ)⌋₊).filter Nat.Prime
  have hP : ∀ p ∈ P₀, p.Prime := fun _ hp ↦ (mem_filter.mp hp).2
  have ha_fact : a ∈ Nat.factoredNumbers P₀ := Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
    ⟨ha0, fun _ hp ↦ mem_of_pf_prod_pow hP (by rwa [← smallPrimePart_apply, ← ha_def])⟩
  have hcomp : ∑ e₀ ∈ a.divisors, (e₀ : ℝ) / a =
      ∑ f₀ ∈ a.divisors, ∏ p ∈ P₀, ((p : ℝ)⁻¹) ^ padicValNat p f₀ := by
    rw [← Nat.sum_div_divisors a (fun f₀ ↦ ∏ p ∈ P₀, ((p : ℝ)⁻¹) ^ padicValNat p f₀)]
    refine sum_congr rfl fun e₀ he₀ ↦ ?_; have hdvd := Nat.dvd_of_mem_divisors he₀
    have hf : a / e₀ ∈ a.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, ha0⟩
    have hpr : ((a / e₀ : ℕ) : ℝ) = ∏ p ∈ P₀, (p : ℝ) ^ padicValNat p (a / e₀) := by
      exact_mod_cast (TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hP
        (mem_fact_of_div ha_fact hf)).symm
    rw [← inv_div, ← Nat.cast_div hdvd (by exact_mod_cast (Nat.pos_of_mem_divisors he₀).ne'),
      hpr, ← prod_inv_distrib]; exact prod_congr rfl fun _ _ ↦ (inv_pow _ _).symm
  rw [hcomp]; refine ((sum_div_prod_pow_le hP ha_fact (fun _ _ ↦ by positivity) fun p hp ↦
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (hP p hp).one_lt)).trans_eq
    (prod_congr rfl fun p hp ↦ ?_)).trans ((hM _ (by linarith [add_one_le_exp (u0P d : ℝ),
      (by exact_mod_cast hu0 : (1 : ℝ) ≤ u0P d)])).trans_eq (by rw [Real.log_exp]))
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
private lemma bScale_mono (d : ℕ) : Monotone (bScale d) := fun _ _ hab ↦ by
  simp only [boxScale_apply]; exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [etaParam_nonneg d]) hab) (Nat.cast_nonneg _)
private lemma sum_bScale_ωbox_le {d b : ℕ} (hb1 : 1 ≤ b) (hbd : b ≤ d) :
    ∑ j : Fin (bCnt d), bScale d j.1 * (ωbox d j.1 b : ℝ) ≤ log d := by
  let S := univ.biUnion fun j : Fin (bCnt d) ↦ (pBox d j.1).filter (· ∣ b)
  have hsum_le : ∑ j : Fin (bCnt d), bScale d j.1 * (ωbox d j.1 b : ℝ) ≤ ∑ p ∈ S, log p := by
    rw [sum_biUnion (pBox_filter_disj d b)]; refine sum_le_sum fun j _ ↦ ?_
    rw [boxCardDistinct_apply, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    rcases mem_primeBox_iff.mp (mem_filter.mp hp).1 with ⟨hpr, hgt, _⟩
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hpr.pos)).mpr hgt).le
  have hS_sub : S ⊆ b.primeFactors := fun p hp ↦ by
    rcases mem_biUnion.mp hp with ⟨_, _, hj⟩; rcases mem_filter.mp hj with ⟨hpbox, hpb⟩
    exact Nat.mem_primeFactors.mpr ⟨prime_of_mem_primeBox hpbox, hpb, by omega⟩
  refine (hsum_le.trans (sum_le_sum_of_subset_of_nonneg hS_sub fun _ hp _ ↦
    log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))).trans ?_
  rw [← Real.log_prod fun _ hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero,
    ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
    (by exact_mod_cast (Nat.le_of_dvd hb1 (Nat.prod_primeFactors_dvd b)).trans hbd)
private lemma sum_Hbox_le {d : ℕ} (hd : 4 ≤ log (log d)) :
    ∑ j : Fin (bCnt d), Hbox d j.1 ≤ 3 * log (log d) + |meisselMertensConstant| + 15 := by
  let u := log (log d); let Y := exp (bScale d (bCnt d))
  have hsub : actPrimes d ⊆ Nat.primesLE ⌊Y⌋₊ := fun p hp ↦ by
    rcases mem_biUnion.mp hp with ⟨j, _, hj⟩; rcases mem_primeBox_iff.mp hj with ⟨hpr, _, hle⟩
    rw [Nat.primesLE_eq_filter_Icc_one]; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,
      Nat.le_floor (hle.trans (exp_le_exp.mpr (bScale_mono d (Nat.succ_le_of_lt j.2))))⟩, hpr⟩
  have hsum_mert : ∑ j : Fin (bCnt d), Hbox d j.1 ≤ mertensSecondSum Y := by
    simp only [primeBoxRecipSum_apply]; rw [← sum_biUnion pBox_disj, mertensSecondSum_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hB_ge4 : 4 ≤ bScale d (bCnt d) := ((by linarith [add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ exp 4
    ).trans ((exp_le_exp.mpr hd).trans_eq (exp_log (log_pos_of_llog_pos (by linarith))))).trans
    (log_le_boxScale_boxCount hd)
  have hmert := (le_abs_self _).trans
    (abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith [add_one_le_exp (bScale d (bCnt d))] : 2 ≤ Y)); rw [Real.log_exp] at hmert
  have hu0_pos : (0 : ℝ) < u0P d := Nat.cast_pos.mpr (one_le_u0Param_of_four_le hd)
  have hlog_η : log (1 + ηP d) ≤ (sqrt u)⁻¹ := etaParam_apply d ▸
    (Real.log_le_sub_one_of_pos (by linarith [etaParam_nonneg d])).trans (by linarith)
  have hJ_log : (bCnt d : ℝ) * log (1 + ηP d) ≤ 2 * u :=
    (mul_le_mul (bCnt_le hd) hlog_η (log_nonneg (by linarith [etaParam_nonneg d]))
      (by positivity)).trans_eq (by
        have hs0 : sqrt (log (log d)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        dsimp only [u]; rw [inv_eq_one_div, mul_one_div, div_eq_iff hs0]
        rw [show sqrt (log (log d)) ^ 3 = sqrt (log (log d)) * sqrt (log (log d)) ^ 2 by ring,
          sq_sqrt (by linarith)]
        ring)
  have hlog_box : log (bScale d (bCnt d)) ≤ 3 * log (log d) := by
    rw [boxScale_apply, Real.log_mul hu0_pos.ne'
      (pow_pos (by linarith [etaParam_nonneg d]) _).ne', Real.log_pow]; linarith [log_u0P_le hd]
  linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 15) (by linarith : 1 ≤ bScale d (bCnt d)),
    le_abs_self meisselMertensConstant]
private lemma sum_Qbox_le_one (d : ℕ) : ∑ j : Fin (bCnt d), Qbox d j.1 ≤ 1 := by
  simp only [primeBoxRecipSqSum_apply, one_div]; rw [← sum_biUnion pBox_disj]
  have hsub : actPrimes d ⊆ Ioc 1 ((actPrimes d).sup id + 1) := fun p hp ↦
    mem_Ioc.mpr ⟨(prime_of_actPrimes hp).one_lt, (le_sup (f := id) hp).trans (Nat.le_succ _)⟩
  refine ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_Ioc_inv_sq_le_sub one_ne_zero (Nat.le_add_left 1 _))).trans ?_
  have : (0 : ℝ) ≤ (((actPrimes d).sup id + 1 : ℕ) : ℝ)⁻¹ := by positivity
  norm_num at *; linarith
private lemma sum_optZ_sq_Qbox_le {d b : ℕ}
    (hd : 4 ≤ log (log d)) (hb1 : 1 ≤ b) (hbd : b ≤ d) :
    ∑ j : Fin (bCnt d), (optZ d b j) ^ 2 * Qbox d j.1 ≤
      6 + (bCnt d : ℝ) * exp (2 * sqrt (log (log d))) := by
  let u := log (log d); have hld := log_pos_of_llog_pos (by linarith : 0 < u)
  have hld1 : 1 ≤ log d := (by linarith [add_one_le_exp (4 : ℝ)] : (1 : ℝ) ≤ exp 4).trans
    ((exp_le_exp.mpr hd).trans_eq (exp_log hld))
  have hpt (j : Fin (bCnt d)) : (optZ d b j) ^ 2 * Qbox d j.1 ≤
      4 * Qbox d j.1 + exp (2 * sqrt u) + (ωbox d j.1 b : ℝ) / (log d) ^ 2 := by
    let H := Hbox d j.1; let Q := Qbox d j.1; let ω := (ωbox d j.1 b : ℝ)
    have hQH : Q ≤ exp (-bScale d j.1) * H := by
      dsimp only [Q, H]; rw [primeBoxRecipSqSum_apply, primeBoxRecipSum_apply, mul_sum]
      refine sum_le_sum fun p hp ↦ (by ring : 1 / (p : ℝ) ^ 2 = (1 / p) * (1 / p)).trans_le
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) (mem_primeBox_iff.mp hp).2.1.le
    have hz_sq : (optZ d b j) ^ 2 ≤ 4 + ω / H := by
      rw [optZ_apply]; change (max 2 (sqrt (ω / H))) ^ 2 ≤ 4 + ω / H
      rcases le_total (sqrt (ω / H)) 2 with h | h
      · rw [max_eq_left h]; linarith [div_nonneg (Nat.cast_nonneg (ωbox d j.1 b)) (Hbox_nn d j.1)]
      · rw [max_eq_right h, sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Hbox_nn d j.1))]; linarith
    have hωQH : (ω / H) * Q ≤ ω * exp (-bScale d j.1) := by
      by_cases hH0 : H = 0
      · rw [hH0, div_zero, zero_mul]; positivity
      · exact (mul_le_mul_of_nonneg_left hQH (div_nonneg (Nat.cast_nonneg _)
          (Hbox_nn d j.1))).trans_eq (by rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hH0])
    have hωe : ω * exp (-bScale d j.1) ≤ exp (2 * sqrt u) + ω / (log d) ^ 2 := by
      rcases le_total (bScale d j.1) (2 * u) with hle | hge
      · have hcard : ω ≤ exp (bScale d (j.1 + 1)) := ((ωbox_le_card d j.1 b).trans
          (Nat.cast_le.mpr (primeBox_apply d j.1 ▸ (card_filter_le _ _).trans_eq
            (by simp [Nat.card_Icc])))).trans (Nat.floor_le (exp_nonneg _))
        have h1 : ω * exp (-bScale d j.1) ≤ exp (2 * sqrt u) :=
          ((mul_le_mul_of_nonneg_right hcard (exp_nonneg _)).trans_eq
            (by rw [← exp_add, boxScale_succ]; congr 1; ring)).trans <|
              exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hle (etaParam_nonneg d)).trans_eq (by
                dsimp only [u]
                rw [← mul_assoc, mul_comm (ηP d) 2, mul_assoc, eta_mul_llog (by linarith)]))
        linarith [show 0 ≤ ω / (log d) ^ 2 by positivity]
      · have h2 : ω * exp (-bScale d j.1) ≤ ω / (log d) ^ 2 := by
          rw [div_eq_mul_one_div]; refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
            (by linarith : -bScale d j.1 ≤ -(2 * u))).trans_eq ?_) (Nat.cast_nonneg _)
          rw [exp_neg, show (2 : ℝ) * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul,
            exp_log hld, one_div]
        linarith [exp_nonneg (2 * sqrt u)]
    nlinarith [mul_le_mul_of_nonneg_right hz_sq (Qbox_nn d j.1)]
  have hsum_ω : (∑ j : Fin (bCnt d), (ωbox d j.1 b : ℝ)) / (log d) ^ 2 ≤ 1 := by
    have hω_ld : ∑ j : Fin (bCnt d), (ωbox d j.1 b : ℝ) ≤ log d :=
      (sum_le_sum fun j _ ↦ le_mul_of_one_le_left (Nat.cast_nonneg _)
        ((by exact_mod_cast one_le_u0Param_of_four_le hd : (1 : ℝ) ≤ u0P d).trans
          (bScale_ge_u0P d j.1))).trans (sum_bScale_ωbox_le hb1 hbd)
    rw [div_le_one (by positivity)]; nlinarith
  have hsum := (sum_le_sum fun j (_ : j ∈ univ) ↦ hpt j).trans_eq
    (by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul,
      ← sum_div])
  dsimp only [u] at hsum; linarith [sum_Qbox_le_one d]
private noncomputable def uStar (d : ℕ) : ℝ := log (log d) - 4 * sqrt (log (log d))
private lemma uStar_bds {d : ℕ} (hd : 64 ≤ log (log d)) :
    8 ≤ sqrt (log (log d)) ∧ 32 ≤ uStar d ∧ log (log d) / 2 ≤ uStar d := by
  have hs : 8 ≤ sqrt (log (log d)) :=
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 8) ▸ sqrt_le_sqrt (by linarith)
  have hhalf : 4 * sqrt (log (log d)) ≤ log (log d) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ log (log d))]
  rw [uStar]; exact ⟨hs, by linarith, by linarith⟩
private lemma sum_low_sqrt_le {d : ℕ} (hd : 64 ≤ log (log d)) (b : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin (bCnt d) ↦ bScale d j.1 < uStar d),
      sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ)) ≤ 2 * sqrt (log d) * exp (-sqrt (log (log d))) := by
  obtain ⟨hs_ge8, hust, _⟩ := uStar_bds hd; let u := log (log d); let η := ηP d
  have hη_pos : 0 < η := etaParam_pos_of_one_le_u0Param (one_le_u0Param_of_four_le (by linarith))
  let α : ℝ := (1 + η)⁻¹ / 2; let X : ℝ := exp ((1 + η) * uStar d)
  have hα_lt : α < 1 / 2 := by
    dsimp only [α]; linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + η)]
  let Low := univ.filter fun j : Fin (bCnt d) ↦ bScale d j.1 < uStar d
  have hbox_le (j : Fin (bCnt d)) (_ : j ∈ Low) :
      sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ)) ≤ ∑ p ∈ pBox d j.1, (p : ℝ) ^ (-α) := by
    have hH_le : Hbox d j.1 ≤ ((pBox d j.1).card : ℝ) * exp (-bScale d j.1) := by
      rw [primeBoxRecipSum_apply, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun p hp ↦ ?_
      rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (exp_pos _)
        (mem_primeBox_iff.mp hp).2.1.le
    have hprod_le : Hbox d j.1 * (ωbox d j.1 b : ℝ) ≤
        (((pBox d j.1).card : ℝ) * exp (-bScale d j.1 / 2)) ^ 2 :=
      (mul_le_mul hH_le (ωbox_le_card d j.1 b) (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by rw [sq, mul_mul_mul_comm, ← exp_add, add_halves]; ring)
    refine ((sqrt_le_sqrt hprod_le).trans_eq (sqrt_sq (by positivity))).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun p hp ↦ ?_
    rcases mem_primeBox_iff.mp hp with ⟨hpr, _, hp_le⟩; rw [boxScale_succ] at hp_le
    refine (exp_le_exp.mpr (le_of_eq ?_)).trans
      ((exp_mul ((1 + ηP d) * bScale d j.1) (-α)).trans_le
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpr.pos) hp_le
          (by linarith [show 0 < α by positivity])))
    dsimp only [α, η]
    rw [mul_neg, ← mul_div_assoc, mul_right_comm, mul_inv_cancel₀ (by linarith), one_mul, neg_div]
  have hsub : Low.biUnion (fun j ↦ pBox d j.1) ⊆ (Icc 1 ⌊X⌋₊).filter Nat.Prime := fun p hp ↦ by
    rcases mem_biUnion.mp hp with ⟨j, hjLow, hjbox⟩
    rcases mem_primeBox_iff.mp hjbox with ⟨hpr, _, hp_le⟩; rw [boxScale_succ] at hp_le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hp_le.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hjLow).2.le (by linarith))))⟩, hpr⟩
  have hexp_X : X ^ (1 - α) ≤ sqrt (log d) * exp (-sqrt u) := by
    rw [sqrt_log_eq_exp (by linarith), ← exp_add]; dsimp only [X, u]; rw [← exp_mul]
    have h1α : (1 + η) * (1 - α) = 1 / 2 + η := by
      dsimp only [α]; rw [inv_eq_one_div]; field_simp [(by linarith : 1 + η ≠ 0)]; ring
    have hηs : η * sqrt (log (log d)) = 1 := by
      dsimp only [η]; rw [etaParam_apply, inv_mul_cancel₀ (by linarith)]
    rw [mul_right_comm, h1α, uStar]; refine exp_le_exp.mpr ?_
    linarith [eta_mul_llog (by linarith : 0 < log (log d)),
      show (1 / 2 + η) * (log (log d) - 4 * sqrt (log (log d))) = log (log d) / 2 -
        2 * sqrt (log (log d)) + η * log (log d) - 4 * (η * sqrt (log (log d))) by ring]
  refine (((sum_le_sum hbox_le).trans_eq (sum_biUnion pBox_disj).symm).trans
    (((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_prime_rpow_neg_le (Real.one_le_exp (by positivity)) (by positivity)
        (by linarith))).trans (show _ ≤ 2 * X ^ (1 - α) from ?_))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_X (by norm_num))
  rw [div_eq_mul_inv, mul_comm, inv_eq_one_div]
  exact mul_le_mul_of_nonneg_right ((one_div_le_one_div_of_le (by norm_num)
    (by linarith : (1 / 2 : ℝ) ≤ 1 - α)).trans_eq (by norm_num))
    (Real.rpow_nonneg (by positivity) _)
private lemma high_box_factor_le {u s u_star : ℝ} (hs8 : 8 ≤ s) (hu_sq : s ^ 2 = u)
    (hust : u_star = u - 4 * s) :
    (1 + 1 / s) * (u / u_star + 38 * u / u_star ^ 2) ≤ (1 + 86 / s) ^ 2 := by
  let t := s - 4; have ht4 : 4 ≤ t := by dsimp only [t]; linarith
  have hus : u_star = s * t := by dsimp only [t]; nlinarith
  have hrew : u / u_star + 38 * u / u_star ^ 2 = 1 + 4 / t + 38 / t ^ 2 := by
    rw [← hu_sq, hus]; field_simp [(by linarith : s ≠ 0), (by linarith : t ≠ 0)]; ring
  have h1s : 1 + 1 / s ≤ 1 + 1 / t :=
    add_le_add_right (one_div_le_one_div_of_le (by linarith) (by dsimp only [t]; linarith)) 1
  have hpoly : (1 + 1 / t) * (1 + 4 / t + 38 / t ^ 2) ≤ (1 + 43 / t) ^ 2 := by
    rw [← sub_nonneg, show (1 + 43 / t) ^ 2 - (1 + 1 / t) * (1 + 4 / t + 38 / t ^ 2) =
      (81 * t ^ 2 + 1807 * t - 38) / t ^ 3 by field_simp [(by linarith : t ≠ 0)]; ring]
    exact div_nonneg (by nlinarith) (by positivity)
  rw [hrew]; exact (mul_le_mul_of_nonneg_right h1s (by positivity)).trans (hpoly.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right ((div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (show s / 2 ≤ t by dsimp only [t]; linarith)).trans_eq (by ring)) 1) 2))
private lemma sum_high_sqrt_le {d b : ℕ}
    (hd : 64 ≤ log (log d)) (hb1 : 1 ≤ b) (hbd : b ≤ d) :
    ∑ j ∈ univ.filter (fun j : Fin (bCnt d) ↦ ¬ (bScale d j.1 < uStar d)),
      sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ)) ≤
        (1 + 86 / sqrt (log (log d))) * sqrt (log d / log (log d)) := by
  obtain ⟨hs8, hust, _⟩ := uStar_bds hd; let u := log (log d); let s := sqrt u
  let High := univ.filter fun j : Fin (bCnt d) ↦ ¬ (bScale d j.1 < uStar d)
  have hcs : (∑ j ∈ High, sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ))) ^ 2 ≤
      (∑ j ∈ High, bScale d j.1 * (ωbox d j.1 b : ℝ)) *
        (∑ j ∈ High, Hbox d j.1 / bScale d j.1) := by
    have hrew : ∀ j ∈ High, sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ)) =
        sqrt (bScale d j.1 * (ωbox d j.1 b : ℝ)) * sqrt (Hbox d j.1 / bScale d j.1) :=
      fun j hj ↦ by
        have hU_pos := (by linarith : 0 < uStar d).trans_le (not_lt.mp (mem_filter.mp hj).2)
        rw [← sqrt_mul (by positivity)]; congr 1; field_simp [hU_pos.ne']
    rw [sum_congr rfl hrew]; refine (sum_mul_sq_le_sq_mul_sq High _ _).trans_eq ?_; congr 1
    · exact sum_congr rfl fun j _ ↦ sq_sqrt (mul_nonneg (boxScale_nonneg d j.1) (Nat.cast_nonneg _))
    · exact sum_congr rfl fun j _ ↦ sq_sqrt (div_nonneg (Hbox_nn d j.1) (boxScale_nonneg d j.1))
  have hfac1 : ∑ j ∈ High, bScale d j.1 * (ωbox d j.1 b : ℝ) ≤ log d :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦
      mul_nonneg (boxScale_nonneg d j.1) (Nat.cast_nonneg _)).trans (sum_bScale_ωbox_le hb1 hbd)
  have hfac2 : ∑ j ∈ High, Hbox d j.1 / bScale d j.1 ≤
      (1 + ηP d) * (1 / uStar d + 38 / (uStar d) ^ 2) := by
    let y := exp (uStar d); let Y := exp (bScale d (bCnt d))
    have hyY : y ≤ Y := exp_le_exp.mpr <|
      ((by rw [uStar]; linarith [sqrt_nonneg u] : uStar d ≤ u).trans
        (by linarith [add_one_le_exp u, exp_log (log_pos_of_llog_pos (by linarith))])).trans
        (log_le_boxScale_boxCount (by linarith))
    have htl (j : Fin (bCnt d)) (hj : j ∈ High) : Hbox d j.1 / bScale d j.1 ≤
        (1 + ηP d) * ∑ p ∈ pBox d j.1, (1 / ((p : ℝ) * log (p : ℝ))) := by
      have hU_pos := (by linarith : 0 < uStar d).trans_le (not_lt.mp (mem_filter.mp hj).2)
      rw [primeBoxRecipSum_apply, sum_div, mul_sum]; refine sum_le_sum fun p hp ↦ ?_
      rcases mem_primeBox_iff.mp hp with ⟨hpr, _, hp_le⟩; rw [boxScale_succ] at hp_le
      have hlp := log_pos (by exact_mod_cast hpr.one_lt : (1 : ℝ) < p)
      have hlogp_le := (Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mpr hp_le
      calc
        1 / (p : ℝ) / bScale d j.1
            = (1 + ηP d) * (1 / ((p : ℝ) * ((1 + ηP d) * bScale d j.1))) := by
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
          have hη_ne : 1 + ηP d ≠ 0 := by linarith [etaParam_nonneg d]
          field_simp [hp_ne, hU_pos.ne', hη_ne]
        _ ≤ (1 + ηP d) * (1 / ((p : ℝ) * log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos
            (by exact_mod_cast hpr.pos) hlp)
            (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg _)))
            (by linarith [etaParam_nonneg d])
    have hsub : High.biUnion (fun j ↦ pBox d j.1) ⊆
        (Icc 1 ⌊Y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ)) := fun p hp ↦ by
      rcases mem_biUnion.mp hp with ⟨j, hjHigh, hjbox⟩
      rcases mem_primeBox_iff.mp hjbox with ⟨hpr, hgt, hle⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hle.trans
        (exp_le_exp.mpr (bScale_mono d (Nat.succ_le_of_lt j.2))))⟩, hpr,
        (exp_le_exp.mpr (not_lt.mp (mem_filter.mp hjHigh).2)).trans_lt hgt⟩
    refine ((sum_le_sum htl).trans_eq (by rw [← mul_sum, sum_biUnion pBox_disj])).trans
      (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_).trans ?_)
        (by linarith [etaParam_nonneg d]))
    · have := log_pos (by exact_mod_cast (mem_filter.mp hp).2.1.one_lt : (1 : ℝ) < p); positivity
    · rw [← Real.log_exp (uStar d)]
      exact sum_prime_inv_mul_log_tail_le (by linarith [add_one_le_exp (uStar d)]) hyY
  have hprod : log d * ((1 + ηP d) * (1 / uStar d + 38 / (uStar d) ^ 2)) ≤
      (log d / u) * (1 + 86 / s) ^ 2 := by
    have hrew : log d * ((1 + ηP d) * (1 / uStar d + 38 / (uStar d) ^ 2)) =
        (log d / u) * ((1 + 1 / s) * (u / uStar d + 38 * u / (uStar d) ^ 2)) := by
      rw [etaParam_apply, ← one_div]; dsimp only [s, u]
      conv_lhs => lhs; rw [← div_mul_cancel₀ (log (d : ℝ)) (b := log (log (d : ℝ))) (by linarith)]
      ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left (high_box_factor_le hs8 (sq_sqrt (by linarith)) rfl)
      (div_nonneg (Real.log_natCast_nonneg d) (by linarith))
  rw [← sqrt_sq (sum_nonneg fun _ _ ↦ sqrt_nonneg _),
    ← sqrt_sq (mul_nonneg (by positivity) (sqrt_nonneg _))]
  refine sqrt_le_sqrt ((hcs.trans (mul_le_mul hfac1 hfac2
    (sum_nonneg fun j _ ↦ div_nonneg (Hbox_nn d j.1) (boxScale_nonneg d j.1))
    (Real.log_natCast_nonneg d))).trans (hprod.trans_eq ?_))
  dsimp only [s, u]
  rw [mul_pow, sq_sqrt (div_nonneg (Real.log_natCast_nonneg d) (by linarith)), mul_comm]
private lemma lower_order_bound {L C_abs M_abs Q_s H_s bC u s S : ℝ}
    (hC0 : 0 ≤ C_abs) (hM0 : 0 ≤ M_abs) (hs8 : 8 ≤ s) (hu : s ^ 2 = u) (hSs : S * s = exp (u / 2))
    (hL : L ≤ C_abs + u) (hQ : Q_s ≤ 6 + bC * exp (2 * s)) (hbC : bC ≤ 2 * s ^ 3)
    (hH : H_s ≤ 3 * u + M_abs + 15) :
    L + 2 * Q_s + 4 * H_s + 4 * (S * s) * exp (-s) ≤
      (C_abs + 4 * M_abs + 94) * s ^ 3 * exp (-s) * S := by
  let X := s ^ 3 * exp (2 * s); let K := C_abs + 4 * M_abs + 94
  have he2 : 1 ≤ exp (2 * s) := Real.one_le_exp (by linarith)
  have h1X : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) he2
  have huX : u ≤ X :=
    (by nlinarith : u ≤ s ^ 3).trans (le_mul_of_one_le_right (by positivity) he2)
  have hbX : bC * exp (2 * s) ≤ 2 * X :=
    (mul_le_mul_of_nonneg_right hbC (exp_nonneg _)).trans_eq (by dsimp only [X]; ring)
  have hlinX : L + 2 * Q_s + 4 * H_s ≤ (K - 4) * X := by
    dsimp only [K]; linarith [le_mul_of_one_le_right hC0 h1X, le_mul_of_one_le_right hM0 h1X]
  have hexp3 : exp (3 * s) ≤ S := le_of_mul_le_mul_right (((mul_le_mul_of_nonneg_left
    (by linarith [add_one_le_exp s]) (exp_nonneg _)).trans_eq (exp_add (3 * s) s).symm).trans
    ((exp_le_exp.mpr (by nlinarith : 3 * s + s ≤ u / 2)).trans_eq hSs.symm)) (by linarith)
  have hXS : X ≤ s ^ 3 * (exp (-s) * S) := by
    dsimp only [X]
    rw [show exp (2 * s) = exp (-s) * exp (3 * s) by rw [← exp_add]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp3 (exp_nonneg _))
      (by positivity)
  have hmain := hlinX.trans (mul_le_mul_of_nonneg_left hXS (by dsimp only [K]; linarith))
  have hlow_S : 4 * (S * s) * exp (-s) ≤ 4 * (s ^ 3 * (exp (-s) * S)) :=
    (by ring : 4 * (S * s) * exp (-s) = 4 * s * (exp (-s) * S)).trans_le <|
      (mul_le_mul_of_nonneg_right (by nlinarith : 4 * s ≤ 4 * s ^ 3)
        (mul_nonneg (exp_nonneg _) ((exp_pos _).le.trans hexp3))).trans_eq (by ring)
  dsimp only [K] at hmain; linarith
/-- Uniform asymptotic upper bound on `partitionTi d C` across all `C ∈ sievePartition d`. -/
theorem sievePartition_partitionTi_le :
    ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop, ∀ C ∈ sievePartition d,
      partitionTi d C ≤ exp ((2 + ε₂ d) * sqrt (log d / log (log d))) := by
  obtain ⟨C_M, hC_pos, hM⟩ := prod_prime_div_sub_one_le
  let K : ℝ := |log C_M| + 4 * |meisselMertensConstant| + 94
  let ε₂ : ℕ → ℝ := fun d ↦
    K * (sqrt (log (log d))) ^ 3 * exp (-sqrt (log (log d))) + 172 / sqrt (log (log d))
  have hu_top := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs_top := tendsto_sqrt_atTop.comp hu_top; refine ⟨ε₂, ?_, ?_⟩
  · have hlim := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) 1 zero_lt_one).comp
      hs_top).const_mul K).add ((tendsto_inv_atTop_zero.comp hs_top).const_mul 172)
    simp only [mul_zero, add_zero] at hlim; refine hlim.congr' (Eventually.of_forall fun d ↦ ?_)
    dsimp only [ε₂, Function.comp_apply]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  · filter_upwards [hu_top.eventually (eventually_ge_atTop (max 64 (exp 8)))] with d hdu
    have hu_ge64 : 64 ≤ log (log d) := le_of_max_le_left hdu
    obtain ⟨hs_ge8, _, _⟩ := uStar_bds hu_ge64
    have hu0_ge8 : 8 ≤ u0P d := u0Param_apply d ▸ Nat.le_floor ((by rw [Real.log_exp]; norm_num :
      ((8 : ℕ) : ℝ) = log (exp 8)).trans_le (log_le_log (exp_pos 8) (le_of_max_le_right hdu)))
    clear hdu; have hlogd_pos := log_pos_of_llog_pos (by linarith : 0 < log (log d))
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlogd_pos
    set u := log (log d) with hu_def; set s := sqrt u with hs_def
    set S := sqrt (log d / u) with hS_def
    have hη : ηP d ≤ 1 / 2 := etaParam_apply d ▸ inv_eq_one_div s ▸
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    intro C hC; rw [sievePartition_apply, mem_image] at hC; rcases hC with ⟨⟨a, r⟩, _, rfl⟩
    refine (partitionTi_le_div_of_forall_sum_dvd hd_pos
      (mul_nonneg (Nat.cast_nonneg d) (exp_nonneg ((2 + ε₂ d) * S))) fun m hm ↦ ?_).trans_eq
        (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd_pos.ne'))
    have hmIcc := mem_Icc.mp (mem_sieveClass_iff.mp hm).1
    have hma : aPart d m = a :=
      congrArg Prod.fst (boxClassKey_apply d m ▸ (mem_sieveClass_iff.mp hm).2)
    have ha_pos : (0 : ℝ) < a := hma ▸ Nat.cast_pos.mpr (smallPrimePart_pos d m)
    let b := bPart d m; let z := optZ d b; have hb1 : 1 ≤ b := largePrimePart_pos d m
    have hbd : b ≤ d := (Nat.le_of_dvd (by omega) ⟨aPart d m, by
      linarith [eq_smallPrimePart_mul_largePrimePart (by linarith) hmIcc.1 hmIcc.2]⟩).trans
      hmIcc.2
    let E_mom := exp (∑ j : Fin (bCnt d), z j * Hbox d j.1 +
      2 * ∑ j : Fin (bCnt d), (z j) ^ 2 * Qbox d j.1)
    let cnt (e' : ℕ) : ℝ :=
      boxSupportedCount d (d / ((a * e' : ℕ) : ℝ)) fun j ↦ r j - bOm d j.1 e'
    let zp (e' : ℕ) : ℝ := ∏ j : Fin (bCnt d), (z j) ^ (-(((r j - bOm d j.1 e' : ℕ) : ℤ)))
    have hstep : ((∑ e ∈ m.divisors, ∑ n ∈ sieveClass d (a, r) with e ∣ n, e : ℕ) : ℝ) ≤
        (d : ℝ) * (∑ e₀ ∈ a.divisors, (e₀ : ℝ) / a) * (∑ e' ∈ b.divisors, zp e') * E_mom := by
      have h1 : ((∑ e ∈ m.divisors, ∑ n ∈ sieveClass d (a, r) with e ∣ n, e : ℕ) : ℝ) ≤
          ∑ e₀ ∈ a.divisors, ∑ e' ∈ b.divisors, (e₀ : ℝ) * e' * cnt e' := by
        dsimp only [b, cnt]; exact_mod_cast sum_divisors_sieveClass_le (by linarith) hm
      refine (h1.trans (sum_le_sum fun e₀ _ ↦ sum_le_sum fun e' he' ↦
        show _ ≤ ((e₀ : ℝ) / a) * (zp e' * (d * E_mom)) from ?_)).trans_eq
        (by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring)
      have he'_pos : (0 : ℝ) < e' := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he')
      refine (mul_le_mul_of_nonneg_left (multi_moment_bound (by positivity) (two_le_optZ d b)
        (optZ_le_exp_div_two hu0_ge8 hη b) (t := fun j ↦ r j - bOm d j.1 e'))
        (by positivity)).trans_eq ?_
      dsimp only [cnt, zp, z, E_mom]; push_cast; field_simp [ha_pos.ne', he'_pos.ne']
    have ha_sum := hma ▸ sum_div_aPart_div_le (by omega : 1 ≤ u0P d) hM
    have hb_sum := sum_div_bPart_zpow_le hm (two_le_optZ d b)
    have hCu_pos : 0 < C_M * (u0P d : ℝ) := mul_pos hC_pos (Nat.cast_pos.mpr (by omega))
    have hraw : ((∑ e ∈ m.divisors, ∑ n ∈ sieveClass d (a, r) with e ∣ n, e : ℕ) : ℝ) ≤
        (d : ℝ) * exp (log (C_M * (u0P d : ℝ)) +
          ∑ j : Fin (bCnt d), (z j * Hbox d j.1 + (ωbox d j.1 b : ℝ) / z j) +
          2 * (∑ j : Fin (bCnt d), (ωbox d j.1 b : ℝ) / (z j) ^ 2) +
          2 * ∑ j : Fin (bCnt d), (z j) ^ 2 * Qbox d j.1) := by
      refine (hstep.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left ha_sum (Nat.cast_nonneg _)) hb_sum
          (sum_nonneg fun _ _ ↦ prod_nonneg fun j _ ↦
            zpow_nonneg (by linarith [two_le_optZ d b j]) _)
          (mul_nonneg (Nat.cast_nonneg _) hCu_pos.le)) (exp_nonneg _)).trans_eq ?_
      dsimp only [E_mom, z, b]; conv_lhs => rw [(exp_log hCu_pos).symm]
      rw [mul_assoc (d : ℝ), mul_assoc (d : ℝ), ← exp_add, ← exp_add]
      congr 2; simp only [sum_add_distrib, mul_sum]; ring
    refine hraw.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg d))
    have hz1 := (sum_le_sum fun j (_ : j ∈ univ) ↦ (optZ_bds d b j).1).trans_eq
      (by rw [sum_add_distrib, ← mul_sum, ← mul_sum])
    have hz2 := sum_le_sum fun j (_ : j ∈ univ) ↦ (optZ_bds d b j).2
    have hlow := sum_low_sqrt_le hu_ge64 b; have hhigh := sum_high_sqrt_le hu_ge64 hb1 hbd
    have hsplit_sqrt := (sum_filter_add_sum_filter_not univ
      (fun j : Fin (bCnt d) ↦ bScale d j.1 < uStar d)
      (fun j ↦ sqrt (Hbox d j.1 * (ωbox d j.1 b : ℝ)))).symm
    have hH_sum := sum_Hbox_le (by linarith : 4 ≤ log (log d))
    have hQ_sum := sum_optZ_sq_Qbox_le (by linarith) hb1 hbd
    rw [← hu_def] at hlow hhigh hH_sum hQ_sum; rw [← hs_def] at hlow hhigh hQ_sum
    rw [← hS_def] at hhigh
    have hs_sq : s ^ 2 = u := hs_def ▸ sq_sqrt (by linarith)
    have hS_mul : sqrt (log d) = S * s := by
      rw [hS_def, Real.sqrt_div hlogd_pos.le, ← hs_def, div_mul_cancel₀ _ (by linarith : s ≠ 0)]
    have hlog_Cu : log (C_M * (u0P d : ℝ)) ≤ |log C_M| + u := by
      rw [Real.log_mul hC_pos.ne' (Nat.cast_ne_zero.mpr (by omega))]
      linarith [hu_def ▸ log_u0P_le (by linarith : 4 ≤ log (log d)), le_abs_self (log C_M)]
    have hpart1 : log (C_M * (u0P d : ℝ)) + 2 * (∑ j : Fin (bCnt d), (z j) ^ 2 * Qbox d j.1) +
        4 * (∑ j : Fin (bCnt d), Hbox d j.1) + 4 * (S * s) * exp (-s) ≤
        K * s ^ 3 * exp (-s) * S :=
      lower_order_bound (abs_nonneg _) (abs_nonneg _) hs_ge8 hs_sq
        (by rw [← hS_mul, sqrt_log_eq_exp (by linarith), ← hu_def]) hlog_Cu hQ_sum
        (hs_def ▸ bCnt_le (by linarith)) hH_sum
    have hrhs : (2 + ε₂ d) * S = K * s ^ 3 * exp (-s) * S + 2 * ((1 + 86 / s) * S) := by
      dsimp only [ε₂]; rw [← hu_def, ← hs_def]; ring
    rw [hS_mul] at hlow; dsimp only [z] at hpart1 ⊢
    clear *- hz1 hz2 hlow hhigh hsplit_sqrt hpart1 hrhs; linarith

/-- Combined sieve-theoretic partition existence statement: for every sufficiently large integer
`d`, `[1, d]` admits a partition into nonempty pairwise disjoint classes whose cardinality is
`< exp(o(sqrt(log d / log log d)))` and whose divisor-sum parameter `partitionTi` on each class is
`≤ exp((2 + o(1)) * sqrt(log d / log log d))`. -/
theorem sieve_theoretic_partition :
    ∃ ε₁ ε₂ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧ Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∃ P : Finset (Finset ℕ),
        (∀ C ∈ P, C.Nonempty) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        P.biUnion id = Icc 1 d ∧
        (P.card : ℝ) < exp (ε₁ d * sqrt (log d / log (log d))) ∧
        ∀ C ∈ P, partitionTi d C ≤ exp ((2 + ε₂ d) * sqrt (log d / log (log d))) := by
  obtain ⟨ε₁, hε₁, hcard⟩ := exists_tendsto_card_sievePartition_lt
  obtain ⟨ε₂, hε₂, hTi⟩ := sievePartition_partitionTi_le
  refine ⟨ε₁, ε₂, hε₁, hε₂, ?_⟩; filter_upwards [hcard, hTi] with d hc hT
  exact let ⟨h1, h2, h3⟩ := isPartition_sievePartition d; ⟨sievePartition d, h1, h2, h3, hc, hT⟩

end Papers.arxiv_2607_24655
