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
public import PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors
public import PaperLib.Probability.Distributions.Benford.Basic

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial

/-!
# Failure of Benford's Law for $s(n)$ with Respect to Natural Density

Formalization of Section 3 (Remark and Proposition 3.6) of Benli–Dartyge–Dombrowsky–Pollack–
Thompson, *On the digits of the sum of proper divisors* (`arXiv:2607.18981`), proved under
standard Lean axioms:

* `prop_not_benford_naturalDensity`: for every integer base $g \ge 2$, the sequence $s(n)$ of
  sums of proper divisors does not obey Benford's law with respect to natural density in base $g$.
* `prop_not_equidistributedModOne_logb_sumProperDivisors`: equivalently, the fractional parts
  $\{\log_g s(n)\}$ are not uniformly distributed modulo $1$ with respect to natural density.
-/

public section

namespace Papers.arxiv_2607_18981

open Finset Filter PaperLib
open scoped Topology

/-! ### 1. Telescoping sum and Mertens product lower bound -/

/-- Exact telescoping identity for `∑ k ∈ Ioc a b, (1 / (k - 1) - 1 / k)` when `a ≤ b`. -/
private lemma sum_Ioc_inv_sub_one_sub_inv {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hmem : b + 1 ∉ Finset.Ioc a b := by simp
    have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert hmem, ih]
    push_cast
    ring

/-- Upper bound `∑ k ∈ Ioc a b, 1 / (k * (k - 1)) ≤ 1 / a` for `1 ≤ a`. -/
private lemma sum_Ioc_inv_mul_sub_one_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · have heq :
        ∑ k ∈ Finset.Ioc a b, 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
          ∑ k ∈ Finset.Ioc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        have := (Finset.mem_Ioc.mp hk).1
        exact_mod_cast (by omega : 2 ≤ k)
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [heq, sum_Ioc_inv_sub_one_sub_inv hab]
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc a b = ∅ := by
      ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

/-- Upper bound `∑ k ∈ Ioc a b, 1 / k ^ 2 ≤ 1 / a` for `1 ≤ a`. -/
private lemma sum_Ioc_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ioc a b, 1 / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Ioc_inv_mul_sub_one_le ha)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have := (Finset.mem_Ioc.mp hk).1
    exact_mod_cast (by omega : 2 ≤ k)
  refine one_div_le_one_div_of_le (by nlinarith) ?_
  nlinarith

/-- For `k ≥ 1`, we have `g ≤ g ^ k`. -/
private lemma le_pow_of_one_le {g k : ℕ} (hk : 1 ≤ k) : g ≤ g ^ k :=
  Nat.le_self_pow (by omega) g

/-- For `g ≥ 2` and `k ≥ 3`, we have `6 < g ^ k`. -/
private lemma six_lt_pow_of_two_le {g k : ℕ} (hg : 2 ≤ g) (hk : 3 ≤ k) : 6 < g ^ k := by
  have h1 : 6 < 2 ^ 3 := by norm_num
  have h2 : 2 ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
  have h3 : g ^ 3 ≤ g ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Explicit lower bound on `∏ p ∈ Nat.primesLE (g ^ 300), (1 - (p : ℝ)⁻¹)` for `g ≥ 2`. -/
private lemma prod_primesLE_one_sub_inv_ge {g : ℕ} (hg : 2 ≤ g) :
    1 / (656100 * Real.log (g : ℝ)) ≤
      ∏ p ∈ Nat.primesLE (g ^ 300), (1 - (p : ℝ)⁻¹) := by
  set M := g ^ 300
  have hM2 : 2 ≤ M := hg.trans (le_pow_of_one_le (by norm_num))
  have hpos_factor : ∀ p ∈ Nat.primesLE M, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hprod_pos : (0 : ℝ) < ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_pos hpos_factor
  have hlog_prod :
      -Real.log (∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹)) =
        ∑ p ∈ Nat.primesLE M, -Real.log (1 - (p : ℝ)⁻¹) := by
    rw [Real.log_prod (fun p hp ↦ (hpos_factor p hp).ne'), Finset.sum_neg_distrib]
  have hterm :
      ∀ p ∈ Nat.primesLE M,
        -Real.log (1 - (p : ℝ)⁻¹) ≤
          (p : ℝ)⁻¹ + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hinv_lt : (p : ℝ)⁻¹ < 1 := by
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    have hle := EulerProduct.neg_log_one_sub_sub_le hinv_lt
    have halg : ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1m : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
      field_simp
    linarith
  have hsum_err : ∑ p ∈ Nat.primesLE M, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : Nat.primesLE M ⊆ Finset.Ioc 1 M := by
      rw [Nat.primesLE_eq_filter_Ioc_one]
      exact Finset.filter_subset _ _
    calc ∑ p ∈ Nat.primesLE M, 1 / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Ioc 1 M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Ioc.mp hk).1
            exact_mod_cast (by omega : 2 ≤ k)
          exact one_div_nonneg.mpr (by nlinarith)
      _ ≤ 1 / ((1 : ℕ) : ℝ) := sum_Ioc_inv_mul_sub_one_le (a := 1) (by norm_num)
      _ = 1 := by norm_num
  have hlogM : Real.log (M : ℝ) = 300 * Real.log (g : ℝ) := by
    have hcast : (M : ℝ) = (g : ℝ) ^ 300 := by exact_mod_cast rfl
    rw [hcast, Real.log_pow]
    norm_num
  have hlogg_pos : (0 : ℝ) < Real.log (g : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hneg_log_le :
      -Real.log (∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹)) ≤
        Real.log (300 * Real.log (g : ℝ)) + 7 := by
    rw [hlog_prod]
    calc ∑ p ∈ Nat.primesLE M, -Real.log (1 - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Nat.primesLE M, ((p : ℝ)⁻¹ + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹) +
            ∑ p ∈ Nat.primesLE M, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := Finset.sum_add_distrib
      _ ≤ (Real.log (Real.log (M : ℝ)) + 6) + 1 :=
          add_le_add (Nat.sum_primesLE_inv_le hM2) hsum_err
      _ = Real.log (300 * Real.log (g : ℝ)) + 7 := by rw [hlogM]; ring
  have hexp7 : Real.exp 7 ≤ 2187 := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h7]
    calc (Real.exp 1) ^ 7 ≤ (3 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 7
      _ = 2187 := by norm_num
  have h300_pos : (0 : ℝ) < 300 * Real.log (g : ℝ) := by positivity
  have hprod_ge :
      (300 * Real.log (g : ℝ) * Real.exp 7)⁻¹ ≤ ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) := by
    have hexp_le := Real.exp_le_exp.mpr (by linarith :
      -(Real.log (300 * Real.log (g : ℝ)) + 7) ≤ Real.log (∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹)))
    rwa [Real.exp_log hprod_pos, Real.exp_neg, Real.exp_add, Real.exp_log h300_pos] at hexp_le
  have hdenom_le : 300 * Real.log (g : ℝ) * Real.exp 7 ≤ 656100 * Real.log (g : ℝ) := by
    have := mul_le_mul_of_nonneg_left hexp7 h300_pos.le
    linarith
  exact (one_div (656100 * Real.log (g : ℝ)) ▸
    inv_anti₀ (mul_pos h300_pos (Real.exp_pos 7)) hdenom_le).trans hprod_ge

/-! ### 2. Lower bound on the count of convenient integers -/

/-- The finset of `(g, N)`-convenient integers in `[g ^ N, g ^ N + g ^ (N - 100)]`. -/
private def convSet (g N : ℕ) : Finset ℕ :=
  let _ : DecidablePred (isConvenient g N) := fun _ ↦ decidable_of_iff _ isConvenient_iff.symm
  (Finset.Icc (g ^ N) (g ^ N + g ^ (N - 100))).filter (isConvenient g N)

/-- Euler's totient ratio of `primorial M` equals `∏ p ∈ primesLE M, (1 - 1 / p)`. -/
private lemma totient_primorial_div (M : ℕ) :
    ((primorial M).totient : ℝ) / (primorial M : ℝ) =
      ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) := by
  have hq : ((primorial M).totient : ℚ) =
      (primorial M : ℚ) * ∏ p ∈ (primorial M).primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors (primorial M)
  have hr : ((primorial M).totient : ℝ) =
      (primorial M : ℝ) * ∏ p ∈ (primorial M).primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.cast (K := ℝ)) hq
  have hPpos : (primorial M : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero M
  rw [primeFactors_primorial] at hr
  rw [hr, mul_div_cancel_left₀ _ hPpos]

/-- For `m ≠ 0`, `m` is coprime to `primorial M` iff every prime factor of `m` exceeds `M`. -/
private lemma coprime_primorial_iff {m M : ℕ} (hm : m ≠ 0) :
    Nat.Coprime m (primorial M) ↔ ∀ p ∈ m.primeFactors, M < p := by
  constructor
  · intro hcop p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    by_contra hle
    push Not at hle
    exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm (hpp.dvd_primorial_iff.mpr hle))
  · intro hgt
    refine Nat.coprime_of_dvd fun p hpp hpm hpP ↦ ?_
    have h1 : M < p := hgt p (Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm⟩)
    have h2 : p ≤ M := hpp.dvd_primorial_iff.mp hpP
    omega

/-- Every block `[A, A + P)` of length `P > 0` contains `P.totient` integers coprime to `P`. -/
private lemma card_Ico_filter_coprime (A : ℕ) {P : ℕ} (hP : 0 < P) :
    ((Finset.Ico A (A + P)).filter (fun m ↦ Nat.Coprime m P)).card = P.totient := by
  have htot : P.totient = ((Finset.range P).filter (fun r ↦ Nat.Coprime r P)).card := by
    rw [Nat.totient]; congr 1; ext r; simp [Nat.coprime_comm]
  rw [htot]
  refine Finset.card_bij (fun m _ ↦ m % P) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
    refine ⟨Nat.mod_lt m hP, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec P m, Nat.gcd_comm]
    exact hm.2.gcd_eq_one
  · intro m₁ hm₁ m₂ hm₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
    have hq : ∀ a b : ℕ, A ≤ a → a < A + P → A ≤ b → b < A + P → a ≤ b →
        a % P = b % P → a = b := by
      intro a b ha1 _ _ hb2 hab heq
      have hda : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
      have hdb : b = P * (b / P) + b % P := (Nat.div_add_mod b P).symm
      have hqle : a / P ≤ b / P := Nat.div_le_div_right hab
      by_cases hqeq : a / P = b / P
      · rw [hqeq] at hda; omega
      · have hmul : P * (a / P) + P ≤ P * (b / P) := by
          have := Nat.mul_le_mul_left P (by omega : a / P + 1 ≤ b / P)
          simpa [Nat.mul_add] using this
        omega
    rcases le_total m₁ m₂ with hle | hle
    · exact hq m₁ m₂ hm₁.1.1 hm₁.1.2 hm₂.1.1 hm₂.1.2 hle hmod
    · exact (hq m₂ m₁ hm₂.1.1 hm₂.1.2 hm₁.1.1 hm₁.1.2 hle hmod.symm).symm
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    set t := (r + P - A % P) % P
    have ht_lt : t < P := Nat.mod_lt _ hP
    have hAmod : A % P < P := Nat.mod_lt A hP
    have hmod : (A + t) % P = r := by
      calc (A + t) % P
          = (A % P + (r + P - A % P) % P) % P := by
              rw [Nat.add_mod, show t % P = (r + P - A % P) % P from Nat.mod_mod _ _]
        _ = (A % P + (r + P - A % P)) % P := Nat.add_mod_mod _ _ _
        _ = (r + P) % P := by congr 1; omega
        _ = r % P := Nat.add_mod_right r P
        _ = r := Nat.mod_eq_of_lt hr.1
    refine ⟨A + t, ?_, hmod⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.le_add_right A t, by omega⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec P (A + t), hmod]
    exact hr.2.gcd_eq_one

/-- `q` consecutive blocks of length `P > 0` contain `q * P.totient` integers coprime to `P`. -/
private lemma card_Ico_mul_filter_coprime (A q : ℕ) {P : ℕ} (hP : 0 < P) :
    ((Finset.Ico A (A + q * P)).filter (fun m ↦ Nat.Coprime m P)).card = q * P.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit :
        Finset.Ico A (A + (q + 1) * P) =
          Finset.Ico A (A + q * P) ∪ Finset.Ico (A + q * P) (A + q * P + P) := by
      have heq : A + (q + 1) * P = A + q * P + P := by ring
      rw [heq, Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    have hdisj := Finset.Ico_disjoint_Ico_consecutive A (A + q * P) (A + q * P + P)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_Ico_filter_coprime (A + q * P) hP]
    ring

/-- Explicit lower bound on `((convSet g N).card : ℝ)` for all sufficiently large `N`. -/
private lemma eventually_card_convSet_ge {g : ℕ} (hg : 2 ≤ g) :
    ∀ᶠ N : ℕ in atTop,
      (g : ℝ) ^ (N - 100) / (8000000 * Real.log (g : ℝ)) ≤ ((convSet g N).card : ℝ) := by
  set P := primorial (g ^ 300)
  have hPpos : 0 < P := primorial_pos (g ^ 300)
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hlogg_pos : (0 : ℝ) < Real.log (g : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  set c₀ : ℝ := 1 / (656100 * Real.log (g : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  have htot_ratio : c₀ ≤ (P.totient : ℝ) / (P : ℝ) := by
    rw [totient_primorial_div]; exact prod_primesLE_one_sub_inv_ge hg
  have hgrow : Tendsto (fun N : ℕ ↦ (g : ℝ) ^ (N - 100)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < g))).comp
      (tendsto_sub_atTop_nat 100)
  filter_upwards [eventually_ge_atTop 101,
    hgrow.eventually (eventually_ge_atTop ((c₀ + (P.totient : ℝ)) / (c₀ / 12)))] with N hN hbig
  set A := (g ^ N + 5) / 6
  set B := (g ^ N + g ^ (N - 100)) / 6
  have hA_pos : 1 ≤ A := by
    have hgN : 6 ≤ g ^ N := by
      calc 6 ≤ 2 ^ 3 := by norm_num
        _ ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
        _ ≤ g ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hA_le : A ≤ B + 1 := by omega
  have hmap :
      ((Finset.Icc A B).filter (fun m ↦ Nat.Coprime m P)).card ≤ (convSet g N).card := by
    refine Finset.card_le_card_of_injOn (fun m ↦ 6 * m) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      have hm_ne : m ≠ 0 := by omega
      simp only [convSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, isConvenient_iff]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega, dvd_mul_right 6 m, ?_⟩
      rw [Nat.mul_div_right m (by norm_num)]
      exact (coprime_primorial_iff hm_ne).mp hm.2
    · intro m₁ _ m₂ _ heq
      dsimp only at heq
      omega
  set q := (B + 1 - A) / P
  have hsub :
      (Finset.Ico A (A + q * P)).filter (fun m ↦ Nat.Coprime m P) ⊆
        (Finset.Icc A B).filter (fun m ↦ Nat.Coprime m P) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hm ⊢
    have hqP : q * P ≤ B + 1 - A := Nat.div_mul_le_self (B + 1 - A) P
    exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
  have hcard_nat : q * P.totient ≤ (convSet g N).card :=
    (card_Ico_mul_filter_coprime A q hPpos).symm.le.trans ((Finset.card_le_card hsub).trans hmap)
  have hq_lb : ((B + 1 - A : ℕ) : ℝ) / (P : ℝ) - 1 ≤ (q : ℝ) := by
    have hlt : B + 1 - A < (q + 1) * P := by
      have hdiv : q * P + (B + 1 - A) % P = B + 1 - A := by
        simpa [q, mul_comm] using Nat.div_add_mod (B + 1 - A) P
      have hmod := Nat.mod_lt (B + 1 - A) hPpos
      have : (q + 1) * P = q * P + P := by ring
      omega
    have hltr : ((B + 1 - A : ℕ) : ℝ) < ((q : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hlt
    linarith [(div_lt_iff₀ hPr).mpr hltr]
  have hBA_lb : (g : ℝ) ^ (N - 100) / 6 - 1 ≤ ((B + 1 - A : ℕ) : ℝ) := by
    have h6Ar : 6 * (A : ℝ) ≤ (g : ℝ) ^ N + 5 := by exact_mod_cast (by omega : 6 * A ≤ g ^ N + 5)
    have h6Br : (g : ℝ) ^ N + (g : ℝ) ^ (N - 100) ≤ 6 * (B : ℝ) + 5 := by
      exact_mod_cast (by omega : g ^ N + g ^ (N - 100) ≤ 6 * B + 5)
    rw [Nat.cast_sub hA_le]; push_cast; linarith
  have hcard_real :
      (g : ℝ) ^ (N - 100) * (c₀ / 6) - (c₀ + (P.totient : ℝ)) ≤ ((convSet g N).card : ℝ) := by
    have h1 : (q : ℝ) * (P.totient : ℝ) ≤ ((convSet g N).card : ℝ) := by exact_mod_cast hcard_nat
    have h2 : (((B + 1 - A : ℕ) : ℝ) / (P : ℝ) - 1) * (P.totient : ℝ) ≤
        (q : ℝ) * (P.totient : ℝ) := mul_le_mul_of_nonneg_right hq_lb (by positivity)
    have h3 : (((B + 1 - A : ℕ) : ℝ) / (P : ℝ) - 1) * (P.totient : ℝ) =
        ((B + 1 - A : ℕ) : ℝ) * ((P.totient : ℝ) / (P : ℝ)) - (P.totient : ℝ) := by ring
    have h4 : ((B + 1 - A : ℕ) : ℝ) * c₀ ≤
        ((B + 1 - A : ℕ) : ℝ) * ((P.totient : ℝ) / (P : ℝ)) :=
      mul_le_mul_of_nonneg_left htot_ratio (by positivity)
    have h5 : ((g : ℝ) ^ (N - 100) / 6 - 1) * c₀ ≤ ((B + 1 - A : ℕ) : ℝ) * c₀ :=
      mul_le_mul_of_nonneg_right hBA_lb hc₀_pos.le
    linarith
  have htail : c₀ + (P.totient : ℝ) ≤ (g : ℝ) ^ (N - 100) * (c₀ / 12) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < c₀ / 12)).mp hbig
  have hfinal_c :
      (g : ℝ) ^ (N - 100) / (8000000 * Real.log (g : ℝ)) ≤ (g : ℝ) ^ (N - 100) * (c₀ / 12) := by
    have hcoeff : 1 / (8000000 * Real.log (g : ℝ)) ≤ c₀ / 12 := by
      have : c₀ / 12 = 1 / (7873200 * Real.log (g : ℝ)) := by simp only [c₀]; ring
      rw [this]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (g : ℝ) ^ (N - 100) / (8000000 * Real.log (g : ℝ))
        = (g : ℝ) ^ (N - 100) * (1 / (8000000 * Real.log (g : ℝ))) := by ring
      _ ≤ (g : ℝ) ^ (N - 100) * (c₀ / 12) := mul_le_mul_of_nonneg_left hcoeff (by positivity)
  linarith

/-! ### 3. First-moment upper bound and Markov tail estimate -/

/-- Exact value `ArithmeticFunction.sigma 1 6 = 12`. -/
private lemma sigma_one_six : ArithmeticFunction.sigma 1 6 = 12 := by
  have h := Nat.sumProperDivisors_add_self (n := 6) (by norm_num)
  rw [Nat.sumProperDivisors_six] at h
  omega

/-- Every `(g, N)`-convenient integer `n` with `g ≥ 2` and `N ≥ 101` satisfies
`σ(n) / n - 2 = 2 * ∑ d ∈ (n / 6).divisors.filter (1 < ·), d⁻¹` and `n ≤ s(n)`. -/
private lemma convenient_sigma_ratio {g N n : ℕ} (hg : 2 ≤ g) (hN : 101 ≤ N)
    (hn : n ∈ convSet g N) :
    ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2 =
      2 * ∑ d ∈ (n / 6).divisors.filter (1 < ·), (d : ℝ)⁻¹) ∧
    (n ≤ Nat.sumProperDivisors n) := by
  simp only [convSet, Finset.mem_filter, Finset.mem_Icc, isConvenient_iff] at hn
  rcases hn with ⟨⟨hgn, _⟩, _, _, h6dvd, hpf⟩
  set m := n / 6
  have hnm : 6 * m = n := Nat.mul_div_cancel' h6dvd
  have hn6 : 6 ≤ n := by
    calc 6 ≤ 2 ^ 3 := by norm_num
      _ ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
      _ ≤ g ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n := hgn
  have hm1 : 1 ≤ m := by omega
  have hcop : Nat.Coprime 6 m := by
    refine Nat.coprime_of_dvd fun p hpp hp6 hpm ↦ ?_
    have hple : p ≤ 6 := Nat.le_of_dvd (by norm_num) hp6
    have hpgt : g ^ 300 < p := hpf p (Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩)
    have hg300 : 6 < g ^ 300 := six_lt_pow_of_two_le hg (by norm_num)
    omega
  have hsig_mul : ArithmeticFunction.sigma 1 n = 12 * ArithmeticFunction.sigma 1 m := by
    rw [← hnm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_six]
  have hadd_m := Nat.sumProperDivisors_add_self hm1
  have hadd_n := Nat.sumProperDivisors_add_self (by omega : 1 ≤ n)
  refine ⟨?_, by omega⟩
  have hn_cast : (n : ℝ) = 6 * (m : ℝ) := by exact_mod_cast hnm.symm
  have hsig_cast :
      (ArithmeticFunction.sigma 1 n : ℝ) = 12 * (ArithmeticFunction.sigma 1 m : ℝ) := by
    exact_mod_cast hsig_mul
  have hadd_m_cast :
      (ArithmeticFunction.sigma 1 m : ℝ) = (Nat.sumProperDivisors m : ℝ) + (m : ℝ) := by
    exact_mod_cast hadd_m.symm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [hn_cast, hsig_cast, hadd_m_cast]
  have hsimp :
      12 * ((Nat.sumProperDivisors m : ℝ) + (m : ℝ)) / (6 * (m : ℝ)) - 2 =
        2 * ((Nat.sumProperDivisors m : ℝ) / (m : ℝ)) := by
    field_simp; ring
  rw [hsimp, Nat.sumProperDivisors_div_self_eq_sum_inv hm1]

/-- Number of multiples of `d` in `Finset.Icc 1 K` is at most `K / d`. -/
private lemma card_Icc_filter_dvd_le (K d : ℕ) :
    ((Finset.Icc 1 K).filter (d ∣ ·)).card ≤ K / d := by
  have hle :
      ((Finset.Icc 1 K).filter (d ∣ ·)).card ≤ (Finset.Icc 1 (K / d)).card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / d) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn.2
      have hpos : 1 ≤ n / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      exact ⟨hpos, Nat.div_le_div_right hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hn₁.2).symm
        _ = d * (n₂ / d) := congrArg (d * ·) heq
        _ = n₂ := Nat.mul_div_cancel' hn₂.2
  simpa [Nat.card_Icc] using hle

/-- First-moment upper bound on `σ(n) / n - 2` summed over `convSet g N`. -/
private lemma sum_convSet_sigma_div_sub_two_le {g N : ℕ} (hg : 2 ≤ g) (hN : 300 ≤ N) :
    ∑ n ∈ convSet g N, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2) ≤
      4 * (g : ℝ) ^ (N - 300) := by
  set K := 2 * g ^ N
  have hg300_pos : 1 ≤ g ^ 300 := Nat.pos_of_ne_zero (pow_ne_zero 300 (by omega))
  have hgN_pos : 1 ≤ g ^ N := Nat.pos_of_ne_zero (pow_ne_zero N (by omega))
  have hstep1 :
      ∑ n ∈ convSet g N, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2) ≤
        2 * ∑ n ∈ convSet g N,
          ∑ d ∈ (Finset.Ioc (g ^ 300) K).filter (· ∣ n), (d : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [(convenient_sigma_ratio hg (by omega) hn).1]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [convSet, Finset.mem_filter, Finset.mem_Icc, isConvenient_iff] at hn
    rcases hn with ⟨⟨hgn, hle⟩, _, _, h6dvd, hpf⟩
    have hnm : 6 * (n / 6) = n := Nat.mul_div_cancel' h6dvd
    have hd_dvd_n : d ∣ n := hd.1.1.trans ⟨6, by linarith⟩
    have hmin_mem : d.minFac ∈ (n / 6).primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd d).trans hd.1.1, hd.1.2⟩
    have hgt : g ^ 300 < d := lt_of_lt_of_le (hpf _ hmin_mem) (Nat.minFac_le (by omega))
    have hgn_le : g ^ (N - 100) ≤ g ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd_n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hgt, by omega⟩, hd_dvd_n⟩
  have hsub_K : convSet g N ⊆ Finset.Icc 1 K := by
    intro n hn
    simp only [convSet, Finset.mem_filter, Finset.mem_Icc] at hn
    have h2 : g ^ (N - 100) ≤ g ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Finset.mem_Icc]
    omega
  have hstep2 :
      ∑ n ∈ convSet g N, ∑ d ∈ (Finset.Ioc (g ^ 300) K).filter (· ∣ n), (d : ℝ)⁻¹ ≤
        ∑ n ∈ Finset.Icc 1 K, ∑ d ∈ (Finset.Ioc (g ^ 300) K).filter (· ∣ n), (d : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_K fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity
  have hswap :
      ∑ n ∈ Finset.Icc 1 K, ∑ d ∈ (Finset.Ioc (g ^ 300) K).filter (· ∣ n), (d : ℝ)⁻¹ =
        ∑ d ∈ Finset.Ioc (g ^ 300) K,
          (d : ℝ)⁻¹ * (((Finset.Icc 1 K).filter (d ∣ ·)).card : ℝ) := by
    trans ∑ n ∈ Finset.Icc 1 K,
        ∑ d ∈ Finset.Ioc (g ^ 300) K, if d ∣ n then (d : ℝ)⁻¹ else 0
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hstep3 :
      ∑ d ∈ Finset.Ioc (g ^ 300) K,
          (d : ℝ)⁻¹ * (((Finset.Icc 1 K).filter (d ∣ ·)).card : ℝ) ≤
        (K : ℝ) * ∑ d ∈ Finset.Ioc (g ^ 300) K, 1 / (d : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hcard : (((Finset.Icc 1 K).filter (d ∣ ·)).card : ℝ) ≤ (K : ℝ) / (d : ℝ) :=
      (Nat.cast_le.mpr (card_Icc_filter_dvd_le K d)).trans Nat.cast_div_le
    calc (d : ℝ)⁻¹ * (((Finset.Icc 1 K).filter (d ∣ ·)).card : ℝ)
        ≤ (d : ℝ)⁻¹ * ((K : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = (K : ℝ) * (1 / (d : ℝ) ^ 2) := by ring
  have hpow_eq :
      2 * ((K : ℝ) * (1 / ((g ^ 300 : ℕ) : ℝ))) = 4 * (g : ℝ) ^ (N - 300) := by
    have hK_cast : (K : ℝ) = 2 * (g : ℝ) ^ N := by exact_mod_cast rfl
    have hg300_cast : ((g ^ 300 : ℕ) : ℝ) = (g : ℝ) ^ 300 := by exact_mod_cast rfl
    have hg_ne : (g : ℝ) ≠ 0 := by positivity
    have hN_split : (g : ℝ) ^ N = (g : ℝ) ^ (N - 300) * (g : ℝ) ^ 300 := by
      rw [← pow_add, Nat.sub_add_cancel hN]
    rw [hK_cast, hg300_cast, hN_split]
    field_simp
    ring
  calc ∑ n ∈ convSet g N, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2)
      ≤ 2 * ∑ n ∈ convSet g N,
          ∑ d ∈ (Finset.Ioc (g ^ 300) K).filter (· ∣ n), (d : ℝ)⁻¹ := hstep1
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 K,
          ∑ d ∈ (Finset.Ioc (g ^ 300) K).filter (· ∣ n), (d : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ = 2 * ∑ d ∈ Finset.Ioc (g ^ 300) K,
          (d : ℝ)⁻¹ * (((Finset.Icc 1 K).filter (d ∣ ·)).card : ℝ) := by rw [hswap]
    _ ≤ 2 * ((K : ℝ) * ∑ d ∈ Finset.Ioc (g ^ 300) K, 1 / (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep3 (by norm_num)
    _ ≤ 2 * ((K : ℝ) * (1 / ((g ^ 300 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hg300_pos) (by positivity)) (by norm_num)
    _ = 4 * (g : ℝ) ^ (N - 300) := hpow_eq

/-- The subset of `convSet g N` where `σ(n) / n - 2 < g ^ (-100)`. -/
private noncomputable def goodSet (g N : ℕ) : Finset ℕ :=
  let _ := Classical.decPred fun n ↦
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2 < (g : ℝ) ^ (-100 : ℤ)
  (convSet g N).filter fun n ↦
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2 < (g : ℝ) ^ (-100 : ℤ)

/-- Lower bound on `((goodSet g N).card : ℝ)` for all sufficiently large `N`. -/
private lemma eventually_card_goodSet_ge {g : ℕ} (hg : 2 ≤ g) :
    ∀ᶠ N : ℕ in atTop,
      (g : ℝ) ^ (N - 100) / (8000000 * Real.log (g : ℝ)) - 4 * (g : ℝ) ^ (N - 200) ≤
        ((goodSet g N).card : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop 300, eventually_card_convSet_ge hg] with N hN hconv
  set Pbad : ℕ → Prop := fun n ↦
    (g : ℝ) ^ (-100 : ℤ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2
  set bad := (convSet g N).filter Pbad
  have hgood_eq : goodSet g N = (convSet g N).filter (fun n ↦ ¬ Pbad n) := by
    ext n; simp only [goodSet, Pbad, Finset.mem_filter, not_le]
  have hpart : (goodSet g N).card + bad.card = (convSet g N).card := by
    rw [hgood_eq, add_comm]
    exact Finset.card_filter_add_card_filter_not Pbad
  have hnonneg :
      ∀ n ∈ convSet g N, (0 : ℝ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2 := by
    intro n hn
    rw [(convenient_sigma_ratio hg (by omega) hn).1]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hmarkov : (bad.card : ℝ) * (g : ℝ) ^ (-100 : ℤ) ≤ 4 * (g : ℝ) ^ (N - 300) := by
    calc (bad.card : ℝ) * (g : ℝ) ^ (-100 : ℤ)
        = ∑ _ ∈ bad, (g : ℝ) ^ (-100 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2) :=
          Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ convSet g N, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦
            hnonneg n hn
      _ ≤ 4 * (g : ℝ) ^ (N - 300) := sum_convSet_sigma_div_sub_two_le hg hN
  have hbad_le : (bad.card : ℝ) ≤ 4 * (g : ℝ) ^ (N - 200) := by
    have hg_ne : (g : ℝ) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 100)
    have hlhs : (bad.card : ℝ) * (g : ℝ) ^ (-100 : ℤ) * (g : ℝ) ^ 100 = (bad.card : ℝ) := by
      rw [mul_assoc, zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 100 hg_ne), mul_one]
    have hrhs : 4 * (g : ℝ) ^ (N - 300) * (g : ℝ) ^ 100 = 4 * (g : ℝ) ^ (N - 200) := by
      rw [mul_assoc, ← pow_add, show N - 300 + 100 = N - 200 by omega]
    linarith
  have hpart_r : ((goodSet g N).card : ℝ) + (bad.card : ℝ) = ((convSet g N).card : ℝ) := by
    exact_mod_cast hpart
  linarith

/-! ### 4. Mantissa localization and contradiction -/

/-- Every `n ∈ goodSet g N` (with `g ≥ 2`, `N ≥ 300`) has base-`g` mantissa of `s(n)` in
`[1, g ^ (5 * g ^ (-100 : ℤ)))`. -/
private lemma mantissa_mem_Ico_of_mem_goodSet {g N n : ℕ} (hg : 2 ≤ g) (hN : 300 ≤ N)
    (hn : n ∈ goodSet g N) :
    Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ) ∈
      Set.Ico (1 : ℝ) ((g : ℝ) ^ (5 * (g : ℝ) ^ (-100 : ℤ))) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hmem :
      n ∈ convSet g N ∧
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) - 2 < (g : ℝ) ^ (-100 : ℤ) := by
    simpa [goodSet] using hn
  rcases hmem with ⟨hn_conv, hratio⟩
  have hle_sn : n ≤ Nat.sumProperDivisors n := (convenient_sigma_ratio hg (by omega) hn_conv).2
  simp only [convSet, Finset.mem_filter, Finset.mem_Icc, isConvenient_iff] at hn_conv
  rcases hn_conv with ⟨⟨hgn, hng_hi⟩, _, _, _, _⟩
  have hgN_pos : 1 ≤ g ^ N := Nat.pos_of_ne_zero (pow_ne_zero N (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hadd_n : (Nat.sumProperDivisors n : ℝ) + (n : ℝ) = (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast Nat.sumProperDivisors_add_self (by omega : 1 ≤ n)
  set u : ℝ := (g : ℝ) ^ (-100 : ℤ)
  have hu_pos : 0 < u := by positivity
  have hs_div_lt : (Nat.sumProperDivisors n : ℝ) / (n : ℝ) < 1 + u := by
    have hdiv :
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) =
          (Nat.sumProperDivisors n : ℝ) / (n : ℝ) + 1 := by
      rw [← hadd_n, add_div, div_self hn_pos.ne']
    linarith
  have hs_lo : (g : ℝ) ^ N ≤ (Nat.sumProperDivisors n : ℝ) := by exact_mod_cast hgn.trans hle_sn
  have hn_hi : (n : ℝ) ≤ (g : ℝ) ^ N * (1 + u) := by
    have h1 : (n : ℝ) ≤ (g : ℝ) ^ N + (g : ℝ) ^ (N - 100) := by exact_mod_cast hng_hi
    have h2 : (g : ℝ) ^ N * u = (g : ℝ) ^ (N - 100) := by
      have hsplit : (g : ℝ) ^ N = (g : ℝ) ^ (N - 100) * (g : ℝ) ^ 100 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      simp only [u, zpow_neg, zpow_ofNat]
      rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 100 hg_pos.ne'), mul_one]
    linarith
  have hs_hi : (Nat.sumProperDivisors n : ℝ) ≤ (g : ℝ) ^ N * (1 + u) ^ 2 := by
    have h1 : (Nat.sumProperDivisors n : ℝ) < (n : ℝ) * (1 + u) := by
      rwa [div_lt_iff₀ hn_pos, mul_comm] at hs_div_lt
    have h2 := mul_le_mul_of_nonneg_right hn_hi (by linarith : (0 : ℝ) ≤ 1 + u)
    linarith
  have hs_pos : (0 : ℝ) < (Nat.sumProperDivisors n : ℝ) := lt_of_lt_of_le (by positivity) hs_lo
  have hlogb_lo : (N : ℝ) ≤ Real.logb (g : ℝ) (Nat.sumProperDivisors n : ℝ) := by
    have h := Real.logb_le_logb_of_le hg1 (by positivity) hs_lo
    rwa [Real.logb_pow, Real.logb_self_eq_one hg1, mul_one] at h
  have hlogb_hi :
      Real.logb (g : ℝ) (Nat.sumProperDivisors n : ℝ) ≤
        (N : ℝ) + 2 * Real.logb (g : ℝ) (1 + u) := by
    have h := Real.logb_le_logb_of_le hg1 hs_pos hs_hi
    rwa [Real.logb_mul (pow_ne_zero N hg_pos.ne') (pow_ne_zero 2 (by linarith)),
      Real.logb_pow, Real.logb_self_eq_one hg1, mul_one, Real.logb_pow] at h
  have hlogg_ge : (1 / 2 : ℝ) < Real.log (g : ℝ) := by
    have h2le : Real.log 2 ≤ Real.log (g : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hg)
    linarith [Real.log_two_gt_d9]
  have h2logb_lt : 2 * Real.logb (g : ℝ) (1 + u) < 5 * u := by
    rw [Real.logb]
    have hlog1u : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)]
    have hdiv : Real.log (1 + u) / Real.log (g : ℝ) ≤ 2 * u := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlogg_ge.le (by positivity : (0 : ℝ) ≤ 2 * u)
      linarith
    linarith
  have h5u_lt_one : 5 * u < 1 := by
    have hpow : (5 : ℝ) < (g : ℝ) ^ 100 := by
      calc (5 : ℝ) < (2 : ℝ) ^ 100 := by norm_num
        _ ≤ (g : ℝ) ^ 100 := by exact_mod_cast Nat.pow_le_pow_left hg 100
    simp only [u, zpow_neg]
    rwa [mul_inv_lt_iff₀ (by positivity), one_mul]
  have hfract_lt : Int.fract (Real.logb (g : ℝ) (Nat.sumProperDivisors n : ℝ)) < 5 * u := by
    have hfloor : ⌊Real.logb (g : ℝ) (Nat.sumProperDivisors n : ℝ)⌋ = (N : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hlogb_lo, by linarith⟩
    rw [Int.fract, hfloor]; push_cast; linarith
  refine ⟨Real.one_le_mantissa hg1.le _, ?_⟩
  rw [Real.mantissa_def]
  exact (Real.rpow_lt_rpow_left_iff hg1).mpr hfract_lt

/-- For every integer base `g ≥ 2`, the sequence `n ↦ s(n)` of sums of proper divisors does not
satisfy Benford's law with respect to natural density in base `g`. -/
theorem prop_not_benford_naturalDensity {g : ℕ} (hg : 2 ≤ g) :
    ¬ Real.IsBenfordSeq (g : ℝ) (fun n ↦ (Nat.sumProperDivisors n : ℝ)) := by
  intro hB
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hlogg_pos : (0 : ℝ) < Real.log (g : ℝ) := Real.log_pos hg1
  set c : ℝ := 5 * (g : ℝ) ^ (-100 : ℤ)
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := by
    have hpow : (5 : ℝ) < (g : ℝ) ^ 100 := by
      calc (5 : ℝ) < (2 : ℝ) ^ 100 := by norm_num
        _ ≤ (g : ℝ) ^ 100 := by exact_mod_cast Nat.pow_le_pow_left hg 100
    simp only [c, zpow_neg]
    rwa [mul_inv_lt_iff₀ (by positivity), one_mul]
  set a : ℝ := (g : ℝ) ^ c
  have ha1 : 1 ≤ a := le_of_lt (Real.one_lt_rpow hg1 hc_pos)
  have hab : a < (g : ℝ) := by
    calc a = (g : ℝ) ^ c := rfl
      _ < (g : ℝ) ^ (1 : ℝ) := (Real.rpow_lt_rpow_left_iff hg1).mpr hc_lt_one
      _ = (g : ℝ) := Real.rpow_one (g : ℝ)
  have hlogb_a : Real.logb (g : ℝ) a = c := Real.logb_rpow hg_pos hg1.ne'
  set F : ℕ → ℝ := fun M ↦
    ∑ n ∈ Finset.Icc 1 M,
      (Set.Ico (1 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))
        (Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ))
  have htend : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * F M) atTop (𝓝 c) := by
    have h := (Real.isBenfordSeq_iff (g : ℝ) (fun n ↦ (Nat.sumProperDivisors n : ℝ))).mp hB
      a ha1 hab
    rwa [hlogb_a] at h
  set ε : ℝ := (g : ℝ) ^ (-200 : ℤ)
  have hε_pos : 0 < ε := by positivity
  have hev_M : ∀ᶠ M : ℕ in atTop, |(M : ℝ)⁻¹ * F M - c| < ε := by
    rcases Metric.tendsto_atTop.mp htend ε hε_pos with ⟨M₀, hM₀⟩
    exact eventually_atTop.mpr ⟨M₀, fun M hM ↦ by simpa [Real.dist_eq] using hM₀ M hM⟩
  have htend_pow : Tendsto (fun N : ℕ ↦ g ^ N) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ ?_⟩
    calc b ≤ N := hN
      _ ≤ 2 ^ N := Nat.lt_two_pow_self.le
      _ ≤ g ^ N := Nat.pow_le_pow_left hg N
  have htend_M1 : Tendsto (fun N : ℕ ↦ g ^ N - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp htend_pow
  have htend_M2 : Tendsto (fun N : ℕ ↦ g ^ N + g ^ (N - 100)) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_add_right (g ^ N) (g ^ (N - 100))) htend_pow
  have hev_all :
      ∀ᶠ N : ℕ in atTop,
        300 ≤ N ∧
        ((g : ℝ) ^ (N - 100) / (8000000 * Real.log (g : ℝ)) - 4 * (g : ℝ) ^ (N - 200) ≤
          ((goodSet g N).card : ℝ)) ∧
        |((g ^ N - 1 : ℕ) : ℝ)⁻¹ * F (g ^ N - 1) - c| < ε ∧
        |((g ^ N + g ^ (N - 100) : ℕ) : ℝ)⁻¹ * F (g ^ N + g ^ (N - 100)) - c| < ε := by
    filter_upwards [eventually_ge_atTop 300, eventually_card_goodSet_ge hg,
      htend_M1.eventually hev_M, htend_M2.eventually hev_M] with N hN hgood hM1 hM2
    exact ⟨hN, hgood, hM1, hM2⟩
  rcases hev_all.exists with ⟨N, hN, hgood_lb, hM1_bd, hM2_bd⟩
  set M₁ := g ^ N - 1
  set M₂ := g ^ N + g ^ (N - 100)
  have hgN_ge : 2 ≤ g ^ N := by
    calc 2 ≤ g := hg
      _ = g ^ 1 := (pow_one g).symm
      _ ≤ g ^ N := Nat.pow_le_pow_right (by omega) (by omega)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  have hFM1_gt : (c - ε) * (M₁ : ℝ) < F M₁ := by
    have h := (abs_lt.mp hM1_bd).1
    have hmul := mul_lt_mul_of_pos_right (by linarith : c - ε < (M₁ : ℝ)⁻¹ * F M₁) hM1_pos
    rwa [mul_comm ((M₁ : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hM1_pos.ne', mul_one] at hmul
  have hFM2_lt : F M₂ < (c + ε) * (M₂ : ℝ) := by
    have h := (abs_lt.mp hM2_bd).2
    have hmul := mul_lt_mul_of_pos_right (by linarith : (M₂ : ℝ)⁻¹ * F M₂ < c + ε) hM2_pos
    rwa [mul_comm ((M₂ : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hM2_pos.ne', mul_one] at hmul
  have hM1_cast : (M₁ : ℝ) = (g : ℝ) ^ N - 1 := by
    simp only [M₁]; rw [Nat.cast_sub (by omega : 1 ≤ g ^ N)]; push_cast; rfl
  have hM2_cast : (M₂ : ℝ) = (g : ℝ) ^ N + (g : ℝ) ^ (N - 100) := by
    simp only [M₂]; push_cast; rfl
  have hpow100 : (g : ℝ) ^ (-100 : ℤ) * (g : ℝ) ^ (N - 100) = (g : ℝ) ^ (N - 200) := by
    have hsplit : (g : ℝ) ^ (N - 100) = (g : ℝ) ^ (N - 200) * (g : ℝ) ^ 100 := by
      rw [← pow_add, show N - 200 + 100 = N - 100 by omega]
    rw [zpow_neg, zpow_ofNat, hsplit, mul_comm ((g : ℝ) ^ (N - 200)), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 100 hg_pos.ne'), one_mul]
  have hpow200 : (g : ℝ) ^ (-200 : ℤ) * (g : ℝ) ^ N = (g : ℝ) ^ (N - 200) := by
    have hsplit : (g : ℝ) ^ N = (g : ℝ) ^ (N - 200) * (g : ℝ) ^ 200 := by
      rw [← pow_add, show N - 200 + 200 = N by omega]
    rw [zpow_neg, zpow_ofNat, hsplit, mul_comm ((g : ℝ) ^ (N - 200)), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 200 hg_pos.ne'), one_mul]
  have hdiff_lt : F M₂ - F M₁ < 13 * (g : ℝ) ^ (N - 200) := by
    have hsub_le : (M₂ : ℝ) - (M₁ : ℝ) ≤ 2 * (g : ℝ) ^ (N - 100) := by
      have h1le : (1 : ℝ) ≤ (g : ℝ) ^ (N - 100) := one_le_pow₀ hg1.le
      rw [hM1_cast, hM2_cast]; linarith
    have hadd_le : (M₂ : ℝ) + (M₁ : ℝ) ≤ 3 * (g : ℝ) ^ N := by
      have hle : (g : ℝ) ^ (N - 100) ≤ (g : ℝ) ^ N := pow_le_pow_right₀ hg1.le (by omega)
      rw [hM1_cast, hM2_cast]; linarith
    have hc_term : c * ((M₂ : ℝ) - (M₁ : ℝ)) ≤ 10 * (g : ℝ) ^ (N - 200) := by
      calc c * ((M₂ : ℝ) - (M₁ : ℝ))
          ≤ c * (2 * (g : ℝ) ^ (N - 100)) := mul_le_mul_of_nonneg_left hsub_le hc_pos.le
        _ = 10 * ((g : ℝ) ^ (-100 : ℤ) * (g : ℝ) ^ (N - 100)) := by simp only [c]; ring
        _ = 10 * (g : ℝ) ^ (N - 200) := by rw [hpow100]
    have hε_term : ε * ((M₂ : ℝ) + (M₁ : ℝ)) ≤ 3 * (g : ℝ) ^ (N - 200) := by
      calc ε * ((M₂ : ℝ) + (M₁ : ℝ))
          ≤ ε * (3 * (g : ℝ) ^ N) := mul_le_mul_of_nonneg_left hadd_le hε_pos.le
        _ = 3 * ((g : ℝ) ^ (-200 : ℤ) * (g : ℝ) ^ N) := by simp only [ε]; ring
        _ = 3 * (g : ℝ) ^ (N - 200) := by rw [hpow200]
    linarith
  have hdiff_ge : ((goodSet g N).card : ℝ) ≤ F M₂ - F M₁ := by
    have hIcc_split : Finset.Icc 1 M₂ = Finset.Icc 1 M₁ ∪ Finset.Icc (g ^ N) M₂ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hIcc_disj : Disjoint (Finset.Icc 1 M₁) (Finset.Icc (g ^ N) M₂) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hF_diff :
        F M₂ - F M₁ =
          ∑ n ∈ Finset.Icc (g ^ N) M₂,
            (Set.Ico (1 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))
              (Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ)) := by
      simp only [F]; rw [hIcc_split, Finset.sum_union hIcc_disj, add_sub_cancel_left]
    rw [hF_diff]
    have hsub : goodSet g N ⊆ Finset.Icc (g ^ N) M₂ := by
      intro n hn
      have hconv : n ∈ convSet g N := (Finset.mem_filter.mp hn).1
      simp only [convSet, Finset.mem_filter] at hconv
      exact hconv.1
    calc ((goodSet g N).card : ℝ)
        = ∑ _ ∈ goodSet g N, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ n ∈ goodSet g N,
            (Set.Ico (1 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))
              (Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Set.indicator_of_mem (mantissa_mem_Ico_of_mem_goodSet hg hN hn)]
      _ ≤ ∑ n ∈ Finset.Icc (g ^ N) M₂,
            (Set.Ico (1 : ℝ) a).indicator (fun _ ↦ (1 : ℝ))
              (Real.mantissa (g : ℝ) (Nat.sumProperDivisors n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
  have hcontra_div :
      (g : ℝ) ^ (N - 100) / (8000000 * Real.log (g : ℝ)) < 17 * (g : ℝ) ^ (N - 200) := by
    linarith
  have hmul_denom :=
    mul_lt_mul_of_pos_right hcontra_div (by positivity : (0 : ℝ) < 8000000 * Real.log (g : ℝ))
  rw [div_mul_cancel₀ _ (by positivity)] at hmul_denom
  have hN_split : (g : ℝ) ^ (N - 100) = (g : ℝ) ^ 100 * (g : ℝ) ^ (N - 200) := by
    rw [← pow_add, show 100 + (N - 200) = N - 100 by omega]
  rw [hN_split] at hmul_denom
  have hg100_lt : (g : ℝ) ^ 100 < 136000000 * Real.log (g : ℝ) := by
    have hrew :
        17 * (g : ℝ) ^ (N - 200) * (8000000 * Real.log (g : ℝ)) =
          (136000000 * Real.log (g : ℝ)) * (g : ℝ) ^ (N - 200) := by ring
    rw [hrew] at hmul_denom
    exact lt_of_mul_lt_mul_right hmul_denom (by positivity)
  have hlog_lt : Real.log (g : ℝ) < (g : ℝ) := by linarith [Real.log_le_sub_one_of_pos hg_pos]
  have hg99_lt : (g : ℝ) ^ 99 < 136000000 := by
    have h1 : (g : ℝ) ^ 99 * (g : ℝ) < 136000000 * (g : ℝ) := by
      have : (g : ℝ) ^ 100 = (g : ℝ) ^ 99 * (g : ℝ) := by ring
      linarith
    exact lt_of_mul_lt_mul_right h1 hg_pos.le
  have h2_99 : (136000000 : ℝ) ≤ (g : ℝ) ^ 99 := by
    calc (136000000 : ℝ) ≤ (2 : ℝ) ^ 99 := by norm_num
      _ ≤ (g : ℝ) ^ 99 := by exact_mod_cast Nat.pow_le_pow_left hg 99
  linarith

/-- Equivalently, for every integer base `g ≥ 2`, the sequence `n ↦ Real.logb g (s n)` is not
uniformly distributed modulo `1` with respect to natural density. -/
theorem prop_not_equidistributedModOne_logb_sumProperDivisors {g : ℕ} (hg : 2 ≤ g) :
    ¬ Real.IsEquidistributedModOne (fun n ↦ Real.logb (g : ℝ) (Nat.sumProperDivisors n : ℝ)) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  rw [← Real.isBenfordSeq_iff_isEquidistributedModOne_logb hg1]
  exact prop_not_benford_naturalDensity hg

end Papers.arxiv_2607_18981
