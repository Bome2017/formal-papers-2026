module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakai Guo, Ruichen Qiu, Yichuan Cao, Ruyong
   Feng, Xiao-Shan Gao, "A Greatest Common Divisor Criterion of Certain Binomial Coefficients",
   arXiv:2606.22997, https://arxiv.org/abs/2606.22997. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Finite-Difference Reduction

This module provides the core definitions, compatibility bridges, Newton forward-difference
interpolation, the Lucas non-vanishing criterion, and the prime-divisor bound for the binomial gcd
$D(k) = \gcd_{2 \le q \le k+1} \binom{qk}{k}$.

## Main declarations

- `D`, `D_pos`, `dvd_choose_of_dvd_D`: the binomial greatest common divisor $D(k)$ and its basic
  positivity and divisibility properties.
- `ppart`, `ppart_pos`, `ppart_dvd`, `pow_factorization_le_ppart`, `isPrimePow_ppart`: the largest
  exact prime-power component $\mathrm{ppart}(n)$ of $n \ge 2$.
- `GCDCondition`, `PrimePowerCondition`, `gcdCondition_iff_D_eq_one`,
  `max_primePow_divisor_eq_ppart`, `primePowerCondition_iff_ppart`: benchmark predicates and
  compatibility equivalences identifying them with $D(k) = 1$ and $n / \mathrm{ppart}(n) >
  \mathrm{ppart}(n)$.
- `newton_interpolation`: Newton forward-difference expansion of a polynomial of degree at most $d$
  over a field of characteristic zero.
- `lucas_nonvanishing`: base-$p$ digitwise criterion for $p \nmid \binom{N}{K}$.
- `prime_dvd_succ_of_dvd_D`: every prime dividing $D(k)$ divides $k + 1$ for $k \ge 1$.

## Source correspondence

Formalizes material from Sections 1, 2.1, 2.2, 3.1, and 3.2 of
`main.tex` (arXiv:2606.22997):
- `D`, `ppart`, `GCDCondition`, `PrimePowerCondition`, and the compatibility bridges correspond to
  Section 1 and Section 3.1 (`subsec:lean-target`).
- `newton_interpolation` corresponds to Lemma `lem:newton` (Section 2.1, Section 3.2).
- `lucas_nonvanishing` corresponds to Lemma `lem:lucas` (Section 2.1, Section 3.2).
- `prime_dvd_succ_of_dvd_D` corresponds to Lemma `lem:prime-divides-n` (Section 2.2, Section 3.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22997

open scoped fwdDiff

/-! ### Binomial GCD and exact prime-power part -/

/-- The greatest common divisor `D k` of the binomial coefficients `(q * k).choose k` for
`2 ≤ q ≤ k + 1`. -/
@[expose] def D (k : ℕ) : ℕ :=
  (Finset.Icc 2 (k + 1)).gcd fun q ↦ Nat.choose (q * k) k

/-- Unfolding lemma for `D`. -/
theorem D_def (k : ℕ) :
    D k = (Finset.Icc 2 (k + 1)).gcd fun q ↦ Nat.choose (q * k) k :=
  rfl

/-- For `1 ≤ k`, `D k` is strictly positive. -/
theorem D_pos {k : ℕ} (hk : 1 ≤ k) : 0 < D k := by
  rw [D_def, Nat.pos_iff_ne_zero, Finset.gcd_ne_zero_iff]
  refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, (Nat.choose_pos (by omega)).ne'⟩

/-- Any divisor of `D k` divides `(q * k).choose k` for `2 ≤ q ≤ k + 1`. -/
theorem dvd_choose_of_dvd_D {k d q : ℕ} (hd : d ∣ D k) (hq2 : 2 ≤ q) (hqk : q ≤ k + 1) :
    d ∣ Nat.choose (q * k) k :=
  hd.trans (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hq2, hqk⟩))

/-- The largest exact prime-power component `p ^ (n.factorization p)` dividing `n`. -/
@[expose] def ppart (n : ℕ) : ℕ :=
  n.primeFactors.sup fun p ↦ p ^ n.factorization p

/-- Unfolding lemma for `ppart`. -/
theorem ppart_def (n : ℕ) :
    ppart n = n.primeFactors.sup fun p ↦ p ^ n.factorization p :=
  rfl

private theorem exists_primeFactor_eq_ppart {n : ℕ} (hn : 2 ≤ n) :
    ∃ p ∈ n.primeFactors, ppart n = p ^ n.factorization p := by
  rw [ppart_def]
  exact Finset.exists_mem_eq_sup n.primeFactors (Nat.nonempty_primeFactors.mpr (by omega))
    fun p ↦ p ^ n.factorization p

/-- For `2 ≤ n`, `ppart n` is a prime power. -/
theorem isPrimePow_ppart {n : ℕ} (hn : 2 ≤ n) : IsPrimePow (ppart n) := by
  obtain ⟨p, hp, hpp⟩ := exists_primeFactor_eq_ppart hn
  rw [hpp, isPrimePow_nat_iff]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact ⟨p, n.factorization p, hp_prime, hp_prime.factorization_pos_of_dvd (by omega) hp_dvd, rfl⟩

/-- For `2 ≤ n`, `ppart n` is strictly positive. -/
theorem ppart_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ppart n :=
  (isPrimePow_ppart hn).pos

/-- For `2 ≤ n`, `ppart n` divides `n`. -/
theorem ppart_dvd {n : ℕ} (hn : 2 ≤ n) : ppart n ∣ n := by
  obtain ⟨p, _, hpp⟩ := exists_primeFactor_eq_ppart hn
  rw [hpp]
  exact Nat.ordProj_dvd n p

/-- For `2 ≤ n` and any `p`, the exact component `p ^ (n.factorization p)` is at most
`ppart n`. -/
theorem pow_factorization_le_ppart {n p : ℕ} (hn : 2 ≤ n) :
    p ^ n.factorization p ≤ ppart n := by
  by_cases hp : p ∈ n.primeFactors
  · rw [ppart_def]
    exact Finset.le_sup (f := fun q ↦ q ^ n.factorization q) hp
  · have hzero : n.factorization p = 0 := by
      by_cases hp_prime : p.Prime
      · refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hp ?_
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
      · exact Nat.factorization_eq_zero_of_not_prime n hp_prime
    rw [hzero, pow_zero]
    exact ppart_pos hn

/-! ### Benchmark predicates and compatibility bridges -/

/-- The gcd condition indexed over `Finset.range k`: the gcd of `((i + 2) * k).choose k` for
`i < k` equals `1`. -/
@[expose] def GCDCondition (k : ℕ) : Prop :=
  (Finset.range k).gcd (fun i ↦ Nat.choose ((i + 2) * k) k) = 1

/-- Unfolding lemma for `GCDCondition`. -/
theorem gcdCondition_def (k : ℕ) :
    GCDCondition k ↔ (Finset.range k).gcd (fun i ↦ Nat.choose ((i + 2) * k) k) = 1 :=
  Iff.rfl

/-- The prime-power condition on `k`: letting `P` be the largest prime-power divisor of `k`,
`k / P > P`. -/
@[expose] def PrimePowerCondition (k : ℕ) : Prop :=
  let P := ((Nat.divisors k).filter IsPrimePow).max.getD 0
  k / P > P

/-- Unfolding lemma for `PrimePowerCondition`. -/
theorem primePowerCondition_def (k : ℕ) :
    PrimePowerCondition k ↔
      let P := ((Nat.divisors k).filter IsPrimePow).max.getD 0
      k / P > P :=
  Iff.rfl

/-- `GCDCondition k` holds if and only if `D k = 1`. -/
theorem gcdCondition_iff_D_eq_one (k : ℕ) : GCDCondition k ↔ D k = 1 := by
  have hIcc : Finset.Icc 2 (k + 1) = (Finset.range k).image (· + 2) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hq
      exact ⟨q - 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have hgcd : D k = (Finset.range k).gcd (fun i ↦ Nat.choose ((i + 2) * k) k) := by
    rw [D_def, hIcc, Finset.gcd_image]
    rfl
  rw [gcdCondition_def, hgcd]

/-- For `2 ≤ n`, the maximum prime-power divisor of `n` equals `ppart n`. -/
theorem max_primePow_divisor_eq_ppart (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.divisors n).filter IsPrimePow).max.getD 0 = ppart n := by
  let S := (Nat.divisors n).filter IsPrimePow
  have hmem : ppart n ∈ S :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ppart_dvd hn, by omega⟩, isPrimePow_ppart hn⟩
  have hle : ∀ d ∈ S, d ≤ ppart n := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff d).mp hd.2
    have hkle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd.1.1
    exact (Nat.pow_le_pow_right hp.pos hkle).trans (pow_factorization_le_ppart hn)
  have hne : S.Nonempty := ⟨ppart n, hmem⟩
  have hmax' : S.max' hne = ppart n :=
    le_antisymm (Finset.max'_le S hne _ hle) (Finset.le_max' S _ hmem)
  have hmax : S.max = ↑(ppart n) := by
    rw [← Finset.coe_max' hne]
    exact congrArg (WithBot.some) hmax'
  change S.max.getD 0 = ppart n
  rw [hmax]
  rfl

/-- For `2 ≤ n`, `PrimePowerCondition n` is equivalent to `n / ppart n > ppart n`. -/
theorem primePowerCondition_iff_ppart (n : ℕ) (hn : 2 ≤ n) :
    PrimePowerCondition n ↔ n / ppart n > ppart n := by
  rw [primePowerCondition_def]
  dsimp only
  rw [max_primePow_divisor_eq_ppart n hn]

/-! ### Newton interpolation, Lucas criterion, and prime divisors of `D k` -/

/-- Newton forward-difference interpolation formula: over a field of characteristic zero, any
polynomial `f` of degree at most `d` equals its Newton expansion centered at an integer `a`. -/
theorem newton_interpolation {R : Type*} [Field R] [CharZero R] (f : Polynomial R) (d : ℕ)
    (hf : f.natDegree ≤ d) (a : ℤ) (x : R) :
    f.eval x = ∑ r ∈ Finset.range (d + 1),
      Ring.choose (x - a) r * Δ_[1]^[r] (fun t : R ↦ f.eval t) a := by
  let g : Polynomial R := ∑ r ∈ Finset.range (d + 1),
    Polynomial.C ((r.factorial : R)⁻¹ * Δ_[1]^[r] (fun t : R ↦ f.eval t) a) *
      (descPochhammer R r).comp (Polynomial.X - Polynomial.C (a : R))
  have hg_eval (y : R) : g.eval y = ∑ r ∈ Finset.range (d + 1),
      Ring.choose (y - a) r * Δ_[1]^[r] (fun t : R ↦ f.eval t) a := by
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpoch : (descPochhammer R r).eval (y - a) =
        (descPochhammer ℤ r).smeval (y - a) := by
      rw [← descPochhammer_map (Int.castRingHom R), Polynomial.eval_map,
        ← algebraMap_int_eq, ← Polynomial.aeval_def, Polynomial.aeval_eq_smeval]
    rw [Ring.choose_eq_smul, smul_eq_mul, ← hpoch]
    ring
  have hfg : f = g := by
    refine Polynomial.eq_of_infinite_eval_eq f g ?_
    refine Set.infinite_of_injective_forall_mem
      (f := fun j : ℕ ↦ (a : R) + (j : R)) ?_ fun j ↦ ?_
    · intro j₁ j₂ h
      exact Nat.cast_injective (add_left_cancel h)
    · simp only [Set.mem_ofPred_eq]
      rw [hg_eval, add_sub_cancel_left]
      have hshift := shift_eq_sum_fwdDiff_iter (1 : R) (fun t : R ↦ f.eval t) j (a : R)
      simp only [nsmul_eq_mul, mul_one] at hshift
      have hsum_g : ∑ r ∈ Finset.range (d + 1),
          Ring.choose (j : R) r * Δ_[1]^[r] (fun t : R ↦ f.eval t) a =
          ∑ r ∈ Finset.range (d + 1),
            (Nat.choose j r : R) * Δ_[1]^[r] (fun t : R ↦ f.eval t) a :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Ring.choose_natCast]
      rw [hshift, hsum_g]
      have hsub₁ : Finset.range (j + 1) ⊆ Finset.range (max j d + 1) :=
        Finset.range_mono (by omega)
      have hsub₂ : Finset.range (d + 1) ⊆ Finset.range (max j d + 1) :=
        Finset.range_mono (by omega)
      rw [Finset.sum_subset hsub₁, Finset.sum_subset hsub₂]
      · intro r _ hr
        rw [Finset.mem_range, not_lt] at hr
        have hdiff : Δ_[1]^[r] (fun t : R ↦ f.eval t) = 0 :=
          Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)
        simp [hdiff]
      · intro r _ hr
        rw [Finset.mem_range, not_lt] at hr
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [← hg_eval x, hfg]

/-- Lucas non-vanishing criterion: a prime `p` does not divide `N.choose K` if and only if every
base-`p` digit of `K` is at most the corresponding base-`p` digit of `N`. -/
theorem lucas_nonvanishing (p : ℕ) (hp : p.Prime) (N K : ℕ) :
    ¬ (p ∣ Nat.choose N K) ↔ ∀ i, K / p ^ i % p ≤ N / p ^ i % p := by
  have : Fact p.Prime := ⟨hp⟩
  let a := max N K + 1
  have haN : N < p ^ a := (by omega : N < a).trans (Nat.lt_pow_self hp.one_lt)
  have haK : K < p ^ a := (by omega : K < a).trans (Nat.lt_pow_self hp.one_lt)
  have hluc := Choose.lucas_theorem_nat haN haK
  have hmod : ¬ (p ∣ Nat.choose N K) ↔
      ¬ (p ∣ ∏ i ∈ Finset.range a, Nat.choose (N / p ^ i % p) (K / p ^ i % p)) := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [hluc]
  rw [hmod, hp.prime.dvd_finsetProd_iff]
  push Not
  have hdigit (i : ℕ) :
      ¬ (p ∣ Nat.choose (N / p ^ i % p) (K / p ^ i % p)) ↔
        K / p ^ i % p ≤ N / p ^ i % p := by
    constructor
    · intro hndvd
      by_contra! hlt
      exact hndvd (by rw [Nat.choose_eq_zero_of_lt hlt]; exact dvd_zero p)
    · intro hle
      exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt (Nat.mod_lt _ hp.pos) hle)
  constructor
  · intro h i
    by_cases hi : i < a
    · exact (hdigit i).mp (h i (Finset.mem_range.mpr hi))
    · have hK : K < p ^ i :=
        haK.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
      rw [Nat.div_eq_of_lt hK, Nat.zero_mod]
      exact Nat.zero_le _
  · intro h i _
    exact (hdigit i).mpr (h i)

/-- For `1 ≤ k`, every prime divisor of `D k` divides `k + 1`. -/
theorem prime_dvd_succ_of_dvd_D (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hdiv : p ∣ D k) :
    p ∣ k + 1 := by
  let F : Polynomial ℚ := (k.factorial : ℚ)⁻¹ •
    (descPochhammer ℚ k).comp (Polynomial.C (k : ℚ) * Polynomial.X)
  have hF_deg : F.natDegree ≤ k := by
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine Polynomial.natDegree_comp_le.trans ?_
    have hmul : (Polynomial.C (k : ℚ) * Polynomial.X).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_X_pow_le (k : ℚ) 1
    simpa [descPochhammer_natDegree] using Nat.mul_le_mul_left k hmul
  have hF_eval (q : ℕ) : F.eval (q : ℚ) = (Nat.choose (q * k) k : ℚ) := by
    simp only [F, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm (k : ℚ) (q : ℚ), ← Nat.cast_mul, Nat.cast_choose_eq_descPochhammer_div ℚ,
      div_eq_inv_mul]
  let m : ℕ → ℤ := fun r ↦
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) *
      (Nat.choose ((1 + j) * k) k : ℤ)
  have hm_cast (r : ℕ) : Δ_[1]^[r] (fun t : ℚ ↦ F.eval t) (1 : ℚ) = (m r : ℚ) := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [nsmul_eq_mul, mul_one, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_natCast, m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq : (1 : ℚ) + (j : ℚ) = ((1 + j : ℕ) : ℚ) := by push_cast; rfl
    rw [hq, hF_eval (1 + j), zsmul_eq_mul]
    push_cast
    ring
  have hinterp := newton_interpolation F k hF_deg 1 0
  have hF0 : F.eval 0 = 0 := by
    simpa [Nat.choose_eq_zero_of_lt (by omega : 0 < k)] using hF_eval 0
  have hchoose_neg (r : ℕ) : Ring.choose ((0 : ℚ) - (1 : ℚ)) r = (-1 : ℚ) ^ r := by
    have h01 : (0 : ℚ) - (1 : ℚ) = -((1 : ℕ) : ℚ) := by simp
    rw [h01, Ring.choose_neg]
    have hadd : ((1 : ℕ) : ℚ) + (r : ℚ) - 1 = (r : ℚ) := by ring
    rw [hadd, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Units.smul_def, zsmul_one,
      Int.cast_negOnePow_natCast]
  have hsum_Q : ((∑ r ∈ Finset.range (k + 1), (-1 : ℤ) ^ r * m r : ℤ) : ℚ) = 0 := by
    rw [← hF0, hinterp]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hchoose_neg r, hm_cast r]
  have hsum_Z : ∑ r ∈ Finset.range (k + 1), (-1 : ℤ) ^ r * m r = 0 :=
    Int.cast_injective hsum_Q
  have hm_zmod (r : ℕ) (hr : r ≤ k) : (m r : ZMod p) = (-1 : ZMod p) ^ r := by
    dsimp only [m]
    rw [Int.cast_sum, Finset.sum_range_succ']
    have h0 : (((-1 : ℤ) ^ (r - 0) * (r.choose 0 : ℤ) *
        (Nat.choose ((1 + 0) * k) k : ℤ) : ℤ) : ZMod p) = (-1 : ZMod p) ^ r := by
      simp [Nat.choose_self]
    rw [h0]
    have htail : ∑ j ∈ Finset.range r, (((-1 : ℤ) ^ (r - (j + 1)) * (r.choose (j + 1) : ℤ) *
        (Nat.choose ((1 + (j + 1)) * k) k : ℤ) : ℤ) : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hdvd_nat : p ∣ Nat.choose ((1 + (j + 1)) * k) k :=
        dvd_choose_of_dvd_D hdiv (by omega) (by omega)
      have hcz : ((Nat.choose ((1 + (j + 1)) * k) k : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd_nat
      push_cast
      rw [hcz, mul_zero]
    rw [htail, zero_add]
  have hzmod : ((k + 1 : ℕ) : ZMod p) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have hsum0 : ((∑ r ∈ Finset.range (k + 1), (-1 : ℤ) ^ r * m r : ℤ) : ZMod p) = 0 := by
      rw [hsum_Z, Int.cast_zero]
    push_cast at hsum0
    calc
      ((k + 1 : ℕ) : ZMod p) = ∑ _ ∈ Finset.range (k + 1), (1 : ZMod p) := by simp
      _ = ∑ r ∈ Finset.range (k + 1), (-1 : ZMod p) ^ r * (m r : ZMod p) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hm_zmod r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), ← pow_add, ← two_mul,
          pow_mul, neg_one_sq, one_pow]
      _ = 0 := hsum0
  exact (ZMod.natCast_eq_zero_iff (k + 1) p).mp hzmod

end Papers.arxiv_2606_22997
