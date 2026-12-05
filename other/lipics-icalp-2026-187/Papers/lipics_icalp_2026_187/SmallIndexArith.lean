module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Bounds for Small-Index Subgroups of Symmetric Groups

Elementary natural-number inequalities used in the unconditional proof of Dixon–Mortimer
Theorem 5.2B (`SmallIndexSym.lean`):
- Monotonicity of `m ↦ m.choose (m / 4)` and `k ↦ m.choose k` for `4 * k ≤ m`.
- `m.choose (m / 4) ≤ primorial (m - 3)` for all `m ≥ 10` with `m ≠ 12, 13`.
- `(a!)^b * b! * (a * b).choose k ≤ (a * b)!` for all `a, b ≥ 2`, `a * b ≥ 9`, `4 * k ≤ a * b`.
-/

namespace Papers.lipics_icalp_2026_187

public section

section BinomialMono

theorem choose_step_le {m j : ℕ} (hj : 2 * j + 1 ≤ m) :
    m.choose j ≤ m.choose (j + 1) := by
  have h1 : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
    have := Nat.choose_succ_right_eq m j
    linarith
  have hle : j + 1 ≤ m - j := by omega
  have hmul : (j + 1) * m.choose j ≤ (j + 1) * m.choose (j + 1) := by
    rw [h1]
    exact Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)

theorem choose_le_choose_of_le_half {m k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : 2 * k₂ ≤ m) :
    m.choose k₁ ≤ m.choose k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hk1 : k₁ ≤ k := Nat.lt_succ_iff.1 hlt
      exact (ih hk1 (by omega)).trans (choose_step_le (by omega))

theorem choose_le_choose_div_four {m k : ℕ} (hk : 4 * k ≤ m) :
    m.choose k ≤ m.choose (m / 4) :=
  choose_le_choose_of_le_half (by omega) (by omega)

theorem choose_div_four_monotone : Monotone (fun m : ℕ => m.choose (m / 4)) := by
  refine monotone_nat_of_le_succ fun m => ?_
  by_cases h : (m + 1) / 4 = m / 4
  · rw [h]
    exact Nat.choose_le_choose (m / 4) (Nat.le_succ m)
  · have hsucc : (m + 1) / 4 = m / 4 + 1 := by omega
    rw [hsucc, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

end BinomialMono

section PrimorialBound

private lemma choose_pow_four_mul_le (m : ℕ) :
    (m.choose (m / 4)) ^ 4 * 27 ^ m ≤ 256 ^ m := by
  have hsum : m.choose (m / 4) * 3 ^ (m - m / 4) ≤ 4 ^ m := by
    have hbin : (1 + 3) ^ m = ∑ k ∈ Finset.range (m + 1), m.choose k * 1 ^ k * 3 ^ (m - k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.cast_id]
      ring
    have h4 : 4 ^ m = ∑ k ∈ Finset.range (m + 1), m.choose k * 3 ^ (m - k) := by
      simpa using hbin
    rw [h4]
    exact Finset.single_le_sum (f := fun k => m.choose k * 3 ^ (m - k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have hpow : (m.choose (m / 4) * 3 ^ (m - m / 4)) ^ 4 ≤ (4 ^ m) ^ 4 :=
    Nat.pow_le_pow_left hsum 4
  have h4pow : (4 ^ m) ^ 4 = 256 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h27 : 27 ^ m ≤ (3 ^ (m - m / 4)) ^ 4 := by
    have h27eq : 27 ^ m = 3 ^ (3 * m) := by
      rw [pow_mul]; norm_num
    rw [h27eq, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    (m.choose (m / 4)) ^ 4 * 27 ^ m
        ≤ (m.choose (m / 4)) ^ 4 * (3 ^ (m - m / 4)) ^ 4 :=
      Nat.mul_le_mul_left _ h27
    _ = (m.choose (m / 4) * 3 ^ (m - m / 4)) ^ 4 := by rw [mul_pow]
    _ ≤ (4 ^ m) ^ 4 := hpow
    _ = 256 ^ m := h4pow

private lemma prod_primesLE_le_primorial (N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    ∏ p ∈ S, p ≤ primorial N := by
  rw [primorial_eq_prod_primesLE]
  have hsub : S ⊆ Nat.primesLE N := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc]
    have ⟨hpr, hle⟩ := hS p hp
    exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
  exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter] at hp
    exact hp.2.one_le)

private lemma list_prod_le_primorial (N : ℕ) (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ p ∈ L, p.Prime ∧ p ≤ N) :
    L.prod ≤ primorial N := by
  have h1 : L.prod = ∏ p ∈ L.toFinset, p := by
    simpa using (List.prod_toFinset id hnd).symm
  rw [h1]
  exact prod_primesLE_le_primorial N L.toFinset (fun p hp => hL p (List.mem_toFinset.1 hp))

private lemma choose_le_of_pow_four {b P : ℕ} (h : 256 ^ b ≤ P ^ 4 * 27 ^ b) :
    b.choose (b / 4) ≤ P := by
  have h1 : (b.choose (b / 4)) ^ 4 * 27 ^ b ≤ P ^ 4 * 27 ^ b :=
    (choose_pow_four_mul_le b).trans h
  have h2 : (b.choose (b / 4)) ^ 4 ≤ P ^ 4 :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  by_contra hlt
  push Not at hlt
  have : P ^ 4 < (b.choose (b / 4)) ^ 4 := Nat.pow_lt_pow_left hlt (by norm_num)
  omega

private lemma prod_pow_log_eq_primorial_mul_excess (N : ℕ) :
    ∏ p ∈ Nat.primesLE N, p ^ Nat.log p N =
      primorial N * ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1) := by
  rw [primorial_eq_prod_primesLE]
  have hsub : Nat.primesLE (Nat.sqrt N) ⊆ Nat.primesLE N :=
    Nat.primesLE_mono (Nat.sqrt_le_self N)
  have hsplit : ∏ p ∈ Nat.primesLE N, p ^ (Nat.log p N - 1) =
      ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1) := by
    symm
    refine Finset.prod_subset hsub fun p hp hpnot => ?_
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc] at hp
    have hgt : Nat.sqrt N < p := by
      by_contra hle
      push Not at hle
      apply hpnot
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.2.two_le, hle⟩, hp.2⟩
    have hlt2 : N < p ^ 2 := by
      have hsq := Nat.lt_succ_sqrt N
      have hp1 : Nat.sqrt N + 1 ≤ p := hgt
      calc
        N < (Nat.sqrt N + 1) ^ 2 := by nlinarith
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp1 2
    have hlog_lt : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by
      intro hN0; subst hN0; simp at hp; omega) hlt2
    have hlog_sub : Nat.log p N - 1 = 0 := by omega
    rw [hlog_sub, pow_zero]
  rw [← hsplit, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc] at hp
  have hlog_ge : 1 ≤ Nat.log p N :=
    Nat.le_log_of_pow_le hp.2.one_lt (by simpa using hp.1.2)
  conv_lhs => rw [show Nat.log p N = 1 + (Nat.log p N - 1) by omega, pow_add, pow_one]

/-- Erdős's elementary lower bound via the central binomial coefficient:
`2 ^ (N - 1) ≤ (N + 1) * primorial N * ∏_{p ≤ √N} p ^ (log p N - 1)`. -/
private lemma two_pow_le_mul_primorial_mul_excess {N : ℕ} (hN : 2 ≤ N) :
    2 ^ (N - 1) ≤
      (N + 1) * primorial N * ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1) := by
  set n := N / 2
  have h2n_le : 2 * n ≤ N := Nat.mul_div_le N 2
  have hN_le : N - 1 ≤ 2 * n := by omega
  have h4n : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
    have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 2 ^ (2 * n) :=
      Nat.sum_range_choose (2 * n)
    have h4eq : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [h4eq, ← hsum]
    calc
      ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k
          ≤ ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmid := Nat.choose_le_middle k (2 * n)
        simpa [show 2 * n / 2 = n by omega] using hmid
      _ = (2 * n + 1) * (2 * n).choose n := by simp
  have hch_le : (2 * n).choose n ≤ ∏ p ∈ Nat.primesLE N, p ^ Nat.log p N := by
    rw [← Nat.prod_pow_factorization_choose (2 * n) n (by omega)]
    have hsub : (Finset.range (2 * n + 1)).filter Nat.Prime ⊆ Nat.primesLE N := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.2.two_le, by omega⟩, hp.2⟩
    have hfilt : ∏ p ∈ Finset.range (2 * n + 1), p ^ ((2 * n).choose n).factorization p =
        ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
          p ^ ((2 * n).choose n).factorization p := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
      have hnp : ¬ p.Prime := fun hpr => hpnot (Finset.mem_filter.2 ⟨hp, hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    rw [hfilt]
    calc
      ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
          p ^ ((2 * n).choose n).factorization p
          ≤ ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, p ^ Nat.log p N := by
        refine Finset.prod_le_prod fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have h1 : ((2 * n).choose n).factorization p ≤ Nat.log p (2 * n) :=
          Nat.factorization_choose_le_log
        exact Nat.pow_le_pow_right hp.2.pos (h1.trans (Nat.log_mono_right h2n_le))
      _ ≤ ∏ p ∈ Nat.primesLE N, p ^ Nat.log p N := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
        rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter] at hp
        exact Nat.one_le_pow _ _ hp.2.pos
  rw [prod_pow_log_eq_primorial_mul_excess] at hch_le
  have h2pow : 2 ^ (N - 1) ≤ 4 ^ n := by
    rw [show 4 ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]
    exact Nat.pow_le_pow_right (by norm_num) hN_le
  calc
    2 ^ (N - 1) ≤ 4 ^ n := h2pow
    _ ≤ (2 * n + 1) * (2 * n).choose n := h4n
    _ ≤ (N + 1) * (primorial N *
        ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1)) :=
      Nat.mul_le_mul (by omega) hch_le
    _ = (N + 1) * primorial N *
        ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1) := by ring

private lemma choose_div_four_le_primorial_of_excess {m E : ℕ} (hm : 10 ≤ m)
    (hE : ∏ p ∈ Nat.primesLE (Nat.sqrt (m - 3)), p ^ (Nat.log p (m - 3) - 1) ≤ E)
    (hineq : 65536 * m ^ 4 * 16 ^ m * E ^ 4 ≤ 27 ^ m) :
    m.choose (m / 4) ≤ primorial (m - 3) := by
  have hlow := two_pow_le_mul_primorial_mul_excess (N := m - 3) (by omega)
  have hm_eq : m - 3 + 1 ≤ m := by omega
  have h2 : 2 ^ (m - 4) ≤ m * primorial (m - 3) * E := by
    have hsub : m - 3 - 1 = m - 4 := by omega
    rw [hsub] at hlow
    calc
      2 ^ (m - 4) ≤ (m - 3 + 1) * primorial (m - 3) *
          ∏ p ∈ Nat.primesLE (Nat.sqrt (m - 3)), p ^ (Nat.log p (m - 3) - 1) := hlow
      _ ≤ m * primorial (m - 3) * E :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hm_eq) hE
  have h2pow : 2 ^ (4 * (m - 4)) ≤ m ^ 4 * (primorial (m - 3)) ^ 4 * E ^ 4 := by
    calc
      2 ^ (4 * (m - 4)) = (2 ^ (m - 4)) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ (m * primorial (m - 3) * E) ^ 4 := Nat.pow_le_pow_left h2 4
      _ = m ^ 4 * (primorial (m - 3)) ^ 4 * E ^ 4 := by ring
  have h65536 : 16 ^ m = 65536 * 2 ^ (4 * (m - 4)) := by
    have h16 : 16 ^ m = 2 ^ (4 * m) := by rw [pow_mul]; norm_num
    rw [h16, show 65536 = 2 ^ 16 by norm_num, ← pow_add, show 16 + 4 * (m - 4) = 4 * m by omega]
  have hchoose := choose_pow_four_mul_le m
  have hstep : (m.choose (m / 4)) ^ 4 * (65536 * m ^ 4 * 16 ^ m * E ^ 4) ≤
      (primorial (m - 3)) ^ 4 * (65536 * m ^ 4 * 16 ^ m * E ^ 4) := by
    calc
      (m.choose (m / 4)) ^ 4 * (65536 * m ^ 4 * 16 ^ m * E ^ 4)
          ≤ (m.choose (m / 4)) ^ 4 * 27 ^ m := Nat.mul_le_mul_left _ hineq
      _ ≤ 256 ^ m := hchoose
      _ = 16 ^ m * 16 ^ m := by rw [← mul_pow]; norm_num
      _ = 16 ^ m * (65536 * 2 ^ (4 * (m - 4))) := by rw [h65536]
      _ = (65536 * 16 ^ m) * 2 ^ (4 * (m - 4)) := by ring
      _ ≤ (65536 * 16 ^ m) * (m ^ 4 * (primorial (m - 3)) ^ 4 * E ^ 4) :=
        Nat.mul_le_mul_left _ h2pow
      _ = (primorial (m - 3)) ^ 4 * (65536 * m ^ 4 * 16 ^ m * E ^ 4) := by ring
  have hEpos : 0 < E := by
    have hprod_pos :
        0 < ∏ p ∈ Nat.primesLE (Nat.sqrt (m - 3)), p ^ (Nat.log p (m - 3) - 1) := by
      refine Finset.prod_pos fun p hp => pow_pos ?_ _
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter] at hp
      exact hp.2.pos
    exact lt_of_lt_of_le hprod_pos hE
  have hpos : 0 < 65536 * m ^ 4 * 16 ^ m * E ^ 4 := by positivity
  have hpow4 : (m.choose (m / 4)) ^ 4 ≤ (primorial (m - 3)) ^ 4 :=
    Nat.le_of_mul_le_mul_right hstep hpos
  by_contra hlt
  push Not at hlt
  have : (primorial (m - 3)) ^ 4 < (m.choose (m / 4)) ^ 4 :=
    Nat.pow_lt_pow_left hlt (by norm_num)
  omega

private lemma two_pow_three_mul_sixteen_pow_le (m : ℕ) :
    2 ^ (3 * (m / 4)) * 16 ^ m ≤ 27 ^ m := by
  have h4 : 2 ^ 3 * 16 ^ 4 ≤ 27 ^ 4 := by norm_num
  have hq : (2 ^ 3 * 16 ^ 4) ^ (m / 4) ≤ (27 ^ 4) ^ (m / 4) := Nat.pow_le_pow_left h4 _
  have hr : 16 ^ (m % 4) ≤ 27 ^ (m % 4) := Nat.pow_le_pow_left (by norm_num) _
  have hdiv : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
  calc
    2 ^ (3 * (m / 4)) * 16 ^ m
        = 2 ^ (3 * (m / 4)) * 16 ^ (4 * (m / 4) + m % 4) := by rw [hdiv]
    _ = (2 ^ 3 * 16 ^ 4) ^ (m / 4) * 16 ^ (m % 4) := by
      rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (27 ^ 4) ^ (m / 4) * 27 ^ (m % 4) := Nat.mul_le_mul hq hr
    _ = 27 ^ (4 * (m / 4) + m % 4) := by rw [← pow_mul, ← pow_add]
    _ = 27 ^ m := by rw [hdiv]

private lemma excess_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∏ p ∈ Nat.primesLE (Nat.sqrt N₁), p ^ (Nat.log p N₁ - 1) ≤
      ∏ p ∈ Nat.primesLE (Nat.sqrt N₂), p ^ (Nat.log p N₂ - 1) := by
  have hsub : Nat.primesLE (Nat.sqrt N₁) ⊆ Nat.primesLE (Nat.sqrt N₂) :=
    Nat.primesLE_mono (Nat.sqrt_le_sqrt h)
  calc
    ∏ p ∈ Nat.primesLE (Nat.sqrt N₁), p ^ (Nat.log p N₁ - 1)
        ≤ ∏ p ∈ Nat.primesLE (Nat.sqrt N₁), p ^ (Nat.log p N₂ - 1) := by
      refine Finset.prod_le_prod fun p hp => ?_
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter] at hp
      exact Nat.pow_le_pow_right hp.2.pos (Nat.sub_le_sub_right (Nat.log_mono_right h) 1)
    _ ≤ ∏ p ∈ Nat.primesLE (Nat.sqrt N₂), p ^ (Nat.log p N₂ - 1) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter] at hp
      exact Nat.one_le_pow _ _ hp.2.pos

private lemma excess_interval_step {m lo hi E : ℕ} (hlo : 10 ≤ lo) (hm1 : lo ≤ m) (hm2 : m ≤ hi)
    (hE : ∏ p ∈ Nat.primesLE (Nat.sqrt (hi - 3)), p ^ (Nat.log p (hi - 3) - 1) ≤ E)
    (hbound : 65536 * hi ^ 4 * E ^ 4 ≤ 2 ^ (3 * (lo / 4))) :
    m.choose (m / 4) ≤ primorial (m - 3) := by
  refine choose_div_four_le_primorial_of_excess (by omega)
    ((excess_mono (by omega : m - 3 ≤ hi - 3)).trans hE) ?_
  have hpow : 2 ^ (3 * (lo / 4)) ≤ 2 ^ (3 * (m / 4)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm4 : m ^ 4 ≤ hi ^ 4 := Nat.pow_le_pow_left hm2 4
  calc
    65536 * m ^ 4 * 16 ^ m * E ^ 4
        = (65536 * m ^ 4 * E ^ 4) * 16 ^ m := by ring
    _ ≤ (65536 * hi ^ 4 * E ^ 4) * 16 ^ m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm4))
    _ ≤ 2 ^ (3 * (lo / 4)) * 16 ^ m := Nat.mul_le_mul_right _ hbound
    _ ≤ 2 ^ (3 * (m / 4)) * 16 ^ m := Nat.mul_le_mul_right _ hpow
    _ ≤ 27 ^ m := two_pow_three_mul_sixteen_pow_le m

private lemma card_primesLE_le_half_add_one (n : ℕ) :
    (Nat.primesLE n).card ≤ n / 2 + 1 := by
  have hsub : Nat.primesLE n ⊆ insert 2 ((Finset.Icc 1 (n / 2)).image (fun i => 2 * i + 1)) := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_insert, Finset.mem_image]
    rcases hp.2.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · refine Or.inr ⟨p / 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  calc
    (Nat.primesLE n).card
        ≤ (insert 2 ((Finset.Icc 1 (n / 2)).image (fun i => 2 * i + 1))).card :=
      Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (n / 2)).image (fun i => 2 * i + 1)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (Finset.Icc 1 (n / 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = n / 2 + 1 := by simp

private lemma linear_le_two_pow_div_eight {t : ℕ} (ht : 48 ≤ t) :
    t + 1 ≤ 2 ^ (t / 8) := by
  have hbase : ∀ k : ℕ, 6 ≤ k → 8 * k + 8 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have hk : 6 ≤ t / 8 := by omega
  have h := hbase (t / 8) hk
  omega

private lemma choose_div_four_le_primorial_large {m : ℕ} (hm : 2304 ≤ m) :
    m.choose (m / 4) ≤ primorial (m - 3) := by
  set t := Nat.sqrt m with ht_def
  have ht48 : 48 ≤ t := by
    rw [ht_def, Nat.le_sqrt]
    omega
  have htsq : t * t ≤ m := Nat.sqrt_le m
  have hmlt : m < (t + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt m
    nlinarith
  have hNsqrt : Nat.sqrt (m - 3) ≤ t := Nat.sqrt_le_sqrt (by omega)
  have hcard : (Nat.primesLE (Nat.sqrt (m - 3))).card ≤ t / 2 + 1 :=
    (card_primesLE_le_half_add_one _).trans (by omega)
  have hE : ∏ p ∈ Nat.primesLE (Nat.sqrt (m - 3)), p ^ (Nat.log p (m - 3) - 1) ≤
      m ^ (t / 2 + 1) := by
    calc
      ∏ p ∈ Nat.primesLE (Nat.sqrt (m - 3)), p ^ (Nat.log p (m - 3) - 1)
          ≤ ∏ _p ∈ Nat.primesLE (Nat.sqrt (m - 3)), m := by
        refine Finset.prod_le_prod fun p hp => ?_
        rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter] at hp
        have h1 : p ^ (Nat.log p (m - 3) - 1) ≤ p ^ Nat.log p (m - 3) :=
          Nat.pow_le_pow_right hp.2.pos (Nat.sub_le _ _)
        have h2 : p ^ Nat.log p (m - 3) ≤ m - 3 :=
          Nat.pow_log_le_self p (by omega)
        omega
      _ = m ^ (Nat.primesLE (Nat.sqrt (m - 3))).card := by rw [Finset.prod_const]
      _ ≤ m ^ (t / 2 + 1) := Nat.pow_le_pow_right (by omega) hcard
  refine choose_div_four_le_primorial_of_excess (by omega) hE ?_
  have hm_le_pow : m ≤ 2 ^ (2 * (t / 8)) := by
    have htpow : t + 1 ≤ 2 ^ (t / 8) := linear_le_two_pow_div_eight ht48
    have hsq : (t + 1) ^ 2 ≤ (2 ^ (t / 8)) ^ 2 := Nat.pow_le_pow_left htpow 2
    rw [← pow_mul, mul_comm] at hsq
    omega
  have hE4 : 65536 * m ^ 4 * (m ^ (t / 2 + 1)) ^ 4 ≤ 2 ^ (3 * (m / 4)) := by
    have h65536 : 65536 = 2 ^ 16 := by norm_num
    have hexp : 16 + 2 * (t / 8) * (4 * (t / 2 + 2)) ≤ 3 * (m / 4) := by
      have h1 : t / 8 * 8 ≤ t := Nat.div_mul_le_self t 8
      have h2 : t / 2 * 2 ≤ t := Nat.div_mul_le_self t 2
      have h3 : m / 4 * 4 + 3 ≥ m := by omega
      nlinarith
    calc
      65536 * m ^ 4 * (m ^ (t / 2 + 1)) ^ 4
          = 2 ^ 16 * m ^ (4 * (t / 2 + 2)) := by
        rw [h65536, ← pow_mul, mul_assoc, ← pow_add]
        congr 2; ring
      _ ≤ 2 ^ 16 * (2 ^ (2 * (t / 8))) ^ (4 * (t / 2 + 2)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le_pow _)
      _ = 2 ^ (16 + 2 * (t / 8) * (4 * (t / 2 + 2))) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (3 * (m / 4)) := Nat.pow_le_pow_right (by norm_num) hexp
  calc
    65536 * m ^ 4 * 16 ^ m * (m ^ (t / 2 + 1)) ^ 4
        = (65536 * m ^ 4 * (m ^ (t / 2 + 1)) ^ 4) * 16 ^ m := by ring
    _ ≤ 2 ^ (3 * (m / 4)) * 16 ^ m := Nat.mul_le_mul_right _ hE4
    _ ≤ 27 ^ m := two_pow_three_mul_sixteen_pow_le m

private lemma interval_monotone_step {m a b : ℕ} (ha : a ≤ m) (hb : m ≤ b)
    (h : b.choose (b / 4) ≤ primorial (a - 3)) :
    m.choose (m / 4) ≤ primorial (m - 3) :=
  (choose_div_four_monotone hb).trans (h.trans (primorial_mono (by omega)))

private lemma interval_pow4_step {m a b : ℕ} (ha : a ≤ m) (hb : m ≤ b) (L : List ℕ)
    (hnd : L.Nodup) (hL : ∀ p ∈ L, p.Prime ∧ p ≤ a - 3)
    (hpow : 256 ^ b ≤ L.prod ^ 4 * 27 ^ b) :
    m.choose (m / 4) ≤ primorial (m - 3) :=
  interval_monotone_step ha hb
    ((choose_le_of_pow_four hpow).trans (list_prod_le_primorial _ L hnd hL))

private lemma excess_le_of_list (N k E : ℕ) (hk : Nat.sqrt N ≤ k) (L : List ℕ) (hnd : L.Nodup)
    (hsub : ∀ p ∈ List.range (k + 1), 2 ≤ p → p.Prime → p ∈ L)
    (hprod : (L.map (fun p => p ^ (Nat.log p N - 1))).prod ≤ E) :
    ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1) ≤ E := by
  have hS : Nat.primesLE (Nat.sqrt N) ⊆ L.toFinset := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [List.mem_toFinset]
    exact hsub p (List.mem_range.2 (by omega)) hp.1.1 hp.2
  have hle : ∏ p ∈ Nat.primesLE (Nat.sqrt N), p ^ (Nat.log p N - 1) ≤
      ∏ p ∈ L.toFinset, p ^ (Nat.log p N - 1) := by
    refine Finset.prod_le_prod_of_subset_of_one_le hS fun p _ _ => ?_
    by_cases hp0 : p = 0
    · subst hp0
      have : Nat.log 0 N - 1 = 0 := by simp
      rw [this, pow_zero]
    · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp0)
  have heq : ∏ p ∈ L.toFinset, p ^ (Nat.log p N - 1) =
      (L.map (fun p => p ^ (Nat.log p N - 1))).prod :=
    List.prod_toFinset (fun p => p ^ (Nat.log p N - 1)) hnd
  exact (hle.trans_eq heq).trans hprod

private lemma sqrt_le_of_lt_sq {N k : ℕ} (h : N < (k + 1) ^ 2) : Nat.sqrt N ≤ k := by
  have hsq := Nat.sqrt_le' N
  by_contra hgt
  push Not at hgt
  have : (k + 1) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hgt 2
  omega

theorem choose_div_four_le_primorial {m : ℕ} (hm : 10 ≤ m) (h12 : m ≠ 12) (h13 : m ≠ 13) :
    m.choose (m / 4) ≤ primorial (m - 3) := by
  by_cases hbig : 2304 ≤ m
  · exact choose_div_four_le_primorial_large hbig
  push Not at hbig
  by_cases h14 : m < 14
  · have hm_cases : m = 10 ∨ m = 11 := by omega
    rcases hm_cases with rfl | rfl
    · have hp : ([2, 3, 5, 7] : List ℕ).prod ≤ primorial 7 :=
        list_prod_le_primorial 7 _ (by decide) (by decide)
      exact le_trans (by decide : (10).choose 2 ≤ ([2, 3, 5, 7] : List ℕ).prod) hp
    · have hp : ([2, 3, 5, 7] : List ℕ).prod ≤ primorial 8 :=
        list_prod_le_primorial 8 _ (by decide) (by decide)
      exact le_trans (by decide : (11).choose 2 ≤ ([2, 3, 5, 7] : List ℕ).prod) hp
  push Not at h14
  by_cases h16 : m ≤ 16
  · refine interval_monotone_step h14 h16 ?_
    have hp : ([2, 3, 5, 7, 11] : List ℕ).prod ≤ primorial 11 :=
      list_prod_le_primorial 11 _ (by decide) (by decide)
    exact le_trans (by decide : (16).choose 4 ≤ ([2, 3, 5, 7, 11] : List ℕ).prod) hp
  by_cases h22 : m ≤ 22
  · refine interval_monotone_step (by omega : 17 ≤ m) h22 ?_
    have hp : ([2, 3, 5, 7, 11, 13] : List ℕ).prod ≤ primorial 14 :=
      list_prod_le_primorial 14 _ (by decide) (by decide)
    exact le_trans (by decide : (22).choose 5 ≤ ([2, 3, 5, 7, 11, 13] : List ℕ).prod) hp
  by_cases h28 : m ≤ 28
  · exact interval_pow4_step (by omega : 23 ≤ m) h28
      [2, 3, 5, 7, 11, 13, 17, 19] (by decide) (by decide) (by decide)
  by_cases h34 : m ≤ 34
  · exact interval_pow4_step (by omega : 29 ≤ m) h34
      [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide) (by decide) (by decide)
  by_cases h46 : m ≤ 46
  · exact interval_pow4_step (by omega : 35 ≤ m) h46
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide) (by decide) (by decide)
  by_cases h65 : m ≤ 65
  · exact interval_pow4_step (by omega : 47 ≤ m) h65
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] (by decide) (by decide) (by decide)
  by_cases h94 : m ≤ 94
  · exact interval_pow4_step (by omega : 66 ≤ m) h94
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
      (by decide) (by decide) (by decide)
  by_cases h140 : m ≤ 140
  · exact interval_pow4_step (by omega : 95 ≤ m) h140
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
      (by decide) (by decide) (by decide)
  by_cases h216 : m ≤ 216
  · refine interval_pow4_step (by omega : 141 ≤ m) h216
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107, 109, 113, 127, 131, 137]
      (by decide)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          norm_num) ?_
    rw [show 256 ^ 216 = (256 ^ 12) ^ 18 by rw [← pow_mul],
      show 27 ^ 216 = (27 ^ 12) ^ 18 by rw [← pow_mul]]
    decide
  by_cases h260 : m ≤ 260
  · refine interval_pow4_step (by omega : 217 ≤ m) h260
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
        191, 193, 197, 199, 211]
      (by decide)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          norm_num) ?_
    rw [show 256 ^ 260 = (256 ^ 20) ^ 13 by rw [← pow_mul],
      show 27 ^ 260 = (27 ^ 20) ^ 13 by rw [← pow_mul]]
    decide
  by_cases h350 : m ≤ 350
  · exact excess_interval_step (by norm_num) (by omega : 261 ≤ m) h350 (E := 30875644800)
      (excess_le_of_list 347 18 _ (sqrt_le_of_lt_sq (by norm_num))
        [2, 3, 5, 7, 11, 13, 17] (by decide) (by decide) (by decide))
      (by rw [show 2 ^ (3 * (261 / 4)) = (2 ^ 15) ^ 13 by rw [← pow_mul]]; decide)
  by_cases h550 : m ≤ 550
  · exact excess_interval_step (by norm_num) (by omega : 351 ≤ m) h550 (E := 26985313555200)
      (excess_le_of_list 547 23 _ (sqrt_le_of_lt_sq (by norm_num))
        [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide) (by decide) (by decide))
      (by rw [show 2 ^ (3 * (351 / 4)) = 2 * (2 ^ 20) ^ 13 by rw [← pow_mul, ← pow_succ']]; decide)
  by_cases h1000 : m ≤ 1000
  · exact excess_interval_step (by norm_num) (by omega : 551 ≤ m) h1000
      (E := 363896953291872000)
      (excess_le_of_list 997 31 _ (sqrt_le_of_lt_sq (by norm_num))
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide) (by decide) (by decide))
      (by rw [show 2 ^ (3 * (551 / 4)) = 2 ^ 11 * (2 ^ 20) ^ 20 by
        rw [← pow_mul, ← pow_add]]; decide)
  · exact excess_interval_step (by norm_num) (by omega : 1001 ≤ m) (by omega : m ≤ 2304)
      (E := 1914465732943006925345664000)
      (excess_le_of_list 2301 47 _ (sqrt_le_of_lt_sq (by norm_num))
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
        (by decide) (by decide) (by decide))
      (by rw [show 2 ^ (3 * (1001 / 4)) = (2 ^ 25) ^ 30 by rw [← pow_mul]]; decide)

end PrimorialBound

section ImprimitiveBound

private lemma factorial_le_pow_pred {a : ℕ} (ha : 1 ≤ a) :
    Nat.factorial a ≤ a ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    calc
      (a + 1) * Nat.factorial a ≤ (a + 1) * a ^ (a - 1) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + 1) * (a + 1) ^ (a - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _)
      _ = (a + 1) ^ a := by
        rw [← pow_succ']
        congr 1; omega

private lemma three_mul_factorial_le_succ_pow {a : ℕ} (ha : 3 ≤ a) :
    3 * Nat.factorial a ≤ (a + 1) ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [Nat.factorial_succ]
    calc
      3 * ((a + 1) * Nat.factorial a) = (a + 1) * (3 * Nat.factorial a) := by ring
      _ ≤ (a + 1) * (a + 1) ^ a := Nat.mul_le_mul_left _ ih
      _ = (a + 1) ^ (a + 1) := by rw [← pow_succ']
      _ ≤ (a + 2) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _

private lemma factorial_mul_pow_le {p q : ℕ} (h : p ≤ q) :
    Nat.factorial p * (p + 1) ^ (q - p) ≤ Nat.factorial q := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [Nat.factorial_succ, show q + 1 - p = (q - p) + 1 by omega, pow_succ]
    calc
      Nat.factorial p * ((p + 1) ^ (q - p) * (p + 1))
          = (p + 1) * (Nat.factorial p * (p + 1) ^ (q - p)) := by ring
      _ ≤ (q + 1) * Nat.factorial q := Nat.mul_le_mul (by omega) ih

private lemma imprimitive_le_two_mid {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 9 ≤ a * b) :
    (Nat.factorial a) ^ b * Nat.factorial b ≤
      2 * Nat.factorial (a * b / 2) * Nat.factorial (a * b - a * b / 2) := by
  by_cases hb2 : b = 2
  · subst hb2
    have hdiv : a * 2 / 2 = a := by omega
    rw [hdiv, show a * 2 - a = a by omega]
    norm_num [pow_two]; ring_nf; exact le_rfl
  by_cases ha2 : a = 2
  · subst ha2
    have hb5 : 5 ≤ b := by omega
    clear hb hb2 hab
    induction b, hb5 using Nat.le_induction with
    | base => decide
    | succ b hb ih =>
      have hdiv1 : 2 * b / 2 = b := by omega
      have hdiv2 : 2 * (b + 1) / 2 = b + 1 := by omega
      rw [hdiv1, show 2 * b - b = b by omega] at ih
      rw [hdiv2, show 2 * (b + 1) - (b + 1) = b + 1 by omega,
        pow_succ, Nat.factorial_succ b]
      calc
        (Nat.factorial 2) ^ b * Nat.factorial 2 * ((b + 1) * Nat.factorial b)
            = (2 * (b + 1)) * ((Nat.factorial 2) ^ b * Nat.factorial b) := by
          norm_num; ring
        _ ≤ (b + 1) ^ 2 * (2 * Nat.factorial b * Nat.factorial b) := by
          refine Nat.mul_le_mul ?_ ih
          nlinarith
        _ = 2 * ((b + 1) * Nat.factorial b) * ((b + 1) * Nat.factorial b) := by ring
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  clear hb hb2 hab
  induction b, hb3 using Nat.le_induction with
  | base =>
    set p := a * 3 / 2
    set q := a * 3 - p
    have hap : a ≤ p := by omega
    have haq : a ≤ q := by omega
    have hsum : (p - a) + (q - a) = a := by omega
    have hp := factorial_mul_pow_le hap
    have hq := factorial_mul_pow_le haq
    have h3 := three_mul_factorial_le_succ_pow ha3
    have hfac3 : Nat.factorial 3 = 6 := by decide
    have hpow_split : (a + 1) ^ a = (a + 1) ^ (p - a) * (a + 1) ^ (q - a) := by
      rw [← pow_add, hsum]
    calc
      (Nat.factorial a) ^ 3 * Nat.factorial 3
          = 2 * ((Nat.factorial a * Nat.factorial a) * (3 * Nat.factorial a)) := by
        rw [hfac3]; ring
      _ ≤ 2 * ((Nat.factorial a * Nat.factorial a) * (a + 1) ^ a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 2 * ((Nat.factorial a * (a + 1) ^ (p - a)) * (Nat.factorial a * (a + 1) ^ (q - a))) := by
        rw [hpow_split]; ring
      _ ≤ 2 * (Nat.factorial p * Nat.factorial q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hq)
      _ = 2 * Nat.factorial p * Nat.factorial q := by ring
  | succ b hb ih =>
    set p := a * b / 2
    set q := a * b - p
    set p' := a * (b + 1) / 2
    set q' := a * (b + 1) - p'
    have hprod : a * (b + 1) = a * b + a := by ring
    have hp_def : 2 * p ≤ a * b ∧ a * b ≤ 2 * p + 1 := ⟨Nat.mul_div_le _ _, by omega⟩
    have hp'_def : 2 * p' ≤ a * b + a ∧ a * b + a ≤ 2 * p' + 1 := by
      refine ⟨by rw [← hprod]; exact Nat.mul_div_le _ _, by omega⟩
    have hpp' : p ≤ p' := Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.le_succ b))
    have hqq' : q ≤ q' := by omega
    have hpq : p ≤ q := by omega
    have hsum : (p' - p) + (q' - q) = a := by omega
    have hfac_p := factorial_mul_pow_le hpp'
    have hfac_q : Nat.factorial q * (p + 1) ^ (q' - q) ≤ Nat.factorial q' :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p + 1 ≤ q + 1) _)).trans
        (factorial_mul_pow_le hqq')
    have hstep : (b + 1) * Nat.factorial a ≤ (p + 1) ^ a := by
      have hab_b : 2 * b ≤ a * b := by nlinarith
      have hab_a : 2 * a ≤ a * b := by nlinarith
      have hp_ge_b : b + 1 ≤ p + 1 := by omega
      have hp_ge_a : a ≤ p + 1 := by omega
      have hfa := factorial_le_pow_pred (by omega : 1 ≤ a)
      calc
        (b + 1) * Nat.factorial a
            ≤ (p + 1) * a ^ (a - 1) := Nat.mul_le_mul hp_ge_b hfa
        _ ≤ (p + 1) * (p + 1) ^ (a - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_ge_a _)
        _ = (p + 1) ^ a := by
          rw [← pow_succ']; congr 1; omega
    have hpow_split : (p + 1) ^ a = (p + 1) ^ (p' - p) * (p + 1) ^ (q' - q) := by
      rw [← pow_add, hsum]
    calc
      (Nat.factorial a) ^ (b + 1) * Nat.factorial (b + 1)
          = ((b + 1) * Nat.factorial a) * ((Nat.factorial a) ^ b * Nat.factorial b) := by
        rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ (p + 1) ^ a * (2 * Nat.factorial p * Nat.factorial q) :=
        Nat.mul_le_mul hstep ih
      _ = 2 * ((Nat.factorial p * (p + 1) ^ (p' - p)) *
          (Nat.factorial q * (p + 1) ^ (q' - q))) := by
        rw [hpow_split]; ring
      _ ≤ 2 * (Nat.factorial p' * Nat.factorial q') :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hfac_p hfac_q)
      _ = 2 * Nat.factorial p' * Nat.factorial q' := by ring

private lemma two_mid_le_quarter {m : ℕ} (hm : 9 ≤ m) :
    2 * Nat.factorial (m / 2) * Nat.factorial (m - m / 2) ≤
      Nat.factorial (m / 4) * Nat.factorial (m - m / 4) := by
  set k := m / 4
  set h := m / 2
  have hk2 : 2 ≤ k := by omega
  have hkh : k + 2 ≤ h := by omega
  have hmh : 2 * k ≤ m - h := by omega
  suffices ∀ d : ℕ, 2 ≤ d → k + d ≤ h →
      2 * Nat.factorial (k + d) * Nat.factorial (m - (k + d)) ≤
        Nat.factorial k * Nat.factorial (m - k) by
    have := this (h - k) (by omega) (by omega)
    simpa [show k + (h - k) = h by omega] using this
  intro d hd hkd
  induction d, hd using Nat.le_induction with
  | base =>
    have hmk : m - k = (m - (k + 2)) + 2 := by omega
    rw [hmk]
    simp only [Nat.factorial_succ]
    have h2k : 2 * k ≤ m - (k + 2) := by omega
    have h1 : 2 * (k + 2) * (k + 1) ≤ (m - (k + 2) + 2) * (m - (k + 2) + 1) := by
      nlinarith
    calc
      2 * ((k + 2) * ((k + 1) * Nat.factorial k)) * Nat.factorial (m - (k + 2))
          = (2 * (k + 2) * (k + 1)) * (Nat.factorial k * Nat.factorial (m - (k + 2))) := by ring
      _ ≤ ((m - (k + 2) + 2) * (m - (k + 2) + 1)) *
          (Nat.factorial k * Nat.factorial (m - (k + 2))) := Nat.mul_le_mul_right _ h1
      _ = Nat.factorial k * ((m - (k + 2) + 2) * ((m - (k + 2) + 1) *
          Nat.factorial (m - (k + 2)))) := by ring
  | succ d hd ih =>
    have hstep : m - (k + d) = (m - (k + (d + 1))) + 1 := by omega
    have hle : k + (d + 1) ≤ m - (k + d) := by omega
    have ih' := ih (by omega)
    calc
      2 * Nat.factorial (k + (d + 1)) * Nat.factorial (m - (k + (d + 1)))
          = (k + (d + 1)) * (2 * Nat.factorial (k + d) * Nat.factorial (m - (k + (d + 1)))) := by
        rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]; ring
      _ ≤ (m - (k + d)) * (2 * Nat.factorial (k + d) * Nat.factorial (m - (k + (d + 1)))) :=
        Nat.mul_le_mul_right _ hle
      _ = 2 * Nat.factorial (k + d) * Nat.factorial (m - (k + d)) := by
        rw [hstep, Nat.factorial_succ]; ring
      _ ≤ Nat.factorial k * Nat.factorial (m - k) := ih'

theorem imprimitive_factorial_le {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : 9 ≤ a * b) (hk : 4 * k ≤ a * b) :
    (Nat.factorial a) ^ b * Nat.factorial b * (a * b).choose k ≤ Nat.factorial (a * b) := by
  have hchoose := choose_le_choose_div_four hk
  have h1 := imprimitive_le_two_mid ha hb hab
  have h2 := two_mid_le_quarter hab
  have h12 : (Nat.factorial a) ^ b * Nat.factorial b ≤
      Nat.factorial (a * b / 4) * Nat.factorial (a * b - a * b / 4) := h1.trans h2
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self (a * b) 4)
  calc
    (Nat.factorial a) ^ b * Nat.factorial b * (a * b).choose k
        ≤ (Nat.factorial (a * b / 4) * Nat.factorial (a * b - a * b / 4)) *
            (a * b).choose (a * b / 4) := Nat.mul_le_mul h12 hchoose
    _ = (a * b).choose (a * b / 4) * Nat.factorial (a * b / 4) *
            Nat.factorial (a * b - a * b / 4) := by ring
    _ = Nat.factorial (a * b) := hmul

end ImprimitiveBound

end

end Papers.lipics_icalp_2026_187
