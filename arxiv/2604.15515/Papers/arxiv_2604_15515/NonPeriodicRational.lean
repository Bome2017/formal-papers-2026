module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import PaperLib.Computability.Automata.Substitution
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2604_15515.SimplexCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Non-Periodic Rational Reciprocal Sums over $S$-Smooth Numbers

This module formalizes Proposition 1.4 and Section 5 of Nikola Veselinov,
*"Extremal densities for forbidden configurations in $S$-smooth numbers"*
(`arXiv:2604.15515v1`): for any finite set of primes $S$ with $|S| \ge 2$, there exists a binary
sequence $(c_k)_{k \ge 1}$ that is not eventually periodic while its reciprocal sum over the
increasing enumeration $d^{(S)}_1 < d^{(S)}_2 < \cdots$ of positive $S$-smooth numbers satisfies
$\sum_{k=1}^\infty c_k / d^{(S)}_k \in \mathbb{Q}$.

## Main declarations

- `irrational_logb_prime`: for distinct primes `p` and `q`, `Real.logb (p : ℝ) (q : ℝ)` is
  irrational.
- `exists_nonperiodic_binary_rational_reciprocal_sum`: for any finite set `S` of primes with
  `2 ≤ S.card`, there exists a binary sequence `c` whose shifted sequence `fun n ↦ c (n + 1)` is
  not eventually periodic, while the reciprocal sum over `smoothSeq S k` (`k ≥ 1`) converges to a
  rational number.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Section 1
`\label{prop:intro-nonperiodic}` and Section 5):
- `irrational_logb_prime`: irrationality of $\log_p q$ for distinct primes $p, q$.
- `exists_nonperiodic_binary_rational_reciprocal_sum`: Proposition 1.4 and its Section 5 proof
  taking $c_k = 1$ iff $d^{(S)}_k = p^m$ ($m \ge 1$), giving sum $1 / (p - 1) \in \mathbb{Q}$ and
  unbounded gaps $k_{m+1} - k_m \ge \lfloor m / \log_p q \rfloor$ via the smooth integers
  $p^{\lceil m - b \log_p q \rceil} q^b \in (p^m, p^{m+1})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15515

/-- For distinct primes `p` and `q`, the base-`p` logarithm $\log_p q$ is irrational. -/
theorem irrational_logb_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Real.logb (p : ℝ) (q : ℝ)) := by
  rintro ⟨r, hr⟩
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt
  have hlogb_pos : 0 < Real.logb (p : ℝ) (q : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogq_pos hlogp_pos
  have hr_pos : (0 : ℚ) < r := by
    have : (0 : ℝ) < (r : ℝ) := hr.symm ▸ hlogb_pos
    exact_mod_cast this
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  set u : ℕ := r.num.toNat
  set v : ℕ := r.den
  have hv_pos : 0 < v := r.pos
  have hu_cast : (u : ℝ) = (r.num : ℝ) := by
    have : (u : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast this
  have hr_eq : (r : ℝ) = (u : ℝ) / (v : ℝ) := by
    rw [Rat.cast_def, hu_cast]
  have hdiv : (u : ℝ) / (v : ℝ) = Real.log (q : ℝ) / Real.log (p : ℝ) := by
    rw [← hr_eq, hr, Real.logb]
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  have hmul : (u : ℝ) * Real.log (p : ℝ) = (v : ℝ) * Real.log (q : ℝ) := by
    have h1 := (div_eq_div_iff hv_ne hlogp_pos.ne').mp hdiv
    linarith
  have hlog_eq : Real.log ((p : ℝ) ^ u) = Real.log ((q : ℝ) ^ v) := by
    rw [Real.log_pow, Real.log_pow, hmul]
  have hpow_real : (p : ℝ) ^ u = (q : ℝ) ^ v :=
    Real.log_injOn_pos (pow_pos (by positivity) u) (pow_pos (by positivity) v) hlog_eq
  have hpow_nat : p ^ u = q ^ v := by exact_mod_cast hpow_real
  have hqdvd : q ∣ p ^ u := hpow_nat ▸ dvd_pow_self q hv_pos.ne'
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hqdvd
  exact hpq ((hp.dvd_iff_eq hq.ne_one).mp hqp)

private lemma prime_pow_mul_mem_factoredNumbers {S : Finset ℕ} {p q : ℕ}
    (hpS : p ∈ S) (hqS : q ∈ S) (hp : p.Prime) (hq : q.Prime) (a b : ℕ) :
    p ^ a * q ^ b ∈ Nat.factoredNumbers S := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  refine ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero), fun r hr ↦ ?_⟩
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ p ^ a * q ^ b := Nat.dvd_of_mem_primeFactors hr
  rcases hr_prime.dvd_mul.mp hr_dvd with h1 | h2
  · have hpr : p = r := (hp.dvd_iff_eq hr_prime.ne_one).mp (hr_prime.dvd_of_dvd_pow h1)
    exact hpr ▸ hpS
  · have hqr : q = r := (hq.dvd_iff_eq hr_prime.ne_one).mp (hr_prime.dvd_of_dvd_pow h2)
    exact hqr ▸ hqS

private lemma smoothSeq_smoothCount_of_mem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) {n : ℕ} (hn : n ∈ Nat.factoredNumbers S) :
    1 ≤ smoothCount S (n : ℝ) ∧ smoothSeq S (smoothCount S (n : ℝ)) = n := by
  have hn_pos : 1 ≤ n := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hn
    exact Nat.one_le_iff_ne_zero.mpr hn.1
  have hn_mem : n ∈ Nat.factoredNumbersIcc S n :=
    Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers.mpr ⟨hn, le_rfl⟩
  have hsc_eq : smoothCount S (n : ℝ) = (Nat.factoredNumbersIcc S n).card := by
    rw [smoothCount_eq_card_factoredNumbersIcc S (Nat.cast_nonneg n), Nat.floor_natCast]
  set k := smoothCount S (n : ℝ)
  have hk_pos : 1 ≤ k := by
    rw [hsc_eq]
    exact Finset.one_le_card.mpr ⟨n, hn_mem⟩
  refine ⟨hk_pos, ?_⟩
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hle_real : (smoothSeq S k : ℝ) ≤ (n : ℝ) :=
    (smoothSeq_le_real_iff_le_smoothCount hS hS_ne hk_pos hn_real).mpr le_rfl
  have hle : smoothSeq S k ≤ n := by exact_mod_cast hle_real
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : smoothSeq S k < n := not_le.mp hlt
  have hsub : Nat.factoredNumbersIcc S (smoothSeq S k) ⊆ Nat.factoredNumbersIcc S n := by
    intro x hx
    rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers] at hx ⊢
    exact ⟨hx.1, hx.2.trans hle⟩
  have hnot_mem : n ∉ Nat.factoredNumbersIcc S (smoothSeq S k) := by
    rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers]
    exact fun h ↦ absurd h.2 (not_le.mpr hlt')
  have hcard_lt :
      (Nat.factoredNumbersIcc S (smoothSeq S k)).card < (Nat.factoredNumbersIcc S n).card :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨n, hn_mem, hnot_mem⟩)
  have hcard_eq : (Nat.factoredNumbersIcc S (smoothSeq S k)).card = k := by
    have h1 := smoothCount_smoothSeq hS hS_ne hk_pos
    rwa [smoothCount_eq_card_factoredNumbersIcc S (Nat.cast_nonneg _), Nat.floor_natCast] at h1
  omega

private lemma factorization_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) : (p ^ a * q ^ b).factorization q = b := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hp.factorization, hq.factorization_self, Finsupp.single_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpq), mul_zero, zero_add, mul_one]

private lemma prime_pow_between {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {m b : ℕ} (hb1 : 1 ≤ b) (hb_le : b ≤ ⌊(m : ℝ) / Real.logb (p : ℝ) (q : ℝ)⌋₊) :
    p ^ m < p ^ ⌈(m : ℝ) - (b : ℝ) * Real.logb (p : ℝ) (q : ℝ)⌉₊ * q ^ b ∧
      p ^ ⌈(m : ℝ) - (b : ℝ) * Real.logb (p : ℝ) (q : ℝ)⌉₊ * q ^ b < p ^ (m + 1) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt
  have hlogb_pos : 0 < Real.logb (p : ℝ) (q : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogq_pos hlogp_pos
  set L := Real.logb (p : ℝ) (q : ℝ)
  set x : ℝ := (m : ℝ) - (b : ℝ) * L
  set a : ℕ := ⌈x⌉₊
  have hb_real : (b : ℝ) ≤ (m : ℝ) / L :=
    (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg m) hlogb_pos.le)).mp hb_le
  have hx_nonneg : 0 ≤ x := by
    have hmul : (b : ℝ) * L ≤ (m : ℝ) := (le_div_iff₀ hlogb_pos).mp hb_real
    linarith
  have hx_ne : x ≠ (a : ℝ) := by
    intro hxa
    have hirr := irrational_logb_prime hp hq hpq
    apply hirr
    refine ⟨((m : ℚ) - (a : ℚ)) / (b : ℚ), ?_⟩
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [div_eq_iff hb_ne]
    linarith
  have hlt_a : x < (a : ℝ) := lt_of_le_of_ne (Nat.le_ceil x) hx_ne
  have ha_lt : (a : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have hmid1 : (m : ℝ) < (a : ℝ) + (b : ℝ) * L := by linarith
  have hmid2 : (a : ℝ) + (b : ℝ) * L < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hL_mul : L * Real.log (p : ℝ) = Real.log (q : ℝ) := by
    dsimp only [L]
    rw [Real.logb, div_mul_cancel₀ _ hlogp_pos.ne']
  have hlog_mid :
      Real.log ((p ^ a * q ^ b : ℕ) : ℝ) = ((a : ℝ) + (b : ℝ) * L) * Real.log (p : ℝ) := by
    have hp_ne : ((p ^ a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a hp.ne_zero)
    have hq_ne : ((q ^ b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero b hq.ne_zero)
    rw [Nat.cast_mul, Real.log_mul hp_ne hq_ne, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow, ← hL_mul]
    ring
  have hlog_lhs : Real.log ((p ^ m : ℕ) : ℝ) < Real.log ((p ^ a * q ^ b : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, hlog_mid]
    exact mul_lt_mul_of_pos_right hmid1 hlogp_pos
  have hlog_rhs : Real.log ((p ^ a * q ^ b : ℕ) : ℝ) < Real.log ((p ^ (m + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, hlog_mid]
    exact mul_lt_mul_of_pos_right hmid2 hlogp_pos
  have hpos1 : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos m
  have hpos2 : (0 : ℝ) < ((p ^ a * q ^ b : ℕ) : ℝ) := by
    exact_mod_cast mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have hpos3 : (0 : ℝ) < ((p ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos (m + 1)
  have hreal1 : ((p ^ m : ℕ) : ℝ) < ((p ^ a * q ^ b : ℕ) : ℝ) := by
    rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
    exact Real.exp_strictMono hlog_lhs
  have hreal2 : ((p ^ a * q ^ b : ℕ) : ℝ) < ((p ^ (m + 1) : ℕ) : ℝ) := by
    rw [← Real.exp_log hpos2, ← Real.exp_log hpos3]
    exact Real.exp_strictMono hlog_rhs
  exact ⟨by exact_mod_cast hreal1, by exact_mod_cast hreal2⟩

private lemma smoothCount_prime_pow_gap {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (hpq : p ≠ q) (m : ℕ) :
    ⌊(m : ℝ) / Real.logb (p : ℝ) (q : ℝ)⌋₊ ≤
      smoothCount S ((p ^ (m + 1) : ℕ) : ℝ) - smoothCount S ((p ^ m : ℕ) : ℝ) := by
  have hp : p.Prime := hS p hpS
  have hq : q.Prime := hS q hqS
  set B : ℕ := ⌊(m : ℝ) / Real.logb (p : ℝ) (q : ℝ)⌋₊
  let g : ℕ → ℕ := fun b ↦
    p ^ ⌈(m : ℝ) - (b : ℝ) * Real.logb (p : ℝ) (q : ℝ)⌉₊ * q ^ b
  have hg_inj : Function.Injective g := fun b₁ b₂ hEq ↦ by
    simpa only [g, factorization_prime_pow_mul hp hq hpq] using
      congrArg (fun n : ℕ ↦ n.factorization q) hEq
  have hsub : (Finset.Icc 1 B).image g ⊆
      Nat.factoredNumbersIcc S (p ^ (m + 1)) \ Nat.factoredNumbersIcc S (p ^ m) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rw [Finset.mem_Icc] at hb
    have hbet := prime_pow_between hp hq hpq hb.1 hb.2
    rw [Finset.mem_sdiff, Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers,
      Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers]
    exact ⟨⟨prime_pow_mul_mem_factoredNumbers hpS hqS hp hq _ b, hbet.2.le⟩,
      fun h ↦ absurd h.2 (not_le.mpr hbet.1)⟩
  have hle_sub : Nat.factoredNumbersIcc S (p ^ m) ⊆ Nat.factoredNumbersIcc S (p ^ (m + 1)) := by
    intro x hx
    rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers] at hx ⊢
    exact ⟨hx.1, hx.2.trans (Nat.pow_le_pow_right hp.pos (Nat.le_succ m))⟩
  have hcard : B ≤ (Nat.factoredNumbersIcc S (p ^ (m + 1))).card -
      (Nat.factoredNumbersIcc S (p ^ m)).card := by
    calc
      B = (Finset.Icc 1 B).card := by simp
      _ = ((Finset.Icc 1 B).image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ (Nat.factoredNumbersIcc S (p ^ (m + 1)) \ Nat.factoredNumbersIcc S (p ^ m)).card :=
        Finset.card_le_card hsub
      _ = (Nat.factoredNumbersIcc S (p ^ (m + 1))).card -
          (Nat.factoredNumbersIcc S (p ^ m)).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hle_sub]
  simpa only [smoothCount_eq_card_factoredNumbersIcc S (Nat.cast_nonneg _),
    Nat.floor_natCast] using hcard

/-- For any finite set `S` of primes with at least two elements, there exists a binary sequence
$(c_k)_{k \ge 1}$ whose reciprocal sum over the increasing enumeration $d^{(S)}_k$ of positive
$S$-smooth numbers converges to a rational number, while $(c_k)_{k \ge 1}$ is not eventually
periodic. -/
theorem exists_nonperiodic_binary_rational_reciprocal_sum {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card) :
    ∃ c : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → c k = 0 ∨ c k = 1) ∧
      Summable (fun k : ℕ ↦ if 1 ≤ k then (c k : ℝ) / (smoothSeq S k : ℝ) else 0) ∧
      (∃ r : ℚ,
        (∑' k : ℕ, if 1 ≤ k then (c k : ℝ) / (smoothSeq S k : ℝ) else 0) = (r : ℝ)) ∧
      ¬ Function.IsEventuallyPeriodicSeq (fun n : ℕ ↦ c (n + 1)) := by
  classical
  obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hS_ne : S.Nonempty := ⟨p, hpS⟩
  have hp : p.Prime := hS p hpS
  have hq : q.Prime := hS q hqS
  let c : ℕ → ℕ := fun k ↦ if ∃ m : ℕ, 1 ≤ m ∧ smoothSeq S k = p ^ m then 1 else 0
  let kOf : ℕ → ℕ := fun m ↦ smoothCount S ((p ^ m : ℕ) : ℝ)
  have hkOf_spec : ∀ m : ℕ, 1 ≤ kOf m ∧ smoothSeq S (kOf m) = p ^ m := fun m ↦ by
    have hmem : p ^ m ∈ Nat.factoredNumbers S := by
      simpa using prime_pow_mul_mem_factoredNumbers hpS hqS hp hq m 0
    exact smoothSeq_smoothCount_of_mem hS hS_ne hmem
  have hkOf_strictMono : StrictMono kOf := by
    intro a b hab
    by_contra hle
    have hle' : kOf b ≤ kOf a := not_lt.mp hle
    have hmono := (strictMonoOn_smoothSeq hS hS_ne).monotoneOn
      (hkOf_spec b).1 (hkOf_spec a).1 hle'
    rw [(hkOf_spec b).2, (hkOf_spec a).2] at hmono
    exact absurd hmono (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt hab))
  let f : ℕ → ℝ := fun k ↦ if 1 ≤ k then (c k : ℝ) / (smoothSeq S k : ℝ) else 0
  let idx : ℕ → ℕ := fun j ↦ kOf (j + 1)
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ hEq
    have := hkOf_strictMono.injective hEq
    omega
  have hf_zero : ∀ k ∉ Set.range idx, f k = 0 := by
    intro k hk_not
    dsimp only [f]
    split_ifs with hk1
    · suffices hc0 : c k = 0 by simp [hc0]
      dsimp only [c]
      rw [ite_eq_right_iff]
      rintro ⟨m, hm1, hm_eq⟩
      exfalso
      refine hk_not ⟨m - 1, ?_⟩
      have hm_succ : m - 1 + 1 = m := by omega
      have hseq_eq : smoothSeq S (idx (m - 1)) = smoothSeq S k := by
        dsimp only [idx]
        rw [(hkOf_spec (m - 1 + 1)).2, hm_succ, hm_eq]
      exact (strictMonoOn_smoothSeq hS hS_ne).injOn (hkOf_spec (m - 1 + 1)).1 hk1 hseq_eq
    · rfl
  have hf_idx : ∀ j : ℕ, f (idx j) = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ j := by
    intro j
    have h1 : 1 ≤ idx j := (hkOf_spec (j + 1)).1
    have h2 : smoothSeq S (idx j) = p ^ (j + 1) := (hkOf_spec (j + 1)).2
    have hc1 : c (idx j) = 1 := by
      dsimp only [c]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨j + 1, by omega, h2⟩ h
    dsimp only [f]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), hc1, h2, Nat.cast_one, Nat.cast_pow, one_div,
      pow_succ', mul_inv, inv_pow]
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  have hgeom : HasSum (f ∘ idx) ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one hpinv_nonneg hpinv_lt).mul_left (p : ℝ)⁻¹
    exact h.congr_fun fun j ↦ hf_idx j
  have hsum : HasSum f ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) :=
    (hidx_inj.hasSum_iff hf_zero).mp hgeom
  refine ⟨c, ?_, hsum.summable, ?_, ?_⟩
  · intro k _
    dsimp only [c]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · refine ⟨(1 : ℚ) / ((p : ℚ) - 1), ?_⟩
    rw [hsum.tsum_eq]
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
    have h1_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      exact hpinv_lt.ne'
    push_cast
    field_simp
  · intro hper
    rw [Function.isEventuallyPeriodicSeq_iff] at hper
    obtain ⟨N, P, hP_pos, hP⟩ := hper
    have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
    have hlogb_pos : 0 < Real.logb (p : ℝ) (q : ℝ) := by
      rw [Real.logb]
      exact div_pos (Real.log_pos hq_gt) (Real.log_pos hp_gt)
    set m : ℕ := max (N + 1) ⌈((P + 1 : ℕ) : ℝ) * Real.logb (p : ℝ) (q : ℝ)⌉₊
    have hm_ge_N : N + 1 ≤ m := le_max_left _ _
    have hm_ge_ceil : ⌈((P + 1 : ℕ) : ℝ) * Real.logb (p : ℝ) (q : ℝ)⌉₊ ≤ m := le_max_right _ _
    have hm_le_k : m ≤ kOf m := hkOf_strictMono.id_le m
    have hkOf_pos : 1 ≤ kOf m := (hkOf_spec m).1
    have hkm_ge : N ≤ kOf m - 1 := by omega
    have hc_km : c (kOf m) = 1 := by
      dsimp only [c]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by omega, (hkOf_spec m).2⟩ h
    have hc_shift : c (kOf m + P) = 1 := by
      have hstep := hP (kOf m - 1) hkm_ge
      have hidx1 : kOf m - 1 + P + 1 = kOf m + P := by omega
      have hidx2 : kOf m - 1 + 1 = kOf m := by omega
      rw [hidx1, hidx2, hc_km] at hstep
      exact hstep
    have hex : ∃ j : ℕ, 1 ≤ j ∧ smoothSeq S (kOf m + P) = p ^ j := by
      by_contra hnot
      have hc0 : c (kOf m + P) = 0 := by
        dsimp only [c]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      omega
    obtain ⟨j, _, hj_eq⟩ := hex
    have hlt_pow : p ^ m < p ^ j := by
      rw [← (hkOf_spec m).2, ← hj_eq]
      exact strictMonoOn_smoothSeq hS hS_ne hkOf_pos (by omega : 1 ≤ kOf m + P) (by omega)
    have hm_lt_j : m < j := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_pow
    have hpow_le : smoothSeq S (kOf (m + 1)) ≤ smoothSeq S (kOf m + P) := by
      rw [(hkOf_spec (m + 1)).2, hj_eq]
      exact Nat.pow_le_pow_right hp.pos hm_lt_j
    have hkm1_le : kOf (m + 1) ≤ kOf m + P := by
      by_contra hgt
      have hlt_seq := strictMonoOn_smoothSeq hS hS_ne (by omega : 1 ≤ kOf m + P)
        (hkOf_spec (m + 1)).1 (not_le.mp hgt)
      exact absurd hpow_le (not_le.mpr hlt_seq)
    have hP_le_floor : P + 1 ≤ ⌊(m : ℝ) / Real.logb (p : ℝ) (q : ℝ)⌋₊ := by
      have h1 : ((P + 1 : ℕ) : ℝ) * Real.logb (p : ℝ) (q : ℝ) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hm_ge_ceil)
      exact Nat.le_floor ((le_div_iff₀ hlogb_pos).mpr h1)
    have hgap := smoothCount_prime_pow_gap hS hpS hqS hpq m
    change ⌊(m : ℝ) / Real.logb (p : ℝ) (q : ℝ)⌋₊ ≤ kOf (m + 1) - kOf m at hgap
    omega

end Papers.arxiv_2604_15515
