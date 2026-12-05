module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues

/-!
# Certified Prime-Reciprocal-Power Tail Enclosures for $p > 73$

Formalizes the prime-reciprocal-power tail series $S_k = \sum_{p > 73} p^{-2k}$ and derives
high-precision certified rational enclosures for $S_1$, $S_2$, and $S_3$ from the Euler products for
$\zeta(2) = \pi^2 / 6$, $\zeta(4) = \pi^4 / 90$, and $\zeta(6) = \pi^6 / 945$, supporting the
rigorous numerical evaluation of $c_{\mathrm{dead}}(b)$ in Evan Chen et al., *Dead ends in
square-free digit walks* (`arXiv:2602.05095v2`, `main.tex`,
Section 4.2).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `primeEvenPowTail73`, `primeEvenPowTail73_def`, `primeEvenPowTail73_zero`,
  `summable_primeEvenPowTail73`, `primeEvenPowTail73_nonneg`, `primeEvenPowTail73_le`:
  the prime-reciprocal-power tail series $S_k = \sum_{p > 73} p^{-2k}$ and its elementary
  telescoping upper bound $\frac{1}{(2k - 1) \cdot 73^{2k - 1}}$ for $k \ge 1$.
- `primeEvenPowTail73_three_bounds`, `primeEvenPowTail73_three_tight_bounds`,
  `primeEvenPowTail73_two_bounds`, `primeEvenPowTail73_one_bounds`:
  certified rational enclosures for $S_3$, $S_2$, and $S_1$.

## Source correspondence

- `main.tex` (`arXiv:2602.05095v2`), Section 4.2 (lines 969–984):
  logarithmic prime-power series expansion and prime-reciprocal-power tail estimates for computing
  $c_{\mathrm{dead}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_05095

open Filter Finset
open scoped Topology

/-! ### Section 2: Certified Prime-Reciprocal-Power Tail Enclosures for $p > 73$ -/

/-- The prime-reciprocal-power tail series
$$S_k := \sum_{p > 73} \frac{1}{p^{2k}}$$
indexed unconditionally over `Nat.Primes` (evaluating to `0` at `k = 0`). -/
noncomputable def primeEvenPowTail73 (k : ℕ) : ℝ :=
  ∑' p : Nat.Primes, if 73 < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0

/-- Definitional unfolding for `primeEvenPowTail73`. -/
theorem primeEvenPowTail73_def (k : ℕ) :
    primeEvenPowTail73 k =
      ∑' p : Nat.Primes, if 73 < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0 :=
  rfl

/-- At $k = 0$, the prime-reciprocal-power tail `primeEvenPowTail73 0` vanishes by non-summability
of the indicator of infinitely many primes $p > 73$. -/
@[simp, grind =]
theorem primeEvenPowTail73_zero : primeEvenPowTail73 0 = 0 := by
  rw [primeEvenPowTail73_def, tsum_eq_zero_of_not_summable]
  intro hsum
  have hite :
      Summable (fun n : ℕ ↦
        if n.Prime then (if 73 < n then (1 : ℝ) / (n : ℝ) ^ (2 * 0) else 0) else 0) :=
    (Nat.Primes.summable_iff_summable_ite
      (fun n : ℕ ↦ if 73 < n then (1 : ℝ) / (n : ℝ) ^ (2 * 0) else 0)).mp hsum
  have hzero := hite.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero (1 / 2) (by norm_num)
  obtain ⟨r, hr_le, hr_prime⟩ := Nat.exists_infinite_primes (max 74 N)
  have hlt := hN r (le_of_max_le_right hr_le)
  have hr_gt : 73 < r := by omega
  simp only [hr_prime, hr_gt, ↓reduceIte, mul_zero, pow_zero, div_one, Real.dist_eq, sub_zero,
    abs_one] at hlt
  linarith

private lemma summable_prime_even_pow {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ (2 * k)) := by
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  exact (hs.comp_injective Nat.Primes.coe_nat_injective).congr fun _ ↦ rfl

private lemma summable_prime_tail_after (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : Nat.Primes ↦ if M < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0) := by
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (summable_prime_even_pow hk)
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · positivity

/-- For every $k \ge 1$, the prime-reciprocal-power tail series defining `primeEvenPowTail73 k`
is summable. -/
theorem summable_primeEvenPowTail73 {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun p : Nat.Primes ↦ if 73 < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0) :=
  summable_prime_tail_after 73 hk

/-- For every $k \in \mathbb{N}$, `primeEvenPowTail73 k` is nonnegative. -/
theorem primeEvenPowTail73_nonneg (k : ℕ) : 0 ≤ primeEvenPowTail73 k := by
  rw [primeEvenPowTail73_def]
  refine tsum_nonneg fun p ↦ ?_
  split_ifs <;> positivity

private lemma sub_pow_ge_mul_pow_pred {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    (d : ℝ) * a ^ (d - 1) ≤ (a + 1) ^ d - a ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ m =>
      have hm_le : a ^ (m + 1) ≤ (a + 1) ^ (m + 1) :=
        pow_le_pow_left₀ ha (by linarith) (m + 1)
      have hmul : a * ((m + 1 : ℝ) * a ^ m) ≤ a * ((a + 1) ^ (m + 1) - a ^ (m + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        simpa using ih
      have hdecomp :
          (a + 1) ^ (m + 2) - a ^ (m + 2) =
            a * ((a + 1) ^ (m + 1) - a ^ (m + 1)) + (a + 1) ^ (m + 1) := by
        ring
      have hlhs :
          ((m + 1 + 1 : ℕ) : ℝ) * a ^ (m + 1) =
            a * ((m + 1 : ℝ) * a ^ m) + a ^ (m + 1) := by
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      linarith

private lemma one_div_pow_le_telescope {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) :
    1 / (m : ℝ) ^ (d + 1) ≤
      (1 / (d : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) ^ d - 1 / (m : ℝ) ^ d) := by
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  have hm_eq : (m : ℝ) = a + 1 := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1]
    push_cast
    rfl
  have ha_pos : 0 < a := by
    have : 1 ≤ m - 1 := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hm_eq]
  have hpow : (d : ℝ) * a ^ (d - 1) ≤ (a + 1) ^ d - a ^ d :=
    sub_pow_ge_mul_pow_pred ha_pos.le d
  have hpow' : (d : ℝ) * a ^ d ≤ a * ((a + 1) ^ d - a ^ d) := by
    have hexp : a * ((d : ℝ) * a ^ (d - 1)) = (d : ℝ) * a ^ d := by
      calc a * ((d : ℝ) * a ^ (d - 1))
        _ = (d : ℝ) * (a * a ^ (d - 1)) := by ring
        _ = (d : ℝ) * a ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
    linarith [mul_le_mul_of_nonneg_left hpow ha_pos.le]
  have hstep : (d : ℝ) * a ^ d ≤ (a + 1) * ((a + 1) ^ d - a ^ d) := by
    have hdiff_nonneg : 0 ≤ (a + 1) ^ d - a ^ d :=
      sub_nonneg.mpr (pow_le_pow_left₀ ha_pos.le (by linarith) d)
    nlinarith
  have hrhs :
      (1 / (d : ℝ)) * (1 / a ^ d - 1 / (a + 1) ^ d) =
        ((a + 1) ^ d - a ^ d) / ((d : ℝ) * (a ^ d * (a + 1) ^ d)) := by
    field_simp [ha_pos.ne', hd_pos.ne', (show (0 : ℝ) < a + 1 by positivity).ne']
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * ((d : ℝ) * (a ^ d * (a + 1) ^ d))
    _ = ((d : ℝ) * a ^ d) * (a + 1) ^ d := by ring
    _ ≤ ((a + 1) * ((a + 1) ^ d - a ^ d)) * (a + 1) ^ d := by gcongr
    _ = ((a + 1) ^ d - a ^ d) * (a + 1) ^ (d + 1) := by ring

private lemma tsum_prime_tail_after_le {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    (∑' p : Nat.Primes, if M < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0) ≤
      1 / ((2 * k - 1 : ℝ) * (M : ℝ) ^ (2 * k - 1)) := by
  set d : ℕ := 2 * k - 1
  have hd : 1 ≤ d := by omega
  have h2k : 2 * k = d + 1 := by omega
  have hd_cast : (d : ℝ) = 2 * k - 1 := by
    have : (d : ℝ) + 1 = 2 * k := by exact_mod_cast h2k.symm
    linarith
  have hnat_sum : Summable (fun n : ℕ ↦ if M < n then 1 / (n : ℝ) ^ (2 * k) else 0) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      (Real.summable_one_div_nat_pow (p := 2 * k) |>.mpr (by omega))
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  have hle_nat :
      (∑' p : Nat.Primes, if M < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0) ≤
        ∑' n : ℕ, if M < n then 1 / (n : ℝ) ^ (2 * k) else 0 := by
    rw [Nat.Primes.tsum_eq_tsum_ite
      (fun n : ℕ ↦ if M < n then 1 / (n : ℝ) ^ (2 * k) else 0)]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ hnat_sum
    · split_ifs
      · exact le_rfl
      · positivity
      · positivity
      · exact le_rfl
    · exact (Nat.Primes.summable_iff_summable_ite _).mp (summable_prime_tail_after M hk)
  have hshift :
      (∑' n : ℕ, if M < n then 1 / (n : ℝ) ^ (2 * k) else 0) =
        ∑' j : ℕ, 1 / ((j + (M + 1) : ℕ) : ℝ) ^ (d + 1) := by
    rw [← Summable.sum_add_tsum_nat_add (M + 1) hnat_sum]
    have hinit : (∑ i ∈ range (M + 1), if M < i then 1 / (i : ℝ) ^ (2 * k) else 0) = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      rw [mem_range] at hi
      rw [ite_eq_right (by omega)]
    rw [hinit, zero_add]
    refine tsum_congr fun j ↦ ?_
    rw [ite_eq_left (by omega), h2k]
  have hbound_nat :
      (∑' j : ℕ, 1 / ((j + (M + 1) : ℕ) : ℝ) ^ (d + 1)) ≤
        1 / ((d : ℝ) * (M : ℝ) ^ d) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    calc (∑ j ∈ range N, 1 / ((j + (M + 1) : ℕ) : ℝ) ^ (d + 1))
      _ ≤ ∑ j ∈ range N,
          (1 / (d : ℝ)) *
            (1 / ((j + M : ℕ) : ℝ) ^ d - 1 / ((j + 1 + M : ℕ) : ℝ) ^ d) := by
        refine sum_le_sum fun j _ ↦ ?_
        have h1 := one_div_pow_le_telescope (m := j + (M + 1)) (d := d) (by omega) hd
        have hm1 : j + (M + 1) - 1 = j + M := by omega
        have hm2 : j + (M + 1) = j + 1 + M := by omega
        rw [hm1] at h1
        nth_rw 2 [hm2] at h1
        exact h1
      _ = (1 / (d : ℝ)) * (1 / (M : ℝ) ^ d - 1 / ((N + M : ℕ) : ℝ) ^ d) := by
        rw [← mul_sum, sum_range_sub' (fun j ↦ 1 / ((j + M : ℕ) : ℝ) ^ d) N]
        simp
      _ ≤ (1 / (d : ℝ)) * (1 / (M : ℝ) ^ d) := by
        gcongr
        have : 0 ≤ 1 / ((N + M : ℕ) : ℝ) ^ d := by positivity
        linarith
      _ = 1 / ((d : ℝ) * (M : ℝ) ^ d) := by ring
  rw [← hd_cast]
  exact hle_nat.trans (hshift.trans_le hbound_nat)

/-- Elementary telescoping upper bound for the prime-reciprocal-power tail series:
for every $k \ge 1$,
$$\sum_{p > 73} \frac{1}{p^{2k}} \le \frac{1}{(2k - 1) \cdot 73^{2k - 1}}.$$ -/
theorem primeEvenPowTail73_le {k : ℕ} (hk : 1 ≤ k) :
    primeEvenPowTail73 k ≤ 1 / ((2 * k - 1 : ℝ) * (73 : ℝ) ^ (2 * k - 1)) := by
  rw [primeEvenPowTail73_def]
  exact tsum_prime_tail_after_le (by decide) hk

private lemma primeEvenPowTail73_split {M : ℕ} (hM : 73 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    primeEvenPowTail73 k =
      (∑ p ∈ (Ioc 73 M).filter Nat.Prime, 1 / (p : ℝ) ^ (2 * k)) +
        ∑' p : Nat.Primes, if M < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * k) else 0 := by
  let f : ℕ → ℝ := fun n ↦
    if n.Prime then (if 73 < n ∧ n ≤ M then 1 / (n : ℝ) ^ (2 * k) else 0) else 0
  let g : ℕ → ℝ := fun n ↦
    if n.Prime then (if M < n then 1 / (n : ℝ) ^ (2 * k) else 0) else 0
  have hf_eq : ∀ n ∉ (Ioc 73 M).filter Nat.Prime, f n = 0 := by
    intro n hn
    dsimp [f]
    split_ifs with hp hrange
    · exfalso
      exact hn (mem_filter.mpr ⟨mem_Ioc.mpr hrange, hp⟩)
    · rfl
    · rfl
  have hf_sum : Summable f := summable_of_ne_finset_zero hf_eq
  have hg_sum : Summable g :=
    (Nat.Primes.summable_iff_summable_ite
      (fun n : ℕ ↦ if M < n then 1 / (n : ℝ) ^ (2 * k) else 0)).mp
      (summable_prime_tail_after M hk)
  rw [primeEvenPowTail73_def,
    Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ if 73 < n then 1 / (n : ℝ) ^ (2 * k) else 0),
    Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ if M < n then 1 / (n : ℝ) ^ (2 * k) else 0)]
  have hfg :
      ∀ n : ℕ,
        (if n.Prime then (if 73 < n then 1 / (n : ℝ) ^ (2 * k) else 0) else 0) = f n + g n := by
    intro n
    dsimp [f, g]
    by_cases hp : n.Prime
    · by_cases h1 : 73 < n
      · by_cases h2 : n ≤ M
        · have hnot : ¬ M < n := by omega
          simp [hp, h1, h2, hnot]
        · have hgt : M < n := by omega
          simp [hp, h1, h2, hgt]
      · have hnot : ¬ M < n := by omega
        simp [hp, h1, hnot]
    · simp [hp]
  rw [tsum_congr hfg, hf_sum.tsum_add hg_sum, tsum_eq_sum hf_eq]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  have hp := (mem_filter.mp hn).2
  have hrange := mem_Ioc.mp (mem_filter.mp hn).1
  dsimp [f]
  simp [hp, hrange.1, hrange.2]

/-- Certified rational enclosure for the sixth-power prime tail $S_3 = \sum_{p > 73} p^{-6}$
obtained by summing the four primes in $(73, 97]$ and bounding the remainder over $p > 97$ by
$\frac{1}{5 \cdot 97^5}$. -/
theorem primeEvenPowTail73_three_bounds :
    (1 : ℝ) / 79 ^ 6 + 1 / 83 ^ 6 + 1 / 89 ^ 6 + 1 / 97 ^ 6 ≤ primeEvenPowTail73 3 ∧
      primeEvenPowTail73 3 ≤
        (1 : ℝ) / 79 ^ 6 + 1 / 83 ^ 6 + 1 / 89 ^ 6 + 1 / 97 ^ 6 + 1 / (5 * 97 ^ 5) := by
  have hsplit := primeEvenPowTail73_split (M := 97) (by decide) (k := 3) (by decide)
  have hfin : (Ioc 73 97).filter Nat.Prime = ({79, 83, 89, 97} : Finset ℕ) := by decide
  rw [hfin] at hsplit
  have hsum4 :
      (∑ p ∈ ({79, 83, 89, 97} : Finset ℕ), 1 / (p : ℝ) ^ (2 * 3)) =
        (1 : ℝ) / 79 ^ 6 + 1 / 83 ^ 6 + 1 / 89 ^ 6 + 1 / 97 ^ 6 := by
    norm_num
  rw [hsum4] at hsplit
  have hrem_nonneg :
      0 ≤ ∑' p : Nat.Primes, if 97 < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * 3) else 0 := by
    refine tsum_nonneg fun p ↦ ?_
    split_ifs <;> positivity
  have hrem_le :
      (∑' p : Nat.Primes, if 97 < (p : ℕ) then 1 / ((p : ℕ) : ℝ) ^ (2 * 3) else 0) ≤
        1 / (5 * 97 ^ 5) := by
    have h := tsum_prime_tail_after_le (M := 97) (by decide) (k := 3) (by decide)
    norm_num at h ⊢
    exact h
  constructor <;> linarith

/-! ### Euler Product Log-Tail Expansion for $\zeta(2)$ and $\zeta(4)$ -/

private noncomputable def natRecipEvenPowHom (m : ℕ) (hm : 1 ≤ m) : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ) ^ (2 * m)
  map_zero' := by simp [show 2 * m ≠ 0 by omega]
  map_one' := by simp
  map_mul' a b := by
    push_cast
    rw [mul_pow, one_div_mul_one_div]

private lemma tprod_prime_one_sub_inv_even_pow {m : ℕ} (hm : 1 ≤ m) :
    ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m))⁻¹ =
      ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) := by
  have hsum : Summable (fun n : ℕ ↦ ‖natRecipEvenPowHom m hm n‖) := by
    have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * m)) :=
      Real.summable_one_div_nat_pow (p := 2 * m) |>.mpr (by omega)
    refine hs.congr fun n ↦ ?_
    change 1 / (n : ℝ) ^ (2 * m) = ‖1 / (n : ℝ) ^ (2 * m)‖
    exact (Real.norm_of_nonneg (by positivity)).symm
  simpa [natRecipEvenPowHom] using
    EulerProduct.eulerProduct_completely_multiplicative_tprod (f := natRecipEvenPowHom m hm) hsum

private def primesLe73 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}

private lemma filter_prime_Iic_73_eq :
    (Iic 73).filter Nat.Prime = primesLe73 := by
  decide

private lemma log_zeta_mul_prod_primesLe73_eq_tsum {m : ℕ} (hm : 1 ≤ m) :
    Real.log
        ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) *
          ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * m))) =
      ∑' j : ℕ, primeEvenPowTail73 (m * (j + 1)) / ((j : ℝ) + 1) := by
  have hp_lt_one : ∀ p : Nat.Primes, 1 / ((p : ℕ) : ℝ) ^ (2 * m) < 1 := by
    intro p
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hpow : (2 : ℝ) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (2 * m) := by
      calc (2 : ℝ) ^ 2
        _ ≤ ((p : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
        _ ≤ ((p : ℕ) : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [div_lt_one (by positivity)]
    linarith
  have hlog_sum_all :
      Summable (fun p : Nat.Primes ↦ -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m))) := by
    have hneg : Summable (fun p : Nat.Primes ↦ -(1 / ((p : ℕ) : ℝ) ^ (2 * m))) :=
      (summable_prime_even_pow hm).neg
    simpa [sub_eq_add_neg] using (Real.summable_log_one_add_of_summable hneg).neg
  let g_all : ℕ → ℝ := fun n ↦
    if n.Prime then -Real.log (1 - 1 / (n : ℝ) ^ (2 * m)) else 0
  let g_le : ℕ → ℝ := fun n ↦
    if n.Prime then (if n ≤ 73 then -Real.log (1 - 1 / (n : ℝ) ^ (2 * m)) else 0) else 0
  let g_gt : ℕ → ℝ := fun n ↦
    if n.Prime then (if 73 < n then -Real.log (1 - 1 / (n : ℝ) ^ (2 * m)) else 0) else 0
  have hg_all_sum : Summable g_all :=
    (Nat.Primes.summable_iff_summable_ite _).mp hlog_sum_all
  have hg_le_zero : ∀ n ∉ primesLe73, g_le n = 0 := by
    intro n hn
    rw [← filter_prime_Iic_73_eq] at hn
    dsimp [g_le]
    split_ifs with hp h73
    · exfalso
      exact hn (mem_filter.mpr ⟨mem_Iic.mpr h73, hp⟩)
    · rfl
    · rfl
  have hg_le_sum : Summable g_le := summable_of_ne_finset_zero hg_le_zero
  have hg_gt_sum : Summable g_gt := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hg_all_sum
    · dsimp [g_gt]
      split_ifs with hp h73
      · have h1 : 1 / (n : ℝ) ^ (2 * m) < 1 := hp_lt_one ⟨n, hp⟩
        have hpos : 0 ≤ 1 / (n : ℝ) ^ (2 * m) := by positivity
        exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      · exact le_rfl
      · exact le_rfl
    · dsimp [g_gt, g_all]
      split_ifs with hp h73
      · exact le_rfl
      · have h1 : 1 / (n : ℝ) ^ (2 * m) < 1 := hp_lt_one ⟨n, hp⟩
        have hpos : 0 ≤ 1 / (n : ℝ) ^ (2 * m) := by positivity
        exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      · exact le_rfl
  have hsplit_g : ∀ n : ℕ, g_all n = g_le n + g_gt n := by
    intro n
    dsimp [g_all, g_le, g_gt]
    by_cases hp : n.Prime
    · by_cases h73 : n ≤ 73
      · have hnot : ¬ 73 < n := by omega
        simp [hp, h73, hnot]
      · have hgt : 73 < n := by omega
        simp [hp, h73, hgt]
    · simp [hp]
  have hexp_zeta :
      Real.exp (∑' p : Nat.Primes, -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m))) =
        ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) := by
    have hlog_inv :
        (fun p : Nat.Primes ↦ -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m))) =
          fun p : Nat.Primes ↦ Real.log ((1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m))⁻¹) := by
      ext p
      rw [Real.log_inv]
    rw [hlog_inv, Real.rexp_tsum_eq_tprod]
    · exact tprod_prime_one_sub_inv_even_pow hm
    · intro p
      have := hp_lt_one p
      exact inv_pos.mpr (by linarith)
    · rwa [← hlog_inv]
  have hzeta_pos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) := by
    rw [← hexp_zeta]
    exact Real.exp_pos _
  have hlog_zeta :
      Real.log (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) = ∑' n : ℕ, g_all n := by
    rw [← hexp_zeta, Real.log_exp,
      Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ -Real.log (1 - 1 / (n : ℝ) ^ (2 * m)))]
  have hprod_pos : ∀ p ∈ primesLe73, 0 < 1 - 1 / (p : ℝ) ^ (2 * m) := by
    intro p hp
    rw [← filter_prime_Iic_73_eq, mem_filter] at hp
    have h1 : 1 / (p : ℝ) ^ (2 * m) < 1 := hp_lt_one ⟨p, hp.2⟩
    linarith
  have hprod_all_pos : 0 < ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * m)) :=
    prod_pos hprod_pos
  have hlog_prod :
      Real.log (∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * m))) = -∑' n : ℕ, g_le n := by
    rw [tsum_eq_sum hg_le_zero, Real.log_prod fun p hp ↦ (hprod_pos p hp).ne', ← sum_neg_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← filter_prime_Iic_73_eq, mem_filter, mem_Iic] at hp
    dsimp [g_le]
    simp [hp.1, hp.2]
  have hlhs_eq :
      Real.log
          ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) *
            ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * m))) =
        ∑' p : Nat.Primes,
          if 73 < (p : ℕ) then -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m)) else 0 := by
    rw [Real.log_mul hzeta_pos.ne' hprod_all_pos.ne', hlog_zeta, hlog_prod,
      tsum_congr hsplit_g, hg_le_sum.tsum_add hg_gt_sum,
      Nat.Primes.tsum_eq_tsum_ite
        (fun n : ℕ ↦ if 73 < n then -Real.log (1 - 1 / (n : ℝ) ^ (2 * m)) else 0)]
    change (∑' n : ℕ, g_le n) + (∑' n : ℕ, g_gt n) + -∑' n : ℕ, g_le n = ∑' n : ℕ, g_gt n
    ring
  rw [hlhs_eq]
  let F : Nat.Primes → ℕ → ℝ := fun p j ↦
    if 73 < (p : ℕ) then (1 / ((p : ℕ) : ℝ) ^ (2 * (m * (j + 1)))) / ((j : ℝ) + 1) else 0
  have hF_nonneg : 0 ≤ Function.uncurry F := by
    rintro ⟨p, j⟩
    dsimp [Function.uncurry, F]
    split_ifs <;> positivity
  have hF_p :
      ∀ p : Nat.Primes,
        HasSum (fun j : ℕ ↦ F p j)
          (if 73 < (p : ℕ) then -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m)) else 0) := by
    intro p
    dsimp [F]
    by_cases hp73 : 73 < (p : ℕ)
    · simp only [hp73, ↓reduceIte]
      have hx : |1 / ((p : ℕ) : ℝ) ^ (2 * m)| < 1 := by
        rw [abs_of_pos (by positivity)]
        exact hp_lt_one p
      refine (Real.hasSum_pow_div_log_of_abs_lt_one hx).congr_fun fun j ↦ ?_
      rw [one_div_pow, ← pow_mul, mul_assoc]
    · simp only [hp73, ↓reduceIte]
      exact hasSum_zero
  have hF_j_sum : ∀ j : ℕ, Summable (fun p : Nat.Primes ↦ F p j) := by
    intro j
    have hs := summable_primeEvenPowTail73 (k := m * (j + 1)) (by nlinarith)
    refine (hs.div_const ((j : ℝ) + 1)).congr fun p ↦ ?_
    dsimp [F]
    split_ifs <;> simp
  have hF_j_tsum :
      ∀ j : ℕ, (∑' p : Nat.Primes, F p j) = primeEvenPowTail73 (m * (j + 1)) / ((j : ℝ) + 1) := by
    intro j
    rw [primeEvenPowTail73_def, ← tsum_div_const]
    refine tsum_congr fun p ↦ ?_
    dsimp [F]
    split_ifs <;> simp
  have hF_uncurry : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg hF_nonneg).mpr ⟨fun p ↦ (hF_p p).summable, ?_⟩
    have hsum_tail_log :
        Summable (fun p : Nat.Primes ↦
          if 73 < (p : ℕ) then -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m)) else 0) :=
      (Nat.Primes.summable_iff_summable_ite _).mpr hg_gt_sum
    exact hsum_tail_log.congr fun p ↦ ((hF_p p).tsum_eq).symm
  have hcomm :=
    hF_uncurry.tsum_comm' (fun p ↦ (hF_p p).summable) hF_j_sum
  calc
    (∑' p : Nat.Primes,
        if 73 < (p : ℕ) then -Real.log (1 - 1 / ((p : ℕ) : ℝ) ^ (2 * m)) else 0)
      = ∑' p : Nat.Primes, ∑' j : ℕ, F p j := tsum_congr fun p ↦ ((hF_p p).tsum_eq).symm
    _ = ∑' j : ℕ, ∑' p : Nat.Primes, F p j := hcomm.symm
    _ = ∑' j : ℕ, primeEvenPowTail73 (m * (j + 1)) / ((j : ℝ) + 1) := tsum_congr hF_j_tsum

private lemma prod_primesLe73_split (f : ℕ → ℝ) :
    ∏ p ∈ primesLe73, f p =
      (f 2 * f 3 * f 5 * f 7 * f 11) *
      (f 13 * f 17 * f 19 * f 23 * f 29) *
      (f 31 * f 37 * f 41 * f 43 * f 47) *
      (f 53 * f 59 * f 61 * f 67 * f 71 * f 73) := by
  set p1 : Finset ℕ := {2, 3, 5, 7, 11}
  set p2 : Finset ℕ := {13, 17, 19, 23, 29}
  set p3 : Finset ℕ := {31, 37, 41, 43, 47}
  set p4 : Finset ℕ := {53, 59, 61, 67, 71, 73}
  have hu : primesLe73 = p1 ∪ p2 ∪ p3 ∪ p4 := by decide
  have hd12 : Disjoint p1 p2 := by decide
  have hd123 : Disjoint (p1 ∪ p2) p3 := by decide
  have hd1234 : Disjoint (p1 ∪ p2 ∪ p3) p4 := by decide
  rw [hu, prod_union hd1234, prod_union hd123, prod_union hd12]
  have hp1 : ∏ p ∈ p1, f p = f 2 * f 3 * f 5 * f 7 * f 11 := by
    dsimp [p1]
    repeat rw [prod_insert (by decide)]
    rw [prod_singleton]
    ring
  have hp2 : ∏ p ∈ p2, f p = f 13 * f 17 * f 19 * f 23 * f 29 := by
    dsimp [p2]
    repeat rw [prod_insert (by decide)]
    rw [prod_singleton]
    ring
  have hp3 : ∏ p ∈ p3, f p = f 31 * f 37 * f 41 * f 43 * f 47 := by
    dsimp [p3]
    repeat rw [prod_insert (by decide)]
    rw [prod_singleton]
    ring
  have hp4 : ∏ p ∈ p4, f p = f 53 * f 59 * f 61 * f 67 * f 71 * f 73 := by
    dsimp [p4]
    repeat rw [prod_insert (by decide)]
    rw [prod_singleton]
    ring
  rw [hp1, hp2, hp3, hp4]

private lemma pi_sq_bounds_18 :
    (9869604401089358615 : ℝ) / 10 ^ 18 < Real.pi ^ 2 ∧
      Real.pi ^ 2 < (9869604401089358623 : ℝ) / 10 ^ 18 := by
  have hlo : (3141592653589793238 : ℝ) / 10 ^ 18 < Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hhi : Real.pi < (3141592653589793239 : ℝ) / 10 ^ 18 := by
    have h := Real.pi_lt_d20
    linarith
  constructor
  · calc (9869604401089358615 : ℝ) / 10 ^ 18
      _ < ((3141592653589793238 : ℝ) / 10 ^ 18) ^ 2 := by norm_num
      _ < Real.pi ^ 2 := by gcongr
  · calc Real.pi ^ 2
      _ < ((3141592653589793239 : ℝ) / 10 ^ 18) ^ 2 := by
        have := Real.pi_pos.le
        gcongr
      _ < (9869604401089358623 : ℝ) / 10 ^ 18 := by norm_num

private lemma log_bounds_of_gt_one {Z : ℝ} (hZ : 1 < Z) (n : ℕ) :
    2 * (∑ i ∈ range n, ((Z - 1) / (Z + 1)) ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log Z ∧
      Real.log Z ≤
        2 * ((∑ i ∈ range n, ((Z - 1) / (Z + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
          ((Z - 1) / (Z + 1)) ^ (2 * n + 1) / (1 - ((Z - 1) / (Z + 1)) ^ 2)) := by
  set y : ℝ := (Z - 1) / (Z + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hZ_eq : (1 + y) / (1 - y) = Z := by
    have hZ1 : Z + 1 ≠ 0 := by linarith
    have h1y : 1 - y = 2 / (Z + 1) := by
      dsimp [y]
      field_simp [hZ1]
      ring
    have h1py : 1 + y = 2 * Z / (Z + 1) := by
      dsimp [y]
      field_simp [hZ1]
      ring
    rw [h1py, h1y]
    field_simp [hZ1]
  have hlo := Real.sum_range_le_log_div hy0 hy1 n
  have hhi := Real.log_div_le_sum_range_add hy0 hy1 n
  rw [hZ_eq] at hlo hhi
  constructor <;> linarith

private lemma cayley_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (a - 1) / (a + 1) < (b - 1) / (b + 1) := by
  have hb : 0 < b := ha.trans hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma summable_primeEvenPowTail73_div (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun j : ℕ ↦ primeEvenPowTail73 (m * (j + 1)) / ((j : ℝ) + 1)) := by
  have hdom : Summable (fun j : ℕ ↦ (1 / (73 : ℝ) ^ (2 * m)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) < (73 : ℝ) ^ 2 := by norm_num
      exact this.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hdom
  · have := primeEvenPowTail73_nonneg (m * (j + 1))
    positivity
  · have hk1 : 1 ≤ m * (j + 1) := by nlinarith
    have hle := primeEvenPowTail73_le (k := m * (j + 1)) hk1
    have hdiv :
        primeEvenPowTail73 (m * (j + 1)) / ((j : ℝ) + 1) ≤ primeEvenPowTail73 (m * (j + 1)) :=
      div_le_self (primeEvenPowTail73_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    refine hdiv.trans (hle.trans ?_)
    have hcoef : (1 : ℝ) ≤ 2 * ((m * (j + 1) : ℕ) : ℝ) - 1 := by
      have hc : (1 : ℝ) ≤ ((m * (j + 1) : ℕ) : ℝ) := by exact_mod_cast hk1
      linarith
    have hexp : 2 * m * j ≤ 2 * (m * (j + 1)) - 1 := by
      have : 2 * m * j + 2 * m = 2 * (m * (j + 1)) := by ring
      omega
    have hpow :
        ((73 : ℝ) ^ (2 * m)) ^ j ≤
          (2 * ((m * (j + 1) : ℕ) : ℝ) - 1) * (73 : ℝ) ^ (2 * (m * (j + 1)) - 1) := by
      rw [← pow_mul]
      calc (73 : ℝ) ^ (2 * m * j)
        _ = 1 * (73 : ℝ) ^ (2 * m * j) := (one_mul _).symm
        _ ≤ (2 * ((m * (j + 1) : ℕ) : ℝ) - 1) * (73 : ℝ) ^ (2 * (m * (j + 1)) - 1) :=
          mul_le_mul hcoef (pow_le_pow_right₀ (by norm_num) hexp) (by positivity) (by linarith)
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow

private lemma tail_sum_from_two_le (m : ℕ) (hm : 1 ≤ m) :
    (∑' i : ℕ, primeEvenPowTail73 (m * (i + 2)) / ((i : ℝ) + 2)) ≤
      (1 / ((4 * m - 1 : ℕ) * 2 : ℝ)) * (1 / (73 : ℝ) ^ (4 * m - 1)) /
        (1 - 1 / (73 : ℝ) ^ (2 * m)) := by
  have hsum := summable_primeEvenPowTail73_div m hm
  set C : ℝ := (1 / ((4 * m - 1 : ℕ) * 2 : ℝ)) * (1 / (73 : ℝ) ^ (4 * m - 1))
  have hr_lt : 1 / (73 : ℝ) ^ (2 * m) < 1 := by
    rw [div_lt_one (by positivity)]
    have h2 : (1 : ℝ) < (73 : ℝ) ^ 2 := by norm_num
    exact h2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hgeom :
      HasSum (fun i : ℕ ↦ C * (1 / (73 : ℝ) ^ (2 * m)) ^ i)
        (C / (1 - 1 / (73 : ℝ) ^ (2 * m))) := by
    rw [div_eq_mul_inv C]
    exact (hasSum_geometric_of_lt_one (by positivity) hr_lt).mul_left C
  rw [← hgeom.tsum_eq]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ hgeom.summable
  · have hle := primeEvenPowTail73_le (k := m * (i + 2)) (by nlinarith)
    have hdiv :
        primeEvenPowTail73 (m * (i + 2)) / ((i : ℝ) + 2) ≤
          primeEvenPowTail73 (m * (i + 2)) / 2 :=
      div_le_div_of_nonneg_left (primeEvenPowTail73_nonneg _) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) i])
    refine hdiv.trans ?_
    have h4m_pos : 0 < ((4 * m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 4 * m - 1 by omega)
    have hcoef : ((4 * m - 1 : ℕ) : ℝ) ≤ 2 * ((m * (i + 2) : ℕ) : ℝ) - 1 := by
      have hc : 2 * m ≤ m * (i + 2) := by nlinarith
      have hcr : (2 * m : ℝ) ≤ ((m * (i + 2) : ℕ) : ℝ) := by exact_mod_cast hc
      have hsub : ((4 * m - 1 : ℕ) : ℝ) + 1 = 4 * (m : ℝ) := by
        exact_mod_cast (show (4 * m - 1) + 1 = 4 * m by omega)
      linarith
    have hexp : 2 * (m * (i + 2)) - 1 = (4 * m - 1) + 2 * m * i := by
      have : 2 * (m * (i + 2)) = 4 * m + 2 * m * i := by ring
      omega
    have hden :
        ((4 * m - 1 : ℕ) * 2 : ℝ) * (73 : ℝ) ^ ((4 * m - 1) + 2 * m * i) ≤
          2 * ((2 * ((m * (i + 2) : ℕ) : ℝ) - 1) * (73 : ℝ) ^ (2 * (m * (i + 2)) - 1)) := by
      rw [hexp]
      have hp : 0 ≤ (73 : ℝ) ^ ((4 * m - 1) + 2 * m * i) := by positivity
      nlinarith
    calc primeEvenPowTail73 (m * (i + 2)) / 2
      _ ≤ (1 / ((2 * ((m * (i + 2) : ℕ) : ℝ) - 1) *
            (73 : ℝ) ^ (2 * (m * (i + 2)) - 1))) / 2 := by gcongr
      _ = 1 / (2 * ((2 * ((m * (i + 2) : ℕ) : ℝ) - 1) *
            (73 : ℝ) ^ (2 * (m * (i + 2)) - 1))) := by rw [div_div, mul_comm]
      _ ≤ 1 / (((4 * m - 1 : ℕ) * 2 : ℝ) * (73 : ℝ) ^ ((4 * m - 1) + 2 * m * i)) :=
        one_div_le_one_div_of_le (by positivity) hden
      _ = C * (1 / (73 : ℝ) ^ (2 * m)) ^ i := by
        dsimp [C]
        rw [pow_add, pow_mul, one_div_pow]
        ring
  · have hs := (summable_nat_add_iff 1).mpr hsum
    refine hs.congr fun i ↦ ?_
    have h1 : i + 1 + 1 = i + 2 := by omega
    have h2 : ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
    rw [h1, h2]

private lemma primeEvenPowTail73_enclosure_of_zeta_bounds {m : ℕ} (hm : 1 ≤ m)
    {zlo zhi ylo yhi qlo qhi : ℝ}
    (hz_eq :
      (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * m)) ∈
        Set.Ioo zlo zhi)
    (hzlo : 1 < zlo)
    (hylo : ylo < (zlo - 1) / (zlo + 1))
    (hyhi : (zhi - 1) / (zhi + 1) < yhi)
    (hyhi_lt : yhi < 1)
    (hqlo :
      qlo <
        2 * ylo -
          (1 / ((4 * m - 1 : ℕ) * 2 : ℝ)) * (1 / (73 : ℝ) ^ (4 * m - 1)) /
            (1 - 1 / (73 : ℝ) ^ (2 * m)))
    (hqhi : 2 * (yhi + yhi ^ 3 / (1 - yhi ^ 2)) < qhi) :
    qlo < primeEvenPowTail73 m ∧ primeEvenPowTail73 m < qhi := by
  set Z : ℝ :=
    (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * m))
  obtain ⟨hz_lo, hz_hi⟩ := hz_eq
  have hZ_gt : 1 < Z := hzlo.trans hz_lo
  have hlog_eq := log_zeta_mul_prod_primesLe73_eq_tsum hm
  obtain ⟨hlog_lo_raw, hlog_hi_raw⟩ := log_bounds_of_gt_one hZ_gt 1
  simp only [range_one, sum_singleton, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one,
    mul_one] at hlog_lo_raw hlog_hi_raw
  have hy_lo : ylo < (Z - 1) / (Z + 1) := hylo.trans (cayley_mono (by positivity) hz_lo)
  have hy_hi : (Z - 1) / (Z + 1) < yhi := (cayley_mono (by positivity) hz_hi).trans hyhi
  have hy_nonneg : 0 ≤ (Z - 1) / (Z + 1) := by positivity
  have hyhi_pos : 0 ≤ yhi := hy_nonneg.trans hy_hi.le
  have hden_pos : 0 < 1 - yhi ^ 2 := by nlinarith
  have hlog_hi : Real.log Z < 2 * (yhi + yhi ^ 3 / (1 - yhi ^ 2)) := by
    refine hlog_hi_raw.trans_lt ?_
    have hpow3 : ((Z - 1) / (Z + 1)) ^ 3 ≤ yhi ^ 3 := by gcongr
    have hden_le : 1 - yhi ^ 2 ≤ 1 - ((Z - 1) / (Z + 1)) ^ 2 := by gcongr
    have hfrac :
        ((Z - 1) / (Z + 1)) ^ 3 / (1 - ((Z - 1) / (Z + 1)) ^ 2) ≤ yhi ^ 3 / (1 - yhi ^ 2) :=
      div_le_div₀ (by positivity) hpow3 hden_pos hden_le
    linarith
  have hsum := summable_primeEvenPowTail73_div m hm
  have hdecomp :
      Real.log Z =
        primeEvenPowTail73 m +
          ∑' i : ℕ, primeEvenPowTail73 (m * (i + 2)) / ((i : ℝ) + 2) := by
    rw [hlog_eq, ← Summable.sum_add_tsum_nat_add 1 hsum]
    simp only [range_one, sum_singleton, zero_add, mul_one, Nat.cast_zero, div_one]
    congr 1
    refine tsum_congr fun i ↦ ?_
    have h1 : i + 1 + 1 = i + 2 := by omega
    have h2 : ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
    rw [h1, h2]
  have htail_nonneg :
      0 ≤ ∑' i : ℕ, primeEvenPowTail73 (m * (i + 2)) / ((i : ℝ) + 2) :=
    tsum_nonneg fun i ↦ div_nonneg (primeEvenPowTail73_nonneg _) (by positivity)
  have htail_le := tail_sum_from_two_le m hm
  constructor <;> linarith

private lemma prod_step_enclosure {a a_lo a_hi b c_lo c_hi : ℝ}
    (ha_lo : a_lo < a) (ha_hi : a < a_hi) (hb : 0 < b)
    (hc_lo : c_lo < a_lo * b) (hc_hi : a_hi * b < c_hi) :
    c_lo < a * b ∧ a * b < c_hi :=
  ⟨hc_lo.trans (mul_lt_mul_of_pos_right ha_lo hb),
    (mul_lt_mul_of_pos_right ha_hi hb).trans hc_hi⟩

private lemma prod_step4_enclosure
    {a a_lo a_hi f1 f2 f3 f4 s1_lo s1_hi s2_lo s2_hi s3_lo s3_hi s4_lo s4_hi : ℝ}
    (ha_lo : a_lo < a) (ha_hi : a < a_hi)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (h1_lo : s1_lo < a_lo * f1) (h1_hi : a_hi * f1 < s1_hi)
    (h2_lo : s2_lo < s1_lo * f2) (h2_hi : s1_hi * f2 < s2_hi)
    (h3_lo : s3_lo < s2_lo * f3) (h3_hi : s2_hi * f3 < s3_hi)
    (h4_lo : s4_lo < s3_lo * f4) (h4_hi : s3_hi * f4 < s4_hi) :
    s4_lo < a * (f1 * f2 * f3 * f4) ∧ a * (f1 * f2 * f3 * f4) < s4_hi := by
  obtain ⟨u1_lo, u1_hi⟩ := prod_step_enclosure ha_lo ha_hi hf1 h1_lo h1_hi
  obtain ⟨u2_lo, u2_hi⟩ := prod_step_enclosure u1_lo u1_hi hf2 h2_lo h2_hi
  obtain ⟨u3_lo, u3_hi⟩ := prod_step_enclosure u2_lo u2_hi hf3 h3_lo h3_hi
  obtain ⟨u4_lo, u4_hi⟩ := prod_step_enclosure u3_lo u3_hi hf4 h4_lo h4_hi
  have heq : a * (f1 * f2 * f3 * f4) = a * f1 * f2 * f3 * f4 := by ring
  rw [heq]
  exact ⟨u4_lo, u4_hi⟩

private lemma z2_bounds :
    (Real.pi ^ 4 / 90) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 4) ∈
      Set.Ioo ((1000000146400109817 : ℝ) / 10 ^ 18) ((1000000146400109824 : ℝ) / 10 ^ 18) := by
  obtain ⟨hpi2_lo, hpi2_hi⟩ := pi_sq_bounds_18
  rw [prod_primesLe73_split, Set.mem_Ioo]
  have hpi4 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
  have hs0_lo : (1082323233711138190 : ℝ) / 10 ^ 18 < Real.pi ^ 4 / 90 := by
    rw [hpi4]
    calc (1082323233711138190 : ℝ) / 10 ^ 18
      _ < ((9869604401089358615 : ℝ) / 10 ^ 18) ^ 2 / 90 := by norm_num
      _ < (Real.pi ^ 2) ^ 2 / 90 := by gcongr
  have hs0_hi : Real.pi ^ 4 / 90 < (1082323233711138193 : ℝ) / 10 ^ 18 := by
    rw [hpi4]
    have h0 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    calc (Real.pi ^ 2) ^ 2 / 90
      _ < ((9869604401089358623 : ℝ) / 10 ^ 18) ^ 2 / 90 := by gcongr
      _ < (1082323233711138193 : ℝ) / 10 ^ 18 := by norm_num
  exact prod_step4_enclosure
    (s1_lo := (1000062668964455128 : ℝ) / 10 ^ 18)
    (s1_hi := (1000062668964455132 : ℝ) / 10 ^ 18)
    (s2_lo := (1000003019784157264 : ℝ) / 10 ^ 18)
    (s2_hi := (1000003019784157269 : ℝ) / 10 ^ 18)
    (s3_lo := (1000000552075789257 : ℝ) / 10 ^ 18)
    (s3_hi := (1000000552075789263 : ℝ) / 10 ^ 18)
    hs0_lo hs0_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational enclosure for the fourth-power prime tail $S_2 = \sum_{p > 73} p^{-4}$
with interval width $8 \times 10^{-15} \le 10^{-12}$, proved from the Euler product
$\prod_p (1 - p^{-4})^{-1} = \pi^4 / 90$. -/
theorem primeEvenPowTail73_two_bounds :
    (146400092 : ℝ) / 10 ^ 15 < primeEvenPowTail73 2 ∧
      primeEvenPowTail73 2 < (146400100 : ℝ) / 10 ^ 15 := by
  have hz :
      (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * 2)) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * 2)) ∈
        Set.Ioo ((1000000146400109817 : ℝ) / 10 ^ 18) ((1000000146400109824 : ℝ) / 10 ^ 18) := by
    change (∑' n : ℕ, 1 / (n : ℝ) ^ 4) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 4) ∈ _
    rw [hasSum_zeta_four.tsum_eq]
    exact z2_bounds
  exact primeEvenPowTail73_enclosure_of_zeta_bounds (m := 2) (by decide)
    (ylo := (1464000991 : ℝ) / (2 * 10 ^ 16))
    (yhi := (36600024777 : ℝ) / (5 * 10 ^ 17))
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hasSum_zeta_six : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) (Real.pi ^ 6 / 945) := by
  convert hasSum_zeta_nat (k := 3) (by decide) using 1
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1), bernoulli'_def]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_one]
    rw [bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
      bernoulli'_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide)]
    norm_num [Nat.choose]
  rw [hb6]
  norm_num [Nat.factorial]
  ring

private lemma z3_bounds :
    (Real.pi ^ 6 / 945) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 6) ∈
      Set.Ioo ((1000000000015231730 : ℝ) / 10 ^ 18) ((1000000000015231738 : ℝ) / 10 ^ 18) := by
  obtain ⟨hpi2_lo, hpi2_hi⟩ := pi_sq_bounds_18
  rw [prod_primesLe73_split, Set.mem_Ioo]
  have hpi6 : Real.pi ^ 6 = (Real.pi ^ 2) ^ 3 := by ring
  have hs0_lo : (1017343061984449138 : ℝ) / 10 ^ 18 < Real.pi ^ 6 / 945 := by
    rw [hpi6]
    calc (1017343061984449138 : ℝ) / 10 ^ 18
      _ < ((9869604401089358615 : ℝ) / 10 ^ 18) ^ 3 / 945 := by norm_num
      _ < (Real.pi ^ 2) ^ 3 / 945 := by gcongr
  have hs0_hi : Real.pi ^ 6 / 945 < (1017343061984449142 : ℝ) / 10 ^ 18 := by
    rw [hpi6]
    have h0 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    calc (Real.pi ^ 2) ^ 3 / 945
      _ < ((9869604401089358623 : ℝ) / 10 ^ 18) ^ 3 / 945 := by gcongr
      _ < (1017343061984449142 : ℝ) / 10 ^ 18 := by norm_num
  exact prod_step4_enclosure
    (s1_lo := (1000000280404533173 : ℝ) / 10 ^ 18)
    (s1_hi := (1000000280404533178 : ℝ) / 10 ^ 18)
    (s2_lo := (1000000002106931322 : ℝ) / 10 ^ 18)
    (s2_hi := (1000000002106931328 : ℝ) / 10 ^ 18)
    (s3_lo := (1000000000128935702 : ℝ) / 10 ^ 18)
    (s3_hi := (1000000000128935709 : ℝ) / 10 ^ 18)
    hs0_lo hs0_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- High-precision certified rational enclosure for the sixth-power prime tail
$S_3 = \sum_{p > 73} p^{-6}$ derived via the Euler product for $\zeta(6) = \pi^6 / 945$. -/
theorem primeEvenPowTail73_three_tight_bounds :
    (15231727 : ℝ) / 10 ^ 18 < primeEvenPowTail73 3 ∧
      primeEvenPowTail73 3 < (15231739 : ℝ) / 10 ^ 18 := by
  have hz :
      (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * 3)) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ (2 * 3)) ∈
        Set.Ioo ((1000000000015231730 : ℝ) / 10 ^ 18) ((1000000000015231738 : ℝ) / 10 ^ 18) := by
    change (∑' n : ℕ, 1 / (n : ℝ) ^ 6) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 6) ∈ _
    rw [hasSum_zeta_six.tsum_eq]
    exact z3_bounds
  exact primeEvenPowTail73_enclosure_of_zeta_bounds (m := 3) (by decide)
    (ylo := (7615864 : ℝ) / 10 ^ 18)
    (yhi := (7615869 : ℝ) / 10 ^ 18)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma z1_bounds :
    (1002359401587447881 : ℝ) / 10 ^ 18 <
        (Real.pi ^ 2 / 6) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 2) ∧
      (Real.pi ^ 2 / 6) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 2) <
        (1002359401587447887 : ℝ) / 10 ^ 18 := by
  obtain ⟨hpi2_lo, hpi2_hi⟩ := pi_sq_bounds_18
  rw [prod_primesLe73_split]
  have hs0_lo : (1644934066848226435 : ℝ) / 10 ^ 18 < Real.pi ^ 2 / 6 := by linarith
  have hs0_hi : Real.pi ^ 2 / 6 < (1644934066848226438 : ℝ) / 10 ^ 18 := by linarith
  exact prod_step4_enclosure
    (s1_lo := (1022750032725468363 : ℝ) / 10 ^ 18)
    (s1_hi := (1022750032725468366 : ℝ) / 10 ^ 18)
    (s2_lo := (1007264583140490080 : ℝ) / 10 ^ 18)
    (s2_hi := (1007264583140490084 : ℝ) / 10 ^ 18)
    (s3_lo := (1003885163078611368 : ℝ) / 10 ^ 18)
    (s3_hi := (1003885163078611373 : ℝ) / 10 ^ 18)
    hs0_lo hs0_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified rational enclosure for the prime-square tail $S_1 = \sum_{p > 73} p^{-2}$
with interval width $2 \times 10^{-14} \le 10^{-13}$, derived from the Euler product
$\prod_p (1 - p^{-2})^{-1} = \pi^2 / 6$ together with the enclosures for $S_2$ and $S_3$. -/
theorem primeEvenPowTail73_one_bounds :
    (235654936474 : ℝ) / 10 ^ 14 < primeEvenPowTail73 1 ∧
      primeEvenPowTail73 1 < (235654936476 : ℝ) / 10 ^ 14 := by
  set Z1 : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ primesLe73, (1 - 1 / (p : ℝ) ^ 2)
  have hlog_eq :
      Real.log Z1 = ∑' j : ℕ, primeEvenPowTail73 (j + 1) / ((j : ℝ) + 1) := by
    have hlog := log_zeta_mul_prod_primesLe73_eq_tsum (m := 1) (by decide)
    simp only [one_mul] at hlog
    rw [hasSum_zeta_two.tsum_eq] at hlog
    exact hlog
  obtain ⟨hz_lo, hz_hi⟩ := z1_bounds
  have hZ1_gt : 1 < Z1 := lt_trans (by norm_num) hz_lo
  obtain ⟨hlog_lo_raw, hlog_hi_raw⟩ := log_bounds_of_gt_one hZ1_gt 2
  have hrange2 :
      ∀ y : ℝ, ∑ i ∈ range 2, y ^ (2 * i + 1) / (2 * i + 1) = y + y ^ 3 / 3 := by
    intro y
    rw [sum_range_succ, sum_range_one]
    norm_num
  rw [hrange2] at hlog_lo_raw hlog_hi_raw
  have hy_lo : (117831073960917 : ℝ) / 10 ^ 17 < (Z1 - 1) / (Z1 + 1) := by
    calc (117831073960917 : ℝ) / 10 ^ 17
      _ < ((1002359401587447881 : ℝ) / 10 ^ 18 - 1) /
          ((1002359401587447881 : ℝ) / 10 ^ 18 + 1) := by norm_num
      _ < (Z1 - 1) / (Z1 + 1) := cayley_mono (by norm_num) hz_lo
  have hy_hi : (Z1 - 1) / (Z1 + 1) < (589155369804587 : ℝ) / (5 * 10 ^ 17) := by
    calc (Z1 - 1) / (Z1 + 1)
      _ < ((1002359401587447887 : ℝ) / 10 ^ 18 - 1) /
          ((1002359401587447887 : ℝ) / 10 ^ 18 + 1) := cayley_mono (by linarith) hz_hi
      _ < (589155369804587 : ℝ) / (5 * 10 ^ 17) := by norm_num
  have hy_nonneg : 0 ≤ (Z1 - 1) / (Z1 + 1) := by positivity
  have hlog_lo :
      2 * ((117831073960917 : ℝ) / 10 ^ 17 +
        ((117831073960917 : ℝ) / 10 ^ 17) ^ 3 / 3) < Real.log Z1 := by
    refine lt_of_lt_of_le ?_ hlog_lo_raw
    have hpow3 :
        ((117831073960917 : ℝ) / 10 ^ 17) ^ 3 < ((Z1 - 1) / (Z1 + 1)) ^ 3 := by gcongr
    linarith
  have hlog_hi :
      Real.log Z1 <
        2 * (((589155369804587 : ℝ) / (5 * 10 ^ 17) +
          ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 3 / 3) +
          ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 5 /
            (1 - ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 2)) := by
    refine hlog_hi_raw.trans_lt ?_
    have hden_pos : 0 < 1 - ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 2 := by norm_num
    have hpow3 :
        ((Z1 - 1) / (Z1 + 1)) ^ 3 ≤ ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 3 := by gcongr
    have hpow5 :
        ((Z1 - 1) / (Z1 + 1)) ^ (2 * 2 + 1) ≤ ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 5 :=
      pow_le_pow_left₀ hy_nonneg hy_hi.le 5
    have hden_le :
        1 - ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 2 ≤ 1 - ((Z1 - 1) / (Z1 + 1)) ^ 2 := by
      gcongr
    have hfrac :
        ((Z1 - 1) / (Z1 + 1)) ^ (2 * 2 + 1) / (1 - ((Z1 - 1) / (Z1 + 1)) ^ 2) ≤
          ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 5 /
            (1 - ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 2) :=
      div_le_div₀ (by positivity) hpow5 hden_pos hden_le
    linarith
  have hsum : Summable (fun j : ℕ ↦ primeEvenPowTail73 (j + 1) / ((j : ℝ) + 1)) := by
    simpa using summable_primeEvenPowTail73_div 1 (by decide)
  have hdecomp :
      Real.log Z1 =
        primeEvenPowTail73 1 + primeEvenPowTail73 2 / 2 + primeEvenPowTail73 3 / 3 +
          ∑' i : ℕ, primeEvenPowTail73 (i + 4) / ((i : ℝ) + 4) := by
    rw [hlog_eq, ← Summable.sum_add_tsum_nat_add 3 hsum]
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    have hinit :
        primeEvenPowTail73 (0 + 1) / (((0 : ℕ) : ℝ) + 1) +
          primeEvenPowTail73 (1 + 1) / (((1 : ℕ) : ℝ) + 1) +
          primeEvenPowTail73 (2 + 1) / (((2 : ℕ) : ℝ) + 1) =
        primeEvenPowTail73 1 + primeEvenPowTail73 2 / 2 + primeEvenPowTail73 3 / 3 := by
      norm_num
    rw [hinit]
    congr 1
    refine tsum_congr fun i ↦ ?_
    have h1 : i + 3 + 1 = i + 4 := by omega
    have h2 : ((i + 3 : ℕ) : ℝ) + 1 = (i : ℝ) + 4 := by push_cast; ring
    rw [h1, h2]
  have htail_nonneg :
      0 ≤ ∑' i : ℕ, primeEvenPowTail73 (i + 4) / ((i : ℝ) + 4) :=
    tsum_nonneg fun i ↦ div_nonneg (primeEvenPowTail73_nonneg _) (by positivity)
  have htail_le :
      (∑' i : ℕ, primeEvenPowTail73 (i + 4) / ((i : ℝ) + 4)) ≤
        (1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7) / (1 - 1 / (73 : ℝ) ^ 2) := by
    have hgeom :
        HasSum (fun i : ℕ ↦ ((1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7)) * (1 / (73 : ℝ) ^ 2) ^ i)
          ((1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7) / (1 - 1 / (73 : ℝ) ^ 2)) := by
      rw [div_eq_mul_inv ((1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7))]
      exact (hasSum_geometric_of_lt_one (by positivity)
        (by norm_num : (1 : ℝ) / 73 ^ 2 < 1)).mul_left ((1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7))
    rw [← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ hgeom.summable
    · have hle := primeEvenPowTail73_le (k := i + 4) (by omega)
      have hdiv :
          primeEvenPowTail73 (i + 4) / ((i : ℝ) + 4) ≤ primeEvenPowTail73 (i + 4) / 4 :=
        div_le_div_of_nonneg_left (primeEvenPowTail73_nonneg _) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) i])
      refine hdiv.trans ?_
      have hcoef : (7 : ℝ) ≤ 2 * ((i + 4 : ℕ) : ℝ) - 1 := by
        have hc : (4 : ℝ) ≤ ((i + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ i + 4)
        linarith
      have hexp : 2 * (i + 4) - 1 = 7 + 2 * i := by omega
      have hden :
          28 * (73 : ℝ) ^ (7 + 2 * i) ≤
            4 * ((2 * ((i + 4 : ℕ) : ℝ) - 1) * (73 : ℝ) ^ (2 * (i + 4) - 1)) := by
        rw [hexp]
        have hp : 0 ≤ (73 : ℝ) ^ (7 + 2 * i) := by positivity
        nlinarith
      calc primeEvenPowTail73 (i + 4) / 4
        _ ≤ (1 / ((2 * ((i + 4 : ℕ) : ℝ) - 1) * (73 : ℝ) ^ (2 * (i + 4) - 1))) / 4 := by gcongr
        _ = 1 / (4 * ((2 * ((i + 4 : ℕ) : ℝ) - 1) * (73 : ℝ) ^ (2 * (i + 4) - 1))) := by
          rw [div_div, mul_comm]
        _ ≤ 1 / (28 * (73 : ℝ) ^ (7 + 2 * i)) :=
          one_div_le_one_div_of_le (by positivity) hden
        _ = ((1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7)) * (1 / (73 : ℝ) ^ 2) ^ i := by
          rw [pow_add, pow_mul, one_div_pow]
          ring
    · have hs := (summable_nat_add_iff 3).mpr hsum
      refine hs.congr fun i ↦ ?_
      have h1 : i + 3 + 1 = i + 4 := by omega
      have h2 : ((i + 3 : ℕ) : ℝ) + 1 = (i : ℝ) + 4 := by push_cast; ring
      rw [h1, h2]
  obtain ⟨hs2_lo, hs2_hi⟩ := primeEvenPowTail73_two_bounds
  obtain ⟨hs3_lo, hs3_hi⟩ := primeEvenPowTail73_three_tight_bounds
  constructor
  · have hstep :
        (235654936474 : ℝ) / 10 ^ 14 <
          2 * ((117831073960917 : ℝ) / 10 ^ 17 +
            ((117831073960917 : ℝ) / 10 ^ 17) ^ 3 / 3) -
          ((146400100 : ℝ) / 10 ^ 15) / 2 -
          ((15231739 : ℝ) / 10 ^ 18) / 3 -
          (1 / 28 : ℝ) * (1 / (73 : ℝ) ^ 7) / (1 - 1 / (73 : ℝ) ^ 2) := by
      norm_num
    linarith
  · have hstep :
        2 * (((589155369804587 : ℝ) / (5 * 10 ^ 17) +
          ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 3 / 3) +
          ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 5 /
            (1 - ((589155369804587 : ℝ) / (5 * 10 ^ 17)) ^ 2)) -
          ((146400092 : ℝ) / 10 ^ 15) / 2 -
          ((15231727 : ℝ) / 10 ^ 18) / 3 <
          (235654936476 : ℝ) / 10 ^ 14 := by
      norm_num
    linarith


end Papers.arxiv_2602_05095
