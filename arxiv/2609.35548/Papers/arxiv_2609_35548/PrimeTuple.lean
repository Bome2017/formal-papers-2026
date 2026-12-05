module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.PrimeCounting

/-!
# Explicit Admissible Prime Tuple and Chebyshev Diameter Bound

This module formalizes the explicit admissible $k$-tuple $\mathcal{H} = (h_1, \dots, h_k)$
consisting of the first $k$ prime numbers strictly exceeding $k$, together with its modular
admissibility and $\mathrm{diam}(\mathcal{H}) = O(k \log k)$ diameter estimate from Section 6 of
Genheng Zhao, *A note on large clusters of $E_2$-numbers* (`arXiv:2609.35548`).

For each $k \in \mathbb{N}$ and $m \in \mathrm{Fin}\,k$, we set
$$
h_m = p_{\pi(k) + m + 1} = \mathrm{Nat.nth}\,\mathrm{Nat.Prime}\,(\pi(k) + m).
$$
Every entry $h_m$ is a prime strictly greater than $k$. Consequently:
* for every prime $p \le k$, no entry $h_m$ is divisible by $p$, so the residue class
  $0 \bmod p$ is omitted;
* for every prime $p > k$, the $k$ entries occupy at most $k < p$ residue classes modulo $p$.

Hence $\mathcal{H}$ is an admissible $k$-tuple. Using Chebyshev's elementary lower bound
$\pi(M) \ge \frac{M \log 2}{\log M}$ for $M \ge 4$, we establish an unconditional elementary upper
bound $p_n = O(n \log n)$ for the $n$-th prime under standard Lean axioms and deduce
$\mathrm{diam}(\mathcal{H}) \le C k \log k$ for all $k \ge 2$.

## Main declarations

* `Papers.arxiv_2609_35548.primeShiftNat`, `Papers.arxiv_2609_35548.primeShiftTuple`: the
  natural-number and integer $k$-tuples of the first $k$ primes strictly exceeding $k$.
* `Papers.arxiv_2609_35548.prime_primeShiftNat`, `Papers.arxiv_2609_35548.lt_primeShiftNat`,
  `Papers.arxiv_2609_35548.primeShiftNat_strictMono`: primality, lower bound $k < h_m$, and
  strict monotonicity of the tuple entries.
* `Papers.arxiv_2609_35548.isAdmissibleTuple_primeShiftTuple`: admissibility of
  `primeShiftTuple k` for every $k \in \mathbb{N}$.
* `Papers.arxiv_2609_35548.nth_prime_le`, `Papers.arxiv_2609_35548.exists_nth_prime_le`:
  unconditional Chebyshev upper bound $\mathrm{Nat.nth}\,\mathrm{Nat.Prime}\,n \le C_0 n \log n$
  for $n \ge 2$.
* `Papers.arxiv_2609_35548.tupleDiam_primeShiftTuple_eq`,
  `Papers.arxiv_2609_35548.tupleDiam_primeShiftTuple_le`,
  `Papers.arxiv_2609_35548.exists_tupleDiam_primeShiftTuple_le`: exact endpoint formula and
  $O(k \log k)$ upper bound for $\mathrm{diam}(\mathcal{H})$.

## Source correspondence

* Section 6 (explicit admissible prime $k$-tuple $h_1, \dots, h_k > k$ and residue counting):
  `primeShiftNat`, `primeShiftTuple`, `prime_primeShiftNat`, `lt_primeShiftNat`,
  `primeShiftNat_strictMono`, `isAdmissibleTuple_primeShiftTuple`.
* Section 6 (diameter bound $\mathrm{diam}(\mathcal{H}) = O(k \log k)$):
  `nth_prime_le`, `exists_nth_prime_le`, `tupleDiam_primeShiftTuple_eq`,
  `tupleDiam_primeShiftTuple_le`, `exists_tupleDiam_primeShiftTuple_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35548

/-! ### Explicit tuple of the first `k` primes exceeding `k` -/

/-- The `m`-th prime strictly exceeding `k`, given as the `(π(k) + m)`-th prime in zero-based
enumeration. -/
noncomputable def primeShiftNat (k : ℕ) (m : Fin k) : ℕ :=
  Nat.nth Nat.Prime (Nat.primeCounting k + m.1)

/-- Definitional formula for `primeShiftNat`. -/
theorem primeShiftNat_def (k : ℕ) (m : Fin k) :
    primeShiftNat k m = Nat.nth Nat.Prime (Nat.primeCounting k + m.1) := by
  rfl

/-- The integer `k`-tuple whose entries are the first `k` primes strictly exceeding `k`. -/
noncomputable def primeShiftTuple (k : ℕ) (m : Fin k) : ℤ :=
  (primeShiftNat k m : ℤ)

/-- Definitional formula for `primeShiftTuple`. -/
theorem primeShiftTuple_def (k : ℕ) (m : Fin k) :
    primeShiftTuple k m = (primeShiftNat k m : ℤ) := by
  rfl

/-- Evaluation of `primeShiftTuple` as the integer cast of `primeShiftNat`. -/
@[simp, grind =]
theorem primeShiftTuple_apply (k : ℕ) (m : Fin k) :
    primeShiftTuple k m = (primeShiftNat k m : ℤ) := by
  rfl

/-- Every entry `primeShiftNat k m` is a prime number. -/
theorem prime_primeShiftNat (k : ℕ) (m : Fin k) : (primeShiftNat k m).Prime := by
  rw [primeShiftNat_def]
  exact Nat.prime_nth_prime (Nat.primeCounting k + m.1)

/-- Every entry `primeShiftNat k m` strictly exceeds `k`. -/
theorem lt_primeShiftNat (k : ℕ) (m : Fin k) : k < primeShiftNat k m := by
  by_contra! hle
  have hmono : Nat.primeCounting (primeShiftNat k m) ≤ Nat.primeCounting k :=
    Nat.monotone_primeCounting hle
  have hcount : Nat.primeCounting (primeShiftNat k m) = Nat.primeCounting k + m.1 + 1 := by
    rw [primeShiftNat_def, Nat.primeCounting_nth_prime]
  omega

/-- Every entry of `primeShiftTuple k` is strictly positive. -/
theorem primeShiftTuple_pos (k : ℕ) (m : Fin k) : 0 < primeShiftTuple k m := by
  rw [primeShiftTuple_def]
  exact Int.natCast_pos.mpr (prime_primeShiftNat k m).pos

/-- The map `primeShiftNat k : Fin k → ℕ` is strictly increasing. -/
theorem primeShiftNat_strictMono (k : ℕ) : StrictMono (primeShiftNat k) := by
  intro i j hij
  rw [primeShiftNat_def, primeShiftNat_def]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hij k.primeCounting)

/-- The integer tuple `primeShiftTuple k : Fin k → ℤ` is strictly increasing. -/
theorem primeShiftTuple_strictMono (k : ℕ) : StrictMono (primeShiftTuple k) := by
  intro i j hij
  rw [primeShiftTuple_def, primeShiftTuple_def]
  exact Int.ofNat_lt.mpr (primeShiftNat_strictMono k hij)

/-- The integer tuple `primeShiftTuple k : Fin k → ℤ` is injective. -/
theorem primeShiftTuple_injective (k : ℕ) : Function.Injective (primeShiftTuple k) :=
  (primeShiftTuple_strictMono k).injective

/-! ### Modular admissibility of `primeShiftTuple` -/

/-- For every `k : ℕ`, the tuple `primeShiftTuple k` of the first `k` primes exceeding `k` is an
admissible `k`-tuple: modulo primes `p ≤ k` it omits `0 mod p`, while modulo primes `p > k` it
occupies at most `k < p` residue classes. -/
theorem isAdmissibleTuple_primeShiftTuple (k : ℕ) :
    SemiprimeSieve.IsAdmissibleTuple (primeShiftTuple k) := by
  rw [SemiprimeSieve.isAdmissibleTuple_iff]
  refine ⟨primeShiftTuple_injective k, fun p hp ↦ ?_⟩
  by_cases hpk : p ≤ k
  · have : NeZero p := ⟨hp.ne_zero⟩
    let S : Finset (ZMod p) :=
      Finset.univ.image (fun m : Fin k ↦ (primeShiftTuple k m : ZMod p))
    have hzero_not_mem : (0 : ZMod p) ∉ S := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, -, hm0⟩
      rw [primeShiftTuple_def, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hm0
      have hpeq : p = primeShiftNat k m :=
        (Nat.prime_dvd_prime_iff_eq hp (prime_primeShiftNat k m)).mp hm0
      have hgt : k < primeShiftNat k m := lt_primeShiftNat k m
      omega
    have hssub : S ⊂ (Finset.univ : Finset (ZMod p)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun hEq ↦ ?_⟩
      exact hzero_not_mem (hEq ▸ Finset.mem_univ (0 : ZMod p))
    simpa [S, ZMod.card p] using Finset.card_lt_card hssub
  · push Not at hpk
    calc
      (Finset.univ.image (fun m : Fin k ↦ (primeShiftTuple k m : ZMod p))).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
      _ < p := hpk

/-! ### Elementary Chebyshev upper bound for the `n`-th prime -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hexp_neg
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hinv : Real.exp (1 / 2 : ℝ) ≤ (1 / 2 : ℝ)⁻¹ :=
      (le_inv_comm₀ (by positivity) hpos).mp hexp_neg
    linarith
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
  rwa [Real.log_exp] at hlog

private lemma one_le_mul_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hn2)
  nlinarith

private lemma nth_prime_le_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) ≤ 33 * (n : ℝ) * Real.log (n : ℝ) := by
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  let t : ℝ := (16 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_ge_256 : (256 : ℝ) ≤ t := by
    have hprod : 16 * Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul hn_real hlogn_ge hlog2_pos.le hn_pos.le
    have h1 : (16 / Real.log 2) * (16 * Real.log 2) ≤ t := by
      have hfac : 0 ≤ 16 / Real.log 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hprod hfac
      dsimp [t]
      linarith
    have h2 : (16 / Real.log 2) * (16 * Real.log 2) = 256 := by
      field_simp [hlog2_pos.ne']
      ring
    linarith
  have hcoeff_le : 16 / Real.log 2 ≤ 32 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have ht_le_32 : t ≤ 32 * (n : ℝ) * Real.log (n : ℝ) := by
    have hprod_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
    nlinarith
  have ht_le_sq : t ≤ 32 * (n : ℝ) ^ 2 := by
    nlinarith
  let M : ℕ := ⌈t⌉₊
  have ht_le_M : t ≤ (M : ℝ) := Nat.le_ceil t
  have hM_ge_4_real : (4 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_ge_4 : 4 ≤ M := by exact_mod_cast hM_ge_4_real
  have hM_le_t1 : (M : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht_pos.le).le
  have hM_le_pow4 : (M : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hsq : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlogM_le : Real.log (M : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by linarith) hM_le_pow4
    simpa [Real.log_pow] using h1
  have hpi_ge : (M : ℝ) * Real.log 2 / Real.log (M : ℝ) ≤ (Nat.primeCounting M : ℝ) :=
    Chebyshev.pi_ge_of_four_le hM_ge_4
  have hquot_ge : 4 * (n : ℝ) ≤ (M : ℝ) * Real.log 2 / Real.log (M : ℝ) := by
    have hstep1 :
        t * Real.log 2 / (4 * Real.log (n : ℝ)) ≤ (M : ℝ) * Real.log 2 / Real.log (M : ℝ) := by
      have hnum : t * Real.log 2 ≤ (M : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right ht_le_M hlog2_pos.le
      exact div_le_div₀ (by positivity) hnum hlogM_pos hlogM_le
    have hstep2 : t * Real.log 2 / (4 * Real.log (n : ℝ)) = 4 * (n : ℝ) := by
      dsimp [t]
      field_simp [hlog2_pos.ne', hlogn_pos.ne']
      ring
    linarith
  have hpi_gt_real : (n : ℝ) + 1 ≤ (Nat.primeCounting M : ℝ) := by linarith
  have hpi_gt : n < Nat.primeCounting M := by
    have hle : n + 1 ≤ Nat.primeCounting M := by exact_mod_cast hpi_gt_real
    omega
  have hnth_le_M : Nat.nth Nat.Prime n ≤ M := by
    rw [Nat.primeCounting, Nat.primeCounting'] at hpi_gt
    exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hpi_gt)
  have hnth_real : (Nat.nth Nat.Prime n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnth_le_M
  have hone_le : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) :=
    one_le_mul_log_of_two_le (by omega)
  linarith

/-- Elementary Chebyshev upper bound on the `n`-th prime: for all `n ≥ 2`,
`Nat.nth Nat.Prime n ≤ 1056 * n * log n`. -/
theorem nth_prime_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) ≤ 1056 * (n : ℝ) * Real.log (n : ℝ) := by
  by_cases hn16 : 16 ≤ n
  · have h33 := nth_prime_le_of_sixteen_le hn16
    have hpos : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      linarith [one_le_mul_log_of_two_le hn]
    linarith
  · have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime 16 :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    have hle16 : (Nat.nth Nat.Prime n : ℝ) ≤ (Nat.nth Nat.Prime 16 : ℝ) := by
      exact_mod_cast hmono
    have h16 := nth_prime_le_of_sixteen_le (le_refl 16)
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two hn2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hprod_le : 2 * Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul hn2 hlog_le hlog2_pos.le (by positivity)
    calc
      (Nat.nth Nat.Prime n : ℝ)
        ≤ 33 * (16 : ℝ) * Real.log (16 : ℝ) := hle16.trans h16
      _ = 1056 * (2 * Real.log 2) := by rw [hlog16]; ring
      _ ≤ 1056 * ((n : ℝ) * Real.log (n : ℝ)) := by linarith
      _ = 1056 * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Existential form of the unconditional Chebyshev upper bound `p_n = O(n log n)` for `n ≥ 2`. -/
theorem exists_nth_prime_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 2 ≤ n →
      (Nat.nth Nat.Prime n : ℝ) ≤ C₀ * (n : ℝ) * Real.log (n : ℝ) :=
  ⟨1056, by norm_num, fun _ hn ↦ nth_prime_le hn⟩

/-! ### Diameter formula and `O(k log k)` bound for `primeShiftTuple` -/

/-- For `1 ≤ k`, the diameter of `primeShiftTuple k` is the difference between its last and first
entries. -/
theorem tupleDiam_primeShiftTuple_eq {k : ℕ} (hk : 1 ≤ k) :
    SemiprimeSieve.tupleDiam (primeShiftTuple k) =
      primeShiftNat k ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ - primeShiftNat k ⟨0, hk⟩ := by
  have hmono := (primeShiftNat_strictMono k).monotone
  refine le_antisymm ?_ ?_
  · rw [SemiprimeSieve.tupleDiam_def]
    refine Finset.sup_le fun ij _ ↦ ?_
    have hi_lo : primeShiftNat k ⟨0, hk⟩ ≤ primeShiftNat k ij.1 :=
      hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hi_hi : primeShiftNat k ij.1 ≤ primeShiftNat k ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
      hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt ij.1.isLt))
    have hj_lo : primeShiftNat k ⟨0, hk⟩ ≤ primeShiftNat k ij.2 :=
      hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hj_hi : primeShiftNat k ij.2 ≤ primeShiftNat k ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
      hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt ij.2.isLt))
    rw [primeShiftTuple_def, primeShiftTuple_def]
    omega
  · have hbound :=
      SemiprimeSieve.natAbs_sub_le_tupleDiam (primeShiftTuple k)
        ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ⟨0, hk⟩
    have hfirst_le_last :
        primeShiftNat k ⟨0, hk⟩ ≤ primeShiftNat k ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
      hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [primeShiftTuple_def, primeShiftTuple_def] at hbound
    omega

/-- Explicit `O(k log k)` upper bound on the diameter of `primeShiftTuple k` for `2 ≤ k`. -/
theorem tupleDiam_primeShiftTuple_le {k : ℕ} (hk : 2 ≤ k) :
    (SemiprimeSieve.tupleDiam (primeShiftTuple k) : ℝ) ≤
      4224 * (k : ℝ) * Real.log (k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hdiam_nat :
      SemiprimeSieve.tupleDiam (primeShiftTuple k) ≤
        primeShiftNat k ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ := by
    rw [tupleDiam_primeShiftTuple_eq hk1]
    exact Nat.sub_le _ _
  have hpi_le : Nat.primeCounting k ≤ k := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hidx_le : Nat.primeCounting k + (k - 1) ≤ 2 * k := by omega
  have hshift_le :
      primeShiftNat k ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ ≤ Nat.nth Nat.Prime (2 * k) := by
    rw [primeShiftNat_def]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hidx_le
  have hdiam_le_nth :
      (SemiprimeSieve.tupleDiam (primeShiftTuple k) : ℝ) ≤ (Nat.nth Nat.Prime (2 * k) : ℝ) := by
    exact_mod_cast hdiam_nat.trans hshift_le
  have h2k : 2 ≤ 2 * k := by omega
  have hnth := nth_prime_le h2k
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2k : Real.log ((2 * k : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    push_cast
    rw [Real.log_mul two_ne_zero hk_pos.ne']
    have hlog2_le : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log zero_lt_two hk_real
    linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hk_real)
  calc
    (SemiprimeSieve.tupleDiam (primeShiftTuple k) : ℝ)
      ≤ (Nat.nth Nat.Prime (2 * k) : ℝ) := hdiam_le_nth
    _ ≤ 1056 * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ) := hnth
    _ = (2112 * (k : ℝ)) * Real.log ((2 * k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (2112 * (k : ℝ)) * (2 * Real.log (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog2k (by positivity)
    _ = 4224 * (k : ℝ) * Real.log (k : ℝ) := by ring

/-- There exists an absolute constant `C > 0` such that for every `k ≥ 2`, the diameter of the
admissible prime `k`-tuple `primeShiftTuple k` satisfies `diam(H) ≤ C * k * log k`. -/
theorem exists_tupleDiam_primeShiftTuple_le :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (SemiprimeSieve.tupleDiam (primeShiftTuple k) : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) :=
  ⟨4224, by norm_num, fun _ hk ↦ tupleDiam_primeShiftTuple_le hk⟩

end Papers.arxiv_2609_35548
