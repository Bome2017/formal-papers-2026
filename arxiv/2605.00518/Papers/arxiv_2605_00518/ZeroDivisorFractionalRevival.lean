module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.CellParallelism
public import Papers.arxiv_2605_00518.PerfectStateTransfer
public import Papers.arxiv_2605_00518.PrimeSqMulPrimeNoFR
public import Papers.arxiv_2605_00518.TwinSpectralSymmetry

import PaperLib.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Fractional Revival Classification on Zero-Divisor Graphs over $\mathbb{Z}_n$

This module formalizes the remaining main results of Section 5 of Bui Phuoc Minh and Songpon
Sriwongsa's *"Quantum fractional revival on zero-divisor graphs over $\mathbb{Z}_n$"*
(`arXiv:2605.00518v1`) under standard Lean axioms:

1. **Prime powers (`\label{no-proper-fr-pk}`, `\label{p-squared}`, `\label{p-cubed}`)**:
   - `not_hasProperFractionalRevival_zeroDivisorGraph_prime_pow`: for prime `p > 3` and `k ≥ 2`,
     `Γ(ℤ_{p^k})` admits no proper fractional revival between any two vertices.
   - `roots_charpoly_adjMatrix_zeroDivisorGraph_prime_sq`,
     `isPeriodicGraph_zeroDivisorGraph_prime_sq`, and
     `not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq`: spectrum `{p - 2, -1^{(p - 2)}}`,
     periodicity at `2π / (p - 1)`, and absence of proper FR for `p ≠ 3` on `Γ(ℤ_{p^2})`.
   - `hasProperFractionalRevivalAt_zeroDivisorGraph_twenty_seven`: on `Γ(ℤ_{27})`, the twin pair
     `{9, 18}` admits proper fractional revival at `τ = 2π / 7` with angle `γ = 5π / 7` and
     amplitudes `α = e^{i ζ} cos(5π / 7)`, `β = i e^{i ζ} sin(5π / 7)`.
2. **Semiprimes and bipartite zero-divisor graphs (`\label{fr-pq}`, `\label{fr-bipartite}`)**:
   - `roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime`,
     `isPeriodicGraph_zeroDivisorGraph_prime_mul_prime`,
     `isPeriodicAt_zeroDivisorGraph_two_mul_prime_center`,
     `not_isPeriodicAt_zeroDivisorGraph_two_mul_prime_leaf_half`, and
     `exists_hasProperFractionalRevival_zeroDivisorGraph_prime_mul_prime_iff`: periodicity and
     proper FR classification (`p = 3` or `q = 3`) on `Γ(ℤ_{pq})`.
   - `isBipartite_zeroDivisorGraph_iff`: Bajaj–Panigrahi bipartite classification
     `n ∈ {8, 9, pq, 4q}` (`p ≠ q` primes, `q ≠ 2`) for composite `n > 4`.
   - `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff` and
     `exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff`: periodicity iff
     `n ≠ 4q` (`q ≠ 2`) and proper FR iff `n ∈ {8, 9, 3q}` (`q ≠ 3`).
3. **Absence of fractional revival in `Γ(ℤ_{p^2 q})` (`\label{no-fr-p2q}`)**:
   - `not_isPeriodicAt_zeroDivisorGraph_prime_sq_mul_prime`,
     `not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`, and
     `not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`: for distinct primes `p, q`,
     `Γ(ℤ_{p^2 q})` admits neither periodicity nor proper fractional revival between any pair of
     distinct vertices.

## Main declarations

- `not_hasProperFractionalRevival_zeroDivisorGraph_prime_pow`
- `roots_charpoly_adjMatrix_zeroDivisorGraph_prime_sq`,
  `isPeriodicGraph_zeroDivisorGraph_prime_sq`,
  `not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq`
- `hasProperFractionalRevivalAt_zeroDivisorGraph_twenty_seven`
- `roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime`,
  `isPeriodicGraph_zeroDivisorGraph_prime_mul_prime`,
  `exists_hasProperFractionalRevival_zeroDivisorGraph_prime_mul_prime_iff`
- `isBipartite_zeroDivisorGraph_iff`,
  `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff`,
  `exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff`
- `not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
- Corollary 5.14 (`\label{no-proper-fr-pk}`, lines 1025–1039):
  `not_hasProperFractionalRevival_zeroDivisorGraph_prime_pow`.
- Example 5.15 (`\label{p-squared}`, lines 1041–1049):
  `roots_charpoly_adjMatrix_zeroDivisorGraph_prime_sq`,
  `isPeriodicGraph_zeroDivisorGraph_prime_sq`,
  `not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq`.
- Example 5.16 (`\label{p-cubed}`, lines 1051–1065):
  `hasProperFractionalRevivalAt_zeroDivisorGraph_twenty_seven`.
- Theorem 5.17 (`\label{fr-pq}`, lines 1072–1105):
  `roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime`,
  `isPeriodicGraph_zeroDivisorGraph_prime_mul_prime`,
  `isPeriodicAt_zeroDivisorGraph_two_mul_prime_center`,
  `not_isPeriodicAt_zeroDivisorGraph_two_mul_prime_leaf_half`,
  `exists_hasProperFractionalRevival_zeroDivisorGraph_prime_mul_prime_iff`.
- Theorem 5.18 (`\label{fr-bipartite}`, lines 1107–1125):
  `isBipartite_zeroDivisorGraph_iff`,
  `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff`,
  `exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff`.
- Theorem 5.20 (`\label{no-fr-p2q}`, lines 1415–1432):
  `not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`.

## Formalization notes

1. **Example 5.16 (`main.tex` lines 1061–1062)**: the off-diagonal amplitude `β` is written
   `e^{i \zeta} \sin(5\pi / 7)` without the imaginary factor `i` required by Chan et al.
   Proposition 5.1; `hasProperFractionalRevivalAt_zeroDivisorGraph_twenty_seven` establishes
   `β = i e^{i \zeta} \sin(5\pi / 7)`.
2. **Theorem 5.18 (`\label{fr-bipartite}`, `main.tex` line 1109)**: states `n ≠ 4q` without
   repeating the standing hypothesis `q ≠ 2` from line 1069 (`n = 4 * 2 = 8` is periodic);
   `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff` states
   `¬ ∃ q, q.Prime ∧ q ≠ 2 ∧ n = 4 * q`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Prime Powers: Corollary 5.14, Example 5.15, and Example 5.16 -/

section PrimePowers

private lemma four_le_cellCard_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    [NeZero (p ^ k)] (d : properDivisorsFinset (p ^ k)) :
    4 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor (p ^ k) x = d)).card := by
  rw [card_filter_zdgDivisor_eq]
  obtain ⟨hd_dvd, hd_gt1, _⟩ := mem_properDivisorsFinset.mp d.2
  rw [Nat.dvd_prime_pow hp] at hd_dvd
  obtain ⟨i, hik, hd_eq⟩ := hd_dvd
  rw [hd_eq] at hd_gt1 ⊢
  have hi_pos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp at hd_gt1
    · exact hpos
  have hi_lt : i < k := by
    by_contra! hge
    have : p ^ k ≤ p ^ i := Nat.pow_le_pow_right hp.pos hge
    omega
  have hdiv : p ^ k / p ^ i = p ^ (k - i) := by
    rw [← Nat.pow_sub_mul_pow p hik, Nat.mul_div_cancel _ (pow_pos hp.pos i)]
  rw [hdiv, Nat.totient_prime_pow hp (by omega : 0 < k - i)]
  have hpow1 : 1 ≤ p ^ (k - i - 1) := Nat.one_le_pow _ _ hp.pos
  have hp5 : 5 ≤ p := by
    rcases eq_or_lt_of_le (show 4 ≤ p by omega) with rfl | hgt
    · exact absurd hp (by decide)
    · omega
  have hp1 : 4 ≤ p - 1 := by omega
  calc 4 ≤ 1 * 4 := by decide
    _ ≤ p ^ (k - i - 1) * (p - 1) := Nat.mul_le_mul hpow1 hp1

/-- **Corollary 5.14 (`\label{no-proper-fr-pk}`)**: for a prime `p > 3` and `k ≥ 2`, the
zero-divisor graph `Γ(ℤ_{p^k})` admits no proper fractional revival between any two vertices. -/
theorem not_hasProperFractionalRevival_zeroDivisorGraph_prime_pow {p k : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (_hk : 2 ≤ k) [NeZero (p ^ k)]
    (u v : Ring.nonZeroZeroDivisors (ZMod (p ^ k))) :
    ¬ HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))) u v := by
  intro hfr
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))
  let S := Finset.univ.filter (fun x ↦ zdgDivisor (p ^ k) x = zdgDivisor (p ^ k) u)
  have hcard : 4 ≤ S.card := four_le_cellCard_prime_pow hp hp3 (zdgDivisor (p ^ k) u)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hua : zdgDivisor (p ^ k) u = zdgDivisor (p ^ k) a := (Finset.mem_filter.mp ha).2.symm
  have hub : zdgDivisor (p ^ k) u = zdgDivisor (p ^ k) b := (Finset.mem_filter.mp hb).2.symm
  obtain ⟨w, huw⟩ : ∃ w, AreTwins G u w := by
    by_cases h1 : u = a
    · subst h1
      exact ⟨b, hab, (forall_adj_iff_gcd_eq u b).mpr (congrArg Subtype.val hub)⟩
    · exact ⟨a, h1, (forall_adj_iff_gcd_eq u a).mpr (congrArg Subtype.val hua)⟩
  by_cases hv_mem : v ∈ ({u, w} : Set (Ring.nonZeroZeroDivisors (ZMod (p ^ k))))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
    rcases hv_mem with rfl | rfl
    · exact hfr.ne rfl
    · have hsc := areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival huw hfr
      have hneg1 := not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow hp k
      have hcard2 := ((areStronglyCospectral_zeroDivisorGraph_iff hneg1 huw.1).mp hsc).2
      dsimp only [S] at hcard
      omega
  · exact not_hasProperFractionalRevival_of_areTwins_notMem huw hv_mem hfr

private lemma properDivisorsFinset_prime_sq {p : ℕ} (hp : p.Prime) :
    properDivisorsFinset (p ^ 2) = {p} := by
  ext d
  simp only [mem_properDivisorsFinset, Nat.dvd_prime_pow hp, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi2, rfl⟩, hd1, _⟩
    interval_cases i
    · simp at hd1
    · simp
    · omega
  · rintro rfl
    exact ⟨⟨1, by omega, by simp⟩, hp.one_lt,
      by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt⟩

/-- **Example 5.15 (`\label{p-squared}`)**: for any prime `p`, the adjacency spectrum multiset of
`Γ(ℤ_{p^2})` is `{(p - 2), -1^{(p - 2)}}`. -/
theorem roots_charpoly_adjMatrix_zeroDivisorGraph_prime_sq {p : ℕ} (hp : p.Prime)
    [NeZero (p ^ 2)] :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).adjMatrix ℝ).charpoly.roots =
      ((p : ℝ) - 2) ::ₘ Multiset.replicate (p - 2) (-1 : ℝ) := by
  have hp_set : properDivisorsFinset (p ^ 2) = {p} := properDivisorsFinset_prime_sq hp
  let e : Fin 1 ≃ properDivisorsFinset (p ^ 2) :=
    { toFun := fun _ ↦ ⟨p, by rw [hp_set]; simp⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Fin.ext (by omega)
      right_inv := fun d ↦ by
        apply Subtype.ext
        have hd : (d : ℕ) ∈ properDivisorsFinset (p ^ 2) := d.2
        simp only [hp_set, Finset.mem_singleton] at hd
        exact hd.symm }
  have hord := roots_charpoly_adjMatrix_zeroDivisorGraph_ordered (n := p ^ 2) (ξ := 1) (t := 0)
    (Nat.zero_le 1) e (fun i ↦ by fin_cases i; simp [e])
  have hdiv_eq : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel_left p hp.pos]
  have htot : (p ^ 2 / p).totient = p - 1 := by rw [hdiv_eq, Nat.totient_prime hp]
  have hmat : upsilonSymQuotMatrix (p ^ 2) =
      Matrix.reindex e e (Matrix.of fun _ _ : Fin 1 ↦ (p : ℝ) - 2) := by
    ext a b
    have ha : a = ⟨p, by rw [hp_set]; simp⟩ := Subtype.ext (by
      have h1 : (a : ℕ) ∈ properDivisorsFinset (p ^ 2) := a.2
      simp only [hp_set, Finset.mem_singleton] at h1; exact h1)
    have hb : b = ⟨p, by rw [hp_set]; simp⟩ := Subtype.ext (by
      have h1 : (b : ℕ) ∈ properDivisorsFinset (p ^ 2) := b.2
      simp only [hp_set, Finset.mem_singleton] at h1; exact h1)
    subst ha hb
    simp only [Matrix.reindex_apply, upsilonSymQuotMatrix_apply, ↓reduceIte, dvd_refl, htot]
    have hp2 : 2 ≤ p := hp.two_le
    rw [show p - 1 - 1 = p - 2 by omega, Nat.cast_sub hp2]
    norm_num
  have hcp : (upsilonSymQuotMatrix (p ^ 2)).charpoly =
      Polynomial.X - Polynomial.C ((p : ℝ) - 2) := by
    rw [hmat, Matrix.charpoly_reindex, Matrix.charpoly, Matrix.det_fin_one]
    simp [Matrix.charmatrix]
  rw [hcp, Polynomial.roots_X_sub_C] at hord
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, not_lt_zero,
    Finset.filter_false, Finset.sum_empty, Nat.zero_le, Finset.filter_true, Finset.sum_singleton,
    e, Equiv.coe_fn_mk, add_zero, tsub_zero, Multiset.replicate_zero, zero_add] at hord
  rw [htot, show p - 1 - 1 = p - 2 by have := hp.two_le; omega] at hord
  rw [hord, add_comm, Multiset.singleton_add]

/-- **Example 5.15 (`\label{p-squared}`)**: for any prime `p`, `Γ(ℤ_{p^2})` is a periodic graph
(with period `2π / (p - 1)`). -/
theorem isPeriodicGraph_zeroDivisorGraph_prime_sq {p : ℕ} (hp : p.Prime) [NeZero (p ^ 2)] :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).IsPeriodicGraph := by
  refine isPeriodicGraph_of_quadratic_spectrum ⟨2 * ((p : ℤ) - 2), 1, Nat.one_pos,
    squarefree_one, fun θ hθ ↦ ?_⟩
  rw [SimpleGraph.spectrumMultiset_def,
    roots_charpoly_adjMatrix_zeroDivisorGraph_prime_sq hp, Multiset.mem_cons,
    Multiset.mem_replicate] at hθ
  rcases hθ with rfl | ⟨_, rfl⟩
  · refine ⟨0, fun _ ↦ Even.zero, ?_⟩
    push_cast; ring
  · refine ⟨2 * (1 - (p : ℤ)), fun _ ↦ ⟨1 - (p : ℤ), by ring⟩, ?_⟩
    rw [Nat.cast_one, Real.sqrt_one]; push_cast; ring

/-- **Example 5.15 (`\label{p-squared}`)**: for any prime `p ≠ 3`, `Γ(ℤ_{p^2})` admits no proper
fractional revival between any two vertices. -/
theorem not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) [NeZero (p ^ 2)] (u v : Ring.nonZeroZeroDivisors (ZMod (p ^ 2))) :
    ¬ HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))) u v := by
  rcases lt_trichotomy p 3 with hlt | rfl | hgt
  · have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    intro hfr
    have huv : u = v := Subtype.ext (by fin_cases u; fin_cases v; rfl)
    exact hfr.ne huv
  · exact absurd rfl hp3
  · exact not_hasProperFractionalRevival_zeroDivisorGraph_prime_pow hp hgt (by omega) u v

private def equivFin2Divisors27 : Fin 2 ≃ properDivisorsFinset 27 where
  toFun i := if i = 0 then ⟨3, by decide⟩ else ⟨9, by decide⟩
  invFun d := if d.1 = 3 then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv d := by
    have hp27 : properDivisorsFinset 27 = {3, 9} := by decide
    apply Subtype.ext
    have hd : (d : ℕ) ∈ properDivisorsFinset 27 := d.2
    simp only [hp27, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h <;> simp [h]

private lemma eigenvalues_upsilonTwentySeven :
    let hM : (upsilonSymQuotMatrix 27).IsHermitian := isHermitian_upsilonSymQuotMatrix 27
    ∃ d₁ d₂ : properDivisorsFinset 27, hM.eigenvalues d₁ = 4 ∧ hM.eigenvalues d₂ = -3 := by
  let hM : (upsilonSymQuotMatrix 27).IsHermitian := isHermitian_upsilonSymQuotMatrix 27
  have hmat : upsilonSymQuotMatrix 27 =
      Matrix.reindex equivFin2Divisors27 equivFin2Divisors27 (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (0 : ℝ)
        else if i = 1 ∧ j = 1 then (1 : ℝ)
        else Real.sqrt 12) := by
    ext a b
    rw [← equivFin2Divisors27.apply_symm_apply a, ← equivFin2Divisors27.apply_symm_apply b]
    generalize equivFin2Divisors27.symm a = i, equivFin2Divisors27.symm b = j
    fin_cases i <;> fin_cases j
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply]
      rw [upsilonSymQuotMatrix_apply, ite_eq_left rfl, ite_eq_right (by decide),
        ite_eq_left (by decide)]
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply]
      rw [upsilonSymQuotMatrix_apply, ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]
      have h12 :
          (27 / (equivFin2Divisors27 0).1).totient *
            (27 / (equivFin2Divisors27 1).1).totient = 12 := by decide
      congr 1; exact_mod_cast h12
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply]
      rw [upsilonSymQuotMatrix_apply, ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]
      have h12 :
          (27 / (equivFin2Divisors27 1).1).totient *
            (27 / (equivFin2Divisors27 0).1).totient = 12 := by decide
      congr 1; exact_mod_cast h12
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply]
      rw [upsilonSymQuotMatrix_apply, ite_eq_left rfl, ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)]
      have h1 : (27 / (equivFin2Divisors27 1).1).totient - 1 = 1 := by decide
      exact_mod_cast h1
  have hcp : (upsilonSymQuotMatrix 27).charpoly =
      (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C (-3)) := by
    rw [hmat, Matrix.charpoly_reindex, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte,
      zero_ne_one, and_false, one_ne_zero]
    norm_num
    simp only [map_ofNat]
    ring
  have hprod : ∏ d : properDivisorsFinset 27, (Polynomial.X - Polynomial.C (hM.eigenvalues d)) =
      (Polynomial.X - Polynomial.C (4 : ℝ)) * (Polynomial.X - Polynomial.C (-3 : ℝ)) := by
    rw [← hcp, hM.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hr4 :
      (∏ d : properDivisorsFinset 27,
        (Polynomial.X - Polynomial.C (hM.eigenvalues d))).eval 4 = 0 := by
    rw [hprod]; simp
  have hrm3 :
      (∏ d : properDivisorsFinset 27,
        (Polynomial.X - Polynomial.C (hM.eigenvalues d))).eval (-3 : ℝ) = 0 := by
    rw [hprod]; simp
  rw [Polynomial.eval_prod] at hr4 hrm3
  obtain ⟨d₁, _, hd₁⟩ := Finset.prod_eq_zero_iff.mp hr4
  obtain ⟨d₂, _, hd₂⟩ := Finset.prod_eq_zero_iff.mp hrm3
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hd₁ hd₂
  exact ⟨d₁, d₂, hd₁.symm, hd₂.symm⟩

private lemma four_and_neg_three_mem_support_twenty_seven (u : Ring.nonZeroZeroDivisors (ZMod 27)) :
    (4 : ℝ) ∈ (SimpleGraph.zeroDivisorGraph (ZMod 27)).eigenvalueSupport u ∧
      (-3 : ℝ) ∈ (SimpleGraph.zeroDivisorGraph (ZMod 27)).eigenvalueSupport u := by
  let hM : (upsilonSymQuotMatrix 27).IsHermitian := isHermitian_upsilonSymQuotMatrix 27
  have hev_mem : ∀ d : properDivisorsFinset 27,
      hM.eigenvalues d ∈ (SimpleGraph.zeroDivisorGraph (ZMod 27)).eigenvalueSupport u := by
    intro d
    set lam : ℝ := hM.eigenvalues d
    let y : properDivisorsFinset 27 → ℝ := ⇑(hM.eigenvectorBasis d)
    have hy_ne : y ≠ 0 := by
      intro h0
      have hnorm := hM.eigenvectorBasis.orthonormal.1 d
      have hzero : hM.eigenvectorBasis d = 0 := by ext q; exact congrFun h0 q
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hy_eig : upsilonSymQuotMatrix 27 *ᵥ y = lam • y := hM.mulVec_eigenvectorBasis d
    have htot9 : Nat.totient 9 = 6 := by decide
    have htot3 : Nat.totient 3 = 2 := by decide
    have hrow3 : Real.sqrt 12 * y ⟨9, by decide⟩ = lam * y ⟨3, by decide⟩ := by
      have h0 := congrFun hy_eig ⟨3, by decide⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h0
      have hp27 : (Finset.univ : Finset (properDivisorsFinset 27)) =
          {⟨3, by decide⟩, ⟨9, by decide⟩} := by decide
      rw [hp27, Finset.sum_pair (by decide)] at h0
      have h33 : upsilonSymQuotMatrix 27 ⟨3, by decide⟩ ⟨3, by decide⟩ = 0 := by
        rw [upsilonSymQuotMatrix_apply]; norm_num
      have h39 : upsilonSymQuotMatrix 27 ⟨3, by decide⟩ ⟨9, by decide⟩ = Real.sqrt 12 := by
        simp only [upsilonSymQuotMatrix_apply, Subtype.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
          upsilonGraph_adj, ne_eq, not_false_eq_true, Nat.reduceMul, dvd_refl, and_self,
          Nat.reduceDiv, htot9, htot3]
        norm_num
      rw [h33, h39, zero_mul, zero_add] at h0
      exact h0
    have hs6_ne : Real.sqrt 12 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hy_all : ∀ q : properDivisorsFinset 27, y q ≠ 0 := by
      intro q hq0
      have hp27 : properDivisorsFinset 27 = {3, 9} := by decide
      have hq_cases : q = ⟨3, by decide⟩ ∨ q = ⟨9, by decide⟩ := by
        have hmem : (q : ℕ) ∈ properDivisorsFinset 27 := q.2
        simp only [hp27, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      have hboth : y ⟨3, by decide⟩ = 0 ∧ y ⟨9, by decide⟩ = 0 := by
        rcases hq_cases with rfl | rfl
        · rw [hq0, mul_zero] at hrow3
          exact ⟨hq0, (mul_eq_zero.mp hrow3).resolve_left hs6_ne⟩
        · rw [hq0, mul_zero] at hrow3
          have hlam_ne : lam ≠ 0 := fun h0 ↦ by
            have hroot := not_isRoot_zero_charpoly_upsilonSymQuotMatrix 27 (by decide)
            have hev0 : (upsilonSymQuotMatrix 27).charpoly.eval 0 = 0 := by
              rw [hM.charpoly_eq, Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [lam, h0])
            exact hroot hev0
          exact ⟨(mul_eq_zero.mp hrow3.symm).resolve_left hlam_ne, hq0⟩
      apply hy_ne
      ext q'
      have hmem : (q' : ℕ) ∈ properDivisorsFinset 27 := q'.2
      simp only [hp27, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have hq' : q' = ⟨3, by decide⟩ := Subtype.ext h
        rw [hq']; exact hboth.1
      · have hq' : q' = ⟨9, by decide⟩ := Subtype.ext h
        rw [hq']; exact hboth.2
    let G := SimpleGraph.zeroDivisorGraph (ZMod 27)
    let x : Ring.nonZeroZeroDivisors (ZMod 27) → ℝ :=
      normPartitionCharMatrix (zdgDivisor 27) *ᵥ y
    have hx_eig : G.adjMatrix ℝ *ᵥ x = lam • x := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec y,
        adjMatrix_mul_normPartitionCharMatrix_of_isEquitablePartition
          (zdgDivisor_surjective 27) (isEquitablePartition_zdgDivisor 27),
        ← upsilonSymQuotMatrix_eq_symmetrizedEquitableQuotient 27,
        ← Matrix.mulVec_mulVec y, hy_eig, Matrix.mulVec_smul]
    have hcell_pos : 0 < (Finset.univ.filter (fun z ↦ zdgDivisor 27 z = zdgDivisor 27 u)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    have hxu : x u ≠ 0 := by
      have hval : x u =
          (Real.sqrt
            ((Finset.univ.filter (fun z ↦ zdgDivisor 27 z = zdgDivisor 27 u)).card : ℝ))⁻¹ *
            y (zdgDivisor 27 u) := by
        simp only [x, Matrix.mulVec, dotProduct, normPartitionCharMatrix_apply]
        rw [Finset.sum_eq_single (zdgDivisor 27 u)]
        · simp
        · intro j _ hju; simp [Ne.symm hju]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hval]
      exact mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hcell_pos)))
        (hy_all _)
    have hx_fix : G.spectralProj lam *ᵥ x = x := G.spectralProj_mulVec_eq_self hx_eig
    by_contra hnot
    have hzero : G.spectralProj lam *ᵥ Pi.single u 1 = 0 :=
      not_ne_iff.mp ((G.mem_eigenvalueSupport_iff u lam).not.mp hnot)
    have hdot :=
      calc x u = x ⬝ᵥ Pi.single u (1 : ℝ) := by simp
        _ = (G.spectralProj lam *ᵥ x) ⬝ᵥ Pi.single u 1 := by rw [hx_fix]
        _ = Pi.single u (1 : ℝ) ⬝ᵥ (G.spectralProj lam *ᵥ x) := dotProduct_comm _ _
        _ = (Pi.single u (1 : ℝ) ᵥ* G.spectralProj lam) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
        _ = (Pi.single u (1 : ℝ) ᵥ* (G.spectralProj lam)ᵀ) ⬝ᵥ x := by rw [G.spectralProj_transpose]
        _ = (G.spectralProj lam *ᵥ Pi.single u 1) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
        _ = 0 := by rw [hzero, zero_dotProduct]
    exact hxu hdot
  obtain ⟨d₁, d₂, hd₁, hd₂⟩ := eigenvalues_upsilonTwentySeven
  exact ⟨hd₁ ▸ hev_mem d₁, hd₂ ▸ hev_mem d₂⟩

/-- **Example 5.16 (`\label{p-cubed}`, `n = 27 = 3^3`)**: on `Γ(ℤ_{27})`, vertices `9` and `18`
are strongly cospectral true twins with `Φ^+_{9, 18} = {4, -3}` and `θ = -1`, admitting proper
fractional revival at `τ = 2π / 7` with angle `γ = 5π / 7` and transition amplitudes
`α = e^{i ζ} cos(5π / 7)` and `β = i e^{i ζ} sin(5π / 7)` (for `ζ = 3π / 7`), giving transition
probabilities `‖α‖^2 = cos^2(5π / 7)` and `‖β‖^2 = sin^2(5π / 7)`. -/
theorem hasProperFractionalRevivalAt_zeroDivisorGraph_twenty_seven :
    let u : Ring.nonZeroZeroDivisors (ZMod 27) := ⟨(9 : ZMod 27), by decide⟩
    let v : Ring.nonZeroZeroDivisors (ZMod 27) := ⟨(18 : ZMod 27), by decide⟩
    let G := SimpleGraph.zeroDivisorGraph (ZMod 27)
    let τ : ℝ := 2 * Real.pi / 7
    let ζ : ℝ := 3 * Real.pi / 7
    let γ : ℝ := 5 * Real.pi / 7
    let α : ℂ := Complex.exp (Complex.I * (ζ : ℂ)) * Complex.cos (γ : ℂ)
    let β : ℂ := Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * Complex.sin (γ : ℂ)
    AreTwins G u v ∧
      G.AreStronglyCospectral u v ∧
      strongCospectralPlusSupport G u v = {4, -3} ∧
      HasProperFractionalRevivalAt G u v α β τ ∧
      ‖α‖ ^ 2 = Real.cos γ ^ 2 ∧
      ‖β‖ ^ 2 = Real.sin γ ^ 2 := by
  intro u v G τ ζ γ α β
  have htwins : AreTwins G u v := by
    refine ⟨by decide, fun w ↦ ?_⟩
    fin_cases w <;> decide
  have hneg1 : ¬ (upsilonSymQuotMatrix 27).charpoly.IsRoot (-1) :=
    not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_pow Nat.prime_three 3
  have hsc : G.AreStronglyCospectral u v :=
    (areStronglyCospectral_zeroDivisorGraph_iff hneg1 htwins.1).mpr (by decide)
  obtain ⟨h4_mem, hm3_mem⟩ := four_and_neg_three_mem_support_twenty_seven u
  have h4_plus : (4 : ℝ) ∈ strongCospectralPlusSupport G u v := by
    rw [strongCospectralPlusSupport_eq_erase_of_areTwins htwins, Finset.mem_erase]
    refine ⟨?_, h4_mem⟩
    have : twinEigenvalue G u v = -1 := twinEigenvalue_of_adj G (by decide)
    linarith
  have hm3_plus : (-3 : ℝ) ∈ strongCospectralPlusSupport G u v := by
    rw [strongCospectralPlusSupport_eq_erase_of_areTwins htwins, Finset.mem_erase]
    refine ⟨?_, hm3_mem⟩
    have : twinEigenvalue G u v = -1 := twinEigenvalue_of_adj G (by decide)
    linarith
  have hplus_eq : strongCospectralPlusSupport G u v = {4, -3} := by
    apply Finset.Subset.antisymm
    · intro θ hθ
      rw [strongCospectralPlusSupport_eq_erase_of_areTwins htwins, Finset.mem_erase] at hθ
      have hroot := Multiset.mem_toFinset.mp (G.eigenvalueSupport_subset_roots u hθ.2)
      rw [roots_charpoly_adjMatrix_zeroDivisorGraph 27] at hroot
      simp only [Multiset.mem_add, Multiset.mem_replicate] at hroot
      have hθ_ne_m1 : θ ≠ -1 := by
        have htw : twinEigenvalue G u v = -1 := twinEigenvalue_of_adj G (by decide)
        rw [htw] at hθ; exact hθ.1
      rcases hroot with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hroot_C
      · exfalso
        have h0 : (0 : ℝ) ∈ G.eigenvalueSupport u := hθ.2
        exact (zero_notMem_eigenvalueSupport_of_dvd_sq (d := zdgDivisor 27 u) (by decide)
          (not_isRoot_zero_charpoly_upsilonSymQuotMatrix 27 (by decide)) rfl).2 h0
      · exact absurd rfl hθ_ne_m1
      · have hev : (upsilonSymQuotMatrix 27).charpoly.eval θ = 0 :=
          (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hroot_C
        have hM : (upsilonSymQuotMatrix 27).IsHermitian := isHermitian_upsilonSymQuotMatrix 27
        rw [hM.charpoly_eq, Polynomial.eval_prod] at hev
        obtain ⟨d, _, hd⟩ := Finset.prod_eq_zero_iff.mp hev
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
          RCLike.ofReal_real_eq_id, id_eq] at hd
        obtain ⟨d₁, d₂, hd₁, hd₂⟩ := eigenvalues_upsilonTwentySeven
        have h_eq : d = d₁ ∨ d = d₂ := by
          have hd₁₂ : d₁ ≠ d₂ := fun heq ↦ by rw [heq, hd₂] at hd₁; norm_num at hd₁
          let S : Finset (properDivisorsFinset 27) := {⟨3, by decide⟩, ⟨9, by decide⟩}
          have hp27 : (Finset.univ : Finset (properDivisorsFinset 27)) = S := by decide
          have hd_mem : d ∈ S := hp27 ▸ Finset.mem_univ d
          have hd₁_mem : d₁ ∈ S := hp27 ▸ Finset.mem_univ d₁
          have hd₂_mem : d₂ ∈ S := hp27 ▸ Finset.mem_univ d₂
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd_mem hd₁_mem hd₂_mem
          rcases hd_mem with rfl | rfl <;> rcases hd₁_mem with rfl | rfl <;>
            rcases hd₂_mem with rfl | rfl <;> simp_all
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h_eq with rfl | rfl
        · exact Or.inl (hd.trans hd₁)
        · exact Or.inr (hd.trans hd₂)
    · intro θ hθ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · exact h4_plus
      · exact hm3_plus
  have hθ_eq : twinEigenvalue G u v = -1 := twinEigenvalue_of_adj G (by decide)
  have halign : Complex.exp (Complex.I * (τ : ℂ) * ((4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ) * ((-3 : ℝ) : ℂ)) := by
    refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := 1) ?_
    dsimp [τ]; push_cast; ring
  have hwalk := quantumWalk_apply_eq_cos_sin_of_areTwins htwins hsc (τ := τ) (μ₁ := (4 : ℝ))
    fun θ hθ ↦ by
      rw [hplus_eq, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · rfl
      · exact halign.symm
  have hphase_eq : τ * ((4 : ℝ) + twinEigenvalue G u v) / 2 = ζ := by
    rw [hθ_eq]; dsimp [τ, ζ]; ring
  have hangle_eq : τ * ((4 : ℝ) - twinEigenvalue G u v) / 2 = γ := by
    rw [hθ_eq]; dsimp [τ, γ]; ring
  have huu : G.quantumWalk τ u u = α := by
    rw [hwalk.1, hphase_eq, hangle_eq, Complex.ofReal_cos]
  have huv : G.quantumWalk τ u v = β := by
    rw [hwalk.2, hphase_eq, hangle_eq, Complex.ofReal_sin]
  have hnorm_alpha : ‖α‖ ^ 2 = Real.cos γ ^ 2 := by
    dsimp [α]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_cos,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_beta : ‖β‖ ^ 2 = Real.sin γ ^ 2 := by
    dsimp [β]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal,
      one_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_sq : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    rw [hnorm_alpha, hnorm_beta]
    exact Real.cos_sq_add_sin_sq γ
  have hbeta_ne : β ≠ 0 := by
    intro h0
    have hsq0 : ‖β‖ ^ 2 = 0 := by rw [h0]; simp
    rw [hnorm_beta, sq_eq_zero_iff] at hsq0
    have hsin_pos : 0 < Real.sin γ := by
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · dsimp [γ]; positivity
      · dsimp [γ]; linarith [Real.pi_pos]
    exact hsin_pos.ne' hsq0
  refine ⟨htwins, hsc, hplus_eq,
    ⟨⟨htwins.1, by dsimp [τ]; positivity, huu, huv, hsum_sq⟩, hbeta_ne⟩,
    hnorm_alpha, hnorm_beta⟩

end PrimePowers

/-! ### 2. Semiprimes and Bipartite Zero-Divisor Graphs: Theorems 5.17 and 5.18 -/

section SemiprimesAndBipartite

private lemma properDivisorsFinset_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    properDivisorsFinset (p * q) = {p, q} := by
  ext d
  simp only [mem_properDivisorsFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd_dvd, hd1, hdpq⟩
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p) with hgcd1 | hgcdp
    · have hcop : Nat.Coprime d p := hgcd1
      have hdq : d ∣ q := hcop.dvd_of_dvd_mul_left hd_dvd
      rcases (Nat.dvd_prime hq).mp hdq with rfl | rfl
      · omega
      · exact Or.inr rfl
    · have hpd : p ∣ d := hgcdp ▸ Nat.gcd_dvd_left d p
      obtain ⟨k, rfl⟩ := hpd
      have hkq : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd_dvd
      rcases (Nat.dvd_prime hq).mp hkq with rfl | rfl
      · exact Or.inl (mul_one p)
      · omega
  · rintro (rfl | rfl)
    · exact ⟨dvd_mul_right d q, hp.one_lt, lt_mul_of_one_lt_right hp.pos hq.one_lt⟩
    · exact ⟨dvd_mul_left d p, hq.one_lt, lt_mul_of_one_lt_left hq.pos hp.one_lt⟩

/-- **Theorem 5.17 (`\label{fr-pq}`, spectrum)**: for distinct primes `p` and `q`, the adjacency
spectrum multiset of `Γ(ℤ_{pq})` is `{±√((p - 1)(q - 1)), 0^{(p + q - 4)}}`. -/
theorem roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p * q)] :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).adjMatrix ℝ).charpoly.roots =
      Real.sqrt (((p - 1) * (q - 1) : ℕ) : ℝ) ::ₘ
        (-Real.sqrt (((p - 1) * (q - 1) : ℕ) : ℝ)) ::ₘ
        Multiset.replicate (p + q - 4) (0 : ℝ) := by
  have hpq_set : properDivisorsFinset (p * q) = {p, q} :=
    properDivisorsFinset_prime_mul_prime hp hq hpq
  let e : Fin 2 ≃ properDivisorsFinset (p * q) :=
    { toFun := fun i ↦ if i = 0 then ⟨p, by rw [hpq_set]; simp⟩ else ⟨q, by rw [hpq_set]; simp⟩
      invFun := fun d ↦ if d.1 = p then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hpq.symm]
      right_inv := fun d ↦ by
        apply Subtype.ext
        have hd := d.2
        simp only [hpq_set, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with h | h <;> simp [h, hpq.symm] }
  have hndvd_p : ¬ p * q ∣ p ^ 2 := by
    rw [sq]; intro hdvd
    have hq_dvd_p : q ∣ p := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p).symm
  have hndvd_q : ¬ p * q ∣ q ^ 2 := by
    rw [sq, mul_comm p q]; intro hdvd
    have hp_dvd_q : p ∣ q := (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q)
  have hord := roots_charpoly_adjMatrix_zeroDivisorGraph_ordered (n := p * q) (ξ := 2) (t := 2)
    (le_refl 2) e (fun i ↦ by
      fin_cases i
      · simp [e, hndvd_p]
      · simp [e, hndvd_q])
  have hdiv_p : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
  have hdiv_q : p * q / q = p := Nat.mul_div_cancel p hq.pos
  have htot_p : (p * q / p).totient = q - 1 := by rw [hdiv_p, Nat.totient_prime hq]
  have htot_q : (p * q / q).totient = p - 1 := by rw [hdiv_q, Nat.totient_prime hp]
  set s : ℝ := Real.sqrt (((p - 1) * (q - 1) : ℕ) : ℝ)
  have hmat : upsilonSymQuotMatrix (p * q) =
      Matrix.reindex e e (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else s) := by
    ext a b
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
    generalize e.symm a = i, e.symm b = j
    fin_cases i <;> fin_cases j <;>
      simp [e, upsilonSymQuotMatrix_apply, htot_p, htot_q, mul_comm, s,
        hpq, hpq.symm, hndvd_p, hndvd_q]
  have hcp : (upsilonSymQuotMatrix (p * q)).charpoly =
      (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s)) := by
    rw [hmat, Matrix.charpoly_reindex, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, zero_add, zero_mul, zero_sub, map_zero, sub_zero,
      Polynomial.C_neg, Polynomial.C_mul]
    ring
  have hs_ne : s ≠ -s := by
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by have := hp.two_le; omega) (by have := hq.two_le; omega)))
    linarith
  have hroots_C : (upsilonSymQuotMatrix (p * q)).charpoly.roots = {s, -s} := by
    rw [hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero s) (Polynomial.X_sub_C_ne_zero (-s))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hsum_val :
      (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2), Nat.totient (p * q / (e i).1)) - 2 =
        p + q - 4 := by
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2) = Finset.univ := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Fin.sum_univ_two]
    simp [e, htot_p, htot_q]
    have := hp.two_le; have := hq.two_le; omega
  have hfilt_ge : Finset.univ.filter (fun i : Fin 2 ↦ 2 ≤ i.1) = ∅ := by
    ext i; fin_cases i <;> simp
  rw [hroots_C, hsum_val, hfilt_ge] at hord
  simp only [Finset.sum_empty, Nat.add_sub_cancel, Multiset.replicate_zero, add_zero] at hord
  rw [hord, add_comm]
  rfl

/-- **Theorem 5.17 (`\label{fr-pq}`, global periodicity)**: for distinct primes `p` and `q`,
`Γ(ℤ_{pq})` is periodic (at time `2π / √((p - 1)(q - 1))`). -/
theorem isPeriodicGraph_zeroDivisorGraph_prime_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p * q)] :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsPeriodicGraph := by
  set D : ℕ := (p - 1) * (q - 1)
  have hD_pos : 0 < D :=
    Nat.mul_pos (by have := hp.two_le; omega) (by have := hq.two_le; omega)
  obtain ⟨s, Δ, hs_pos, hΔ_pos, hsf, hdecomp⟩ := exists_sq_mul_squarefree_pos D hD_pos
  have hsqrt_D : Real.sqrt (D : ℝ) = (s : ℝ) * Real.sqrt Δ := by
    have h1 : (D : ℝ) = ((s : ℝ) * Real.sqrt Δ) ^ 2 := by
      have hcast : (D : ℝ) = ((s ^ 2 * Δ : ℕ) : ℝ) := by exact_mod_cast hdecomp
      rw [hcast]; push_cast; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
    rw [h1, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg s) (Real.sqrt_nonneg Δ))]
  refine isPeriodicGraph_of_quadratic_spectrum ⟨0, Δ, hΔ_pos, hsf, fun θ hθ ↦ ?_⟩
  rw [SimpleGraph.spectrumMultiset_def,
    roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime hp hq hpq,
    Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_replicate] at hθ
  rcases hθ with rfl | rfl | ⟨_, rfl⟩
  · refine ⟨2 * (s : ℤ), fun _ ↦ ⟨(s : ℤ), by ring⟩, ?_⟩
    rw [hsqrt_D]; push_cast; ring
  · refine ⟨-2 * (s : ℤ), fun _ ↦ ⟨-(s : ℤ), by ring⟩, ?_⟩
    rw [hsqrt_D]; push_cast; ring
  · refine ⟨0, fun _ ↦ Even.zero, ?_⟩
    push_cast; ring

/-- **Theorem 5.17 (`\label{fr-pq}`, star center period)**: for an odd prime `q`, in
`Γ(ℤ_{2q}) ≃g K_{1, q - 1}`, the central vertex `q` forms a singleton cell so `0 ∉ Φ_q`, and it is
periodic at `τ = π / √(q - 1)`. -/
theorem isPeriodicAt_zeroDivisorGraph_two_mul_prime_center {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) [NeZero (2 * q)] :
    let u₀ : Ring.nonZeroZeroDivisors (ZMod (2 * q)) :=
      ⟨(q : ZMod (2 * q)), ZMod.natCast_mem_nonZeroZeroDivisors
        (dvd_mul_left q 2) hq.one_lt (lt_mul_of_one_lt_left hq.pos (by decide))⟩
    (SimpleGraph.zeroDivisorGraph (ZMod (2 * q))).IsPeriodicAt u₀
      (Real.pi / Real.sqrt ((q - 1 : ℕ) : ℝ)) := by
  intro u₀
  let G := SimpleGraph.zeroDivisorGraph (ZMod (2 * q))
  have hgcd_u₀ : Nat.gcd u₀.1.val (2 * q) = q := by
    have hlt : q < 2 * q := lt_mul_of_one_lt_left hq.pos (by decide)
    rw [ZMod.val_natCast_of_lt hlt]
    exact Nat.gcd_eq_left (dvd_mul_left q 2)
  have hdiv_u₀ : (zdgDivisor (2 * q) u₀).1 = q := hgcd_u₀
  have hcell_one :
      (Finset.univ.filter (fun x ↦ zdgDivisor (2 * q) x = zdgDivisor (2 * q) u₀)).card = 1 := by
    rw [card_filter_zdgDivisor_eq, hdiv_u₀, Nat.mul_div_cancel _ hq.pos]
    decide
  have h0_not : (0 : ℝ) ∉ G.eigenvalueSupport u₀ := by
    intro hmem
    have hproj := spectralProj_zero_mulVec_single_of_not_dvd_sq (n := 2 * q) (by omega)
      (d := zdgDivisor (2 * q) u₀) (by
        rw [hdiv_u₀, sq]; intro hdvd
        exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
          ((Nat.mul_dvd_mul_iff_right hq.pos).mp hdvd)).symm) rfl
    rw [hcell_one] at hproj
    have hzero : G.spectralProj 0 *ᵥ Pi.single u₀ 1 = 0 := by
      dsimp only [G]
      rw [hproj]
      ext x
      by_cases hxu : x = u₀
      · subst hxu; simp [zdgCellVec_apply]
      · have hne_d : zdgDivisor (2 * q) x ≠ zdgDivisor (2 * q) u₀ := by
          intro heq
          have hsub : ({x, u₀} : Finset _) ⊆
              Finset.univ.filter (fun z ↦ zdgDivisor (2 * q) z = zdgDivisor (2 * q) u₀) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hxu, hcell_one] at hle
          omega
        simp [Pi.single_eq_of_ne hxu, zdgCellVec_apply, hne_d]
    exact ((G.mem_eigenvalueSupport_iff u₀ 0).mp hmem) hzero
  set s : ℝ := Real.sqrt ((q - 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hq.two_le; omega))
  rw [G.isPeriodicAt_iff_norm_eq_one]
  refine ⟨div_pos Real.pi_pos hs_pos, ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty u₀
  have hmem_s : ∀ θ ∈ G.eigenvalueSupport u₀, θ = s ∨ θ = -s := by
    intro θ hθ
    have hr := Multiset.mem_toFinset.mp (G.eigenvalueSupport_subset_roots u₀ hθ)
    rw [roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime Nat.prime_two hq hq2.symm] at hr
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hr
    rcases hr with rfl | rfl | ⟨_, rfl⟩
    · exact Or.inl (by simp [s])
    · exact Or.inr (by simp [s])
    · exact absurd hθ h0_not
  rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport _ u₀ u₀]
  have hsum_eq : ∑ θ ∈ G.eigenvalueSupport u₀,
      Complex.exp (Complex.I * ((Real.pi / s : ℝ) : ℂ) * (θ : ℂ)) * (G.spectralProj θ u₀ u₀ : ℂ) =
      Complex.exp (Complex.I * ((Real.pi / s : ℝ) : ℂ) * (θ₀ : ℂ)) *
        ∑ θ ∈ G.eigenvalueSupport u₀, (G.spectralProj θ u₀ u₀ : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    have hexp1 : Complex.exp (Complex.I * ((Real.pi / s : ℝ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / s : ℝ) : ℂ) * (θ₀ : ℂ)) := by
      rcases hmem_s θ hθ with rfl | rfl <;> rcases hmem_s θ₀ hθ₀ with rfl | rfl
      · rfl
      · refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := 1) ?_
        rw [sub_neg_eq_add, mul_add, div_mul_cancel₀ Real.pi hs_pos.ne']; push_cast; ring
      · refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := -1) ?_
        rw [mul_sub, mul_neg, div_mul_cancel₀ Real.pi hs_pos.ne']; push_cast; ring
      · rfl
    rw [hexp1]
  rw [hsum_eq, ← Complex.ofReal_sum, G.sum_spectralProj_eigenvalueSupport_diag u₀,
    Complex.ofReal_one, mul_one,
    show Complex.I * ((Real.pi / s : ℝ) : ℂ) * (θ₀ : ℂ) =
      ((Real.pi / s * θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Theorem 5.17 (`\label{fr-pq}`, star leaf period)**: for an odd prime `q`, any leaf `x` in
the cell `V_2` of `Γ(ℤ_{2q})` has `0 ∈ Φ_x` and is therefore not periodic at `τ = π / √(q - 1)`
(its minimum period is `2π / √(q - 1)`). -/
theorem not_isPeriodicAt_zeroDivisorGraph_two_mul_prime_leaf_half {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) [NeZero (2 * q)]
    {x : Ring.nonZeroZeroDivisors (ZMod (2 * q))} (hx : (zdgDivisor (2 * q) x).1 = 2) :
    ¬ (SimpleGraph.zeroDivisorGraph (ZMod (2 * q))).IsPeriodicAt x
      (Real.pi / Real.sqrt ((q - 1 : ℕ) : ℝ)) := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod (2 * q))
  have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
  have hcell_ge2 :
      2 ≤ (Finset.univ.filter (fun z ↦ zdgDivisor (2 * q) z = zdgDivisor (2 * q) x)).card := by
    rw [card_filter_zdgDivisor_eq, hx, Nat.mul_div_cancel_left q (by decide), Nat.totient_prime hq]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (Finset.univ.filter (fun z ↦ zdgDivisor (2 * q) z = zdgDivisor (2 * q) x)).card)
  obtain ⟨y, hxy⟩ : ∃ y, AreTwins G x y := by
    by_cases hxa : x = a
    · subst hxa
      exact ⟨b, hab, (forall_adj_iff_gcd_eq x b).mpr
        (congrArg Subtype.val (Finset.mem_filter.mp hb).2).symm⟩
    · exact ⟨a, hxa, (forall_adj_iff_gcd_eq x a).mpr
        (congrArg Subtype.val (Finset.mem_filter.mp ha).2).symm⟩
  have hnot_adj : ¬ G.Adj x y := by
    intro hadj
    have h2 : 2 * q ∣ 2 * 2 := by
      have hg := (forall_adj_iff_gcd_eq x y).mp hxy.2
      have hstr_x : x ∈ ZMod.zeroDivisorStratum (2 * q) 2 := hx
      have hstr_y : y ∈ ZMod.zeroDivisorStratum (2 * q) 2 := hg.symm.trans hx
      exact (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hstr_x hstr_y hxy.1).mp hadj
    have : 2 * q ≤ 4 := Nat.le_of_dvd (by decide) h2
    omega
  have h0_mem : (0 : ℝ) ∈ G.eigenvalueSupport x := by
    rw [← twinEigenvalue_of_not_adj G hnot_adj]
    exact twinEigenvalue_mem_eigenvalueSupport hxy
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let u₀ : Ring.nonZeroZeroDivisors (ZMod (2 * q)) :=
      ⟨(q : ZMod (2 * q)), ZMod.natCast_mem_nonZeroZeroDivisors
        (dvd_mul_left q 2) hq.one_lt (lt_mul_of_one_lt_left hq.pos (by decide))⟩
    refine ⟨u₀, fun z ↦ ?_⟩
    by_cases hzu : z = u₀
    · rw [hzu]
    · have hadj : G.Adj u₀ z := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hzu)]
        have hlt : q < 2 * q := lt_mul_of_one_lt_left hq.pos (by decide)
        rw [ZMod.val_natCast_of_lt hlt]
        have hdvd_gcd : (zdgDivisor (2 * q) z).1 ∣ z.1.val := Nat.gcd_dvd_left _ _
        have hd_cases := properDivisorsFinset_prime_mul_prime Nat.prime_two hq hq2.symm
        have hmem_d := (zdgDivisor (2 * q) z).2
        simp only [hd_cases, Finset.mem_insert, Finset.mem_singleton] at hmem_d
        rcases hmem_d with h2 | hq_eq
        · have h2_dvd : 2 ∣ z.1.val := by convert hdvd_gcd using 1; exact h2.symm
          obtain ⟨k, hk⟩ := h2_dvd
          exact ⟨k, by rw [hk]; ring⟩
        · exfalso
          have hzq : z = u₀ := by
            apply Subtype.ext
            have h2q : 2 * q ∣ z.1.val ∨ z.1.val = q := by
              have hq_dvd : q ∣ z.1.val := by convert hdvd_gcd using 1; exact hq_eq.symm
              obtain ⟨k, hk⟩ := hq_dvd
              have hlt_z : z.1.val < 2 * q := ZMod.val_lt z.1
              have hk_lt : k < 2 := by nlinarith
              interval_cases k
              · simp only [mul_zero] at hk
                have hgcd_q : Nat.gcd z.1.val (2 * q) = q := hq_eq
                rw [hk] at hgcd_q
                simp only [Nat.gcd_zero_left] at hgcd_q
                have := hq.pos
                omega
              · right; omega
            rcases h2q with hdiv | heq
            · exfalso
              have := ZMod.val_lt z.1
              have := Nat.le_of_dvd (by
                by_contra! h0
                have hz0 : z.1 = 0 := (ZMod.val_eq_zero z.1).mp (by omega)
                exact z.2.1 (by simp [hz0])) hdiv
              omega
            · rw [← ZMod.natCast_zmod_val z.1, heq]
          exact hzu hzq
      exact hadj.reachable
  have hSymm : Matrix.IsSymm (G.adjMatrix ℝ) := G.isSymm_adjMatrix
  have hA : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hperron_mem : Matrix.IsSymm.maxEigenvalue hSymm ∈ G.eigenvalueSupport x :=
    maxEigenvalue_mem_eigenvalueSupport_of_connected hconn hA x
  set s : ℝ := Real.sqrt ((q - 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs_eq : Real.sqrt (((2 - 1) * (q - 1) : ℕ) : ℝ) = s := by simp [s]
  have hperron_eq : Matrix.IsSymm.maxEigenvalue hSymm = s := by
    have hr := Multiset.mem_toFinset.mp (G.eigenvalueSupport_subset_roots x hperron_mem)
    rw [roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime Nat.prime_two hq hq2.symm,
      hs_eq] at hr
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hr
    have hpos_eig : 0 < Matrix.IsSymm.maxEigenvalue hSymm := by
      obtain ⟨p⟩ := hconn x y
      cases p with
      | nil => exact absurd rfl hxy.1
      | @cons _ z _ hxz _ =>
        have hx_ne_z : x ≠ z := hxz.ne
        let w : Ring.nonZeroZeroDivisors (ZMod (2 * q)) → ℝ := Pi.single x 1 + Pi.single z 1
        have hww : w ⬝ᵥ w = 2 := by
          simp only [w, dotProduct_add, dotProduct_single, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hx_ne_z, Pi.single_eq_of_ne hx_ne_z.symm, mul_one]
          norm_num
        have hwAw : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = 2 := by
          simp only [w, add_dotProduct, single_dotProduct, Matrix.mulVec_apply, dotProduct_add,
            dotProduct_single, mul_one]
          simp [hxz, hxz.symm]
          norm_num
        have hray := Matrix.IsSymm.dotProduct_mulVec_le_maxEigenvalue_mul hSymm w
        rw [hww, hwAw] at hray
        linarith
    rcases hr with h | h | ⟨_, h⟩
    · exact h
    · linarith
    · linarith
  intro hper
  have hexp := hper.exp_sub_eq_one hperron_mem h0_mem
  rw [hperron_eq, sub_zero] at hexp
  have heq_pi : Complex.I * ((Real.pi / s : ℝ) : ℂ) * (s : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp [hs_pos.ne']
  rw [heq_pi, Complex.exp_pi_mul_I] at hexp
  norm_num at hexp

/-- **Theorem 5.17 (`\label{fr-pq}`, proper fractional revival)**: for distinct primes `p` and
`q`, `Γ(ℤ_{pq})` admits proper fractional revival between some pair of vertices if and only if
`p = 3` or `q = 3`. -/
theorem exists_hasProperFractionalRevival_zeroDivisorGraph_prime_mul_prime_iff {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p * q)] :
    (∃ u v : Ring.nonZeroZeroDivisors (ZMod (p * q)),
      HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod (p * q))) u v) ↔
      p = 3 ∨ q = 3 := by
  constructor
  · rintro ⟨u, v, hfr⟩
    by_contra! hne3
    obtain ⟨hp3, hq3⟩ := hne3
    let G := SimpleGraph.zeroDivisorGraph (ZMod (p * q))
    have hcell_ne2 : ∀ d : properDivisorsFinset (p * q),
        (Finset.univ.filter (fun x ↦ zdgDivisor (p * q) x = d)).card ≠ 2 := by
      intro d
      rw [card_filter_zdgDivisor_eq]
      have hd : (d : ℕ) ∈ properDivisorsFinset (p * q) := d.2
      simp only [properDivisorsFinset_prime_mul_prime hp hq hpq, Finset.mem_insert,
        Finset.mem_singleton] at hd
      rcases hd with h | h
      · rw [h, Nat.mul_div_cancel_left q hp.pos, Nat.totient_prime hq]
        omega
      · rw [h, Nat.mul_div_cancel p hq.pos, Nat.totient_prime hp]
        omega
    have hneg1 : ¬ (upsilonSymQuotMatrix (p * q)).charpoly.IsRoot (-1) := by
      intro hroot
      have hmem : (-1 : ℝ) ∈ (upsilonSymQuotMatrix (p * q)).charpoly.roots :=
        (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
      have hroots := roots_charpoly_adjMatrix_zeroDivisorGraph_prime_mul_prime hp hq hpq
      have hroot_G : (-1 : ℝ) ∈
          ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).adjMatrix ℝ).charpoly.roots := by
        rw [roots_charpoly_adjMatrix_zeroDivisorGraph (p * q)]
        simp [hmem]
      rw [hroots, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_replicate] at hroot_G
      have hs_pos : 0 < Real.sqrt (((p - 1) * (q - 1) : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr
          (Nat.mul_pos (by have := hp.two_le; omega) (by have := hq.two_le; omega)))
      rcases hroot_G with h | h | ⟨_, h⟩
      · linarith
      · have hsq := congrArg (· ^ 2) h
        simp only [one_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
        have hmul1 : (p - 1) * (q - 1) = 1 := by exact_mod_cast hsq.symm
        rcases Nat.eq_zero_or_pos (p - 1) with h0 | h1
        · simp [h0] at hmul1
        · have hp2 := hp.two_le
          have hq2 := hq.two_le
          have hq1 : 0 < q - 1 := by omega
          have : p - 1 = 1 ∧ q - 1 = 1 := ⟨by nlinarith, by nlinarith⟩
          have : p = 2 ∧ q = 2 := by omega
          exact hpq (by omega)
      · norm_num at h
    have hex_cell_ge3 : ∃ d : properDivisorsFinset (p * q),
        3 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor (p * q) x = d)).card := by
      by_cases hp2 : p = 2
      · have hd2 : (2 : ℕ) ∈ properDivisorsFinset (p * q) := by
          rw [properDivisorsFinset_prime_mul_prime hp hq hpq]; simp [hp2]
        refine ⟨⟨2, hd2⟩, ?_⟩
        rw [card_filter_zdgDivisor_eq, show p * q / 2 = q by
          rw [hp2, Nat.mul_div_cancel_left q (by decide)], Nat.totient_prime hq]
        have := hq.two_le; omega
      · refine ⟨⟨q, by rw [properDivisorsFinset_prime_mul_prime hp hq hpq]; simp⟩, ?_⟩
        rw [card_filter_zdgDivisor_eq, Nat.mul_div_cancel p hq.pos, Nat.totient_prime hp]
        have := hp.two_le; omega
    by_cases hsame : zdgDivisor (p * q) u = zdgDivisor (p * q) v
    · have htwins : AreTwins G u v :=
        ⟨hfr.ne, (forall_adj_iff_gcd_eq u v).mpr (congrArg Subtype.val hsame)⟩
      have hsc := areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival htwins hfr
      have hcard2 := ((areStronglyCospectral_zeroDivisorGraph_iff hneg1 hfr.ne).mp hsc).2
      exact hcell_ne2 (zdgDivisor (p * q) u) hcard2
    · obtain ⟨d, hd_ge3⟩ := hex_cell_ge3
      set S := Finset.univ.filter (fun x ↦ zdgDivisor (p * q) x = d)
      have h_uv_mem : zdgDivisor (p * q) u = d ∨ zdgDivisor (p * q) v = d := by
        have hd_mem : d.1 ∈ ({p, q} : Finset ℕ) :=
          properDivisorsFinset_prime_mul_prime hp hq hpq ▸ d.2
        have hu_mem : (zdgDivisor (p * q) u).1 ∈ ({p, q} : Finset ℕ) :=
          properDivisorsFinset_prime_mul_prime hp hq hpq ▸ (zdgDivisor (p * q) u).2
        have hv_mem : (zdgDivisor (p * q) v).1 ∈ ({p, q} : Finset ℕ) :=
          properDivisorsFinset_prime_mul_prime hp hq hpq ▸ (zdgDivisor (p * q) v).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem hu_mem hv_mem
        by_cases hud : zdgDivisor (p * q) u = d
        · exact Or.inl hud
        · right
          apply Subtype.ext
          have hu_ne : (zdgDivisor (p * q) u).1 ≠ d.1 := fun h ↦ hud (Subtype.ext h)
          rcases hd_mem with hd1 | hd1 <;> rcases hu_mem with hu1 | hu1 <;>
            rcases hv_mem with hv1 | hv1
          · exact absurd (hu1.trans hd1.symm) hu_ne
          · exact absurd (hu1.trans hd1.symm) hu_ne
          · exact hv1.trans hd1.symm
          · exact absurd (Subtype.ext (hu1.trans hv1.symm)) hsame
          · exact absurd (Subtype.ext (hu1.trans hv1.symm)) hsame
          · exact hv1.trans hd1.symm
          · exact absurd (hu1.trans hd1.symm) hu_ne
          · exact absurd (hu1.trans hd1.symm) hu_ne
      rcases h_uv_mem with hud | hvd
      · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hud⟩
        have hpos_erase : 0 < (S.erase u).card := by
          rw [Finset.card_erase_of_mem huS]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos_erase
        have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
        have hbd : zdgDivisor (p * q) b = d :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
        have hub_twins : AreTwins (SimpleGraph.zeroDivisorGraph (ZMod (p * q))) u b :=
          ⟨hbu.symm, (forall_adj_iff_gcd_eq u b).mpr
            (by rw [← zdgDivisor_coe, ← zdgDivisor_coe, hud, hbd])⟩
        have hv_not : v ∉ ({u, b} : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)))) := by
          rintro (rfl | rfl)
          · exact hfr.ne rfl
          · exact hsame (hud.trans hbd.symm)
        exact not_hasProperFractionalRevival_of_areTwins_notMem hub_twins hv_not hfr
      · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvd⟩
        have hpos_erase : 0 < (S.erase v).card := by
          rw [Finset.card_erase_of_mem hvS]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos_erase
        have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
        have hbd : zdgDivisor (p * q) b = d :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
        have hvb_twins : AreTwins (SimpleGraph.zeroDivisorGraph (ZMod (p * q))) v b :=
          ⟨hbv.symm, (forall_adj_iff_gcd_eq v b).mpr
            (by rw [← zdgDivisor_coe, ← zdgDivisor_coe, hvd, hbd])⟩
        have hu_not : u ∉ ({v, b} : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)))) := by
          rintro (rfl | rfl)
          · exact hfr.ne rfl
          · exact hsame (hbd.trans hvd.symm)
        exact not_hasProperFractionalRevival_of_areTwins_notMem hvb_twins hu_not hfr.symm
  · rintro (rfl | rfl)
    · refine ⟨⟨(q : ZMod (3 * q)), prime_mem_nonZeroZeroDivisors_three_mul hq⟩,
        ⟨((2 * q : ℕ) : ZMod (3 * q)), two_mul_prime_mem_nonZeroZeroDivisors_three_mul hq⟩, ?_⟩
      exact ⟨_, _, _, hasProperFractionalRevivalAt_of_hasPerfectStateTransferAt
        (hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime hq hpq.symm)⟩
    · suffices hgen : ∀ (m : ℕ) [NeZero m], m = 3 * p →
          ∃ u v : Ring.nonZeroZeroDivisors (ZMod m),
            HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod m)) u v from
        hgen (p * 3) (mul_comm p 3)
      rintro m _ rfl
      exact ⟨⟨(p : ZMod (3 * p)), prime_mem_nonZeroZeroDivisors_three_mul hp⟩,
        ⟨((2 * p : ℕ) : ZMod (3 * p)), two_mul_prime_mem_nonZeroZeroDivisors_three_mul hp⟩,
        ⟨_, _, _, hasProperFractionalRevivalAt_of_hasPerfectStateTransferAt
          (hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime hp hpq)⟩⟩

/-- For an odd prime `q`, `Γ(ℤ_{4q})` is bipartite with bipartition `(V_q ∪ V_{2q}) ⊔ (V_2 ∪ V_4)`.
-/
theorem isBipartite_zeroDivisorGraph_four_mul_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    [NeZero (4 * q)] :
    (SimpleGraph.zeroDivisorGraph (ZMod (4 * q))).IsBipartite := by
  let f : Ring.nonZeroZeroDivisors (ZMod (4 * q)) → Fin 2 := fun x ↦
    if (zdgDivisor (4 * q) x).1 = q ∨ (zdgDivisor (4 * q) x).1 = 2 * q then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk f fun {x y} hadj ↦ ?_⟩
  have hne : x ≠ y := hadj.ne
  have hdvd : 4 * q ∣ (zdgDivisor (4 * q) x).1 * (zdgDivisor (4 * q) y).1 :=
    (ZMod.zeroDivisorGraph_adj_iff_dvd_mul (rfl : x ∈ ZMod.zeroDivisorStratum (4 * q) _)
      (rfl : y ∈ ZMod.zeroDivisorStratum (4 * q) _) hne).mp hadj
  have hprop : ∀ z : Ring.nonZeroZeroDivisors (ZMod (4 * q)),
      (zdgDivisor (4 * q) z).1 = 2 ∨ (zdgDivisor (4 * q) z).1 = 4 ∨
      (zdgDivisor (4 * q) z).1 = q ∨ (zdgDivisor (4 * q) z).1 = 2 * q := by
    intro z
    obtain ⟨hd_dvd, hd1, hd_lt⟩ := mem_properDivisorsFinset.mp (zdgDivisor (4 * q) z).2
    set d := (zdgDivisor (4 * q) z).1
    rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right d q) with hgcd1 | hgcdq
    · have hd4 : d ∣ 4 := Nat.Coprime.dvd_of_dvd_mul_right hgcd1 hd_dvd
      have hd4' : d ∣ 2 ^ 2 := by simpa using hd4
      rw [Nat.dvd_prime_pow Nat.prime_two] at hd4'
      obtain ⟨i, hi2, hd_eq⟩ := hd4'
      rw [hd_eq] at hd1 ⊢
      interval_cases i
      · simp at hd1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hqd : q ∣ d := hgcdq ▸ Nat.gcd_dvd_left d q
      obtain ⟨k, hk_eq⟩ := hqd
      rw [hk_eq] at hd_dvd hd_lt
      have hk4 : k ∣ 4 := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by
        rw [mul_comm 4 q] at hd_dvd; exact hd_dvd)
      have hk4' : k ∣ 2 ^ 2 := by simpa using hk4
      rw [Nat.dvd_prime_pow Nat.prime_two] at hk4'
      obtain ⟨i, hi2, hk_i⟩ := hk4'
      rw [hk_i] at hk_eq hd_lt
      interval_cases i
      · rw [pow_zero, mul_one] at hk_eq
        exact Or.inr (Or.inr (Or.inl hk_eq))
      · rw [mul_comm] at hk_eq; exact Or.inr (Or.inr (Or.inr hk_eq))
      · simp only [pow_two, show 2 * 2 = 4 by decide, mul_comm q 4] at hd_lt; omega
  intro heq_col
  dsimp [f] at heq_col
  by_cases hx0 : (zdgDivisor (4 * q) x).1 = q ∨ (zdgDivisor (4 * q) x).1 = 2 * q <;>
    by_cases hy0 : (zdgDivisor (4 * q) y).1 = q ∨ (zdgDivisor (4 * q) y).1 = 2 * q
  · rcases hx0 with haq | ha2q <;> rcases hy0 with hbq | hb2q
    · rw [haq, hbq] at hdvd
      have h4_dvd : 4 ∣ q * q := dvd_trans (dvd_mul_right 4 q) hdvd
      have h2_dvd : 2 ∣ q :=
        Nat.Prime.dvd_of_dvd_pow Nat.prime_two
          (show 2 ∣ q ^ 2 by rw [sq]; exact dvd_trans (by decide : 2 ∣ 4) h4_dvd)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2_dvd).symm
    · rw [haq, hb2q] at hdvd
      have h4_2q : 4 ∣ 2 * q := (Nat.mul_dvd_mul_iff_right hq.pos).mp
        (by rw [show q * (2 * q) = 2 * q * q by ring] at hdvd; exact hdvd)
      have h2_dvd : 2 ∣ q := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        (by simpa [show 2 * 2 = 4 by decide] using h4_2q)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2_dvd).symm
    · rw [ha2q, hbq] at hdvd
      have h4_2q : 4 ∣ 2 * q := (Nat.mul_dvd_mul_iff_right hq.pos).mp hdvd
      have h2_dvd : 2 ∣ q := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        (by simpa [show 2 * 2 = 4 by decide] using h4_2q)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2_dvd).symm
    · have hcell1 :
          (Finset.univ.filter (fun z ↦ zdgDivisor (4 * q) z = zdgDivisor (4 * q) x)).card = 1 := by
        rw [card_filter_zdgDivisor_eq, ha2q, show 4 * q / (2 * q) = 2 by
          rw [show 4 * q = 2 * q * 2 by ring,
            Nat.mul_div_cancel_left _ (mul_pos (by decide) hq.pos)]]
        decide
      have hsub : ({x, y} : Finset _) ⊆
          Finset.univ.filter (fun z ↦ zdgDivisor (4 * q) z = zdgDivisor (4 * q) x) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (hb2q.trans ha2q.symm)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hcell1] at hle
      omega
  · change
      (if (zdgDivisor (4 * q) x).1 = q ∨ (zdgDivisor (4 * q) x).1 = 2 * q
        then (0 : Fin 2) else 1) =
      (if (zdgDivisor (4 * q) y).1 = q ∨ (zdgDivisor (4 * q) y).1 = 2 * q then 0 else 1)
      at heq_col
    simp only [hx0, hy0, ↓reduceIte] at heq_col
    exact absurd heq_col (by decide)
  · change
      (if (zdgDivisor (4 * q) x).1 = q ∨ (zdgDivisor (4 * q) x).1 = 2 * q
        then (0 : Fin 2) else 1) =
      (if (zdgDivisor (4 * q) y).1 = q ∨ (zdgDivisor (4 * q) y).1 = 2 * q then 0 else 1)
      at heq_col
    simp only [hx0, hy0, ↓reduceIte] at heq_col
    exact absurd heq_col (by decide)
  · have ha24 : (zdgDivisor (4 * q) x).1 = 2 ∨ (zdgDivisor (4 * q) x).1 = 4 := by
      rcases hprop x with h | h | h | h <;> tauto
    have hb24 : (zdgDivisor (4 * q) y).1 = 2 ∨ (zdgDivisor (4 * q) y).1 = 4 := by
      rcases hprop y with h | h | h | h <;> tauto
    rcases ha24 with ha2 | ha4 <;> rcases hb24 with hb2 | hb4
    · rw [ha2, hb2] at hdvd
      have : 4 * q ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have := hq.two_le; omega
    · rw [ha2, hb4] at hdvd
      have : 4 * q ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      have := hq.two_le; omega
    · rw [ha4, hb2] at hdvd
      have : 4 * q ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      have := hq.two_le; omega
    · rw [ha4, hb4] at hdvd
      have hq_dvd : q ∣ 4 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd
      have hq_le : q ≤ 4 := Nat.le_of_dvd (by decide) hq_dvd
      have := hq.two_le; interval_cases q <;> simp_all

/-- Two distinct proper divisors `a, b` of `n` with `n ∣ a * b` are adjacent in `Γ(ℤ_n)`. -/
lemma zdg_adj_of_dvd_mul {n a b : ℕ} [NeZero n]
    (ha_dvd : a ∣ n) (ha1 : 1 < a) (han : a < n)
    (hb_dvd : b ∣ n) (hb1 : 1 < b) (hbn : b < n)
    (hab : a ≠ b) (hmul : n ∣ a * b) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj
      ⟨(a : ZMod n), ZMod.natCast_mem_nonZeroZeroDivisors ha_dvd ha1 han⟩
      ⟨(b : ZMod n), ZMod.natCast_mem_nonZeroZeroDivisors hb_dvd hb1 hbn⟩ := by
  have hne_mod : (a : ZMod n) ≠ (b : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt han, ZMod.val_natCast_of_lt hbn] at hval
    exact hab hval
  rw [SimpleGraph.zeroDivisorGraph_adj]
  refine ⟨fun h ↦ hne_mod (congrArg Subtype.val h), ?_⟩
  dsimp; norm_cast
  exact (ZMod.natCast_eq_zero_iff (a * b) n).mpr hmul

end SemiprimesAndBipartite

end Papers.arxiv_2605_00518
