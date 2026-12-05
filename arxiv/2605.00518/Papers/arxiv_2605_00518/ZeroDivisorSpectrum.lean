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

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Zero-Divisor Graph Architecture, Proper Divisors, and Quotient Spectrum

Formalizes Section 2 (plus Lemma 4.1) of *Quantum fractional revival on zero-divisor graphs over
$\mathbb{Z}_n$* for `SimpleGraph.zeroDivisorGraph (ZMod n)` on `Ring.nonZeroZeroDivisors (ZMod n)`:

1. Proper divisors `properDivisorsFinset n`, order identities
   `|V(Γ(ℤ_n))| = ∑ d ∈ properDivisorsFinset n, φ(n / d) = n - φ(n) - 1`, and composite lower
   bounds.
2. Divisor partition `zdgDivisor n`, quotient graph `upsilonGraph n`, generalized join
   `generalizedJoin`, isomorphisms `zeroDivisorGraphIsoGeneralizedJoin` and
   `induceZeroDivisorStratumIso`, equitable quotient `zdgQuotientMatrix n`, and symmetrized
   quotient `upsilonSymQuotMatrix n`.
3. Adjacency characteristic polynomial and spectrum of `Γ(ℤ_n)` (unordered and ordered),
   Bajaj–Panigrahi Theorem 3.5 (invertibility of `C(Υ_n)` for `n ≠ 4`), and Example 3.2 (`n = 18`).
4. Explicit degree formula in `Γ(ℤ_n)`, equitable cell invariance (`cell-vs-gcd`), and twin
   characterization (`cell-vs-twins`).

## Main declarations

* `properDivisorsFinset`, `card_properDivisorsFinset`, `card_nonZeroZeroDivisors_eq_sum_totient`,
  `card_nonZeroZeroDivisors_eq_sub_totient`, `one_le_card_nonZeroZeroDivisors_of_not_prime`,
  `two_le_card_nonZeroZeroDivisors_of_not_prime`,
  `three_le_card_nonZeroZeroDivisors_of_not_prime`,
  `three_le_card_nonZeroZeroDivisors_of_nine_lt`.
* `zdgDivisor`, `zdgDivisor_surjective`, `card_filter_zdgDivisor_eq`, `upsilonGraph`,
  `generalizedJoin`, `zeroDivisorGraphIsoGeneralizedJoin`, `induceZeroDivisorStratumIso`,
  `zeroDivisorGraphIsoGeneralizedJoinFin`, `zdgQuotientMatrix`, `upsilonSymQuotMatrix`,
  `isEquitablePartition_zdgDivisor`, `upsilonSymQuotMatrix_eq_symmetrizedEquitableQuotient`,
  `charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix`.
* `charpoly_adjMatrix_zeroDivisorGraph`, `roots_charpoly_adjMatrix_zeroDivisorGraph`,
  `roots_charpoly_adjMatrix_zeroDivisorGraph_ordered`,
  `not_isRoot_zero_charpoly_zdgQuotientMatrix`, `not_isRoot_zero_charpoly_upsilonSymQuotMatrix`,
  `card_properDivisorsFinset_eighteen`, `div18Ordering`, `upsilonSymQuotMatrix_eighteen`,
  `roots_charpoly_adjMatrix_zeroDivisorGraph_eighteen`.
* `degree_zeroDivisorGraph`, `degree_eq_imp_gcd_eq`, `gcd_eq_of_isEquitablePartition`,
  `forall_adj_iff_gcd_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
* Lines 270–292: `properDivisorsFinset`, `card_properDivisorsFinset`,
  `card_nonZeroZeroDivisors_eq_sum_totient`, `card_nonZeroZeroDivisors_eq_sub_totient`,
  composite vertex-count bounds.
* Lines 312–354 (`π_D`, `Υ_n`, `\label{zdg_iso}`, `\label{sym_quot_matrix}`): `zdgDivisor`,
  `upsilonGraph`, `generalizedJoin`, `zeroDivisorGraphIsoGeneralizedJoin`,
  `induceZeroDivisorStratumIso`, `zdgQuotientMatrix`, `upsilonSymQuotMatrix`,
  `isEquitablePartition_zdgDivisor`, `upsilonSymQuotMatrix_eq_symmetrizedEquitableQuotient`.
* Lines 355–399 (`\label{spectrum1}`, Bajaj–Panigrahi Thm 3.5, Example 3.2):
  `charpoly_adjMatrix_zeroDivisorGraph`, `roots_charpoly_adjMatrix_zeroDivisorGraph`,
  `roots_charpoly_adjMatrix_zeroDivisorGraph_ordered`,
  `not_isRoot_zero_charpoly_zdgQuotientMatrix`, `not_isRoot_zero_charpoly_upsilonSymQuotMatrix`,
  `card_properDivisorsFinset_eighteen`, `upsilonSymQuotMatrix_eighteen`,
  `roots_charpoly_adjMatrix_zeroDivisorGraph_eighteen`.
* Lines 423–433 (`\label{cell-vs-twins}`): `forall_adj_iff_gcd_eq`.
* Lines 451–500 (`\label{cell-vs-gcd}` and degree formula): `degree_zeroDivisorGraph`,
  `degree_eq_imp_gcd_eq`, `gcd_eq_of_isEquitablePartition`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Proper Divisors and Order of `Γ(ℤ_n)` -/

section ProperDivisorsAndOrder

/-- Computable membership decidability for `Ring.nonZeroZeroDivisors (ZMod n)`. -/
instance instDecidablePredMemNonZeroZeroDivisors (n : ℕ) [NeZero n] :
    DecidablePred (· ∈ Ring.nonZeroZeroDivisors (ZMod n)) := fun _ ↦
  decidable_of_iff _ ZMod.mem_nonZeroZeroDivisors_iff_gcd.symm

/-- Computable membership decidability for `ZMod.zeroDivisorStratum n d`. -/
instance instDecidablePredMemZeroDivisorStratum (n : ℕ) [NeZero n] (d : ℕ) :
    DecidablePred (· ∈ ZMod.zeroDivisorStratum n d) := fun _ ↦
  decidable_of_iff _ ZMod.mem_zeroDivisorStratum_iff.symm

/-- The finset of proper nontrivial divisors `d` of `n` (`1 < d < n`). -/
def properDivisorsFinset (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d ↦ 1 < d ∧ d < n

/-- Definitional unfolding of `properDivisorsFinset`. -/
theorem properDivisorsFinset_def (n : ℕ) :
    properDivisorsFinset n = n.divisors.filter fun d ↦ 1 < d ∧ d < n := rfl

/-- Membership characterization for `properDivisorsFinset`. -/
@[simp, grind =]
theorem mem_properDivisorsFinset {n d : ℕ} :
    d ∈ properDivisorsFinset n ↔ d ∣ n ∧ 1 < d ∧ d < n := by
  simp only [properDivisorsFinset, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨⟨hd, _⟩, h1, h2⟩ ↦ ⟨hd, h1, h2⟩, fun ⟨hd, h1, h2⟩ ↦ ⟨⟨hd, by omega⟩, h1, h2⟩⟩

/-- For `1 < n`, `(properDivisorsFinset n).card = n.divisors.card - 2`. -/
theorem card_properDivisorsFinset {n : ℕ} (hn : 1 < n) :
    (properDivisorsFinset n).card = n.divisors.card - 2 := by
  have hfilt : properDivisorsFinset n = (n.divisors.erase n).erase 1 := by
    ext d; simp only [mem_properDivisorsFinset, Finset.mem_erase, Nat.mem_divisors]
    refine ⟨fun ⟨hd, h1, h2⟩ ↦ ⟨by omega, by omega, hd, by omega⟩, fun ⟨_, _, hd, _⟩ ↦ ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hd; omega
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    exact ⟨hd, by omega, by omega⟩
  have hn0 : n ≠ 0 := by omega
  have h1n : (1 : ℕ) ≠ n := by omega
  rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · omega
  · exact Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩
  · exact Finset.mem_erase.mpr ⟨h1n, Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩⟩

private lemma div_mem_properDivisors {n d : ℕ} (hd : d ∈ properDivisorsFinset n) :
    n / d ∈ properDivisorsFinset n := by
  obtain ⟨hdn, hd1, hd_lt⟩ := mem_properDivisorsFinset.mp hd
  exact mem_properDivisorsFinset.mpr
    ⟨Nat.div_dvd_of_dvd hdn, (Nat.lt_div_iff_mul_lt' hdn 1).mpr (by omega),
      Nat.div_lt_self (by omega) hd1⟩

private lemma one_le_totient_div_of_mem {n d : ℕ} (hd : d ∈ properDivisorsFinset n) :
    1 ≤ Nat.totient (n / d) := by
  obtain ⟨_, _, hdn_lt⟩ := mem_properDivisorsFinset.mp hd
  exact Nat.totient_pos.mpr (Nat.div_pos (le_of_lt hdn_lt) (by omega))

private lemma two_le_totient_of_three_le {m : ℕ} (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have hpos := Nat.totient_pos.mpr (by omega : 0 < m)
  have hne : Nat.totient m ≠ 1 := by
    intro h1
    rw [Nat.totient_eq_one_iff] at h1
    omega
  omega

/-- Canonical projection assigning `gcd(x.val, n)` to each nonzero zero divisor `x` of `ZMod n`. -/
def zdgDivisor (n : ℕ) [NeZero n] (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    properDivisorsFinset n :=
  ⟨Nat.gcd x.1.val n, mem_properDivisorsFinset.mpr (ZMod.mem_proper_divisors_of_zeroDivisor x)⟩

/-- Definitional unfolding of `zdgDivisor`. -/
theorem zdgDivisor_def (n : ℕ) [NeZero n] (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    zdgDivisor n x =
      ⟨Nat.gcd x.1.val n,
        mem_properDivisorsFinset.mpr (ZMod.mem_proper_divisors_of_zeroDivisor x)⟩ := rfl

/-- Underlying natural-number value of `zdgDivisor`. -/
@[simp, grind =]
theorem zdgDivisor_coe (n : ℕ) [NeZero n] (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    (zdgDivisor n x : ℕ) = Nat.gcd x.1.val n := rfl

/-- The canonical divisor projection `zdgDivisor n` is surjective onto `properDivisorsFinset n`. -/
theorem zdgDivisor_surjective (n : ℕ) [NeZero n] : Function.Surjective (zdgDivisor n) := by
  intro ⟨d, hd⟩
  obtain ⟨hdn, hd1, hdlt⟩ := mem_properDivisorsFinset.mp hd
  refine ⟨⟨(d : ZMod n), ZMod.natCast_mem_nonZeroZeroDivisors hdn hd1 hdlt⟩, ?_⟩
  ext; simp [ZMod.val_natCast_of_lt hdlt, Nat.gcd_eq_left hdn]

/-- Each cell of `zdgDivisor n` over `d : properDivisorsFinset n` has cardinality `φ(n / d)`. -/
theorem card_filter_zdgDivisor_eq (n : ℕ) [NeZero n] (d : properDivisorsFinset n) :
    (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card = Nat.totient (n / d.1) := by
  obtain ⟨hd, hd1, hdn⟩ := mem_properDivisorsFinset.mp d.2
  have heq :
      {x : Ring.nonZeroZeroDivisors (ZMod n) // zdgDivisor n x = d} ≃
        ZMod.zeroDivisorStratum n d.1 :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp [Subtype.ext_iff, zdgDivisor_coe, ZMod.mem_zeroDivisorStratum_iff]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr heq,
    ZMod.card_zeroDivisorStratum hd hd1 hdn]

/-- The order of `Γ(ℤ_n)` equals `∑ d ∈ properDivisorsFinset n, φ(n / d)`. -/
theorem card_nonZeroZeroDivisors_eq_sum_totient (n : ℕ) [NeZero n] :
    Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)) =
      ∑ d ∈ properDivisorsFinset n, Nat.totient (n / d) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := zdgDivisor n)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  simp_rw [card_filter_zdgDivisor_eq]
  exact Finset.sum_coe_sort (properDivisorsFinset n) (fun d ↦ Nat.totient (n / d))

/-- For `1 < n`, the order of `Γ(ℤ_n)` equals `n - φ(n) - 1`. -/
theorem card_nonZeroZeroDivisors_eq_sub_totient (n : ℕ) [NeZero n] (hn : 1 < n) :
    Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)) = n - Nat.totient n - 1 := by
  have hn0 : n ≠ 0 := by omega
  have hdiv_sum : ∑ d ∈ n.divisors, Nat.totient (n / d) = n := by
    have hbij : ∑ d ∈ n.divisors, Nat.totient (n / d) = ∑ d ∈ n.divisors, Nat.totient d :=
      Finset.sum_bij (fun d _ ↦ n / d)
        (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩)
        (fun d₁ hd₁ d₂ hd₂ heq ↦ by
          rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hn0,
            ← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hn0, heq])
        (fun m hm ↦ ⟨n / m, Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hn0⟩,
          Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hn0⟩)
        fun _ _ ↦ rfl
    rw [hbij, Nat.sum_totient]
  have hsplit : n.divisors = insert 1 (insert n (properDivisorsFinset n)) := by
    ext d; simp only [Finset.mem_insert, mem_properDivisorsFinset, Nat.mem_divisors]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, ?_⟩
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hd; omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      rcases (by omega : d = 1 ∨ d = n ∨ (1 < d ∧ d < n)) with rfl | rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hd, h1, h2⟩)
    · rintro (rfl | rfl | ⟨hd, _, _⟩)
      · exact ⟨one_dvd n, hn0⟩
      · exact ⟨dvd_refl d, hn0⟩
      · exact ⟨hd, hn0⟩
  have h1_not : (1 : ℕ) ∉ insert n (properDivisorsFinset n) := by
    simp only [Finset.mem_insert, mem_properDivisorsFinset]; omega
  have hn_not : n ∉ properDivisorsFinset n := by simp only [mem_properDivisorsFinset]; omega
  rw [hsplit, Finset.sum_insert h1_not, Finset.sum_insert hn_not, Nat.div_one,
    Nat.div_self (by omega), Nat.totient_one, ← card_nonZeroZeroDivisors_eq_sum_totient]
    at hdiv_sum
  omega

private lemma minFac_mem_properDivisors {n : ℕ} (hn : 4 ≤ n) (hnp : ¬ n.Prime) :
    n.minFac ∈ properDivisorsFinset n := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  exact mem_properDivisorsFinset.mpr ⟨Nat.minFac_dvd n, hp.one_lt,
    lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hnp (h ▸ hp)⟩

/-- For composite `n ≥ 4`, `Γ(ℤ_n)` has at least `1` vertex. -/
theorem one_le_card_nonZeroZeroDivisors_of_not_prime {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hnp : ¬ n.Prime) :
    1 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)) := by
  have hp := minFac_mem_properDivisors hn hnp
  rw [card_nonZeroZeroDivisors_eq_sum_totient]
  exact le_trans (one_le_totient_div_of_mem hp)
    (Finset.single_le_sum (f := fun d ↦ Nat.totient (n / d)) (fun _ _ ↦ Nat.zero_le _) hp)

/-- For composite `n > 4`, `Γ(ℤ_n)` has at least `2` vertices. -/
theorem two_le_card_nonZeroZeroDivisors_of_not_prime {n : ℕ} [NeZero n]
    (hn : 4 < n) (hnp : ¬ n.Prime) :
    2 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)) := by
  have hp := minFac_mem_properDivisors (by omega) hnp
  have hm := div_mem_properDivisors hp
  rw [card_nonZeroZeroDivisors_eq_sum_totient]
  by_cases hpm : n.minFac = n / n.minFac
  · have h3 : 3 ≤ n / n.minFac := by
      by_contra! hlt
      have := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have : n.minFac ≤ 2 := by omega
      nlinarith
    exact le_trans (two_le_totient_of_three_le h3)
      (Finset.single_le_sum (f := fun d ↦ Nat.totient (n / d)) (fun _ _ ↦ Nat.zero_le _) hp)
  · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d ↦ Nat.totient (n / d))
      (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hm⟩)
      fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair hpm] at hsum
    have := one_le_totient_div_of_mem hp; have := one_le_totient_div_of_mem hm; omega

/-- For composite `n ≥ 4` with `n ≠ 4` and `n ≠ 9`, `Γ(ℤ_n)` has at least `3` vertices. -/
theorem three_le_card_nonZeroZeroDivisors_of_not_prime {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hn4 : n ≠ 4) (hn9 : n ≠ 9) :
    3 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)) := by
  have hp_mem := minFac_mem_properDivisors hn hnp
  have hm_mem := div_mem_properDivisors hp_mem
  rw [card_nonZeroZeroDivisors_eq_sum_totient]
  set p := n.minFac; set m := n / p
  have hp_prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hm_gt := (mem_properDivisorsFinset.mp hm_mem).2.1
  have hmul : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  by_cases hpm : p = m
  · have hn_sq : n = p * p := by rw [← hmul, hpm]
    have hp_ge5 : 5 ≤ p := by
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h2 | h3 | h4 | h5
      · rw [h2] at hn_sq; exact absurd hn_sq hn4
      · rw [h3] at hn_sq; exact absurd hn_sq hn9
      · rw [show n.minFac = 4 from h4] at hp_prime; exact absurd hp_prime (by decide)
      · exact h5
    have hphi : 4 ≤ Nat.totient (n / p) := by
      rw [show n / p = p from hpm.symm, Nat.totient_prime hp_prime]; omega
    exact le_trans (by omega)
      (Finset.single_le_sum (f := fun d ↦ Nat.totient (n / d)) (fun _ _ ↦ Nat.zero_le _) hp_mem)
  · have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d ↦ Nat.totient (n / d))
      (Finset.insert_subset_iff.mpr ⟨hp_mem, Finset.singleton_subset_iff.mpr hm_mem⟩)
      fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair hpm, show n / m = p from by rw [← hmul, Nat.mul_div_cancel _ (by omega)]]
      at hsum
    by_cases hm_prime : m.Prime
    · have := hp_prime.two_le; have := hm_prime.two_le
      rw [Nat.totient_prime hm_prime, Nat.totient_prime hp_prime] at hsum; omega
    · have hm_ge4 : 4 ≤ m := by
        rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with h2 | h3 | h4
        · rw [h2] at hm_prime; exact absurd Nat.prime_two hm_prime
        · rw [h3] at hm_prime; exact absurd Nat.prime_three hm_prime
        · exact h4
      have hm_phi : 2 ≤ (n / p).totient := two_le_totient_of_three_le (by omega : 3 ≤ m)
      have hp_phi : 1 ≤ p.totient := Nat.totient_pos.mpr hp_prime.pos
      omega

/-- For composite `n > 9`, `Γ(ℤ_n)` has at least `3` vertices. -/
theorem three_le_card_nonZeroZeroDivisors_of_nine_lt {n : ℕ} [NeZero n]
    (hn : 9 < n) (hnp : ¬ n.Prime) :
    3 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)) :=
  three_le_card_nonZeroZeroDivisors_of_not_prime (by omega) hnp (by omega) (by omega)

end ProperDivisorsAndOrder

/-! ### 2. Generalized Join, Quotient Graph `Υ_n`, and Quotient Matrices -/

section PartitionAndJoin

/-- The divisor quotient graph `Υ_n` on `properDivisorsFinset n`
(`d₁ ~ d₂ ↔ d₁ ≠ d₂ ∧ n ∣ d₁ * d₂`). -/
def upsilonGraph (n : ℕ) : SimpleGraph (properDivisorsFinset n) :=
  SimpleGraph.divisorQuotientGraph n (fun d ↦ d.1)

/-- Definitional unfolding of `upsilonGraph`. -/
theorem upsilonGraph_def (n : ℕ) :
    upsilonGraph n = SimpleGraph.divisorQuotientGraph n (fun d ↦ d.1) := rfl

/-- Adjacency characterization for `upsilonGraph`. -/
@[simp, grind =]
theorem upsilonGraph_adj {n : ℕ} {i j : properDivisorsFinset n} :
    (upsilonGraph n).Adj i j ↔ i ≠ j ∧ n ∣ i.1 * j.1 := Iff.rfl

/-- Decidable adjacency for `upsilonGraph n`. -/
instance instDecidableRelUpsilonGraphAdj (n : ℕ) : DecidableRel (upsilonGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff _ upsilonGraph_adj.symm

/-- The generalized join `H[G_i]` of `G : ∀ i : ι, SimpleGraph (β i)` over `H : SimpleGraph ι`. -/
def generalizedJoin {ι : Type*} (H : SimpleGraph ι) {β : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (β i)) : SimpleGraph (Σ i : ι, β i) :=
  SimpleGraph.sigmaLex H G

/-- Definitional unfolding of `generalizedJoin`. -/
theorem generalizedJoin_def {ι : Type*} (H : SimpleGraph ι) {β : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (β i)) :
    generalizedJoin H G = SimpleGraph.sigmaLex H G := rfl

/-- Logical characterization of adjacency in `generalizedJoin`. -/
@[grind =]
theorem generalizedJoin_adj {ι : Type*} {H : SimpleGraph ι} {β : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (β i)} {x y : Σ i : ι, β i} :
    (generalizedJoin H G).Adj x y ↔
      H.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2 := Iff.rfl

/-- Within a single fiber `i`, adjacency in `generalizedJoin H G` reduces to `(G i).Adj`. -/
@[simp]
theorem generalizedJoin_adj_mk_same {ι : Type*} {H : SimpleGraph ι} {β : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (β i)} {i : ι} {u v : β i} :
    (generalizedJoin H G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v :=
  SimpleGraph.sigmaLex_adj_mk_same

/-- Across distinct fibers `i ≠ j`, adjacency in `generalizedJoin H G` reduces to `H.Adj i j`. -/
theorem generalizedJoin_adj_of_ne {ι : Type*} {H : SimpleGraph ι} {β : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (β i)} {i j : ι} (hij : i ≠ j) {u : β i} {v : β j} :
    (generalizedJoin H G).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ H.Adj i j :=
  SimpleGraph.sigmaLex_adj_mk_of_ne hij

/-- Decidable adjacency for `generalizedJoin H G`. -/
instance instDecidableRelGeneralizedJoinAdj {ι : Type*} [DecidableEq ι] (H : SimpleGraph ι)
    [DecidableRel H.Adj] {β : ι → Type*} (G : ∀ i : ι, SimpleGraph (β i))
    [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (generalizedJoin H G).Adj := fun x y ↦
  decidable_of_iff
    (H.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2)
    generalizedJoin_adj.symm

/-- **Generalized join decomposition of `Γ(ℤ_n)`** (`\label{zdg_iso}`). -/
def zeroDivisorGraphIsoGeneralizedJoin (n : ℕ) [NeZero n] :
    SimpleGraph.zeroDivisorGraph (ZMod n) ≃g
      generalizedJoin (upsilonGraph n)
        (fun d ↦
          (SimpleGraph.zeroDivisorGraph (ZMod n)).induce (ZMod.zeroDivisorStratum n d.1)) where
  toFun x := ⟨zdgDivisor n x, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨d, ⟨x, hx⟩⟩
    have hxeq : zdgDivisor n x = d := Subtype.ext hx
    subst hxeq
    rfl
  map_rel_iff' {x y} := by
    let px : Σ d : properDivisorsFinset n, ZMod.zeroDivisorStratum n d.1 :=
      ⟨zdgDivisor n x, ⟨x, rfl⟩⟩
    let py : Σ d : properDivisorsFinset n, ZMod.zeroDivisorStratum n d.1 :=
      ⟨zdgDivisor n y, ⟨y, rfl⟩⟩
    change (generalizedJoin (upsilonGraph n) _).Adj px py ↔
      (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj x y
    dsimp [px, py]
    rw [generalizedJoin_adj]
    by_cases h : zdgDivisor n x = zdgDivisor n y
    · have hnot : ¬ (upsilonGraph n).Adj (zdgDivisor n x) (zdgDivisor n y) :=
        h ▸ (upsilonGraph n).loopless.irrefl _
      have hval : ∀ {d₁ d₂ : properDivisorsFinset n} (e : d₁ = d₂)
          (a : ZMod.zeroDivisorStratum n d₁.1), (e ▸ a).1 = a.1 := by
        rintro d₁ _ rfl _; rfl
      refine ⟨?_, fun hadj ↦ Or.inr ⟨h, by rw [SimpleGraph.induce_adj, hval]; exact hadj⟩⟩
      rintro (hadj_u | ⟨_, hadj_i⟩)
      · exact absurd hadj_u hnot
      · rw [SimpleGraph.induce_adj, hval] at hadj_i
        exact hadj_i
    · have hne : x ≠ y := fun hxy ↦ h (by subst hxy; rfl)
      have hadj_iff := ZMod.zeroDivisorGraph_adj_iff_dvd_mul (x := x) (y := y)
        (d := (zdgDivisor n x).1) (d' := (zdgDivisor n y).1) rfl rfl hne
      refine ⟨?_, fun hadj ↦ Or.inl ⟨h, hadj_iff.mp hadj⟩⟩
      rintro (hadj_u | ⟨h', _⟩)
      · exact hadj_iff.mpr hadj_u.2
      · exact absurd h' h

@[simp]
theorem zeroDivisorGraphIsoGeneralizedJoin_apply (n : ℕ) [NeZero n]
    (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    zeroDivisorGraphIsoGeneralizedJoin n x = ⟨zdgDivisor n x, ⟨x, rfl⟩⟩ := rfl

@[simp]
theorem zeroDivisorGraphIsoGeneralizedJoin_symm_apply (n : ℕ) [NeZero n]
    (p : Σ d : properDivisorsFinset n, ZMod.zeroDivisorStratum n d.1) :
    (zeroDivisorGraphIsoGeneralizedJoin n).symm p = p.2.1 := rfl

/-- Each stratum induced subgraph of `Γ(ℤ_n)` is isomorphic to `⊤` (`n ∣ d ^ 2`) or `⊥` on
`Fin (φ(n / d))`. -/
noncomputable def induceZeroDivisorStratumIso (n : ℕ) [NeZero n] (d : properDivisorsFinset n) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).induce (ZMod.zeroDivisorStratum n d.1) ≃g
      if n ∣ d.1 ^ 2 then (⊤ : SimpleGraph (Fin (Nat.totient (n / d.1))))
      else (⊥ : SimpleGraph (Fin (Nat.totient (n / d.1)))) :=
  have hcard : Fintype.card (ZMod.zeroDivisorStratum n d.1) = Nat.totient (n / d.1) := by
    obtain ⟨hd, hd1, hdn⟩ := mem_properDivisorsFinset.mp d.2
    rw [← Nat.card_eq_fintype_card, ZMod.card_zeroDivisorStratum hd hd1 hdn]
  let e : ZMod.zeroDivisorStratum n d.1 ≃ Fin (Nat.totient (n / d.1)) :=
    Fintype.equivFinOfCardEq hcard
  { toEquiv := e
    map_rel_iff' := fun {x y} ↦ by
      by_cases hsq : n ∣ d.1 ^ 2
      · simp only [hsq, ↓reduceIte, SimpleGraph.top_adj, e.injective.ne_iff,
          SimpleGraph.induce_adj]
        exact ⟨fun hne ↦ ZMod.isClique_zeroDivisorStratum_of_dvd_sq hsq x.2 y.2
          (Subtype.coe_ne_coe.mpr hne), fun hadj ↦ Subtype.coe_ne_coe.mp hadj.ne⟩
      · simp only [hsq, ↓reduceIte, SimpleGraph.bot_adj, SimpleGraph.induce_adj, false_iff]
        intro hadj
        exact ZMod.isIndepSet_zeroDivisorStratum_of_not_dvd_sq hsq x.2 y.2 hadj.ne hadj }

/-- Isomorphism between `Γ(ℤ_n)` and the generalized join of complete/null `Fin (φ(n / d))`
fibers over `upsilonGraph n`. -/
noncomputable def zeroDivisorGraphIsoGeneralizedJoinFin (n : ℕ) [NeZero n] :
    SimpleGraph.zeroDivisorGraph (ZMod n) ≃g
      generalizedJoin (upsilonGraph n)
        (fun d ↦ if n ∣ d.1 ^ 2 then (⊤ : SimpleGraph (Fin (Nat.totient (n / d.1))))
          else (⊥ : SimpleGraph (Fin (Nat.totient (n / d.1))))) :=
  (zeroDivisorGraphIsoGeneralizedJoin n).trans
    (SimpleGraph.Iso.sigmaLexCongr (induceZeroDivisorStratumIso n))

/-- The equitable quotient matrix of `Γ(ℤ_n)` with respect to `π_D`. -/
def zdgQuotientMatrix (n : ℕ) :
    Matrix (properDivisorsFinset n) (properDivisorsFinset n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if n ∣ i.1 ^ 2 then ((Nat.totient (n / i.1) - 1 : ℕ) : ℝ) else 0)
    else if (upsilonGraph n).Adj i j then (Nat.totient (n / j.1) : ℝ)
    else 0

/-- Definitional unfolding of `zdgQuotientMatrix`. -/
theorem zdgQuotientMatrix_def (n : ℕ) :
    zdgQuotientMatrix n = Matrix.of fun i j ↦
      if i = j then (if n ∣ i.1 ^ 2 then ((Nat.totient (n / i.1) - 1 : ℕ) : ℝ) else 0)
      else if (upsilonGraph n).Adj i j then (Nat.totient (n / j.1) : ℝ)
      else 0 := rfl

/-- Entrywise evaluation of `zdgQuotientMatrix`. -/
@[simp, grind =]
theorem zdgQuotientMatrix_apply (n : ℕ) (i j : properDivisorsFinset n) :
    zdgQuotientMatrix n i j =
      if i = j then (if n ∣ i.1 ^ 2 then ((Nat.totient (n / i.1) - 1 : ℕ) : ℝ) else 0)
      else if (upsilonGraph n).Adj i j then (Nat.totient (n / j.1) : ℝ)
      else 0 := rfl

/-- The symmetrized quotient matrix `C(Υ_n)` (`\label{sym_quot_matrix}`). -/
noncomputable def upsilonSymQuotMatrix (n : ℕ) :
    Matrix (properDivisorsFinset n) (properDivisorsFinset n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if n ∣ i.1 ^ 2 then ((Nat.totient (n / i.1) - 1 : ℕ) : ℝ) else 0)
    else if (upsilonGraph n).Adj i j then
      Real.sqrt ((Nat.totient (n / i.1) : ℝ) * (Nat.totient (n / j.1) : ℝ))
    else 0

/-- Definitional unfolding of `upsilonSymQuotMatrix`. -/
theorem upsilonSymQuotMatrix_def (n : ℕ) :
    upsilonSymQuotMatrix n = Matrix.of fun i j ↦
      if i = j then (if n ∣ i.1 ^ 2 then ((Nat.totient (n / i.1) - 1 : ℕ) : ℝ) else 0)
      else if (upsilonGraph n).Adj i j then
        Real.sqrt ((Nat.totient (n / i.1) : ℝ) * (Nat.totient (n / j.1) : ℝ))
      else 0 := rfl

/-- Entrywise evaluation of `upsilonSymQuotMatrix`. -/
@[simp, grind =]
theorem upsilonSymQuotMatrix_apply (n : ℕ) (i j : properDivisorsFinset n) :
    upsilonSymQuotMatrix n i j =
      if i = j then (if n ∣ i.1 ^ 2 then ((Nat.totient (n / i.1) - 1 : ℕ) : ℝ) else 0)
      else if (upsilonGraph n).Adj i j then
        Real.sqrt ((Nat.totient (n / i.1) : ℝ) * (Nat.totient (n / j.1) : ℝ))
      else 0 := rfl

/-- `upsilonSymQuotMatrix n` is symmetric. -/
theorem isSymm_upsilonSymQuotMatrix (n : ℕ) : (upsilonSymQuotMatrix n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, upsilonSymQuotMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, Ne.symm hij, (upsilonGraph n).adj_comm j i, mul_comm]

/-- `upsilonSymQuotMatrix n` is Hermitian. -/
theorem isHermitian_upsilonSymQuotMatrix (n : ℕ) : (upsilonSymQuotMatrix n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_upsilonSymQuotMatrix n)

/-- `zdgDivisor n` is an equitable partition for the adjacency matrix of `Γ(ℤ_n)` with quotient
`zdgQuotientMatrix n`. -/
theorem isEquitablePartition_zdgDivisor (n : ℕ) [NeZero n] :
    Matrix.IsEquitablePartition (zdgDivisor n) (zdgQuotientMatrix n)
      ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ) := by
  intro u b
  set S : Finset (Ring.nonZeroZeroDivisors (ZMod n)) :=
    Finset.univ.filter fun v ↦ zdgDivisor n v = b
  have hS_card : S.card = Nat.totient (n / b.1) := card_filter_zdgDivisor_eq n b
  by_cases hub : zdgDivisor n u = b
  · rw [hub, zdgQuotientMatrix_apply]; simp only [↓reduceIte]
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hub⟩
    have hub' : u ∈ ZMod.zeroDivisorStratum n b.1 := congrArg Subtype.val hub
    rw [← Finset.sum_erase_add _ _ huS]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, add_zero]
    have hsum :
        (∑ v ∈ S.erase u,
            if (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj u v then (1 : ℝ) else 0) =
          ∑ _v ∈ S.erase u, (if n ∣ b.1 ^ 2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨hvu, hvb⟩ := Finset.mem_erase.mp hv
      have hvb' : v ∈ ZMod.zeroDivisorStratum n b.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp hvb).2
      simp only [ZMod.zeroDivisorGraph_adj_iff_dvd_mul hub' hvb' (Ne.symm hvu), sq]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem huS, hS_card, nsmul_eq_mul]
    split_ifs <;> simp
  · rw [zdgQuotientMatrix_apply]; simp only [hub, ↓reduceIte]
    have hsum :
        ∑ v ∈ S, (SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ u v =
          ∑ _v ∈ S, if (upsilonGraph n).Adj (zdgDivisor n u) b then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvb : zdgDivisor n v = b := (Finset.mem_filter.mp hv).2
      have huv : u ≠ v := fun heq ↦ hub (by rw [heq, hvb])
      have hvb' : v ∈ ZMod.zeroDivisorStratum n b.1 := congrArg Subtype.val hvb
      have hadj : (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj u v ↔
          (upsilonGraph n).Adj (zdgDivisor n u) b := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_mul (x := u) (y := v)
          (d := (zdgDivisor n u).1) (d' := b.1) rfl hvb' huv, upsilonGraph_adj, and_iff_right hub]
      simp only [SimpleGraph.adjMatrix_apply, hadj]
    rw [hsum, Finset.sum_const, hS_card, nsmul_eq_mul]
    split_ifs <;> simp

/-- `upsilonSymQuotMatrix n` coincides with `Matrix.symmetrizedEquitableQuotient` of
`zdgQuotientMatrix n` along `zdgDivisor n`. -/
theorem upsilonSymQuotMatrix_eq_symmetrizedEquitableQuotient (n : ℕ) [NeZero n] :
    upsilonSymQuotMatrix n =
      Matrix.symmetrizedEquitableQuotient (zdgDivisor n) (zdgQuotientMatrix n) := by
  ext i j
  rw [upsilonSymQuotMatrix_apply, Matrix.symmetrizedEquitableQuotient_apply,
    card_filter_zdgDivisor_eq, card_filter_zdgDivisor_eq]
  have hi_pos : (0 : ℝ) < Real.sqrt (Nat.totient (n / i.1) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (one_le_totient_div_of_mem i.2))
  have hj_pos : (0 : ℝ) < Real.sqrt (Nat.totient (n / j.1) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (one_le_totient_div_of_mem j.2))
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, zdgQuotientMatrix_apply]
    rw [mul_div_cancel_left₀ _ hi_pos.ne']
  · simp only [hij, ↓reduceIte, zdgQuotientMatrix_apply]
    by_cases hadj : (upsilonGraph n).Adj i j
    · simp only [hadj, ↓reduceIte]
      have hj_sq := Real.mul_self_sqrt (Nat.cast_nonneg (Nat.totient (n / j.1)))
      symm
      rw [div_eq_iff hj_pos.ne', Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc, hj_sq]
    · simp only [hadj, ↓reduceIte, mul_zero, zero_div]

/-- `upsilonSymQuotMatrix n` and `zdgQuotientMatrix n` share the same characteristic polynomial. -/
theorem charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix (n : ℕ) [NeZero n] :
    (upsilonSymQuotMatrix n).charpoly = (zdgQuotientMatrix n).charpoly := by
  rw [upsilonSymQuotMatrix_eq_symmetrizedEquitableQuotient,
    Matrix.charpoly_symmetrizedEquitableQuotient (zdgDivisor_surjective n)]

end PartitionAndJoin

/-! ### 3. Spectrum of `Γ(ℤ_n)`, Bajaj–Panigrahi Invertibility, and Example `n = 18` -/

section SpectrumAndBajajPanigrahi

/-- **Characteristic polynomial of `Γ(ℤ_n)`** (`\label{spectrum1}`):
`χ(A(Γ(ℤ_n))) = χ(C(Υ_n)) · X^{m₁} · (X + 1)^{m₂}`. -/
theorem charpoly_adjMatrix_zeroDivisorGraph (n : ℕ) [NeZero n] :
    ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ).charpoly =
      (upsilonSymQuotMatrix n).charpoly *
        Polynomial.X ^ (∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ ¬ n ∣ d ^ 2),
          (Nat.totient (n / d) - 1)) *
        (Polynomial.X + 1) ^ (∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ n ∣ d ^ 2),
          (Nat.totient (n / d) - 1)) := by
  classical
  let p : properDivisorsFinset n → ℕ := fun d ↦ Nat.totient (n / d.1)
  let c : properDivisorsFinset n → ℝ := fun d ↦ if n ∣ d.1 ^ 2 then 1 else 0
  let B : Matrix (properDivisorsFinset n) (properDivisorsFinset n) ℝ := (upsilonGraph n).adjMatrix ℝ
  have hp : ∀ d, 1 ≤ p d := fun d ↦ one_le_totient_div_of_mem d.2
  let e := (zeroDivisorGraphIsoGeneralizedJoinFin n).toEquiv
  have hmat : Matrix.reindex e e ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ) =
      Matrix.shiftedBlockEquitableMatrix p (fun _ ↦ 0) c B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.reindex_apply, Equiv.coe_fn_symm_mk]
    change (SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ (e.symm ⟨i, a⟩) (e.symm ⟨j, b⟩) = _
    rw [SimpleGraph.adjMatrix_apply]
    refine (if_congr
      (zeroDivisorGraphIsoGeneralizedJoinFin n).symm.map_rel_iff rfl rfl).trans ?_
    let qa : Σ d : properDivisorsFinset n, Fin (p d) := ⟨i, a⟩
    let qb : Σ d : properDivisorsFinset n, Fin (p d) := ⟨j, b⟩
    change (if (generalizedJoin (upsilonGraph n) _).Adj qa qb then (1 : ℝ) else 0) = _
    dsimp [qa, qb]
    by_cases huv : (⟨i, a⟩ : Σ d : properDivisorsFinset n, Fin (p d)) = ⟨j, b⟩
    · have hij : i = j := congrArg Sigma.fst huv
      subst hij
      obtain rfl : a = b := eq_of_heq (Sigma.mk.inj huv).2
      simp
    · simp only [huv, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have hab : a ≠ b := fun heq ↦ huv (by subst heq; rfl)
        simp only [generalizedJoin_adj_mk_same, ↓reduceIte, c]
        by_cases hsq : n ∣ i.1 ^ 2 <;> simp [hsq, hab]
      · simp [generalizedJoin_adj_of_ne hij, hij, B, SimpleGraph.adjMatrix_apply]
  have hquot : Matrix.shiftedBlockEquitableQuotient p (fun _ ↦ 0) c B = zdgQuotientMatrix n := by
    ext i j; rw [Matrix.shiftedBlockEquitableQuotient_apply, zdgQuotientMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, zero_add, c, p]; split_ifs <;> simp
    · simp only [hij, ↓reduceIte, B, SimpleGraph.adjMatrix_apply, p]; split_ifs <;> simp
  have hsplit :
      ∏ i : properDivisorsFinset n, (Polynomial.X - Polynomial.C (0 - c i)) ^ (p i - 1) =
        (∏ i ∈ Finset.univ.filter (fun d : properDivisorsFinset n ↦ ¬ n ∣ d.1 ^ 2),
          Polynomial.X ^ (p i - 1)) *
        (∏ i ∈ Finset.univ.filter (fun d : properDivisorsFinset n ↦ n ∣ d.1 ^ 2),
          (Polynomial.X + 1) ^ (p i - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun d : properDivisorsFinset n ↦ ¬ n ∣ d.1 ^ 2)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [c, (Finset.mem_filter.mp hi).2]
    · refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
      have hi' : n ∣ i.1 ^ 2 := by simpa using (Finset.mem_filter.mp hi).2
      simp [c, hi', sub_eq_add_neg]
  have hsum_filt : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ i ∈ Finset.univ.filter (fun d : properDivisorsFinset n ↦ P d.1),
          (Nat.totient (n / i.1) - 1) =
        ∑ d ∈ (properDivisorsFinset n).filter P, (Nat.totient (n / d) - 1) := by
    intro P _
    exact Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun d hd ↦ ⟨⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, rfl⟩)
      fun _ _ ↦ rfl
  rw [← Matrix.charpoly_reindex e ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ), hmat,
    Matrix.charpoly_shiftedBlockEquitableMatrix p hp (fun _ ↦ 0) c B, hquot,
    ← charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix n, hsplit,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← mul_assoc,
    hsum_filt (fun d ↦ ¬ n ∣ d ^ 2), hsum_filt (fun d ↦ n ∣ d ^ 2)]

/-- **Adjacency spectrum of `Γ(ℤ_n)`** (`\label{spectrum1}`): eigenvalue multiset decomposition. -/
theorem roots_charpoly_adjMatrix_zeroDivisorGraph (n : ℕ) [NeZero n] :
    ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate
        (∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ ¬ n ∣ d ^ 2),
          (Nat.totient (n / d) - 1)) 0 +
      Multiset.replicate
        (∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ n ∣ d ^ 2),
          (Nat.totient (n / d) - 1)) (-1) +
      (upsilonSymQuotMatrix n).charpoly.roots := by
  set m₁ := ∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ ¬ n ∣ d ^ 2),
    (Nat.totient (n / d) - 1)
  set m₂ := ∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ n ∣ d ^ 2),
    (Nat.totient (n / d) - 1)
  have h1 : (Polynomial.X : ℝ[X]) ^ m₁ ≠ 0 := pow_ne_zero m₁ Polynomial.X_ne_zero
  have h2 : (Polynomial.X + 1 : ℝ[X]) ^ m₂ ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow m₂).ne_zero
  have h0 : (upsilonSymQuotMatrix n).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_adjMatrix_zeroDivisorGraph n,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h0 h1) h2),
    Polynomial.roots_mul (mul_ne_zero h0 h1), Polynomial.roots_pow, Polynomial.roots_X,
    Polynomial.roots_pow,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) by
      simp [sub_eq_add_neg],
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  abel

/-- **Ordered-partition adjacency spectrum of `Γ(ℤ_n)`** (`\label{spectrum1}`): with `t` null cells
followed by `ξ - t` complete cells, `m₁ = ∑_{i < t} φ(n / d_i) - t` and
`m₂ = ∑_{t ≤ i} φ(n / d_i) + t - ξ`. -/
theorem roots_charpoly_adjMatrix_zeroDivisorGraph_ordered {n ξ t : ℕ} [NeZero n]
    (ht : t ≤ ξ) (e : Fin ξ ≃ properDivisorsFinset n)
    (hnull : ∀ i : Fin ξ, i.1 < t ↔ ¬ n ∣ (e i).1 ^ 2) :
    ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate
        ((∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ i.1 < t),
          Nat.totient (n / (e i).1)) - t) 0 +
      Multiset.replicate
        ((∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1),
          Nat.totient (n / (e i).1)) + t - ξ) (-1) +
      (upsilonSymQuotMatrix n).charpoly.roots := by
  have hsum_sub : ∀ s : Finset (Fin ξ),
      ∑ i ∈ s, (Nat.totient (n / (e i).1) - 1) =
        (∑ i ∈ s, Nat.totient (n / (e i).1)) - s.card := by
    intro s
    have hadd : (∑ i ∈ s, (Nat.totient (n / (e i).1) - 1)) + s.card =
        ∑ i ∈ s, Nat.totient (n / (e i).1) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel (one_le_totient_div_of_mem (e i).2)
    omega
  have hbij₁ :
      ∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ ¬ n ∣ d ^ 2), (Nat.totient (n / d) - 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ i.1 < t), (Nat.totient (n / (e i).1) - 1) :=
    (Finset.sum_bij (fun i _ ↦ (e i).1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨(e i).2, (hnull i).mp (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun d hd ↦ ⟨e.symm ⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hnull _).mpr (by simpa using (Finset.mem_filter.mp hd).2)⟩, by simp⟩)
      fun _ _ ↦ rfl).symm
  have hbij₂ :
      ∑ d ∈ (properDivisorsFinset n).filter (fun d ↦ n ∣ d ^ 2), (Nat.totient (n / d) - 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1), (Nat.totient (n / (e i).1) - 1) :=
    (Finset.sum_bij (fun i _ ↦ (e i).1)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨(e i).2, not_not.mp (mt (hnull i).mpr (not_lt.mpr (Finset.mem_filter.mp hi).2))⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun d hd ↦ ⟨e.symm ⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra! hlt
          exact ((hnull _).mp hlt) (by simpa using (Finset.mem_filter.mp hd).2)⟩, by simp⟩)
      fun _ _ ↦ rfl).symm
  have hcard₁ : (Finset.univ.filter (fun i : Fin ξ ↦ i.1 < t)).card = t := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr
      ({ toFun := fun i ↦ ⟨i.1.1, i.2⟩
         invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, j.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
        {i : Fin ξ // i.1 < t} ≃ Fin t)).trans (by simp)
  have hcard₂ : (Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1)).card = ξ - t := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr
      ({ toFun := fun i ↦ ⟨i.1.1 - t, by have := i.1.2; have := i.2; omega⟩
         invFun := fun j ↦ ⟨⟨t + j.1, by have := j.2; omega⟩, Nat.le_add_right t j.1⟩
         left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp; omega))
         right_inv := fun j ↦ Fin.ext (by dsimp; omega) } :
        {i : Fin ξ // t ≤ i.1} ≃ Fin (ξ - t))).trans (by simp)
  have hge₂ : ξ - t ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1),
      Nat.totient (n / (e i).1) :=
    calc ξ - t = ∑ _i ∈ Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1), 1 := by simp [hcard₂]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ one_le_totient_div_of_mem (e i).2
  rw [roots_charpoly_adjMatrix_zeroDivisorGraph, hbij₁, hbij₂, hsum_sub, hsum_sub, hcard₁, hcard₂,
    show (∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1), Nat.totient (n / (e i).1)) -
        (ξ - t) = (∑ i ∈ Finset.univ.filter (fun i : Fin ξ ↦ t ≤ i.1),
          Nat.totient (n / (e i).1)) + t - ξ by omega]

private lemma mulVec_zdgQuotientMatrix_eq_zero_imp {n : ℕ} [NeZero n] (hn4 : n ≠ 4)
    {v : properDivisorsFinset n → ℝ} (hv : zdgQuotientMatrix n *ᵥ v = 0) : v = 0 := by
  have hn_pos : 0 < n := NeZero.pos n
  let y : properDivisorsFinset n → ℝ := fun d ↦ (Nat.totient (n / d.1) : ℝ) * v d
  have hrow : ∀ q : properDivisorsFinset n,
      (∑ j ∈ Finset.univ.filter (fun j : properDivisorsFinset n ↦ q.1 ∣ j.1), y j) =
        if q.1 ^ 2 ∣ n then v ⟨n / q.1, div_mem_properDivisors q.2⟩ else 0 := by
    intro q
    let x : properDivisorsFinset n := ⟨n / q.1, div_mem_properDivisors q.2⟩
    obtain ⟨hqn, _, hq_lt⟩ := mem_properDivisorsFinset.mp q.2
    have hx_pos : 0 < x.1 := Nat.div_pos (le_of_lt hq_lt) (by omega)
    have hdvd_iff : ∀ d : ℕ, n ∣ x.1 * d ↔ q.1 ∣ d := fun d ↦
      calc n ∣ x.1 * d
          ↔ x.1 * q.1 ∣ x.1 * d := by
            have hmul : x.1 * q.1 = n := Nat.div_mul_cancel hqn
            exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hmul]; exact hk⟩,
              fun ⟨k, hk⟩ ↦ ⟨k, hk.trans (congrArg (· * k) hmul)⟩⟩
        _ ↔ q.1 ∣ d := Nat.mul_dvd_mul_iff_left hx_pos
    have hsq_iff : n ∣ x.1 ^ 2 ↔ q.1 ^ 2 ∣ n := by
      rw [sq, hdvd_iff x.1, ← Nat.mul_dvd_mul_iff_left (by omega : 0 < q.1),
        Nat.mul_div_cancel' hqn, sq]
    have hx0 : ∑ j : properDivisorsFinset n, zdgQuotientMatrix n x j * v j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv x
    have hterm : ∀ j : properDivisorsFinset n,
        zdgQuotientMatrix n x j * v j + (if j = x then (if n ∣ x.1 ^ 2 then v x else 0) else 0) =
          if q.1 ∣ j.1 then y j else 0 := fun j ↦ by
      by_cases hjx : j = x
      · subst hjx
        have h1 := one_le_totient_div_of_mem x.2
        by_cases hxsq : n ∣ x.1 ^ 2
        · have hqx : q.1 ∣ x.1 := (hdvd_iff x.1).mp (by rwa [← sq])
          simp only [zdgQuotientMatrix_apply, ↓reduceIte, hxsq, hqx, y]
          rw [Nat.cast_sub h1, Nat.cast_one]; ring
        · have hnqx : ¬ q.1 ∣ x.1 := fun h ↦ hxsq (by rw [sq]; exact (hdvd_iff x.1).mpr h)
          simp [zdgQuotientMatrix_apply, hxsq, hnqx]
      · have hxj : x ≠ j := Ne.symm hjx
        simp only [zdgQuotientMatrix_apply, hxj, ↓reduceIte, hjx, add_zero, upsilonGraph_adj,
          ne_eq, not_false_eq_true, true_and, hdvd_iff]
        split_ifs <;> simp [y, mul_comm]
    have hsum :
        (∑ j : properDivisorsFinset n, zdgQuotientMatrix n x j * v j) +
            (if n ∣ x.1 ^ 2 then v x else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : properDivisorsFinset n ↦ q.1 ∣ j.1), y j := by
      rw [Finset.sum_filter, ← Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]
      simp
    rw [hx0, zero_add] at hsum
    exact hsum.symm.trans (if_congr hsq_iff rfl rfl)
  have hy_gt : ∀ k : ℕ, ∀ q : properDivisorsFinset n, n - q.1 = k → n < q.1 ^ 2 → y q = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q _ hq_sq
      have hnsq : ¬ q.1 ^ 2 ∣ n := Nat.not_dvd_of_pos_of_lt hn_pos hq_sq
      have hsum0 := hrow q
      simp only [hnsq, ↓reduceIte] at hsum0
      have hq_mem : q ∈ Finset.univ.filter (fun j : properDivisorsFinset n ↦ q.1 ∣ j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, dvd_refl q.1⟩
      rw [← Finset.sum_erase_add _ _ hq_mem] at hsum0
      have hrest :
          ∑ j ∈ (Finset.univ.filter (fun j : properDivisorsFinset n ↦ q.1 ∣ j.1)).erase q,
            y j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
        have hlt_j : q.1 < j.1 := lt_of_le_of_ne
          (Nat.le_of_dvd (by have := (mem_properDivisorsFinset.mp j.2).2.1; omega)
            (Finset.mem_filter.mp hmem).2)
          (fun heq ↦ hne (Subtype.ext heq.symm))
        have := (mem_properDivisorsFinset.mp q.2).2.2
        exact ih (n - j.1) (by omega) j rfl
          (lt_of_lt_of_le hq_sq (Nat.pow_le_pow_left hlt_j.le 2))
      rwa [hrest, zero_add] at hsum0
  have hy_all : ∀ k : ℕ, ∀ q : properDivisorsFinset n, n - q.1 = k → y q = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hkq
      have hq_mem : q ∈ Finset.univ.filter (fun j : properDivisorsFinset n ↦ q.1 ∣ j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, dvd_refl q.1⟩
      have hrest :
          ∑ j ∈ (Finset.univ.filter (fun j : properDivisorsFinset n ↦ q.1 ∣ j.1)).erase q,
            y j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
        have hlt_j : q.1 < j.1 := lt_of_le_of_ne
          (Nat.le_of_dvd (by have := (mem_properDivisorsFinset.mp j.2).2.1; omega)
            (Finset.mem_filter.mp hmem).2)
          (fun heq ↦ hne (Subtype.ext heq.symm))
        have := (mem_properDivisorsFinset.mp q.2).2.2
        exact ih (n - j.1) (by omega) j rfl
      rcases lt_trichotomy n (q.1 ^ 2) with hgt | heq | hlt
      · exact hy_gt k q hkq hgt
      · have hq1 := (mem_properDivisorsFinset.mp q.2).2.1
        have hq_ne2 : q.1 ≠ 2 := fun h2 ↦ hn4 (by rw [heq, h2]; norm_num)
        have hphi : 2 ≤ Nat.totient q.1 := two_le_totient_of_three_le (by omega)
        have hsum_eq := hrow q
        have hq_sq : q.1 ^ 2 ∣ n := heq ▸ dvd_refl n
        have hnq_eq : n / q.1 = q.1 := by
          calc n / q.1 = (q.1 * q.1) / q.1 := by rw [← sq, ← heq]
            _ = q.1 := Nat.mul_div_right q.1 (by omega)
        simp only [hq_sq, ↓reduceIte] at hsum_eq
        rw [← Finset.sum_erase_add _ _ hq_mem, hrest, zero_add] at hsum_eq
        have hvq : v ⟨n / q.1, div_mem_properDivisors q.2⟩ = v q := congrArg v (Subtype.ext hnq_eq)
        have hyq : y q = (Nat.totient q.1 : ℝ) * v q := by simp [y, hnq_eq]
        rw [hyq, hvq] at hsum_eq
        have hfac : ((Nat.totient q.1 : ℝ) - 1) * v q = 0 := by linarith
        have hne0 : (Nat.totient q.1 : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (Nat.totient q.1 : ℝ) := by exact_mod_cast hphi
          linarith
        rw [hyq, (mul_eq_zero.mp hfac).resolve_left hne0, mul_zero]
      · let x : properDivisorsFinset n := ⟨n / q.1, div_mem_properDivisors q.2⟩
        have hmul_qx : q.1 * x.1 = n := Nat.mul_div_cancel' (mem_properDivisorsFinset.mp q.2).1
        have hqx_lt : q.1 < x.1 := by nlinarith [sq q.1]
        have hx_sq : n < x.1 ^ 2 := by nlinarith [sq x.1]
        have hvx : v x = 0 := (mul_eq_zero.mp (hy_gt (n - x.1) x rfl hx_sq)).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_totient_div_of_mem x.2)))
        have hsum_eq := hrow q
        rw [← Finset.sum_erase_add _ _ hq_mem, hrest, zero_add] at hsum_eq
        rw [hsum_eq]; split_ifs
        · exact hvx
        · rfl
  ext q
  exact (mul_eq_zero.mp (hy_all (n - q.1) q rfl)).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_totient_div_of_mem q.2)))

/-- **Bajaj–Panigrahi Theorem 3.5**: for `[NeZero n]` with `n ≠ 4`, `0` is not an eigenvalue of
`zdgQuotientMatrix n`. -/
theorem not_isRoot_zero_charpoly_zdgQuotientMatrix (n : ℕ) [NeZero n] (hn4 : n ≠ 4) :
    ¬ (zdgQuotientMatrix n).charpoly.IsRoot 0 := by
  intro hroot
  have hdet0 : (zdgQuotientMatrix n).det = 0 := by
    have hev : (zdgQuotientMatrix n).charpoly.eval 0 = 0 := hroot
    have h0 : (zdgQuotientMatrix n).charpoly.eval 0 =
        (-1 : ℝ) ^ Fintype.card (properDivisorsFinset n) * (zdgQuotientMatrix n).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      have hmat :
          (Polynomial.evalRingHom (0 : ℝ)).mapMatrix (zdgQuotientMatrix n).charmatrix =
            -(zdgQuotientMatrix n) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      rw [hmat, Matrix.det_neg]
    rw [h0] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (mulVec_zdgQuotientMatrix_eq_zero_imp hn4 hv_zero)

/-- **Bajaj–Panigrahi Theorem 3.5**: for `[NeZero n]` with `n ≠ 4`, `0` is not an eigenvalue of
`upsilonSymQuotMatrix n`. -/
theorem not_isRoot_zero_charpoly_upsilonSymQuotMatrix (n : ℕ) [NeZero n] (hn4 : n ≠ 4) :
    ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot 0 := by
  rw [charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix n]
  exact not_isRoot_zero_charpoly_zdgQuotientMatrix n hn4

/-- Proper divisors of `18` are `{2, 3, 6, 9}`, of cardinality `4`. -/
theorem card_properDivisorsFinset_eighteen : (properDivisorsFinset 18).card = 4 := by decide

/-- Explicit ordering `![2, 9, 6, 3]` of `properDivisorsFinset 18` matching Example 3.2. -/
def div18Ordering : Fin 4 ≃ properDivisorsFinset 18 where
  toFun
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨9, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨3, by decide⟩
  invFun d := if d.1 = 2 then 0 else if d.1 = 9 then 1 else if d.1 = 6 then 2 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv d := by
    rcases d with ⟨d, hd⟩
    have hmem : d ∈ ({2, 3, 6, 9} : Finset ℕ) := by
      rwa [show properDivisorsFinset 18 = {2, 3, 6, 9} by decide] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> rfl

/-- **Example 3.2 (`n = 18`)**: under `[2, 9, 6, 3]`, `upsilonSymQuotMatrix 18` matches the `4 × 4`
symmetric matrix of `main.tex` lines 390–395. -/
theorem upsilonSymQuotMatrix_eighteen :
    Matrix.reindex div18Ordering.symm div18Ordering.symm (upsilonSymQuotMatrix 18) =
      Matrix.of (fun
        | (0 : Fin 4), 1 | 1, 0 => Real.sqrt 6
        | 1, 2 | 2, 1 => Real.sqrt 2
        | 2, 2 => 1
        | 2, 3 | 3, 2 => 2
        | _, _ => 0) := by
  have h2 : Nat.totient (18 / 2) = 6 := by decide
  have h9 : Nat.totient (18 / 9) = 1 := by decide
  have h6 : Nat.totient (18 / 6) = 2 := by decide
  have h3 : Nat.totient (18 / 3) = 2 := by decide
  ext i j; rw [Matrix.reindex_apply, Equiv.symm_symm]
  fin_cases i <;> fin_cases j <;>
    simp [div18Ordering, upsilonSymQuotMatrix_apply, h2, h9, h6, h3]

/-- **Example 3.2 (`n = 18`)**: `Γ(ℤ_18)` has zero multiplicity `6` and `-1` multiplicity `1`. -/
theorem roots_charpoly_adjMatrix_zeroDivisorGraph_eighteen :
    ((SimpleGraph.zeroDivisorGraph (ZMod 18)).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate 6 0 + Multiset.replicate 1 (-1) +
        (upsilonSymQuotMatrix 18).charpoly.roots := by
  have hm₁ : ∑ d ∈ (properDivisorsFinset 18).filter (fun d ↦ ¬ 18 ∣ d ^ 2),
      (Nat.totient (18 / d) - 1) = 6 := by decide
  have hm₂ : ∑ d ∈ (properDivisorsFinset 18).filter (fun d ↦ 18 ∣ d ^ 2),
      (Nat.totient (18 / d) - 1) = 1 := by decide
  rw [roots_charpoly_adjMatrix_zeroDivisorGraph 18, hm₁, hm₂]

end SpectrumAndBajajPanigrahi

/-! ### 4. Degree Formula, Equitable Cell Invariance, and Twin Characterization -/

section DegreeCellAndTwins

private lemma zmod_mul_eq_zero_iff {n : ℕ} [NeZero n] (x y : ZMod n) :
    x * y = 0 ↔ n ∣ x.val * y.val := by
  have hcast : x * y = ((x.val * y.val : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff]

private lemma dvd_val_mul_iff_quot_dvd {n : ℕ} [NeZero n]
    (x : Ring.nonZeroZeroDivisors (ZMod n)) (m : ℕ) :
    n ∣ x.1.val * m ↔ n / Nat.gcd x.1.val n ∣ m := by
  set d := Nat.gcd x.1.val n
  have hd_prop := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hd_pos : 0 < d := by omega
  have hdx : d ∣ x.1.val := Nat.gcd_dvd_left x.1.val n
  have hcop : (x.1.val / d).Coprime (n / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  calc n ∣ x.1.val * m
      ↔ d * (n / d) ∣ d * ((x.1.val / d) * m) := by
        rw [Nat.mul_div_cancel' hd_prop.1, ← mul_assoc, Nat.mul_div_cancel' hdx]
    _ ↔ n / d ∣ (x.1.val / d) * m := Nat.mul_dvd_mul_iff_left hd_pos
    _ ↔ n / d ∣ m := ⟨hcop.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩

private def mulZeroEquivFin {n : ℕ} [NeZero n] (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    {y : Ring.nonZeroZeroDivisors (ZMod n) // x.1 * y.1 = 0} ≃
      Fin (Nat.gcd x.1.val n - 1) :=
  let d := Nat.gcd x.1.val n
  have hd_prop := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hd : d ∣ n := hd_prop.1; have hd1 : 1 < d := hd_prop.2.1; have hdn : d < n := hd_prop.2.2
  have hq_pos : 0 < n / d := Nat.div_pos (le_of_lt hdn) (by omega)
  { toFun := fun y ↦ ⟨y.1.1.val / (n / d) - 1, by
      have hy0 : 0 < y.1.1.val := Nat.pos_of_ne_zero fun h ↦ y.1.2.1 ((ZMod.val_eq_zero _).mp h)
      have hqy := (dvd_val_mul_iff_quot_dvd x y.1.1.val).mp
        ((zmod_mul_eq_zero_iff x.1 y.1.1).mp y.2)
      have hlt : y.1.1.val < (n / d) * d := by
        rw [mul_comm, Nat.mul_div_cancel' hd]; exact ZMod.val_lt y.1.1
      have := Nat.div_pos (Nat.le_of_dvd hy0 hqy) hq_pos
      have := Nat.div_lt_of_lt_mul hlt
      omega⟩
    invFun := fun k ↦
      let valNat := (n / d) * (k.1 + 1)
      have hlt : valNat < n := by
        calc (n / d) * (k.1 + 1) < (n / d) * d :=
              Nat.mul_lt_mul_of_pos_left (by have := k.2; omega) hq_pos
          _ = n := by rw [mul_comm, Nat.mul_div_cancel' hd]
      have hmem : (valNat : ZMod n) ∈ Ring.nonZeroZeroDivisors (ZMod n) := by
        rw [Ring.mem_nonZeroZeroDivisors_iff]
        refine ⟨(ZMod.natCast_eq_zero_iff _ _).not.mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hq_pos (by omega)) hlt),
          (d : ZMod n), (ZMod.natCast_eq_zero_iff _ _).not.mpr
            (Nat.not_dvd_of_pos_of_lt (by omega) hdn), ?_⟩
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact ⟨k.1 + 1, by
          calc valNat * d = ((n / d) * d) * (k.1 + 1) := by dsimp [valNat]; ring
            _ = n * (k.1 + 1) := by rw [mul_comm (n / d) d, Nat.mul_div_cancel' hd]⟩
      ⟨⟨(valNat : ZMod n), hmem⟩, by
        rw [zmod_mul_eq_zero_iff, dvd_val_mul_iff_quot_dvd, ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_right _ _⟩
    left_inv := fun y ↦ by
      ext1; ext1
      have hy0 : 0 < y.1.1.val := Nat.pos_of_ne_zero fun h ↦ y.1.2.1 ((ZMod.val_eq_zero _).mp h)
      have hqy := (dvd_val_mul_iff_quot_dvd x y.1.1.val).mp
        ((zmod_mul_eq_zero_iff x.1 y.1.1).mp y.2)
      have hpos := Nat.div_pos (Nat.le_of_dvd hy0 hqy) hq_pos
      change (((n / d) * (y.1.1.val / (n / d) - 1 + 1) : ℕ) : ZMod n) = y.1.1
      rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hqy, ZMod.natCast_zmod_val]
    right_inv := fun k ↦ by
      ext1
      have hlt : (n / d) * (k.1 + 1) < n := by
        calc (n / d) * (k.1 + 1) < (n / d) * d :=
              Nat.mul_lt_mul_of_pos_left (by have := k.2; omega) hq_pos
          _ = n := by rw [mul_comm, Nat.mul_div_cancel' hd]
      change ((n / d * (k.1 + 1) : ℕ) : ZMod n).val / (n / d) - 1 = k.1
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hq_pos]; omega }

/-- **Degree formula in `Γ(ℤ_n)`**: `deg(x) = gcd(x, n) - 2` if `n ∣ gcd(x, n) ^ 2`, and
`gcd(x, n) - 1` otherwise. -/
theorem degree_zeroDivisorGraph {n : ℕ} [NeZero n] (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).degree x =
      if n ∣ (Nat.gcd x.1.val n) ^ 2 then Nat.gcd x.1.val n - 2 else Nat.gcd x.1.val n - 1 := by
  let S : Finset (Ring.nonZeroZeroDivisors (ZMod n)) := Finset.univ.filter fun y ↦ x.1 * y.1 = 0
  have hS_card : S.card = Nat.gcd x.1.val n - 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (mulZeroEquivFin x),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnbr : (SimpleGraph.zeroDivisorGraph (ZMod n)).neighborFinset x = S.erase x := by
    ext y; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.zeroDivisorGraph_adj,
      Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
    exact ⟨fun ⟨hxy, hmul⟩ ↦ ⟨hxy.symm, hmul⟩, fun ⟨hyx, hmul⟩ ↦ ⟨hyx.symm, hmul⟩⟩
  have hxS : x ∈ S ↔ n ∣ (Nat.gcd x.1.val n) ^ 2 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, zmod_mul_eq_zero_iff,
      dvd_val_mul_iff_quot_dvd]
    set d := Nat.gcd x.1.val n
    have hd_prop := ZMod.mem_proper_divisors_of_zeroDivisor x
    have hd : d ∣ n := hd_prop.1; have hd_pos : 0 < d := by omega
    have hdx : d ∣ x.1.val := Nat.gcd_dvd_left x.1.val n
    have hcop : (x.1.val / d).Coprime (n / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    refine ⟨fun hqx ↦ ?_, fun hsq ↦ ?_⟩
    · have hqd : n / d ∣ d := hcop.symm.dvd_of_dvd_mul_right
        (by rw [Nat.mul_div_cancel' hdx]; exact hqx)
      calc n = (n / d) * d := by rw [mul_comm, Nat.mul_div_cancel' hd]
        _ ∣ d * d := mul_dvd_mul_right hqd d
        _ = d ^ 2 := (sq d).symm
    · have hqd : n / d ∣ d := (Nat.mul_dvd_mul_iff_right hd_pos).mp
        (by rw [Nat.div_mul_cancel hd, ← sq]; exact hsq)
      exact dvd_trans hqd hdx
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]
  by_cases h : n ∣ (Nat.gcd x.1.val n) ^ 2
  · simp only [h, ↓reduceIte, Finset.card_erase_of_mem (hxS.mpr h), hS_card]; omega
  · simp only [h, ↓reduceIte, Finset.erase_eq_of_notMem (mt hxS.mp h), hS_card]

/-- Equal vertex degrees in `Γ(ℤ_n)` force equal `gcd(·, n)`. -/
theorem degree_eq_imp_gcd_eq {n : ℕ} [NeZero n] {u v : Ring.nonZeroZeroDivisors (ZMod n)}
    (hdeg : (SimpleGraph.zeroDivisorGraph (ZMod n)).degree u =
      (SimpleGraph.zeroDivisorGraph (ZMod n)).degree v) :
    Nat.gcd u.1.val n = Nat.gcd v.1.val n := by
  have aux : ∀ a b : Ring.nonZeroZeroDivisors (ZMod n),
      (SimpleGraph.zeroDivisorGraph (ZMod n)).degree a =
        (SimpleGraph.zeroDivisorGraph (ZMod n)).degree b →
      Nat.gcd a.1.val n < Nat.gcd b.1.val n → False := by
    intro a b hab hlt
    rw [degree_zeroDivisorGraph a, degree_zeroDivisorGraph b] at hab
    set d₁ := Nat.gcd a.1.val n; set d₂ := Nat.gcd b.1.val n
    have ha := ZMod.mem_proper_divisors_of_zeroDivisor a
    have hb := ZMod.mem_proper_divisors_of_zeroDivisor b
    have hd₁_gt := ha.2.1; have hd₂_gt := hb.2.1
    by_cases ha_sq : n ∣ d₁ ^ 2 <;> by_cases hb_sq : n ∣ d₂ ^ 2 <;>
      simp only [ha_sq, hb_sq, ↓reduceIte] at hab <;> try omega
    have hd₂_eq : d₂ = d₁ + 1 := by omega
    have hcop : d₁.Coprime d₂ := hd₂_eq ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d₁)
    have h1 : d₁ ∣ d₂ := (Nat.mul_dvd_mul_iff_right (by omega : 0 < d₂)).mp
      (sq d₂ ▸ dvd_trans (hcop.mul_dvd_of_dvd_of_dvd ha.1 hb.1) hb_sq)
    have hd1 : d₁ ∣ 1 := (Nat.dvd_add_right (dvd_refl d₁)).mp (hd₂_eq ▸ h1)
    have := Nat.dvd_one.mp hd1; omega
  rcases lt_trichotomy (Nat.gcd u.1.val n) (Nat.gcd v.1.val n) with hlt | heq | hgt
  · exact False.elim (aux u v hdeg hlt)
  · exact heq
  · exact False.elim (aux v u hdeg.symm hgt)

/-- **Lemma 4.1 (`cell-vs-gcd`)**: vertices in the same cell of any equitable partition of `Γ(ℤ_n)`
share the same greatest common divisor with `n`. -/
theorem gcd_eq_of_isEquitablePartition {n : ℕ} {ι : Type*} [NeZero n] [DecidableEq ι]
    {π : Ring.nonZeroZeroDivisors (ZMod n) → ι} {Q : Matrix ι ι ℝ}
    (hπ : Matrix.IsEquitablePartition π Q ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ))
    {u v : Ring.nonZeroZeroDivisors (ZMod n)} (huv : π u = π v) :
    Nat.gcd u.1.val n = Nat.gcd v.1.val n := by
  have hdeg_real : ∀ x : Ring.nonZeroZeroDivisors (ZMod n),
      ((SimpleGraph.zeroDivisorGraph (ZMod n)).degree x : ℝ) =
        ∑ b ∈ Finset.univ.image π, Q (π x) b := fun x ↦ by
    have h1 : ((SimpleGraph.zeroDivisorGraph (ZMod n)).degree x : ℝ) =
        ∑ j : Ring.nonZeroZeroDivisors (ZMod n),
          (SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ x j := by
      simpa [Matrix.mulVec, dotProduct] using
        ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix_mulVec_const_apply
          (a := (1 : ℝ)) (v := x)).symm
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image π) (fun j _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ j))]
    exact Finset.sum_congr rfl fun b _ ↦ hπ x b
  have hdeg_eq : (SimpleGraph.zeroDivisorGraph (ZMod n)).degree u =
      (SimpleGraph.zeroDivisorGraph (ZMod n)).degree v := by
    exact_mod_cast (hdeg_real u).trans ((by rw [huv] :
      ∑ b ∈ Finset.univ.image π, Q (π u) b = ∑ b ∈ Finset.univ.image π, Q (π v) b).trans
      (hdeg_real v).symm)
  exact degree_eq_imp_gcd_eq hdeg_eq

private lemma degree_eq_of_forall_adj_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (htwin : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) :
    G.degree u = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ Equiv.swap u v w) ?_
    (fun _ _ _ _ h ↦ (Equiv.swap u v).injective h) ?_
  · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    by_cases hwu : w = u
    · subst hwu; exact absurd hw (G.loopless.irrefl _)
    · by_cases hwv : w = v
      · subst hwv; simpa [Equiv.swap_apply_right] using hw.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; exact (htwin w hwu hwv).mp hw
  · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨Equiv.swap u v w, ?_, Equiv.swap_apply_self u v w⟩
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hwv : w = v
    · subst hwv; exact absurd hw (G.loopless.irrefl _)
    · by_cases hwu : w = u
      · subst hwu; simpa [Equiv.swap_apply_left] using hw.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; exact (htwin w hwu hwv).mpr hw

/-- **Lemma 3.3 (`cell-vs-twins`)**: two vertices `u, v` of `Γ(ℤ_n)` have identical off-pair
neighborhoods iff `gcd(u, n) = gcd(v, n)`. -/
theorem forall_adj_iff_gcd_eq {n : ℕ} [NeZero n] (u v : Ring.nonZeroZeroDivisors (ZMod n)) :
    (∀ w, w ≠ u → w ≠ v →
      ((SimpleGraph.zeroDivisorGraph (ZMod n)).Adj u w ↔
        (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj v w)) ↔
      Nat.gcd u.1.val n = Nat.gcd v.1.val n := by
  refine ⟨fun htwin ↦ degree_eq_imp_gcd_eq (degree_eq_of_forall_adj_iff htwin),
    fun hgcd w hwu hwv ↦ ?_⟩
  rw [ZMod.zeroDivisorGraph_adj_iff_dvd_mul (x := u) (y := w)
      (d := Nat.gcd u.1.val n) (d' := Nat.gcd w.1.val n) rfl rfl hwu.symm,
    ZMod.zeroDivisorGraph_adj_iff_dvd_mul (x := v) (y := w)
      (d := Nat.gcd v.1.val n) (d' := Nat.gcd w.1.val n) rfl rfl hwv.symm, hgcd]

end DegreeCellAndTwins

end Papers.arxiv_2605_00518
