module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Nth

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting

/-!
# Prime-Exponent State Space and Maximin Capacity Between Consecutive Divisor Records

This module formalizes the prime-exponent transition framework and maximin divisor-capacity
machinery between consecutive highly composite numbers from Marco Mantovanelli, *Prime-Exponent
Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers*
(`arXiv:2608.17045`).

## Main declarations

- `IsConsecutiveHCN`, `factorization_le_of_isHighlyComposite`, `dvd_of_isHighlyComposite_of_lt`,
  `primeFactors_eq_image_nth_of_isHighlyComposite`, `prod_nth_prime_pow_of_isHighlyComposite`.
- `deletionDist`, `insertionDist`, `geodesicLength`, `primeFactorsList_div_gcd_length`.
- `IsPrimeStep`, `IsMonotoneStep`, `IsExponentGeodesic`, `IsAdmissibleGeodesic`, `geodesicCap`,
  `optimalGeodesicCap`, `betaGeo`.
- `boxDelta`, `boxExp`, `boxStateNat`, `boxStateDiv`, `boxStates`, `dpCap`,
  `dpCap_boxDelta_eq_optimalGeodesicCap`.
- `gcdRouteGeodesic`, `card_divisors_gcd_le_optimalGeodesicCap`, `card_divisors_gcd_div_eq_prod`,
  `prod_inv_sub_add_one_le_gcd_div`, `two_zpow_neg_deletionDist_le_prod`,
  `card_divisors_gcd_mul_lcm`.

## Source correspondence

Section 2 and Section 3 of
`hcn_transition_geometry.tex`: `\label{eq:hcn-definition-intro}`, and `\label{eq:gcd-lcm-identity}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-- For `n ≠ 0` and `n.primeFactors ⊆ S`, `n.divisors.card = ∏ p ∈ S, (n.factorization p + 1)`. -/
theorem card_divisors_eq_prod_of_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) : n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [Nat.card_divisors hn]; refine Finset.prod_subset hS fun p _ hp_not ↦ ?_
  have hz : n.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  simp [hz]

/-! ### Consecutive Highly Composite Numbers -/

/-- Two natural numbers `H` and `H'` form a consecutive pair of highly composite numbers if both are
highly composite, `H < H'`, and no integer strictly between `H` and `H'` is highly composite. -/
def IsConsecutiveHCN (H H' : ℕ) : Prop :=
  H.IsHighlyComposite ∧ H'.IsHighlyComposite ∧ H < H' ∧
    ∀ m : ℕ, H < m → m < H' → ¬ m.IsHighlyComposite
theorem isConsecutiveHCN_def (H H' : ℕ) :
    IsConsecutiveHCN H H' = (H.IsHighlyComposite ∧ H'.IsHighlyComposite ∧ H < H' ∧
      ∀ m : ℕ, H < m → m < H' → ¬ m.IsHighlyComposite) := rfl
@[simp, grind =] theorem isConsecutiveHCN_iff {H H' : ℕ} :
    IsConsecutiveHCN H H' ↔ H.IsHighlyComposite ∧ H'.IsHighlyComposite ∧ H < H' ∧
      ∀ m : ℕ, H < m → m < H' → ¬ m.IsHighlyComposite := Iff.rfl

instance instDecidableRelIsConsecutiveHCN : DecidableRel IsConsecutiveHCN := fun H H' ↦
  decidable_of_iff (H.IsHighlyComposite ∧ H'.IsHighlyComposite ∧ H < H' ∧
    ∀ m ∈ Finset.Ioo H H', ¬ m.IsHighlyComposite)
    (by simp only [isConsecutiveHCN_iff, Finset.mem_Ioo, and_imp])
theorem IsConsecutiveHCN.left {H H' : ℕ} (h : IsConsecutiveHCN H H') : H.IsHighlyComposite := h.1
theorem IsConsecutiveHCN.right {H H' : ℕ} (h : IsConsecutiveHCN H H') : H'.IsHighlyComposite :=
  h.2.1
theorem IsConsecutiveHCN.lt {H H' : ℕ} (h : IsConsecutiveHCN H H') : H < H' := h.2.2.1
theorem IsConsecutiveHCN.not_isHighlyComposite_of_oo {H H' m : ℕ} (h : IsConsecutiveHCN H H')
    (hH : H < m) (hH' : m < H') : ¬ m.IsHighlyComposite := h.2.2.2 m hH hH'
theorem IsConsecutiveHCN.pos_left {H H' : ℕ} (h : IsConsecutiveHCN H H') : 0 < H := h.left.pos
theorem IsConsecutiveHCN.pos_right {H H' : ℕ} (h : IsConsecutiveHCN H H') : 0 < H' := h.right.pos
theorem IsConsecutiveHCN.ne_zero_left {H H' : ℕ} (h : IsConsecutiveHCN H H') : H ≠ 0 :=
  h.pos_left.ne'
theorem IsConsecutiveHCN.ne_zero_right {H H' : ℕ} (h : IsConsecutiveHCN H H') : H' ≠ 0 :=
  h.pos_right.ne'
/-- In a consecutive highly composite pair `H < H'`, `H` has strictly fewer divisors than `H'`. -/
theorem IsConsecutiveHCN.card_divisors_lt {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    H.divisors.card < H'.divisors.card := h.right.card_divisors_lt h.pos_left h.lt
theorem IsConsecutiveHCN.le_of_isHighlyComposite_of_lt {H H' r : ℕ} (h : IsConsecutiveHCN H H')
    (hr : r.IsHighlyComposite) (hlt : r < H') : r ≤ H := by
  by_contra! hgt; exact h.not_isHighlyComposite_of_oo hgt hlt hr
/-- Every natural number `m < H'` (including `m = 0`) has at most `H.divisors.card` divisors. -/
theorem IsConsecutiveHCN.card_divisors_le_of_lt {H H' m : ℕ} (h : IsConsecutiveHCN H H')
    (hm : m < H') : m.divisors.card ≤ H.divisors.card := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos; · simp
  obtain ⟨r, hr_le, hr_hcn, hd_le⟩ := Nat.exists_isHighlyComposite_le_and_card_divisors_ge hm_pos
  exact (eq_or_lt_of_le (h.le_of_isHighlyComposite_of_lt hr_hcn (hr_le.trans_lt hm))).elim
    (fun heq ↦ heq ▸ hd_le) fun hr_lt ↦ hd_le.trans (h.left.card_divisors_lt hr_hcn.pos hr_lt).le
/-- Any integer whose divisor count strictly exceeds `H.divisors.card` is at least `H'`. -/
theorem IsConsecutiveHCN.le_of_card_divisors_gt {H H' m : ℕ} (h : IsConsecutiveHCN H H')
    (hm : H.divisors.card < m.divisors.card) : H' ≤ m := by
  by_contra! hlt; exact (h.card_divisors_le_of_lt hlt).not_gt hm
theorem isConsecutiveHCN_one_two : IsConsecutiveHCN 1 2 := by decide
theorem isConsecutiveHCN_two_four : IsConsecutiveHCN 2 4 := by decide
theorem isConsecutiveHCN_four_six : IsConsecutiveHCN 4 6 := by decide
theorem isConsecutiveHCN_six_twelve : IsConsecutiveHCN 6 12 := by decide

/-! ### Prime-Exponent Profile of a Highly Composite Number -/

/-- Prime exponents of a highly composite number are non-increasing with respect to the prime: if
`p < q` are primes, then `H.factorization q ≤ H.factorization p`. -/
theorem factorization_le_of_isHighlyComposite {H p q : ℕ} (hH : H.IsHighlyComposite)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : H.factorization q ≤ H.factorization p := by
  by_contra! hlt; set ap := H.factorization p; set aq := H.factorization q; set d := aq - ap
  have hd_pos : 0 < d := by omega
  have hqd_dvd : q ^ d ∣ H := (pow_dvd_pow q (by omega : d ≤ aq)).trans (Nat.ordProj_dvd H q)
  set K := H / q ^ d; have hK_mul : K * q ^ d = H := Nat.div_mul_cancel hqd_dvd
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ hH.ne_zero (by rw [← hK_mul, h0, zero_mul])
  set M := K * p ^ d; have hM_pos : 0 < M := mul_pos hK_pos (pow_pos hp.pos d)
  have hM_lt : M < H :=
    ((Nat.mul_lt_mul_left hK_pos).mpr (Nat.pow_lt_pow_left hpq hd_pos.ne')).trans_eq hK_mul
  have hH_fact : H.factorization = K.factorization + Finsupp.single q d := by
    rw [← hK_mul, Nat.factorization_mul hK_pos.ne' (pow_ne_zero d hq.ne_zero), hq.factorization_pow]
  have hM_fact : M.factorization = K.factorization + Finsupp.single p d := by
    rw [Nat.factorization_mul hK_pos.ne' (pow_ne_zero d hp.ne_zero), hp.factorization_pow]
  have hp_ne_q : p ≠ q := hpq.ne
  have hK_p : K.factorization p = ap := by
    have := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hH_fact; simpa [ap, hp_ne_q] using this.symm
  have hK_q : K.factorization q = ap := by
    have := congr_arg (fun f : ℕ →₀ ℕ ↦ f q) hH_fact
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this; omega
  set S : Finset ℕ := H.primeFactors ∪ {p, q}
  have hM_sub : M.primeFactors ⊆ S := fun r hr ↦ by
    have hr_prime := Nat.prime_of_mem_primeFactors hr
    rcases hr_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with hK_dvd | hp_dvd
    · exact Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hr_prime, hK_dvd.trans ⟨q ^ d, hK_mul.symm⟩, hH.ne_zero⟩)
    · simp [S, (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp (hr_prime.dvd_of_dvd_pow hp_dvd)]
  refine (hH.card_divisors_lt hM_pos hM_lt).ne ?_
  rw [card_divisors_eq_prod_of_subset hM_pos.ne' hM_sub,
    card_divisors_eq_prod_of_subset hH.ne_zero Finset.subset_union_left]
  refine Finset.prod_equiv (s := S) (t := S) (Equiv.swap p q) (fun r ↦ ?_) (fun r _ ↦ ?_)
  · by_cases hrp : r = p; · subst hrp; simp [S]
    by_cases hrq : r = q; · subst hrq; simp [S]
    simp [Equiv.swap_apply_of_ne_of_ne hrp hrq]
  · by_cases hrp : r = p; · subst hrp; simp [hM_fact, hK_p, aq, d, Nat.add_sub_of_le hlt.le]
    by_cases hrq : r = q; · subst hrq; simp [hM_fact, hK_q, hp_ne_q.symm, ap]
    have h1 := congr_arg (fun f : ℕ →₀ ℕ ↦ f r) hH_fact
    have h2 := congr_arg (fun f : ℕ →₀ ℕ ↦ f r) hM_fact
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hrq,
      Finsupp.single_eq_of_ne hrp, add_zero] at h1 h2
    simp [Equiv.swap_apply_of_ne_of_ne hrp hrq, h1, h2]

/-- Initial-segment prime support: if `H` is highly composite, `p < q` are primes, and `q ∣ H`,
then `p ∣ H`. -/
theorem dvd_of_isHighlyComposite_of_lt {H p q : ℕ} (hH : H.IsHighlyComposite)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqH : q ∣ H) : p ∣ H := by
  rw [hp.dvd_iff_one_le_factorization hH.ne_zero]
  exact ((hq.dvd_iff_one_le_factorization hH.ne_zero).mp hqH).trans
    (factorization_le_of_isHighlyComposite hH hp hq hpq)

theorem mem_primeFactors_of_isHighlyComposite_of_lt {H p q : ℕ} (hH : H.IsHighlyComposite)
    (hp : p.Prime) (hpq : p < q) (hq : q ∈ H.primeFactors) : p ∈ H.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, dvd_of_isHighlyComposite_of_lt hH hp
    (Nat.prime_of_mem_primeFactors hq) hpq (Nat.dvd_of_mem_primeFactors hq), hH.ne_zero⟩

/-- The prime support `H.primeFactors` of a highly composite number `H` consists of the first
`H.primeFactors.card` primes `Nat.nth Nat.Prime 0, ..., Nat.nth Nat.Prime (k - 1)`. -/
theorem primeFactors_eq_image_nth_of_isHighlyComposite {H : ℕ} (hH : H.IsHighlyComposite) :
    H.primeFactors = (Finset.range H.primeFactors.card).image (Nat.nth Nat.Prime) := by
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  refine Finset.eq_of_subset_of_card_le (fun p hp ↦ Finset.mem_image.mpr
    ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)⟩)
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_range])
  rw [Finset.mem_range, Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card (t := H.primeFactors.erase p) fun r hr ↦ ?_).trans_lt
    (Finset.card_erase_lt_of_mem hp)
  rw [Finset.mem_filter, Finset.mem_range] at hr
  exact Finset.mem_erase.mpr ⟨hr.1.ne, mem_primeFactors_of_isHighlyComposite_of_lt hH hr.2 hr.1 hp⟩

/-- Every prime among the first `H.primeFactors.card` primes occurs in `H` with exponent `≥ 1`. -/
theorem one_le_factorization_nth_of_isHighlyComposite {H i : ℕ} (hH : H.IsHighlyComposite)
    (hi : i < H.primeFactors.card) : 1 ≤ H.factorization (Nat.nth Nat.Prime i) := by
  have hmem : Nat.nth Nat.Prime i ∈ H.primeFactors := by
    rw [primeFactors_eq_image_nth_of_isHighlyComposite hH]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  exact ((Nat.prime_nth_prime i).dvd_iff_one_le_factorization hH.ne_zero).mp
    (Nat.dvd_of_mem_primeFactors hmem)

/-- Along `Nat.nth Nat.Prime`, the exponent profile of a highly composite number is antitone. -/
theorem factorization_nth_anti_of_isHighlyComposite {H i j : ℕ} (hH : H.IsHighlyComposite)
    (hij : i ≤ j) : H.factorization (Nat.nth Nat.Prime j) ≤ H.factorization (Nat.nth Nat.Prime i) :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    factorization_le_of_isHighlyComposite hH (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt)

/-- Canonical initial-prime product representation `H = ∏ i ∈ range k, p_i ^ a_i`. -/
theorem prod_nth_prime_pow_of_isHighlyComposite {H : ℕ} (hH : H.IsHighlyComposite) :
    (∏ i ∈ Finset.range H.primeFactors.card,
      (Nat.nth Nat.Prime i) ^ H.factorization (Nat.nth Nat.Prime i)) = H := by
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  rw [← Finset.prod_image (f := fun p ↦ p ^ H.factorization p) (fun _ _ _ _ h ↦ hinj h),
    ← primeFactors_eq_image_nth_of_isHighlyComposite hH]
  exact (Nat.prod_primeFactors_pow_factorization hH.ne_zero).symm

/-- Divisor count of a highly composite number in initial-prime profile coordinates. -/
theorem card_divisors_eq_prod_nth_of_isHighlyComposite {H : ℕ} (hH : H.IsHighlyComposite) :
    H.divisors.card =
      ∏ i ∈ Finset.range H.primeFactors.card, (H.factorization (Nat.nth Nat.Prime i) + 1) := by
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  conv_lhs => rw [Nat.card_divisors hH.ne_zero, primeFactors_eq_image_nth_of_isHighlyComposite hH]
  rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]

/-! ### Deletion Distance, Insertion Distance, and $\ell^1$ Geodesic Length -/

/-- The deletion distance $L_-(m, n) = \sum_p (v_p(m) - v_p(n))_+$. -/
def deletionDist (m n : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors ∪ n.primeFactors, (m.factorization p - n.factorization p)
theorem deletionDist_def (m n : ℕ) :
    deletionDist m n =
      ∑ p ∈ m.primeFactors ∪ n.primeFactors, (m.factorization p - n.factorization p) := rfl

/-- The insertion distance $L_+(m, n) = \sum_p (v_p(n) - v_p(m))_+$. -/
def insertionDist (m n : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors ∪ n.primeFactors, (n.factorization p - m.factorization p)
theorem insertionDist_def (m n : ℕ) :
    insertionDist m n =
      ∑ p ∈ m.primeFactors ∪ n.primeFactors, (n.factorization p - m.factorization p) := rfl

/-- The $\ell^1$ prime-exponent distance $L(m, n) = L_-(m, n) + L_+(m, n)$ between `m` and `n`. -/
def geodesicLength (m n : ℕ) : ℕ := deletionDist m n + insertionDist m n
theorem geodesicLength_def (m n : ℕ) :
    geodesicLength m n = deletionDist m n + insertionDist m n := rfl

@[simp, grind =] theorem insertionDist_eq_deletionDist_swap (m n : ℕ) :
    insertionDist m n = deletionDist n m := by
  simp [insertionDist_def, deletionDist_def, Finset.union_comm]
@[simp, grind =] theorem deletionDist_self (m : ℕ) : deletionDist m m = 0 := by
  simp [deletionDist_def]
@[grind =] theorem insertionDist_self (m : ℕ) : insertionDist m m = 0 := by simp
@[simp, grind =] theorem geodesicLength_self (m : ℕ) : geodesicLength m m = 0 := by
  simp [geodesicLength_def]
theorem geodesicLength_comm (m n : ℕ) : geodesicLength m n = geodesicLength n m := by
  rw [geodesicLength_def, geodesicLength_def, insertionDist_eq_deletionDist_swap,
    insertionDist_eq_deletionDist_swap, add_comm]

theorem deletionDist_eq_sum_of_subset {m n : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    deletionDist m n = ∑ p ∈ S, (m.factorization p - n.factorization p) := by
  have hz {p : ℕ} (hp : p ∉ m.primeFactors) : m.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  exact ((Finset.sum_subset Finset.subset_union_left fun _ _ hp ↦ by simp [hz hp]).symm).trans
    (Finset.sum_subset hS fun _ _ hp ↦ by simp [hz hp])
theorem deletionDist_eq_sum_primeFactors (m n : ℕ) :
    deletionDist m n = ∑ p ∈ m.primeFactors, (m.factorization p - n.factorization p) :=
  deletionDist_eq_sum_of_subset Finset.Subset.rfl
theorem deletionDist_eq_sum_filter (m n : ℕ) :
    deletionDist m n =
      ∑ p ∈ m.primeFactors.filter (fun p ↦ n.factorization p < m.factorization p),
        (m.factorization p - n.factorization p) := by
  rw [deletionDist_eq_sum_primeFactors]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp_not ↦ ?_).symm
  rw [Finset.mem_filter, not_and] at hp_not
  exact Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (hp_not hp))
theorem insertionDist_eq_sum_of_subset {m n : ℕ} {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    insertionDist m n = ∑ p ∈ S, (n.factorization p - m.factorization p) := by
  rw [insertionDist_eq_deletionDist_swap]; exact deletionDist_eq_sum_of_subset hS

theorem geodesicLength_eq_sum_dist_of_subset {m n : ℕ} {S : Finset ℕ}
    (hS : m.primeFactors ∪ n.primeFactors ⊆ S) :
    geodesicLength m n = ∑ p ∈ S, Nat.dist (m.factorization p) (n.factorization p) := by
  rw [geodesicLength_def, deletionDist_eq_sum_of_subset (Finset.subset_union_left.trans hS),
    insertionDist_eq_sum_of_subset (Finset.subset_union_right.trans hS), ← Finset.sum_add_distrib]
  rfl
theorem geodesicLength_eq_sum_dist (m n : ℕ) :
    geodesicLength m n =
      ∑ p ∈ m.primeFactors ∪ n.primeFactors, Nat.dist (m.factorization p) (n.factorization p) :=
  geodesicLength_eq_sum_dist_of_subset Finset.Subset.rfl

theorem deletionDist_triangle (a b c : ℕ) :
    deletionDist a c ≤ deletionDist a b + deletionDist b c := by
  set S := a.primeFactors ∪ b.primeFactors ∪ c.primeFactors
  rw [deletionDist_eq_sum_of_subset (S := S) (by grind),
    deletionDist_eq_sum_of_subset (S := S) (by grind),
    deletionDist_eq_sum_of_subset (S := S) (by grind), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ by omega

theorem geodesicLength_triangle (a b c : ℕ) :
    geodesicLength a c ≤ geodesicLength a b + geodesicLength b c := by
  set S := a.primeFactors ∪ b.primeFactors ∪ c.primeFactors
  rw [geodesicLength_eq_sum_dist_of_subset (S := S) (by grind),
    geodesicLength_eq_sum_dist_of_subset (S := S) (by grind),
    geodesicLength_eq_sum_dist_of_subset (S := S) (by grind), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.dist.triangle_inequality _ _ _

/-- Prime factorization of `m / Nat.gcd m n` equals truncated exponent difference. -/
theorem factorization_div_gcd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (p : ℕ) :
    (m / Nat.gcd m n).factorization p = m.factorization p - n.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left m n), Finsupp.coe_tsub, Pi.sub_apply,
    Nat.factorization_gcd hm hn, Finsupp.inf_apply]; omega

theorem factorization_div_gcd_sum {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m / Nat.gcd m n).factorization.sum (fun _ e ↦ e) = deletionDist m n := by
  have hsub : (m / Nat.gcd m n).primeFactors ⊆ m.primeFactors := fun p hp ↦ by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp ⊢
    have := factorization_div_gcd hm hn p; omega
  rw [Finsupp.sum, Nat.support_factorization, deletionDist_eq_sum_primeFactors]
  refine (Finset.sum_subset hsub fun p _ hp_not ↦ ?_).trans
    (Finset.sum_congr rfl fun p _ ↦ factorization_div_gcd hm hn p)
  rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp_not

private lemma primeFactorsList_length_eq_factorization_sum :
    ∀ k : ℕ, k.primeFactorsList.length = k.factorization.sum (fun _ e ↦ e) := fun k ↦ by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k'; · simp
    · simp
    · set n := k' + 2; set p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
      set q := n / p; have hpq : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hpq; omega
      have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq_pos.ne'
      have hlen : n.primeFactorsList.length = 1 + q.primeFactorsList.length := by
        rw [← hpq, hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
          List.length_singleton]
      have hsum : n.factorization.sum (fun _ e ↦ e) = 1 + q.factorization.sum (fun _ e ↦ e) := by
        rw [← hpq, Nat.factorization_mul hp.ne_zero hq_pos.ne', hp.factorization,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rw [hlen, hsum, ih q (Nat.div_lt_self (by omega) hp.one_lt)]

/-- Counting multiplicity, `m / Nat.gcd m n` has `deletionDist m n` prime factors. -/
theorem primeFactorsList_div_gcd_length {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m / Nat.gcd m n).primeFactorsList.length = deletionDist m n := by
  rw [primeFactorsList_length_eq_factorization_sum, factorization_div_gcd_sum hm hn]
theorem primeFactorsList_div_gcd_right_length {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (n / Nat.gcd m n).primeFactorsList.length = insertionDist m n := by
  rw [Nat.gcd_comm, primeFactorsList_div_gcd_length hn hm, insertionDist_eq_deletionDist_swap]

/-- For positive `m, n`, `deletionDist m n = 0` holds if and only if `m ∣ n`. -/
theorem deletionDist_eq_zero_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    deletionDist m n = 0 ↔ m ∣ n := by
  rw [deletionDist_eq_sum_primeFactors, Finset.sum_eq_zero_iff,
    ← Nat.factorization_le_iff_dvd hm.ne' hn.ne', Finsupp.le_def]
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ by have := h p; omega⟩
  by_cases hp : p ∈ m.primeFactors
  · have := h p hp; omega
  · have hz : m.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    omega
theorem insertionDist_eq_zero_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    insertionDist m n = 0 ↔ n ∣ m := by
  rw [insertionDist_eq_deletionDist_swap]; exact deletionDist_eq_zero_iff hn hm

/-- For positive `m, n`, `geodesicLength m n = 0` holds if and only if `m = n`. -/
theorem geodesicLength_eq_zero_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    geodesicLength m n = 0 ↔ m = n := by
  rw [geodesicLength_def, Nat.add_eq_zero_iff, deletionDist_eq_zero_iff hm hn,
    insertionDist_eq_zero_iff hm hn]
  exact ⟨fun ⟨h1, h2⟩ ↦ Nat.dvd_antisymm h1 h2, fun h ↦ ⟨h ▸ dvd_rfl, h ▸ dvd_rfl⟩⟩

theorem geodesicLength_add_eq_iff_box {m z n : ℕ} :
    geodesicLength m z + geodesicLength z n = geodesicLength m n ↔
      ∀ p : ℕ, min (m.factorization p) (n.factorization p) ≤ z.factorization p ∧
        z.factorization p ≤ max (m.factorization p) (n.factorization p) := by
  set S := m.primeFactors ∪ z.primeFactors ∪ n.primeFactors
  rw [geodesicLength_eq_sum_dist_of_subset (S := S) (by grind),
    geodesicLength_eq_sum_dist_of_subset (S := S) (by grind),
    geodesicLength_eq_sum_dist_of_subset (S := S) (by grind), ← Finset.sum_add_distrib]
  have hle : ∀ p ∈ S, Nat.dist (m.factorization p) (n.factorization p) ≤
      Nat.dist (m.factorization p) (z.factorization p) +
        Nat.dist (z.factorization p) (n.factorization p) :=
    fun _ _ ↦ Nat.dist.triangle_inequality _ _ _
  refine ⟨fun heq p ↦ ?_, fun hbox ↦ Finset.sum_congr rfl fun p _ ↦ ?_⟩
  · by_cases hp : p ∈ S
    · have hp_eq := (Finset.sum_eq_sum_iff_of_le hle).mp heq.symm p hp
      unfold Nat.dist at hp_eq; omega
    · have h0 {x : ℕ} (hx : p ∉ x.primeFactors) : x.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      simp [h0 (by grind : p ∉ m.primeFactors), h0 (by grind : p ∉ z.primeFactors),
        h0 (by grind : p ∉ n.primeFactors)]
  · have := hbox p; unfold Nat.dist; omega

/-! ### Exponent-Lattice Geodesics, Ceiling Admissibility, and Maximin Capacity -/

/-- An elementary prime step between positive integers `u` and `v` changes one prime exponent by
`±1`, i.e. `v = u * p` or `u = v * p` for some prime `p`. -/
def IsPrimeStep (u v : ℕ) : Prop := 0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧ (v = u * p ∨ u = v * p)
theorem isPrimeStep_def (u v : ℕ) :
    IsPrimeStep u v = (0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧ (v = u * p ∨ u = v * p)) := rfl
@[simp, grind =] theorem isPrimeStep_iff {u v : ℕ} :
    IsPrimeStep u v ↔ 0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧ (v = u * p ∨ u = v * p) := Iff.rfl
theorem isPrimeStep_iff_of_pos_left {u v : ℕ} (hu : 0 < u) :
    IsPrimeStep u v ↔ ∃ p : ℕ, p.Prime ∧ (v = u * p ∨ u = v * p) := by
  rw [isPrimeStep_iff]
  refine ⟨fun h ↦ h.2.2, fun ⟨p, hp, hstep⟩ ↦ ⟨hu, ?_, p, hp, hstep⟩⟩
  exact hstep.elim (fun h ↦ h ▸ mul_pos hu hp.pos) fun h ↦
    Nat.pos_of_ne_zero fun hv0 ↦ hu.ne' (by rw [h, hv0, zero_mul])
theorem IsPrimeStep.symm {u v : ℕ} (h : IsPrimeStep u v) : IsPrimeStep v u :=
  let ⟨hu, hv, p, hp, hstep⟩ := h; ⟨hv, hu, p, hp, hstep.symm⟩

instance instDecidableRelIsPrimeStep : DecidableRel IsPrimeStep := fun u v ↦
  decidable_of_iff
    (0 < u ∧ 0 < v ∧ (((v / u).Prime ∧ v = u * (v / u)) ∨ ((u / v).Prime ∧ u = v * (u / v))))
    (by
      rw [isPrimeStep_iff]
      refine and_congr_right fun hu ↦ and_congr_right fun hv ↦
        ⟨fun h ↦ h.elim (fun ⟨hp, he⟩ ↦ ⟨v / u, hp, Or.inl he⟩)
          (fun ⟨hp, he⟩ ↦ ⟨u / v, hp, Or.inr he⟩), ?_⟩
      rintro ⟨p, hp, rfl | rfl⟩
      · left; rw [Nat.mul_div_cancel_left p hu]; exact ⟨hp, rfl⟩
      · right; rw [Nat.mul_div_cancel_left p hv]; exact ⟨hp, rfl⟩)

/-- A prime step `(u, v)` is monotone toward `n` if it multiplies by `p` when `v_p(u) < v_p(n)` or
divides by `p` when `v_p(n) < v_p(u)`. -/
def IsMonotoneStep (n u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧
    ((v = u * p ∧ u.factorization p < n.factorization p) ∨
      (u = v * p ∧ n.factorization p < u.factorization p))
theorem isMonotoneStep_def (n u v : ℕ) :
    IsMonotoneStep n u v = (0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧
      ((v = u * p ∧ u.factorization p < n.factorization p) ∨
        (u = v * p ∧ n.factorization p < u.factorization p))) := rfl
@[simp, grind =] theorem isMonotoneStep_iff {n u v : ℕ} :
    IsMonotoneStep n u v ↔ 0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧
      ((v = u * p ∧ u.factorization p < n.factorization p) ∨
        (u = v * p ∧ n.factorization p < u.factorization p)) := Iff.rfl
theorem IsMonotoneStep.isPrimeStep {n u v : ℕ} (h : IsMonotoneStep n u v) : IsPrimeStep u v := by
  rcases h with ⟨hu, hv, p, hp, ⟨heq, _⟩ | ⟨heq, _⟩⟩ <;> [exact ⟨hu, hv, p, hp, Or.inl heq⟩;
    exact ⟨hu, hv, p, hp, Or.inr heq⟩]

private lemma geodesicLength_step_mul {u p n : ℕ} (hu : 0 < u) (hp : p.Prime) :
    (u.factorization p < n.factorization p →
        geodesicLength u n = geodesicLength (u * p) n + 1) ∧
      (n.factorization p ≤ u.factorization p →
        geodesicLength (u * p) n = geodesicLength u n + 1) := by
  set S := u.primeFactors ∪ (u * p).primeFactors ∪ n.primeFactors ∪ {p}
  have hpS : p ∈ S := by simp [S]
  have h1 : geodesicLength u n =
      (∑ q ∈ S.erase p, Nat.dist (u.factorization q) (n.factorization q)) +
        Nat.dist (u.factorization p) (n.factorization p) := by
    rw [geodesicLength_eq_sum_dist_of_subset (S := S) (by grind), ← Finset.sum_erase_add _ _ hpS]
  have h2 : geodesicLength (u * p) n =
      (∑ q ∈ S.erase p, Nat.dist (u.factorization q) (n.factorization q)) +
        Nat.dist (u.factorization p + 1) (n.factorization p) := by
    rw [geodesicLength_eq_sum_dist_of_subset (S := S) (by grind), ← Finset.sum_erase_add _ _ hpS]
    congr 1
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]
      simp [(Finset.mem_erase.mp hq).1]
    · rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp
  rw [h1, h2]; unfold Nat.dist; omega

theorem IsPrimeStep.geodesicLength_eq_one {u v : ℕ} (h : IsPrimeStep u v) :
    geodesicLength u v = 1 := by
  rcases h with ⟨hu, hv, p, hp, rfl | rfl⟩
  · simpa using (geodesicLength_step_mul (n := u * p) hu hp).1
      (by rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp)
  · rw [geodesicLength_comm]; simpa using (geodesicLength_step_mul (n := v * p) hv hp).1
      (by rw [Nat.factorization_mul hv.ne' hp.ne_zero, hp.factorization]; simp)

theorem IsPrimeStep.geodesicLength_le_succ_and_eq_iff {n u v : ℕ} (h : IsPrimeStep u v) :
    geodesicLength u n ≤ geodesicLength v n + 1 ∧
      (geodesicLength u n = geodesicLength v n + 1 ↔ IsMonotoneStep n u v) := by
  rcases h with ⟨hu, hv, p, hp, rfl | rfl⟩
  · obtain ⟨hinc, hdec⟩ := geodesicLength_step_mul (n := n) hu hp
    by_cases hlt : u.factorization p < n.factorization p
    · exact ⟨by have := hinc hlt; omega,
        ⟨fun _ ↦ ⟨hu, hv, p, hp, Or.inl ⟨rfl, hlt⟩⟩, fun _ ↦ hinc hlt⟩⟩
    · have heq := hdec (Nat.le_of_not_lt hlt); refine ⟨by omega, ⟨by omega, ?_⟩⟩
      rintro ⟨_, _, q, hq, ⟨hmul, hqlt⟩ | ⟨hdiv, _⟩⟩
      · have hpq : p = q := Nat.mul_left_cancel hu hmul; subst hpq; exact absurd hqlt hlt
      · have h1 := lt_mul_of_one_lt_right hu hp.one_lt
        have h2 := Nat.le_mul_of_pos_right (u * p) hq.pos; rw [← hdiv] at h2; omega
  · obtain ⟨hinc, hdec⟩ := geodesicLength_step_mul (n := n) hv hp
    have huf : (v * p).factorization p = v.factorization p + 1 := by
      rw [Nat.factorization_mul hv.ne' hp.ne_zero, hp.factorization]; simp
    by_cases hlt : n.factorization p < (v * p).factorization p
    · have heq := hdec (by omega); exact ⟨by omega, ⟨fun _ ↦ ⟨hu, hv, p, hp, Or.inr ⟨rfl, hlt⟩⟩,
        fun _ ↦ heq⟩⟩
    · have heq := hinc (by omega); refine ⟨by omega, ⟨by omega, ?_⟩⟩
      rintro ⟨_, _, q, hq, ⟨hmul, _⟩ | ⟨hdiv, hqlt⟩⟩
      · have h1 := lt_mul_of_one_lt_right hv hp.one_lt
        have h2 := Nat.le_mul_of_pos_right (v * p) hq.pos; rw [← hmul] at h2; omega
      · have hpq : p = q := Nat.mul_left_cancel hv hdiv; subst hpq; exact absurd hqlt hlt

/-- A vertex list `γ : List ℕ` is a directed exponent-lattice geodesic from `m` to `n` if `m` and
`n` are positive, `γ` begins at `m` and ends at `n`, consecutive vertices form elementary prime
steps, and `γ` attains the minimal length `geodesicLength m n + 1`. -/
def IsExponentGeodesic (m n : ℕ) (γ : List ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ γ.head? = some m ∧ γ.getLast? = some n ∧
    γ.IsChain IsPrimeStep ∧ γ.length = geodesicLength m n + 1
theorem isExponentGeodesic_def (m n : ℕ) (γ : List ℕ) :
    IsExponentGeodesic m n γ = (0 < m ∧ 0 < n ∧ γ.head? = some m ∧ γ.getLast? = some n ∧
      γ.IsChain IsPrimeStep ∧ γ.length = geodesicLength m n + 1) := rfl
@[simp, grind =] theorem isExponentGeodesic_iff {m n : ℕ} {γ : List ℕ} :
    IsExponentGeodesic m n γ ↔ 0 < m ∧ 0 < n ∧ γ.head? = some m ∧ γ.getLast? = some n ∧
      γ.IsChain IsPrimeStep ∧ γ.length = geodesicLength m n + 1 := Iff.rfl
instance instDecidablePredIsExponentGeodesic (m n : ℕ) :
    DecidablePred (IsExponentGeodesic m n) := fun _ ↦ decidable_of_iff _ isExponentGeodesic_iff.symm

private lemma isChain_primeStep_bound_and_monotone_iff {γ : List ℕ} {u n : ℕ}
    (hhead : γ.head? = some u) (hlast : γ.getLast? = some n) (hchain : γ.IsChain IsPrimeStep) :
    geodesicLength u n + 1 ≤ γ.length ∧
      (γ.length = geodesicLength u n + 1 ↔ γ.IsChain (IsMonotoneStep n)) := by
  induction γ generalizing u with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases rest with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; simp
    | cons y tl =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hbound_tl, hiff_tl⟩ := ih rfl (by simpa using hlast) hchain.2
      obtain ⟨hstep_le, hstep_iff⟩ := hchain.1.geodesicLength_le_succ_and_eq_iff (n := n)
      simp only [List.length_cons] at hbound_tl hiff_tl ⊢
      rw [List.isChain_cons_cons, ← hstep_iff, ← hiff_tl]; refine ⟨by omega, ?_⟩; omega

/-- Equivalence characterization of directed exponent-lattice geodesics via monotone steps. -/
theorem isExponentGeodesic_iff_chain_monotone {m n : ℕ} {γ : List ℕ} :
    IsExponentGeodesic m n γ ↔
      0 < m ∧ 0 < n ∧ γ.head? = some m ∧ γ.getLast? = some n ∧ γ.IsChain (IsMonotoneStep n) := by
  rw [isExponentGeodesic_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hhead ↦ and_congr_right fun hlast ↦
      ⟨fun ⟨hch, hlen⟩ ↦ (isChain_primeStep_bound_and_monotone_iff hhead hlast hch).2.mp hlen,
        fun hmo ↦ let hch := hmo.imp fun _ _ h ↦ h.isPrimeStep
          ⟨hch, (isChain_primeStep_bound_and_monotone_iff hhead hlast hch).2.mpr hmo⟩⟩

theorem IsExponentGeodesic.pos_left {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    0 < m := h.1
theorem IsExponentGeodesic.pos_right {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    0 < n := h.2.1
theorem IsExponentGeodesic.head?_eq {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    γ.head? = some m := h.2.2.1
theorem IsExponentGeodesic.getLast?_eq {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    γ.getLast? = some n := h.2.2.2.1
theorem IsExponentGeodesic.isChain_primeStep {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) : γ.IsChain IsPrimeStep := h.2.2.2.2.1
theorem IsExponentGeodesic.length_eq {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    γ.length = geodesicLength m n + 1 := h.2.2.2.2.2
theorem IsExponentGeodesic.isChain_monotone {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) : γ.IsChain (IsMonotoneStep n) :=
  (isExponentGeodesic_iff_chain_monotone.mp h).2.2.2.2
theorem IsExponentGeodesic.ne_nil {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    γ ≠ [] := fun hnil ↦ by have := h.head?_eq; simp [hnil] at this
theorem IsExponentGeodesic.mem_left {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    m ∈ γ := List.mem_of_head? h.head?_eq
theorem IsExponentGeodesic.mem_right {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    n ∈ γ := List.mem_of_getLast? h.getLast?_eq

theorem IsExponentGeodesic.reverse {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    IsExponentGeodesic n m γ.reverse :=
  ⟨h.pos_right, h.pos_left, by rw [List.head?_reverse, h.getLast?_eq],
    by rw [List.getLast?_reverse, h.head?_eq],
    List.isChain_reverse.mpr (h.isChain_primeStep.imp fun _ _ hs ↦ hs.symm),
    by rw [List.length_reverse, geodesicLength_comm, h.length_eq]⟩

/-- Every vertex along an exponent-lattice geodesic is positive. -/
theorem IsExponentGeodesic.pos_of_mem {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ)
    {z : ℕ} (hz : z ∈ γ) : 0 < z := by
  have haux : ∀ {u : ℕ} {l : List ℕ}, 0 < u → l.head? = some u → l.IsChain IsPrimeStep →
      ∀ {w : ℕ}, w ∈ l → 0 < w := by
    intro u l hu hhd hch w hw; induction l generalizing u with
    | nil => simp at hw
    | cons x rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst x
      rcases List.mem_cons.mp hw with rfl | hw_rest; · exact hu
      cases rest with
      | nil => simp at hw_rest
      | cons y tl => rw [List.isChain_cons_cons] at hch; exact ih hch.1.2.1 rfl hch.2 hw_rest
  exact haux h.pos_left h.head?_eq h.isChain_primeStep hz

/-- At index `i` along an exponent-lattice geodesic `γ` from `m` to `n`, the distance from `m` is
`i` and the distance to `n` is `geodesicLength m n - i`. -/
theorem IsExponentGeodesic.geodesicLength_getElem {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) (i : ℕ) (hi : i < γ.length) :
    geodesicLength m γ[i] = i ∧ geodesicLength γ[i] n = geodesicLength m n - i := by
  have haux : ∀ {u : ℕ} {l : List ℕ}, l.head? = some u →
      l.IsChain (IsMonotoneStep n) → ∀ j (hj : j < l.length),
        geodesicLength u l[j] ≤ j ∧ geodesicLength l[j] n + j = geodesicLength u n := by
    intro u l hhd hmo j hj; induction l generalizing u j with
    | nil => simp at hj
    | cons x rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst x
      cases j with
      | zero => simp
      | succ j' =>
        cases rest with
        | nil => simp at hj
        | cons y tl =>
          rw [List.isChain_cons_cons] at hmo
          have hj' : j' < (y :: tl).length := Nat.lt_of_succ_lt_succ hj
          have hstep := hmo.1.isPrimeStep.geodesicLength_le_succ_and_eq_iff.2.mpr hmo.1
          have hstep1 := hmo.1.isPrimeStep.geodesicLength_eq_one
          obtain ⟨hle_rec, heq_rec⟩ := ih rfl hmo.2 j' hj'; simp only [List.getElem_cons_succ]
          have htri := geodesicLength_triangle u y ((y :: tl)[j']'hj'); omega
  obtain ⟨hle, heq⟩ := haux h.head?_eq h.isChain_monotone i hi
  have htri := geodesicLength_triangle m γ[i] n; omega

theorem IsExponentGeodesic.geodesicLength_add_eq {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) {z : ℕ} (hz : z ∈ γ) :
    geodesicLength m z + geodesicLength z n = geodesicLength m n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨h1, h2⟩ := h.geodesicLength_getElem i hi; have hlen := h.length_eq; omega

/-- Every vertex `z` on an exponent-lattice geodesic from `m` to `n` lies in the closed
prime-exponent box: `min (v_p(m)) (v_p(n)) ≤ v_p(z) ≤ max (v_p(m)) (v_p(n))` for all `p`. -/
theorem IsExponentGeodesic.factorization_bounds_of_mem {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) {z : ℕ} (hz : z ∈ γ) (p : ℕ) :
    min (m.factorization p) (n.factorization p) ≤ z.factorization p ∧
      z.factorization p ≤ max (m.factorization p) (n.factorization p) :=
  geodesicLength_add_eq_iff_box.mp (h.geodesicLength_add_eq hz) p

theorem IsExponentGeodesic.gcd_dvd_and_dvd_lcm_of_mem {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) {z : ℕ} (hz : z ∈ γ) :
    Nat.gcd m n ∣ z ∧ z ∣ Nat.lcm m n := by
  have hz_pos := h.pos_of_mem hz
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left h.pos_left.ne') hz_pos.ne',
    ← Nat.factorization_le_iff_dvd hz_pos.ne' (Nat.lcm_ne_zero h.pos_left.ne' h.pos_right.ne'),
    Nat.factorization_gcd h.pos_left.ne' h.pos_right.ne',
    Nat.factorization_lcm h.pos_left.ne' h.pos_right.ne', Finsupp.le_def, Finsupp.le_def]
  exact ⟨fun p ↦ (h.factorization_bounds_of_mem hz p).1,
    fun p ↦ (h.factorization_bounds_of_mem hz p).2⟩

theorem IsExponentGeodesic.nodup {m n : ℕ} {γ : List ℕ} (h : IsExponentGeodesic m n γ) :
    γ.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq; simp only [Fin.mk.injEq]
  have hi_eq := (h.geodesicLength_getElem i hi).1; have hj_eq := (h.geodesicLength_getElem j hj).1
  dsimp at heq; rw [heq] at hi_eq; omega

/-- Full two-endpoint step characterization along an exponent-lattice geodesic. -/
theorem isExponentGeodesic_iff_two_sided_steps {m n : ℕ} {γ : List ℕ} :
    IsExponentGeodesic m n γ ↔
      0 < m ∧ 0 < n ∧ γ.head? = some m ∧ γ.getLast? = some n ∧
        γ.IsChain (fun u v ↦ 0 < u ∧ 0 < v ∧ ∃ p : ℕ, p.Prime ∧
          ((v = u * p ∧ m.factorization p ≤ u.factorization p ∧
              u.factorization p < n.factorization p) ∨
            (u = v * p ∧ n.factorization p < u.factorization p ∧
              u.factorization p ≤ m.factorization p))) := by
  refine ⟨fun h ↦ ⟨h.pos_left, h.pos_right, h.head?_eq, h.getLast?_eq, ?_⟩,
    fun ⟨hm, hn, hhead, hlast, hchain⟩ ↦ isExponentGeodesic_iff_chain_monotone.mpr
      ⟨hm, hn, hhead, hlast, hchain.imp fun _ _ ⟨hu, hv, p, hp, hs⟩ ↦ ⟨hu, hv, p, hp,
        hs.elim (fun ⟨hmul, _, hlt⟩ ↦ Or.inl ⟨hmul, hlt⟩)
          fun ⟨hdiv, hlt, _⟩ ↦ Or.inr ⟨hdiv, hlt⟩⟩⟩⟩
  rw [List.isChain_iff_getElem]; intro i hi
  have hmo := List.isChain_iff_getElem.mp h.isChain_monotone i hi
  have hu_mem : γ[i]'(by omega) ∈ γ := List.getElem_mem (by omega)
  have hbox := h.factorization_bounds_of_mem hu_mem
  rcases hmo with ⟨hu, hv, p, hp, ⟨hmul, hlt⟩ | ⟨hdiv, hlt⟩⟩ <;> have := hbox p
  · exact ⟨hu, hv, p, hp, Or.inl ⟨hmul, by omega, hlt⟩⟩
  · exact ⟨hu, hv, p, hp, Or.inr ⟨hdiv, hlt, by omega⟩⟩

@[grind =] theorem isExponentGeodesic_singleton_iff {m n x : ℕ} :
    IsExponentGeodesic m n [x] ↔ 0 < m ∧ m = n ∧ x = m := by
  rw [isExponentGeodesic_iff]
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton, List.isChain_singleton,
    List.length_singleton, Nat.right_eq_add, true_and]
  exact ⟨fun ⟨hm, _, hx, hn, _⟩ ↦ ⟨hm, hx.symm.trans hn, hx⟩,
    fun ⟨hm, heq, hx⟩ ↦ by subst heq; subst hx; exact ⟨hm, hm, rfl, rfl, by simp⟩⟩

theorem IsPrimeStep.isExponentGeodesic_pair {u v : ℕ} (h : IsPrimeStep u v) :
    IsExponentGeodesic u v [u, v] :=
  ⟨h.1, h.2.1, rfl, rfl, List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton v⟩,
    by rw [h.geodesicLength_eq_one]; rfl⟩

theorem IsExponentGeodesic.glue {m z n : ℕ} {γ₁ γ₂ : List ℕ}
    (h₁ : IsExponentGeodesic m z γ₁) (h₂ : IsExponentGeodesic z n γ₂)
    (hadd : geodesicLength m z + geodesicLength z n = geodesicLength m n) :
    IsExponentGeodesic m n (γ₁.dropLast ++ γ₂) := by
  have h₁_split : γ₁.dropLast ++ [z] = γ₁ := by
    have hlast : γ₁.getLast h₁.ne_nil = z := Option.some.inj (by
      rw [← List.getLast?_eq_some_getLast h₁.ne_nil, h₁.getLast?_eq])
    simpa [hlast] using List.dropLast_append_getLast h₁.ne_nil
  obtain ⟨tl₂, rfl⟩ : ∃ tl, γ₂ = z :: tl := by
    cases γ₂ with
    | nil => exact absurd rfl h₂.ne_nil
    | cons w tl => exact ⟨tl, (Option.some.inj (by simpa using h₂.head?_eq)) ▸ rfl⟩
  refine ⟨h₁.pos_left, h₂.pos_right, ?_,
    by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z tl₂)]; exact h₂.getLast?_eq,
    List.isChain_split.mpr ⟨h₁_split.symm ▸ h₁.isChain_primeStep, h₂.isChain_primeStep⟩, ?_⟩
  · cases hdl : γ₁.dropLast with
    | nil => rw [hdl, List.nil_append] at h₁_split; subst h₁_split; simpa using h₁.head?_eq
    | cons _ _ =>
      have := h₁.head?_eq; rw [← h₁_split, hdl, List.cons_append] at this; simpa using this
  · have hl₁ := h₁.length_eq; have hl₂ := h₂.length_eq
    have hdl_len : γ₁.dropLast.length = geodesicLength m z := by
      rw [List.length_dropLast, hl₁]; omega
    simp only [List.length_append, List.length_cons, hdl_len] at hl₂ ⊢; omega

/-! ### Finite Enumeration of Geodesics, Admissibility, and Optimal Capacity -/

private def monotoneNextVertices (u n : ℕ) : Finset ℕ :=
  (n.primeFactors.filter (fun p ↦ u.factorization p < n.factorization p)).image (fun p ↦ u * p) ∪
    (u.primeFactors.filter (fun p ↦ n.factorization p < u.factorization p)).image (fun p ↦ u / p)

private lemma mem_monotoneNextVertices_iff {u n v : ℕ} (hu : 0 < u) (hn : 0 < n) :
    v ∈ monotoneNextVertices u n ↔ IsMonotoneStep n u v := by
  simp only [monotoneNextVertices, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Nat.mem_primeFactors, isMonotoneStep_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨p, ⟨⟨hp, _, _⟩, hlt⟩, rfl⟩ | ⟨p, ⟨⟨hp, hdvd, _⟩, hlt⟩, rfl⟩)
    · exact ⟨hu, mul_pos hu hp.pos, p, hp, Or.inl ⟨rfl, hlt⟩⟩
    · have hmul : (u / p) * p = u := Nat.div_mul_cancel hdvd
      exact ⟨hu, Nat.pos_of_ne_zero fun h0 ↦ hu.ne' (by rw [← hmul, h0, zero_mul]),
        p, hp, Or.inr ⟨hmul.symm, hlt⟩⟩
  · rintro ⟨_, _, p, hp, ⟨rfl, hlt⟩ | ⟨hdiv, hlt⟩⟩
    · exact Or.inl ⟨p, ⟨⟨hp, (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega), hn.ne'⟩,
        hlt⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨⟨hp, ⟨v, by rw [hdiv, mul_comm]⟩, hu.ne'⟩, hlt⟩,
        by rw [hdiv, Nat.mul_div_cancel _ hp.pos]⟩

private def geodesicsAux (n : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, u => if u = n then {[u]} else ∅
  | k + 1, u =>
    (monotoneNextVertices u n).biUnion (fun v ↦ (geodesicsAux n k v).image (List.cons u))

private lemma mem_geodesicsAux_iff {n k u : ℕ} {γ : List ℕ} (hu : 0 < u) (hn : 0 < n)
    (hk : geodesicLength u n = k) : γ ∈ geodesicsAux n k u ↔ IsExponentGeodesic u n γ := by
  induction k generalizing u γ with
  | zero =>
    have hun : u = n := (geodesicLength_eq_zero_iff hu hn).mp hk; subst hun
    simp only [geodesicsAux, ↓reduceIte, Finset.mem_singleton, isExponentGeodesic_iff, hu,
      geodesicLength_self, zero_add, true_and]
    refine ⟨by rintro rfl; simp, fun ⟨hhd, _, _, hlen⟩ ↦ ?_⟩
    cases γ with | nil => simp at hlen | cons a tl =>
      cases tl with | nil => simpa [eq_comm] using hhd | cons _ _ => simp at hlen
  | succ k ih =>
    simp only [geodesicsAux, Finset.mem_biUnion, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨v, hv_mem, γ', hγ'_mem, rfl⟩
      have hmo := (mem_monotoneNextVertices_iff hu hn).mp hv_mem
      have hstep := hmo.isPrimeStep.geodesicLength_le_succ_and_eq_iff.2.mpr hmo
      have hγ' := (ih hmo.2.1 (by omega)).mp hγ'_mem
      rw [isExponentGeodesic_iff_chain_monotone]
      refine ⟨hu, hn, rfl, by rw [List.getLast?_cons_of_ne_nil hγ'.ne_nil, hγ'.getLast?_eq], ?_⟩
      cases hγ'_eq : γ' with
      | nil => exact absurd hγ'_eq hγ'.ne_nil
      | cons w tl =>
        have hwv : w = v := Option.some.inj (by simpa [hγ'_eq] using hγ'.head?_eq); subst hwv
        exact List.isChain_cons_cons.mpr ⟨hmo, hγ'_eq ▸ hγ'.isChain_monotone⟩
    · intro hγ; have hlen : γ.length = k + 2 := by rw [hγ.length_eq, hk]
      cases γ with | nil => simp at hlen | cons x rest =>
        cases rest with | nil => simp at hlen | cons v tl =>
          have hxu : x = u := Option.some.inj (by simpa using hγ.head?_eq); subst x
          have hmo_chain := List.isChain_cons_cons.mp hγ.isChain_monotone
          have hstep := hmo_chain.1.isPrimeStep.geodesicLength_le_succ_and_eq_iff.2.mpr hmo_chain.1
          exact ⟨v, (mem_monotoneNextVertices_iff hu hn).mpr hmo_chain.1, v :: tl,
            (ih hmo_chain.1.2.1 (by omega)).mpr (isExponentGeodesic_iff_chain_monotone.mpr
              ⟨hmo_chain.1.2.1, hn, rfl, by simpa using hγ.getLast?_eq, hmo_chain.2⟩), rfl⟩

/-- Finite set of all directed exponent-lattice geodesics from `m` to `n`. -/
@[no_expose] def exponentGeodesics (m n : ℕ) : Finset (List ℕ) :=
  if 0 < m ∧ 0 < n then geodesicsAux n (geodesicLength m n) m else ∅
@[simp, grind =] theorem mem_exponentGeodesics {m n : ℕ} {γ : List ℕ} :
    γ ∈ exponentGeodesics m n ↔ IsExponentGeodesic m n γ := by
  unfold exponentGeodesics; split_ifs with hpos
  · exact mem_geodesicsAux_iff hpos.1 hpos.2 rfl
  · simp only [Finset.notMem_empty, false_iff]; exact fun h ↦ hpos ⟨h.pos_left, h.pos_right⟩
theorem finite_setOf_isExponentGeodesic (m n : ℕ) :
    {γ : List ℕ | IsExponentGeodesic m n γ}.Finite :=
  (exponentGeodesics m n).finite_toSet.subset fun _ h ↦ mem_exponentGeodesics.mpr h

/-- A geodesic `γ` from `m` to `n` is `X`-admissible if every vertex `z ∈ γ` satisfies `z ≤ X`. -/
def IsAdmissibleGeodesic (X m n : ℕ) (γ : List ℕ) : Prop :=
  IsExponentGeodesic m n γ ∧ ∀ z ∈ γ, z ≤ X
theorem isAdmissibleGeodesic_def (X m n : ℕ) (γ : List ℕ) :
    IsAdmissibleGeodesic X m n γ = (IsExponentGeodesic m n γ ∧ ∀ z ∈ γ, z ≤ X) := rfl
@[simp, grind =] theorem isAdmissibleGeodesic_iff {X m n : ℕ} {γ : List ℕ} :
    IsAdmissibleGeodesic X m n γ ↔ IsExponentGeodesic m n γ ∧ ∀ z ∈ γ, z ≤ X := Iff.rfl

/-- Finite set of all `X`-admissible directed exponent-lattice geodesics from `m` to `n`. -/
def admissibleGeodesics (X m n : ℕ) : Finset (List ℕ) :=
  (exponentGeodesics m n).filter (fun γ ↦ ∀ z ∈ γ, z ≤ X)
theorem admissibleGeodesics_def (X m n : ℕ) :
    admissibleGeodesics X m n = (exponentGeodesics m n).filter (fun γ ↦ ∀ z ∈ γ, z ≤ X) := rfl
@[simp, grind =] theorem mem_admissibleGeodesics {X m n : ℕ} {γ : List ℕ} :
    γ ∈ admissibleGeodesics X m n ↔ IsAdmissibleGeodesic X m n γ := by
  simp [admissibleGeodesics_def]

/-- Path divisor bottleneck $\mathrm{cap}(\gamma) = \min_{z \in \gamma} d(z)$ on nonempty vertex
lists, taking value `0` on `[]`. -/
def geodesicCap : List ℕ → ℕ
  | [] => 0
  | [z] => z.divisors.card
  | z :: w :: rest => min z.divisors.card (geodesicCap (w :: rest))
@[simp, grind =] theorem geodesicCap_nil : geodesicCap [] = 0 := rfl
@[simp, grind =] theorem geodesicCap_singleton (z : ℕ) : geodesicCap [z] = z.divisors.card := rfl
@[simp, grind =] theorem geodesicCap_cons_cons (z w : ℕ) (rest : List ℕ) :
    geodesicCap (z :: w :: rest) = min z.divisors.card (geodesicCap (w :: rest)) := rfl

theorem geodesicCap_cons_of_ne_nil (z : ℕ) {γ : List ℕ} (hγ : γ ≠ []) :
    geodesicCap (z :: γ) = min z.divisors.card (geodesicCap γ) := by
  cases γ with | nil => exact absurd rfl hγ | cons _ _ => rfl

theorem geodesicCap_append_of_ne_nil {γ₁ γ₂ : List ℕ} (h₁ : γ₁ ≠ []) (h₂ : γ₂ ≠ []) :
    geodesicCap (γ₁ ++ γ₂) = min (geodesicCap γ₁) (geodesicCap γ₂) := by
  induction γ₁ with
  | nil => exact absurd rfl h₁
  | cons z rest ih =>
    cases rest with
    | nil => exact geodesicCap_cons_of_ne_nil z h₂
    | cons w tl =>
      rw [List.cons_append, List.cons_append, geodesicCap_cons_cons, ← List.cons_append,
        ih (List.cons_ne_nil w tl), geodesicCap_cons_cons, min_assoc]

theorem geodesicCap_concat_of_ne_nil {γ : List ℕ} (hγ : γ ≠ []) (z : ℕ) :
    geodesicCap (γ ++ [z]) = min (geodesicCap γ) z.divisors.card := by
  rw [geodesicCap_append_of_ne_nil hγ (List.cons_ne_nil z []), geodesicCap_singleton]

theorem geodesicCap_le_of_mem {γ : List ℕ} {z : ℕ} (hz : z ∈ γ) :
    geodesicCap γ ≤ z.divisors.card := by
  induction γ with
  | nil => simp at hz
  | cons a rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at hz; subst hz; exact le_rfl
    | cons b tl =>
      rw [geodesicCap_cons_cons]
      exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ min_le_left _ _)
        fun h ↦ (min_le_right _ _).trans (ih h)

theorem le_geodesicCap_iff {γ : List ℕ} (hγ : γ ≠ []) {c : ℕ} :
    c ≤ geodesicCap γ ↔ ∀ z ∈ γ, c ≤ z.divisors.card := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rw [geodesicCap_cons_cons, le_min_iff, ih (List.cons_ne_nil b tl)]
      simp only [List.mem_cons, forall_eq_or_imp]

theorem exists_mem_geodesicCap_eq {γ : List ℕ} (hγ : γ ≠ []) :
    ∃ z ∈ γ, geodesicCap γ = z.divisors.card := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.mem_singleton_self a, rfl⟩
    | cons b tl =>
      obtain ⟨z, hz, heq⟩ := ih (List.cons_ne_nil b tl); rw [geodesicCap_cons_cons]
      exact (min_cases a.divisors.card (geodesicCap (b :: tl))).elim
        (fun ⟨hmin, _⟩ ↦ ⟨a, List.mem_cons_self, hmin⟩)
        fun ⟨hmin, _⟩ ↦ ⟨z, List.mem_cons_of_mem a hz, hmin.trans heq⟩

/-- Optimal geodesic divisor bottleneck $\mathcal{G}_X(m, n)$ (equal to `0` when empty). -/
def optimalGeodesicCap (X m n : ℕ) : ℕ := (admissibleGeodesics X m n).sup geodesicCap
theorem optimalGeodesicCap_def (X m n : ℕ) :
    optimalGeodesicCap X m n = (admissibleGeodesics X m n).sup geodesicCap := rfl
theorem geodesicCap_le_optimalGeodesicCap {X m n : ℕ} {γ : List ℕ}
    (hγ : IsAdmissibleGeodesic X m n γ) : geodesicCap γ ≤ optimalGeodesicCap X m n :=
  Finset.le_sup (f := geodesicCap) (mem_admissibleGeodesics.mpr hγ)
theorem optimalGeodesicCap_le_iff {X m n c : ℕ} :
    optimalGeodesicCap X m n ≤ c ↔ ∀ γ, IsAdmissibleGeodesic X m n γ → geodesicCap γ ≤ c := by
  simp [optimalGeodesicCap_def, Finset.sup_le_iff]
theorem exists_mem_admissibleGeodesics_geodesicCap_eq {X m n : ℕ}
    (h : (admissibleGeodesics X m n).Nonempty) :
    ∃ γ ∈ admissibleGeodesics X m n, geodesicCap γ = optimalGeodesicCap X m n := by
  obtain ⟨γ, hγ, hmax⟩ := Finset.exists_max_image (admissibleGeodesics X m n) geodesicCap h
  exact ⟨γ, hγ, le_antisymm (Finset.le_sup hγ) (Finset.sup_le_iff.mpr hmax)⟩

/-- Normalized geodesic capacity $\beta^{\mathrm{geo}}(H, H') = \mathcal{G}_{H'}(H, H') / d(H)$. -/
def betaGeo (H H' : ℕ) : ℚ := (optimalGeodesicCap H' H H' : ℚ) / (H.divisors.card : ℚ)
theorem betaGeo_def (H H' : ℕ) :
    betaGeo H H' = (optimalGeodesicCap H' H H' : ℚ) / (H.divisors.card : ℚ) := rfl
@[simp, grind =] theorem betaGeo_apply (H H' : ℕ) :
    betaGeo H H' = (optimalGeodesicCap H' H H' : ℚ) / (H.divisors.card : ℚ) := rfl

/-! ### Exact Maximin Dynamic-Programming Recursion on the Exponent Box -/

/-- Coordinatewise exponent span $\delta_i = |b_i - a_i|$ of a $k$-prime box. -/
def boxDelta {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) : ℕ := Nat.dist (a i) (b i)
theorem boxDelta_def {k : ℕ} (a b : Fin k → ℕ) :
    boxDelta a b = fun i ↦ Nat.dist (a i) (b i) := rfl
@[simp, grind =] theorem boxDelta_apply {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) :
    boxDelta a b i = Nat.dist (a i) (b i) := rfl

/-- Directed exponent $a_i + \sigma_i r_i$ at offset $r_i$ between $a_i$ and $b_i$. -/
def boxExp {k : ℕ} (a b r : Fin k → ℕ) (i : Fin k) : ℕ :=
  if a i ≤ b i then a i + r i else a i - r i
theorem boxExp_def {k : ℕ} (a b r : Fin k → ℕ) :
    boxExp a b r = fun i ↦ if a i ≤ b i then a i + r i else a i - r i := rfl
@[simp, grind =] theorem boxExp_apply {k : ℕ} (a b r : Fin k → ℕ) (i : Fin k) :
    boxExp a b r i = if a i ≤ b i then a i + r i else a i - r i := rfl
@[simp, grind =] theorem boxExp_zero {k : ℕ} (a b : Fin k → ℕ) : boxExp a b 0 = a := by
  ext i; simp [boxExp]
@[simp, grind =] theorem boxExp_boxDelta {k : ℕ} (a b : Fin k → ℕ) :
    boxExp a b (boxDelta a b) = b := by
  ext i; simp only [boxExp_apply, boxDelta_apply]; unfold Nat.dist; split_ifs <;> omega

/-- Associated integer $N(r) = \prod_i p_i^{a_i + \sigma_i r_i}$ of a box offset vector `r`. -/
def boxStateNat {k : ℕ} (p a b r : Fin k → ℕ) : ℕ := ∏ i, p i ^ boxExp a b r i
theorem boxStateNat_def {k : ℕ} (p a b r : Fin k → ℕ) :
    boxStateNat p a b r = ∏ i, p i ^ boxExp a b r i := rfl
@[simp, grind =] theorem boxStateNat_zero {k : ℕ} (p a b : Fin k → ℕ) :
    boxStateNat p a b 0 = ∏ i, p i ^ a i := by rw [boxStateNat_def, boxExp_zero]
@[simp, grind =] theorem boxStateNat_boxDelta {k : ℕ} (p a b : Fin k → ℕ) :
    boxStateNat p a b (boxDelta a b) = ∏ i, p i ^ b i := by rw [boxStateNat_def, boxExp_boxDelta]

/-- Associated divisor-count formula $D(r) = \prod_i (a_i + \sigma_i r_i + 1)$ of a box state. -/
def boxStateDiv {k : ℕ} (a b r : Fin k → ℕ) : ℕ := ∏ i, (boxExp a b r i + 1)
theorem boxStateDiv_def {k : ℕ} (a b r : Fin k → ℕ) :
    boxStateDiv a b r = ∏ i, (boxExp a b r i + 1) := rfl

/-- Finite set of all offset vectors $r = (r_1, \dots, r_k)$ with $0 \le r_i \le \delta_i$. -/
def boxStates {k : ℕ} (a b : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun i ↦ Finset.Iic (boxDelta a b i))
theorem boxStates_def {k : ℕ} (a b : Fin k → ℕ) :
    boxStates a b = Fintype.piFinset (fun i ↦ Finset.Iic (boxDelta a b i)) := rfl
@[simp, grind =] theorem mem_boxStates {k : ℕ} {a b r : Fin k → ℕ} :
    r ∈ boxStates a b ↔ ∀ i, r i ≤ boxDelta a b i := by simp [boxStates_def]
theorem card_boxStates {k : ℕ} (a b : Fin k → ℕ) :
    (boxStates a b).card = ∏ i, (boxDelta a b i + 1) := by simp [boxStates_def]

private lemma factorization_prod_prime_pow {k : ℕ} {p e : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) :
    (0 < ∏ i, p i ^ e i) ∧ (∀ i, (∏ j, p j ^ e j).factorization (p i) = e i) ∧
      (∀ q, q ∉ Finset.univ.image p → (∏ j, p j ^ e j).factorization q = 0) := by
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin k)), p j ^ e j ≠ 0 :=
    fun j _ ↦ pow_ne_zero (e j) (hp_prime j).ne_zero
  refine ⟨Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos (e i), fun i ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Nat.factorization_prod_apply hne, Finset.sum_eq_single i]
    · rw [(hp_prime i).factorization_pow, Finsupp.single_eq_same]
    · exact fun j _ hji ↦ by
        rw [(hp_prime j).factorization_pow, Finsupp.single_eq_of_ne (hp_inj.ne hji.symm)]
    · simp
  · rw [Nat.factorization_prod_apply hne]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(hp_prime j).factorization_pow]; exact Finsupp.single_eq_of_ne fun hqp ↦
      hq (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hqp.symm⟩)

theorem boxStateDiv_eq_card_divisors {k : ℕ} {p a b r : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) :
    boxStateDiv a b r = (boxStateNat p a b r).divisors.card := by
  obtain ⟨hpos, hfp, hfq⟩ := factorization_prod_prime_pow (e := boxExp a b r) hp_prime hp_inj
  have hsub : (∏ i, p i ^ boxExp a b r i).primeFactors ⊆ Finset.univ.image p := fun q hq ↦ by
    by_contra hnot
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq; exact hq (hfq q hnot)
  rw [boxStateNat_def, card_divisors_eq_prod_of_subset hpos.ne' hsub,
    Finset.prod_image (fun _ _ _ _ h ↦ hp_inj h)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hfp i]

/-- Exact dynamic-programming capacity $F(r)$ on the $k$-prime exponent box under ceiling `X`. -/
def dpCap {k : ℕ} (X : ℕ) (p a b r : Fin k → ℕ) : ℕ :=
  if X < boxStateNat p a b r then 0
  else if r = 0 then boxStateDiv a b 0
  else min (boxStateDiv a b r) (Finset.univ.sup (fun i : Fin k ↦
    if h : 0 < r i ∧ boxStateNat p a b (Function.update r i (r i - 1)) ≤ X then
      dpCap X p a b (Function.update r i (r i - 1)) else 0))
termination_by ∑ i, r i
decreasing_by
  have _hi : 0 < r i := h.1
  have hsum1 : ∑ j, Function.update r i (r i - 1) j =
      (∑ j ∈ Finset.univ.erase i, r j) + (r i - 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have hsum2 := (Finset.sum_erase_add Finset.univ r (Finset.mem_univ i)).symm; omega

theorem dpCap_of_gt {k : ℕ} {X : ℕ} {p a b r : Fin k → ℕ} (hX : X < boxStateNat p a b r) :
    dpCap X p a b r = 0 := by rw [dpCap]; split_ifs; rfl

theorem dpCap_zero_of_le {k : ℕ} {X : ℕ} {p a b : Fin k → ℕ}
    (hX : boxStateNat p a b 0 ≤ X) : dpCap X p a b 0 = boxStateDiv a b 0 := by
  conv_lhs => rw [dpCap]
  simp only [Nat.not_lt.mpr hX, ↓reduceIte]

/-- Widest-path recurrence
$F(r) = \min\{D(r), \max_{i : r_i > 0,\, N(r - e_i) \le X} F(r - e_i)\}$ for ceiling-admissible
nonzero `r`. -/
theorem dpCap_of_ne_zero_of_le {k : ℕ} {X : ℕ} {p a b r : Fin k → ℕ}
    (hr : r ≠ 0) (hX : boxStateNat p a b r ≤ X) :
    dpCap X p a b r = min (boxStateDiv a b r)
      ((Finset.univ.filter (fun i : Fin k ↦
          0 < r i ∧ boxStateNat p a b (Function.update r i (r i - 1)) ≤ X)).sup
        (fun i ↦ dpCap X p a b (Function.update r i (r i - 1)))) := by
  conv_lhs => rw [dpCap]
  simp only [Nat.not_lt.mpr hX, ↓reduceIte, hr]; congr 1
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _; split_ifs with h
    · exact Finset.le_sup (f := fun j ↦ dpCap X p a b (Function.update r j (r j - 1)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    · exact Nat.zero_le _
  · rw [Finset.sup_le_iff]; intro i hi; rw [Finset.mem_filter] at hi
    refine le_trans ?_ (Finset.le_sup (s := Finset.univ) (f := fun j : Fin k ↦
      if h : 0 < r j ∧ boxStateNat p a b (Function.update r j (r j - 1)) ≤ X then
        dpCap X p a b (Function.update r j (r j - 1)) else 0) (Finset.mem_univ i))
    simp [hi.2]

private lemma geodesicLength_boxStateNat_zero {k : ℕ} {p a b r : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hr_box : ∀ i, r i ≤ boxDelta a b i) :
    geodesicLength (boxStateNat p a b 0) (boxStateNat p a b r) = ∑ i, r i := by
  obtain ⟨_, hfp0, hfq0⟩ := factorization_prod_prime_pow (e := boxExp a b 0) hp_prime hp_inj
  obtain ⟨_, hfpr, hfqr⟩ := factorization_prod_prime_pow (e := boxExp a b r) hp_prime hp_inj
  have hsub : (boxStateNat p a b 0).primeFactors ∪ (boxStateNat p a b r).primeFactors ⊆
      Finset.univ.image p := fun q hq ↦ by
    by_contra hnot
    rcases Finset.mem_union.mp hq with hq0 | hqr
    · rw [boxStateNat_def, ← Nat.support_factorization, Finsupp.mem_support_iff] at hq0
      exact hq0 (hfq0 q hnot)
    · rw [boxStateNat_def, ← Nat.support_factorization, Finsupp.mem_support_iff] at hqr
      exact hqr (hfqr q hnot)
  rw [geodesicLength_eq_sum_dist_of_subset hsub, Finset.sum_image (fun _ _ _ _ h ↦ hp_inj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boxStateNat_def, boxStateNat_def, hfp0 i, hfpr i]; have hri := hr_box i
  simp only [boxExp_apply, Pi.zero_apply, add_zero, tsub_zero, boxDelta_apply] at hri ⊢
  unfold Nat.dist at hri ⊢; split_ifs <;> omega

private lemma boxStateNat_update_pred_step {k : ℕ} {p a b r : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hr_box : ∀ i, r i ≤ boxDelta a b i) {i : Fin k} (hi : 0 < r i) :
    IsPrimeStep (boxStateNat p a b (Function.update r i (r i - 1))) (boxStateNat p a b r) := by
  set r' := Function.update r i (r i - 1)
  have hpos_r := (factorization_prod_prime_pow (e := boxExp a b r) hp_prime hp_inj).1
  have hpos_r' := (factorization_prod_prime_pow (e := boxExp a b r') hp_prime hp_inj).1
  have hprod_r : boxStateNat p a b r =
      (∏ j ∈ Finset.univ.erase i, p j ^ boxExp a b r j) * p i ^ boxExp a b r i := by
    rw [boxStateNat_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hprod_r' : boxStateNat p a b r' =
      (∏ j ∈ Finset.univ.erase i, p j ^ boxExp a b r j) * p i ^ boxExp a b r' i := by
    rw [boxStateNat_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [r', boxExp_apply, (Finset.mem_erase.mp hj).1]
  have hri := hr_box i; simp only [boxDelta_apply] at hri; unfold Nat.dist at hri
  by_cases hab : a i ≤ b i
  · have hexp : boxExp a b r i = boxExp a b r' i + 1 := by simp [r', boxExp_apply, hab]; omega
    refine ⟨hpos_r', hpos_r, p i, hp_prime i, Or.inl ?_⟩
    rw [hprod_r, hprod_r', hexp, pow_succ]; ring
  · have hexp : boxExp a b r' i = boxExp a b r i + 1 := by simp [r', boxExp_apply, hab]; omega
    refine ⟨hpos_r', hpos_r, p i, hp_prime i, Or.inr ?_⟩
    rw [hprod_r', hprod_r, hexp, pow_succ]; ring

private lemma exists_update_pred_of_le_of_sum {k : ℕ} {ru r : Fin k → ℕ}
    (hle : ∀ j, ru j ≤ r j) (hsum : (∑ j, ru j) + 1 = ∑ j, r j) :
    ∃ i : Fin k, 0 < r i ∧ ru = Function.update r i (r i - 1) := by
  have hd_sum : ∑ j : Fin k, (r j - ru j) = 1 := by
    have hadd : ∑ j : Fin k, (ru j + (r j - ru j)) = ∑ j, r j :=
      Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (hle j)
    rw [Finset.sum_add_distrib] at hadd; omega
  obtain ⟨i, _, hi_pos⟩ : ∃ i ∈ (Finset.univ : Finset (Fin k)), 0 < r i - ru i := by
    by_contra! h0
    have := Finset.sum_eq_zero (s := Finset.univ) fun j hj ↦ Nat.eq_zero_of_le_zero (h0 j hj); omega
  have herase : (∑ j ∈ Finset.univ.erase i, (r j - ru j)) + (r i - ru i) = 1 := by
    rwa [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest0 : ∀ j ∈ Finset.univ.erase i, r j - ru j = 0 := Finset.sum_eq_zero_iff.mp (by omega)
  refine ⟨i, by omega, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; omega
  · have hj0 := hrest0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have := hle j; simp only [Function.update_of_ne hji]; omega

/-- For every offset vector `r` in the box, `dpCap X p a b r` equals the optimal `X`-admissible
geodesic bottleneck from `boxStateNat p a b 0` to `boxStateNat p a b r`. -/
theorem dpCap_eq_optimalGeodesicCap_state {k : ℕ} (X : ℕ) {p a b r : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hr_box : ∀ i, r i ≤ boxDelta a b i) :
    dpCap X p a b r = optimalGeodesicCap X (boxStateNat p a b 0) (boxStateNat p a b r) := by
  have hmain : ∀ S : ℕ, ∀ r : Fin k → ℕ, (∀ i, r i ≤ boxDelta a b i) → ∑ i, r i = S →
      dpCap X p a b r = optimalGeodesicCap X (boxStateNat p a b 0) (boxStateNat p a b r) := by
    intro S; induction S using Nat.strongRecOn with
    | ind S ih =>
      intro r hr_box hS_def; set m := boxStateNat p a b 0; set nr := boxStateNat p a b r
      have hm_pos : 0 < m := (factorization_prod_prime_pow (e := boxExp a b 0) hp_prime hp_inj).1
      by_cases hX : X < nr
      · rw [dpCap_of_gt hX]; symm; rw [← Nat.le_zero, optimalGeodesicCap_le_iff]
        exact fun _ hγ ↦ absurd (hγ.2 nr hγ.1.mem_right) hX.not_ge
      · have hnr_le : nr ≤ X := Nat.le_of_not_lt hX
        by_cases hr0 : r = 0
        · subst hr0; change dpCap X p a b 0 = optimalGeodesicCap X m m
          have hm_le : m ≤ X := hnr_le
          rw [dpCap_zero_of_le hm_le, boxStateDiv_eq_card_divisors hp_prime hp_inj]
          have hadm : admissibleGeodesics X m m = {[m]} := by
            ext γ; simp only [mem_admissibleGeodesics, isAdmissibleGeodesic_iff,
              Finset.mem_singleton]
            refine ⟨fun ⟨hgeo, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp [hm_pos], by simp [hm_le]⟩⟩
            have hlen : γ.length = 1 := by simpa using hgeo.length_eq
            cases γ with | nil => simp at hlen | cons x rest =>
              cases rest with
              | nil => simpa using Option.some.inj (by simpa using hgeo.head?_eq)
              | cons _ _ => simp at hlen
          change m.divisors.card = optimalGeodesicCap X m m; simp [optimalGeodesicCap_def, hadm]
        · rw [dpCap_of_ne_zero_of_le hr0 hnr_le, boxStateDiv_eq_card_divisors hp_prime hp_inj]
          set P := Finset.univ.filter (fun i : Fin k ↦
            0 < r i ∧ boxStateNat p a b (Function.update r i (r i - 1)) ≤ X)
          have hsum_upd {i : Fin k} (hi : 0 < r i) :
              ∑ j, Function.update r i (r i - 1) j + 1 = S := by
            rw [← hS_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
              ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
            have hcongr : ∑ j ∈ Finset.univ.erase i, Function.update r i (r i - 1) j =
                ∑ j ∈ Finset.univ.erase i, r j :=
              Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
            omega
          have hbox_upd {i : Fin k} : ∀ j, Function.update r i (r i - 1) j ≤ boxDelta a b j := by
            intro j; by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact (Nat.sub_le _ _).trans (hr_box j)
            · simp only [Function.update_of_ne hji]; exact hr_box j
          have hih_P : ∀ i ∈ P, dpCap X p a b (Function.update r i (r i - 1)) =
              optimalGeodesicCap X m (boxStateNat p a b (Function.update r i (r i - 1))) :=
            fun i hi ↦ ih _ (by have := hsum_upd (Finset.mem_filter.mp hi).2.1; omega) _
              hbox_upd rfl
          have hdecomp : ∀ γ, IsAdmissibleGeodesic X m nr γ →
              ∃ i ∈ P, ∃ γ', IsAdmissibleGeodesic X m
                (boxStateNat p a b (Function.update r i (r i - 1))) γ' ∧ γ = γ' ++ [nr] := by
            intro γ ⟨hgeo, hadm_γ⟩
            have hS_pos : 0 < S := by
              by_contra h0; have hsum0 : ∑ i, r i = 0 := by omega
              exact hr0 (funext fun i ↦ Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i))
            have hlen_nr : geodesicLength m nr = S := by
              rw [geodesicLength_boxStateNat_zero hp_prime hp_inj hr_box, hS_def]
            set γ' := γ.dropLast
            have hγ'_ne : γ' ≠ [] := fun hnil ↦ by
              have hlen0 : γ.dropLast.length = 0 := by rw [show γ.dropLast = [] from hnil]; rfl
              rw [List.length_dropLast, hgeo.length_eq, hlen_nr] at hlen0; omega
            have hγ_eq : γ = γ' ++ [nr] := by
              have hlast : γ.getLast hgeo.ne_nil = nr := Option.some.inj (by
                rw [← List.getLast?_eq_some_getLast hgeo.ne_nil, hgeo.getLast?_eq])
              simpa [γ', hlast] using (List.dropLast_append_getLast hgeo.ne_nil).symm
            set u := γ'.getLast hγ'_ne
            have hu_mem_γ : u ∈ γ := hγ_eq ▸ List.mem_append_left _ (List.getLast_mem hγ'_ne)
            have hu_pos : 0 < u := hgeo.pos_of_mem hu_mem_γ
            have hstep_unr : IsPrimeStep u nr ∧ γ'.IsChain IsPrimeStep := by
              have hch := hgeo.isChain_primeStep
              have hch_γ' : γ'.IsChain IsPrimeStep := by
                have h1 := hgeo.isChain_primeStep; rw [hγ_eq] at h1; exact h1.left_of_append
              rw [hγ_eq, ← List.dropLast_append_getLast hγ'_ne, List.append_assoc] at hch
              exact ⟨(List.isChain_cons_cons.mp hch.right_of_append).1, hch_γ'⟩
            have hbox_u := hgeo.geodesicLength_add_eq hu_mem_γ
            rw [hstep_unr.1.geodesicLength_eq_one, hlen_nr] at hbox_u
            have hγ'_geo : IsExponentGeodesic m u γ' :=
              ⟨hm_pos, hu_pos, by
                  have hh := hgeo.head?_eq; rwa [hγ_eq, List.head?_append_of_ne_nil _ hγ'_ne] at hh,
                List.getLast?_eq_some_getLast hγ'_ne, hstep_unr.2,
                by rw [List.length_dropLast, hgeo.length_eq, hlen_nr]; omega⟩
            obtain ⟨_, hfp0, hfq0⟩ :=
              factorization_prod_prime_pow (e := boxExp a b 0) hp_prime hp_inj
            obtain ⟨_, hfpr, hfqr⟩ :=
              factorization_prod_prime_pow (e := boxExp a b r) hp_prime hp_inj
            have hu_box := hgeo.factorization_bounds_of_mem hu_mem_γ
            set ru : Fin k → ℕ := fun j ↦ Nat.dist (a j) (u.factorization (p j))
            have hru_le_and_exp : ∀ j, ru j ≤ r j ∧ boxExp a b ru j = u.factorization (p j) := by
              intro j; have hub := hu_box (p j)
              have hm_j : m.factorization (p j) = boxExp a b 0 j := hfp0 j
              have hnr_j : nr.factorization (p j) = boxExp a b r j := hfpr j
              rw [hm_j, hnr_j] at hub; have hrb := hr_box j
              simp only [boxExp_apply, Pi.zero_apply, add_zero, tsub_zero, boxDelta_apply, ru]
                at hub hrb ⊢
              unfold Nat.dist at hrb ⊢; split_ifs at hub ⊢ <;> omega
            have hu_eq_nat : u = boxStateNat p a b ru := by
              obtain ⟨hpos_ru, hfp_ru, hfq_ru⟩ :=
                factorization_prod_prime_pow (e := boxExp a b ru) hp_prime hp_inj
              refine Nat.eq_of_factorization_eq hu_pos.ne' hpos_ru.ne' fun q ↦ ?_
              by_cases hq_im : q ∈ Finset.univ.image p
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_im
                change u.factorization (p j) = (∏ i, p i ^ boxExp a b ru i).factorization (p j)
                rw [hfp_ru j, (hru_le_and_exp j).2]
              · have hub_q := hu_box q
                have hm_q : m.factorization q = 0 := hfq0 q hq_im
                have hnr_q : nr.factorization q = 0 := hfqr q hq_im
                change u.factorization q = (∏ i, p i ^ boxExp a b ru i).factorization q
                rw [hm_q, hnr_q] at hub_q; rw [hfq_ru q hq_im]; omega
            have hru_sum : (∑ j, ru j) + 1 = ∑ j, r j := by
              have := geodesicLength_boxStateNat_zero hp_prime hp_inj
                (fun j ↦ (hru_le_and_exp j).1.trans (hr_box j))
              change geodesicLength m (boxStateNat p a b ru) = ∑ j, ru j at this
              rw [← hu_eq_nat] at this; omega
            obtain ⟨i, hri_pos, hru_upd⟩ :=
              exists_update_pred_of_le_of_sum (fun j ↦ (hru_le_and_exp j).1) hru_sum
            rw [hru_upd] at hu_eq_nat
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri_pos,
                hu_eq_nat ▸ hadm_γ _ hu_mem_γ⟩, γ',
              ⟨hu_eq_nat ▸ hγ'_geo, fun z hz ↦ hadm_γ z (hγ_eq ▸ List.mem_append_left _ hz)⟩,
              hγ_eq⟩
          rw [Finset.sup_congr rfl hih_P]
          set M := P.sup (fun i ↦
            optimalGeodesicCap X m (boxStateNat p a b (Function.update r i (r i - 1))))
          apply le_antisymm
          · rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hM_pos
            · rw [← hM0, min_zero]; exact Nat.zero_le _
            · have hP_ne : P.Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [M, hempty] at hM_pos
              obtain ⟨i, hiP, hi_max⟩ := Finset.exists_max_image P (fun j ↦
                optimalGeodesicCap X m (boxStateNat p a b (Function.update r j (r j - 1)))) hP_ne
              have hi_eq : optimalGeodesicCap X m
                  (boxStateNat p a b (Function.update r i (r i - 1))) = M :=
                le_antisymm (Finset.le_sup (f := fun j ↦
                  optimalGeodesicCap X m (boxStateNat p a b (Function.update r j (r j - 1)))) hiP)
                  (Finset.sup_le_iff.mpr hi_max)
              have hadm_ne : (admissibleGeodesics X m
                  (boxStateNat p a b (Function.update r i (r i - 1)))).Nonempty := by
                by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
                simp [optimalGeodesicCap_def, hempty, ← hi_eq] at hM_pos
              obtain ⟨γ', hγ'_mem, hγ'_cap⟩ :=
                exists_mem_admissibleGeodesics_geodesicCap_eq hadm_ne
              rw [mem_admissibleGeodesics] at hγ'_mem
              have hi_filt := Finset.mem_filter.mp hiP
              have hstep := boxStateNat_update_pred_step hp_prime hp_inj hr_box hi_filt.2.1
              have hadd : geodesicLength m (boxStateNat p a b (Function.update r i (r i - 1))) +
                  geodesicLength (boxStateNat p a b (Function.update r i (r i - 1))) nr =
                    geodesicLength m nr := by
                rw [hstep.geodesicLength_eq_one,
                  geodesicLength_boxStateNat_zero hp_prime hp_inj hbox_upd,
                  geodesicLength_boxStateNat_zero hp_prime hp_inj hr_box,
                  hsum_upd hi_filt.2.1, hS_def]
              have hglued_geo : IsExponentGeodesic m nr (γ' ++ [nr]) := by
                have hgl := hγ'_mem.1.glue hstep.isExponentGeodesic_pair hadd
                have hlast : γ'.getLast hγ'_mem.1.ne_nil =
                    boxStateNat p a b (Function.update r i (r i - 1)) := Option.some.inj (by
                  rw [← List.getLast?_eq_some_getLast hγ'_mem.1.ne_nil, hγ'_mem.1.getLast?_eq])
                have hsplit := List.dropLast_append_getLast hγ'_mem.1.ne_nil
                rw [hlast] at hsplit
                have hdl :
                    γ'.dropLast ++ [boxStateNat p a b (Function.update r i (r i - 1)), nr] =
                    γ' ++ [nr] :=
                  (List.append_assoc γ'.dropLast
                    [boxStateNat p a b (Function.update r i (r i - 1))] [nr]).symm.trans
                    (congr_arg (· ++ [nr]) hsplit)
                rwa [hdl] at hgl
              have hglued_adm : IsAdmissibleGeodesic X m nr (γ' ++ [nr]) :=
                ⟨hglued_geo, fun z hz ↦ (List.mem_append.mp hz).elim (hγ'_mem.2 z)
                  fun hz_nr ↦ (List.mem_singleton.mp hz_nr) ▸ hnr_le⟩
              rw [min_comm, ← hi_eq, ← hγ'_cap, ← geodesicCap_concat_of_ne_nil hγ'_mem.1.ne_nil]
              exact geodesicCap_le_optimalGeodesicCap hglued_adm
          · rw [optimalGeodesicCap_le_iff]; intro γ hγ
            obtain ⟨i, hiP, γ', hγ', rfl⟩ := hdecomp γ hγ
            rw [geodesicCap_concat_of_ne_nil hγ'.1.ne_nil, min_comm]
            exact min_le_min le_rfl ((geodesicCap_le_optimalGeodesicCap hγ').trans
              (Finset.le_sup (f := fun j ↦
                optimalGeodesicCap X m (boxStateNat p a b (Function.update r j (r j - 1)))) hiP))
  exact hmain (∑ i, r i) r hr_box rfl

/-- Exact maximin dynamic-programming theorem: for distinct primes `p` with
`m = ∏ i, p i ^ a i` and `n = ∏ i, p i ^ b i` under any ceiling `X`,
`dpCap X p a b (boxDelta a b) = optimalGeodesicCap X m n`. -/
theorem dpCap_boxDelta_eq_optimalGeodesicCap {k : ℕ} {X m n : ℕ} {p a b : Fin k → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hm : m = ∏ i, p i ^ a i) (hn : n = ∏ i, p i ^ b i) :
    dpCap X p a b (boxDelta a b) = optimalGeodesicCap X m n := by
  rw [dpCap_eq_optimalGeodesicCap_state X hp_prime hp_inj (fun _ ↦ le_rfl),
    boxStateNat_zero, boxStateNat_boxDelta, hm, hn]

/-! ### The gcd-Route Certificate, Deletion-Overlap Bounds, and the gcd-lcm Identity -/

private def insertChainTail (g : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => (g * p) :: insertChainTail (g * p) ps
private def insertChain (g : ℕ) (ps : List ℕ) : List ℕ := g :: insertChainTail g ps
private lemma insertChain_cons (g p : ℕ) (ps : List ℕ) :
    insertChain g (p :: ps) = g :: insertChain (g * p) ps := rfl

private lemma insertChain_properties {g : ℕ} (hg : 0 < g) {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) :
    (insertChain g ps).head? = some g ∧ (insertChain g ps).getLast? = some (g * ps.prod) ∧
      (insertChain g ps).length = ps.length + 1 ∧ (insertChain g ps).IsChain IsPrimeStep ∧
      (insertChain g ps).IsChain (fun u v ↦ u.divisors.card < v.divisors.card) ∧
      ∀ z ∈ insertChain g ps, 0 < z ∧ g ∣ z ∧ z ∣ g * ps.prod := by
  induction ps generalizing g with
  | nil => simp [insertChain, insertChainTail, hg]
  | cons p tl ih =>
    have hp : p.Prime := hps p List.mem_cons_self; have hgp : 0 < g * p := mul_pos hg hp.pos
    obtain ⟨hhd, hlst, hlen, hch, hdiv_ch, hmem⟩ :=
      ih hgp (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))
    rw [insertChain_cons]; refine ⟨rfl, ?_, by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_of_ne_nil (by simp [insertChain]), hlst]
      simp [List.prod_cons, mul_assoc]
    · rw [List.isChain_cons]; refine ⟨fun y hy ↦ ?_, hch⟩
      rw [hhd, Option.mem_def, Option.some.injEq] at hy; subst hy
      exact ⟨hg, hgp, p, hp, Or.inl rfl⟩
    · rw [List.isChain_cons]; refine ⟨fun y hy ↦ ?_, hdiv_ch⟩
      rw [hhd, Option.mem_def, Option.some.injEq] at hy; subst hy
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Nat.divisors_subset_of_dvd hgp.ne' (dvd_mul_right g p), fun heq ↦ ?_⟩)
      have hmem_gp : g * p ∈ g.divisors := heq ▸ Nat.mem_divisors_self (g * p) hgp.ne'
      have hdvd_g := Nat.le_of_dvd hg (Nat.mem_divisors.mp hmem_gp).1
      have hgt := lt_mul_of_one_lt_right hg hp.one_lt; omega
    · intro z hz; rcases List.mem_cons.mp hz with hzg | hztl
      · subst z; exact ⟨hg, dvd_rfl, dvd_mul_right g (p * tl.prod)⟩
      · obtain ⟨hz_pos, hgp_dvd, hz_dvd⟩ := hmem z hztl
        exact ⟨hz_pos, (dvd_mul_right g p).trans hgp_dvd, by simpa [mul_assoc] using hz_dvd⟩

/-- Canonical delete-then-insert geodesic `m ⇝ Nat.gcd m n ⇝ n`. -/
@[no_expose] def gcdRouteGeodesic (m n : ℕ) : List ℕ :=
  (insertChainTail (Nat.gcd m n) (m / Nat.gcd m n).primeFactorsList).reverse ++
    insertChain (Nat.gcd m n) (n / Nat.gcd m n).primeFactorsList

/-- For positive `m, n`, `gcdRouteGeodesic m n` is a directed exponent-lattice geodesic from `m` to
`n`, every vertex `z` is divisible by `Nat.gcd m n` and divides `m` or `n`, and its bottleneck
capacity equals `(Nat.gcd m n).divisors.card`. -/
theorem gcdRouteGeodesic_spec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsExponentGeodesic m n (gcdRouteGeodesic m n) ∧
      (∀ z ∈ gcdRouteGeodesic m n, Nat.gcd m n ∣ z ∧ (z ∣ m ∨ z ∣ n)) ∧
      geodesicCap (gcdRouteGeodesic m n) = (Nat.gcd m n).divisors.card := by
  set g := Nat.gcd m n; have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  set ps₁ := (m / g).primeFactorsList; set ps₂ := (n / g).primeFactorsList
  have hmg_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg
  have hng_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg
  have hprod₁ : g * ps₁.prod = m := by
    rw [Nat.prod_primeFactorsList hmg_pos.ne', mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
  have hprod₂ : g * ps₂.prod = n := by
    rw [Nat.prod_primeFactorsList hng_pos.ne', mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
  obtain ⟨_, hlst₁, hlen₁, hch₁, _, hmem₁⟩ :=
    insertChain_properties (g := g) hg (fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp) (ps := ps₁)
  obtain ⟨_, hlst₂, hlen₂, hch₂, _, hmem₂⟩ :=
    insertChain_properties (g := g) hg (fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp) (ps := ps₂)
  rw [hprod₁] at hlst₁ hmem₁; rw [hprod₂] at hlst₂ hmem₂
  set L₁ := (insertChainTail g ps₁).reverse
  have hL₁_g : L₁ ++ [g] = (insertChain g ps₁).reverse := by simp [L₁, insertChain]
  have hgeo : IsExponentGeodesic m n (gcdRouteGeodesic m n) := by
    unfold gcdRouteGeodesic; change IsExponentGeodesic m n (L₁ ++ (g :: insertChainTail g ps₂))
    refine ⟨hm, hn, ?_, ?_, List.isChain_split.mpr
      ⟨by rw [hL₁_g, List.isChain_reverse]; exact hch₁.imp fun _ _ hs ↦ hs.symm, hch₂⟩, ?_⟩
    · have hrev_hd : (L₁ ++ [g]).head? = some m := by rw [hL₁_g, List.head?_reverse, hlst₁]
      cases hL₁_eq : L₁ <;> [rw [hL₁_eq] at hrev_hd; rw [hL₁_eq] at hrev_hd] <;> exact hrev_hd
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil g _)]; exact hlst₂
    · have hL₁_len : L₁.length = ps₁.length := by
        simp only [L₁, List.length_reverse]
        simp only [insertChain, List.length_cons] at hlen₁; omega
      simp only [List.length_append]
      change L₁.length + (insertChain g ps₂).length = geodesicLength m n + 1
      rw [hL₁_len, hlen₂, primeFactorsList_div_gcd_length hm.ne' hn.ne',
        primeFactorsList_div_gcd_right_length hm.ne' hn.ne', geodesicLength_def, add_assoc]
  have hmem_all : ∀ z ∈ gcdRouteGeodesic m n, g ∣ z ∧ (z ∣ m ∨ z ∣ n) := fun z hz ↦ by
    unfold gcdRouteGeodesic at hz; rcases List.mem_append.mp hz with hz₁ | hz₂
    · obtain ⟨_, hgd, hzm⟩ := hmem₁ z (List.mem_cons_of_mem g (List.mem_reverse.mp hz₁))
      exact ⟨hgd, Or.inl hzm⟩
    · obtain ⟨_, hgd, hzn⟩ := hmem₂ z hz₂; exact ⟨hgd, Or.inr hzn⟩
  have hg_mem : g ∈ gcdRouteGeodesic m n := by
    unfold gcdRouteGeodesic; exact List.mem_append_right _ List.mem_cons_self
  exact ⟨hgeo, hmem_all, le_antisymm (geodesicCap_le_of_mem hg_mem)
    ((le_geodesicCap_iff hgeo.ne_nil).mpr fun z hz ↦ Finset.card_le_card
      (Nat.divisors_subset_of_dvd (hgeo.pos_of_mem hz).ne' (hmem_all z hz).1))⟩

theorem isAdmissibleGeodesic_gcdRouteGeodesic {X m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : max m n ≤ X) : IsAdmissibleGeodesic X m n (gcdRouteGeodesic m n) := by
  obtain ⟨hgeo, hmem, _⟩ := gcdRouteGeodesic_spec hm hn; refine ⟨hgeo, fun z hz ↦ ?_⟩
  exact (hmem z hz).2.elim (fun hzm ↦ (Nat.le_of_dvd hm hzm).trans ((le_max_left m n).trans hX))
    fun hzn ↦ (Nat.le_of_dvd hn hzn).trans ((le_max_right m n).trans hX)
theorem geodesicCap_gcdRouteGeodesic {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    geodesicCap (gcdRouteGeodesic m n) = (Nat.gcd m n).divisors.card :=
  (gcdRouteGeodesic_spec hm hn).2.2
theorem admissibleGeodesics_nonempty {X m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : max m n ≤ X) : (admissibleGeodesics X m n).Nonempty :=
  ⟨gcdRouteGeodesic m n,
    mem_admissibleGeodesics.mpr (isAdmissibleGeodesic_gcdRouteGeodesic hm hn hX)⟩

theorem gcdRouteGeodesic_of_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) :
    IsExponentGeodesic m n (gcdRouteGeodesic m n) ∧
      (∀ z ∈ gcdRouteGeodesic m n, m ∣ z ∧ z ∣ n) ∧
      geodesicCap (gcdRouteGeodesic m n) = m.divisors.card := by
  obtain ⟨hgeo, hmem, hcap⟩ := gcdRouteGeodesic_spec hm hn
  rw [Nat.gcd_eq_left hdvd] at hmem hcap
  exact ⟨hgeo, fun z hz ↦ ⟨(hmem z hz).1, (hmem z hz).2.elim (fun h ↦ h.trans hdvd) id⟩, hcap⟩

/-- General gcd-route lower bound: for `0 < m`, `0 < n`, and `max m n ≤ X`,
`(Nat.gcd m n).divisors.card ≤ optimalGeodesicCap X m n`. -/
theorem card_divisors_gcd_le_optimalGeodesicCap {X m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : max m n ≤ X) : (Nat.gcd m n).divisors.card ≤ optimalGeodesicCap X m n :=
  geodesicCap_gcdRouteGeodesic hm hn ▸
    geodesicCap_le_optimalGeodesicCap (isAdmissibleGeodesic_gcdRouteGeodesic hm hn hX)
theorem card_divisors_gcd_le_optimalGeodesicCap_self {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (Nat.gcd m n).divisors.card ≤ optimalGeodesicCap n m n :=
  card_divisors_gcd_le_optimalGeodesicCap hm (hm.trans hmn) (max_le hmn.le le_rfl)
theorem card_divisors_gcd_div_le_optimalGeodesicCap_div {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) ≤
      (optimalGeodesicCap n m n : ℚ) / (m.divisors.card : ℚ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_divisors_gcd_le_optimalGeodesicCap_self hm hmn)
    (Nat.cast_nonneg _)
theorem IsConsecutiveHCN.card_divisors_gcd_div_le_betaGeo {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    ((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) ≤ betaGeo H H' :=
  card_divisors_gcd_div_le_optimalGeodesicCap_div h.pos_left h.lt

/-- For consecutive highly composite numbers `H < H'`, `0 < betaGeo H H'`. -/
theorem IsConsecutiveHCN.betaGeo_pos {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    0 < betaGeo H H' := by
  have hgcd_pos : 0 < (Nat.gcd H H').divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.gcd_ne_zero_left h.ne_zero_left)⟩
  have hH_pos : 0 < H.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩
  exact (div_pos (a := ((Nat.gcd H H').divisors.card : ℚ)) (b := (H.divisors.card : ℚ))
    (by exact_mod_cast hgcd_pos) (by exact_mod_cast hH_pos)).trans_le
    h.card_divisors_gcd_div_le_betaGeo

/-- For consecutive highly composite numbers `H < H'`, `betaGeo H H' ≤ 1`. -/
theorem IsConsecutiveHCN.betaGeo_le_one {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    betaGeo H H' ≤ 1 := by
  have hH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  rw [betaGeo_def, div_le_one hH_pos]
  exact_mod_cast (optimalGeodesicCap_le_iff.mpr fun _ hγ ↦ geodesicCap_le_of_mem hγ.1.mem_left)

/-- Exact primewise formula for `d(gcd(m, n)) / d(m)` over decreasing prime coordinates. -/
theorem card_divisors_gcd_div_eq_prod {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) =
      ∏ p ∈ m.primeFactors.filter (fun p ↦ n.factorization p < m.factorization p),
        ((n.factorization p + 1 : ℚ) / (m.factorization p + 1 : ℚ)) := by
  have hg_ne : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_left hm.ne'
  have hg_sub : (Nat.gcd m n).primeFactors ⊆ m.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left m n), hm.ne'⟩
  rw [card_divisors_eq_prod_of_subset hg_ne hg_sub, Nat.card_divisors hm.ne',
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
    ← Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p ↦ n.factorization p < m.factorization p)]
  have h2 : (∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ (n.factorization p < m.factorization p)),
      (((Nat.gcd m n).factorization p + 1 : ℕ) : ℚ) / ((m.factorization p + 1 : ℕ) : ℚ)) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      rw [Nat.factorization_gcd hm.ne' hn.ne', Finsupp.inf_apply,
        min_eq_left (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2), div_self (by positivity)]
  rw [h2, mul_one]; refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Nat.factorization_gcd hm.ne' hn.ne', Finsupp.inf_apply,
    min_eq_right (Finset.mem_filter.mp hp).2.le]; push_cast; rfl

/-- First overlap-versus-deletion inequality:
$\prod_{a_p > b_p} \frac{1}{a_p - b_p + 1} \le \frac{d(\gcd(m, n))}{d(m)}$. -/
theorem prod_inv_sub_add_one_le_gcd_div {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∏ p ∈ m.primeFactors.filter (fun p ↦ n.factorization p < m.factorization p),
      (1 / ((m.factorization p - n.factorization p : ℕ) + 1 : ℚ))) ≤
      ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) := by
  rw [card_divisors_gcd_div_eq_prod hm hn]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  set ap := m.factorization p; set bp := n.factorization p; set r := ap - bp
  have hap : ap = bp + r := (Nat.add_sub_cancel' (Finset.mem_filter.mp hp).2.le).symm
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (by nlinarith : ap + 1 ≤ (bp + 1) * (r + 1))

/-- Second overlap-versus-deletion inequality:
$2^{-L_-(m, n)} \le \prod_{a_p > b_p} \frac{1}{a_p - b_p + 1}$. -/
theorem two_zpow_neg_deletionDist_le_prod {m n : ℕ} :
    (2 : ℚ) ^ (-(deletionDist m n : ℤ)) ≤
      ∏ p ∈ m.primeFactors.filter (fun p ↦ n.factorization p < m.factorization p),
        (1 / ((m.factorization p - n.factorization p : ℕ) + 1 : ℚ)) := by
  have hzpow : (2 : ℚ) ^ (-(deletionDist m n : ℤ)) = (1 / 2 : ℚ) ^ deletionDist m n := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hzpow, deletionDist_eq_sum_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact_mod_cast (Nat.lt_two_pow_self (n := m.factorization p - n.factorization p) :
    (m.factorization p - n.factorization p) + 1 ≤ 2 ^ (m.factorization p - n.factorization p))
theorem two_zpow_neg_deletionDist_le_gcd_div {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (2 : ℚ) ^ (-(deletionDist m n : ℤ)) ≤
      ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) :=
  two_zpow_neg_deletionDist_le_prod.trans (prod_inv_sub_add_one_le_gcd_div hm hn)
theorem half_pow_deletionDist_le_gcd_div {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (1 / 2 : ℚ) ^ deletionDist m n ≤
      ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) := by
  rw [show (1 / 2 : ℚ) ^ deletionDist m n = (2 : ℚ) ^ (-(deletionDist m n : ℤ)) by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]]
  exact two_zpow_neg_deletionDist_le_gcd_div hm hn

/-- Exact primewise divisor identity $d(\gcd(m, n))\,d(\mathrm{lcm}(m, n)) = d(m)\,d(n)$. -/
theorem card_divisors_gcd_mul_lcm (m n : ℕ) :
    (Nat.gcd m n).divisors.card * (Nat.lcm m n).divisors.card =
      m.divisors.card * n.divisors.card := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  set S := m.primeFactors ∪ n.primeFactors
  have hg_sub : (Nat.gcd m n).primeFactors ⊆ S := fun p hp ↦
    Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left m n), hm⟩)
  have hl_sub : (Nat.lcm m n).primeFactors ⊆ S := fun p hp ↦ by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff,
      Nat.factorization_lcm hm hn, Finsupp.sup_apply] at hp
    by_contra hnot
    rw [Finset.mem_union, not_or, ← Nat.support_factorization, ← Nat.support_factorization,
      Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
    simp [hnot.1, hnot.2] at hp
  rw [card_divisors_eq_prod_of_subset (Nat.gcd_ne_zero_left hm) hg_sub,
    card_divisors_eq_prod_of_subset (Nat.lcm_ne_zero hm hn) hl_sub,
    card_divisors_eq_prod_of_subset hm Finset.subset_union_left,
    card_divisors_eq_prod_of_subset hn Finset.subset_union_right,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_gcd hm hn, Nat.factorization_lcm hm hn,
    Finsupp.inf_apply, Finsupp.sup_apply]
  exact (le_total (m.factorization p) (n.factorization p)).elim
    (fun hle ↦ by simp [hle]) fun hle ↦ by simp [hle, mul_comm]

end Papers.arxiv_2608_17045
