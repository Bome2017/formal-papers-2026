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

public import Papers.arxiv_2608_17045.RecordBox
public import Papers.arxiv_2608_17045.Scheduling
public import Papers.arxiv_2608_17045.TwoDeletion

/-!
# Open Problems on Consecutive Highly Composite Transitions

This module formalizes the three open conjectures, their equivalent formulations, the conditional
implications linking them to the mandatory-deletion and vanishing-prime bounds, and concrete
non-vacuity checks on small consecutive highly composite pairs from Marco Mantovanelli,
*Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive Highly Composite
Numbers* (`arXiv:2608.17045`), under standard Lean axioms.

## Main declarations

- **Geodesic half-entropy conjecture**:
  `GeodesicHalfEntropyConjecture`, `geodesicHalfEntropyConjecture_def`,
  `geodesicHalfEntropyConjecture_iff`, `exists_log_entropy_geodesic_iff_one_half_le_betaGeo`,
  `geodesicHalfEntropyConjecture_iff_log_entropy`.
- **Equality classification conjecture**:
  `EqualityClassificationConjecture`, `equalityClassificationConjecture_def`,
  `equalityClassificationConjecture_iff`, `primeFactors_card_lt_iff_exists_vanishing_prime`,
  `betaGeo_le_one_half_of_primeFactors_card_lt`, `betaGeo_eq_one_half_of_primeFactors_card_lt`,
  `factorization_eq_one_of_vanishing_of_geodesicHalfEntropy`,
  `primeFactors_card_lt_iff_exists_exp_one_vanishing_of_geodesicHalfEntropy`,
  `card_primeFactors_le_succ_of_geodesicHalfEntropy`.
- **Record slope–release scheduler conjecture**:
  `RecordSlopeReleaseSchedulerConjecture`, `recordSlopeReleaseSchedulerConjecture_def`,
  `recordSlopeReleaseSchedulerConjecture_iff`,
  `recordSlopeReleaseSchedulerConjecture_iff_cap_eq`.
- **Concrete record-pair sanity checks**:
  `greedyGeodesic_one_two`, `optimalGeodesicCap_one_two`, `geodesicCap_greedyGeodesic_one_two`,
  `greedyGeodesic_four_six`, `optimalGeodesicCap_four_six`, `geodesicCap_greedyGeodesic_four_six`,
  `conjectures_consistent_one_two`, `conjectures_consistent_four_six`.

## Source correspondence

Section 9 of
`hcn_transition_geometry.tex`:
- `\label{conj:geodesic-half}`, `\label{eq:geodesic-half-conjecture}`:
  `GeodesicHalfEntropyConjecture`, `exists_log_entropy_geodesic_iff_one_half_le_betaGeo`,
  `geodesicHalfEntropyConjecture_iff_log_entropy`.
- `\label{conj:equality-classification}`, `\label{eq:equality-classification}`:
  `EqualityClassificationConjecture`, `primeFactors_card_lt_iff_exists_vanishing_prime`,
  `betaGeo_le_one_half_of_primeFactors_card_lt`, `betaGeo_eq_one_half_of_primeFactors_card_lt`,
  `factorization_eq_one_of_vanishing_of_geodesicHalfEntropy`,
  `primeFactors_card_lt_iff_exists_exp_one_vanishing_of_geodesicHalfEntropy`,
  `card_primeFactors_le_succ_of_geodesicHalfEntropy`.
- `\label{conj:greedy}`:
  `RecordSlopeReleaseSchedulerConjecture`, `recordSlopeReleaseSchedulerConjecture_iff_cap_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Geodesic Half-Entropy Conjecture -/

/-- The geodesic half-entropy conjecture asserts that every pair `H < H'` of consecutive highly
composite numbers satisfies `1 / 2 ≤ betaGeo H H'`. -/
def GeodesicHalfEntropyConjecture : Prop :=
  ∀ H H' : ℕ, IsConsecutiveHCN H H' → (1 / 2 : ℚ) ≤ betaGeo H H'

/-- Definitional equation for `GeodesicHalfEntropyConjecture`. -/
theorem geodesicHalfEntropyConjecture_def :
    GeodesicHalfEntropyConjecture =
      ∀ H H' : ℕ, IsConsecutiveHCN H H' → (1 / 2 : ℚ) ≤ betaGeo H H' := rfl

/-- Characterization of `GeodesicHalfEntropyConjecture`. -/
@[simp, grind =] theorem geodesicHalfEntropyConjecture_iff :
    GeodesicHalfEntropyConjecture ↔
      ∀ H H' : ℕ, IsConsecutiveHCN H H' → (1 / 2 : ℚ) ≤ betaGeo H H' := Iff.rfl

/-- For consecutive highly composite numbers `H < H'`, the lower bound `1 / 2 ≤ betaGeo H H'` is
equivalent to the existence of an `H'`-admissible exponent geodesic along which the divisor
entropy `Real.log d(z)` drops by at most `Real.log 2` below `Real.log d(H)`. -/
theorem exists_log_entropy_geodesic_iff_one_half_le_betaGeo {H H' : ℕ}
    (h : IsConsecutiveHCN H H') :
    (∃ γ, IsAdmissibleGeodesic H' H H' γ ∧
        ∀ z ∈ γ, Real.log (H.divisors.card : ℝ) - Real.log 2 ≤ Real.log (z.divisors.card : ℝ)) ↔
      (1 / 2 : ℚ) ≤ betaGeo H H' := by
  rw [← exists_half_safe_geodesic_iff_one_half_le_betaGeo h]
  have hdH_pos : (0 : ℝ) < (H.divisors.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  refine exists_congr fun γ ↦ and_congr_right fun hadm ↦ forall₂_congr fun z hz ↦ ?_
  have hz_pos : 0 < z := (isAdmissibleGeodesic_iff.mp hadm).1.pos_of_mem hz
  have hdz_pos : (0 : ℝ) < (z.divisors.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hz_pos.ne'⟩)
  rw [← Real.log_div hdH_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_le_log_iff (by positivity) hdz_pos,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
  exact_mod_cast Iff.rfl

/-- Equivalent logarithmic divisor-entropy formulation of `GeodesicHalfEntropyConjecture`. -/
theorem geodesicHalfEntropyConjecture_iff_log_entropy :
    GeodesicHalfEntropyConjecture ↔
      ∀ H H' : ℕ, IsConsecutiveHCN H H' →
        ∃ γ, IsAdmissibleGeodesic H' H H' γ ∧
          ∀ z ∈ γ, Real.log (H.divisors.card : ℝ) - Real.log 2 ≤
            Real.log (z.divisors.card : ℝ) :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun h ↦
    (exists_log_entropy_geodesic_iff_one_half_le_betaGeo h).symm

/-! ### Equality Classification Conjecture -/

/-- The equality classification conjecture asserts that for consecutive highly composite numbers
`H < H'`, `betaGeo H H' = 1 / 2` holds if and only if the prime support strictly shrinks, i.e.,
`H'.primeFactors.card < H.primeFactors.card`. -/
def EqualityClassificationConjecture : Prop :=
  ∀ H H' : ℕ, IsConsecutiveHCN H H' →
    (betaGeo H H' = 1 / 2 ↔ H'.primeFactors.card < H.primeFactors.card)

/-- Definitional equation for `EqualityClassificationConjecture`. -/
theorem equalityClassificationConjecture_def :
    EqualityClassificationConjecture =
      ∀ H H' : ℕ, IsConsecutiveHCN H H' →
        (betaGeo H H' = 1 / 2 ↔ H'.primeFactors.card < H.primeFactors.card) := rfl

/-- Characterization of `EqualityClassificationConjecture`. -/
@[simp, grind =] theorem equalityClassificationConjecture_iff :
    EqualityClassificationConjecture ↔
      ∀ H H' : ℕ, IsConsecutiveHCN H H' →
        (betaGeo H H' = 1 / 2 ↔ H'.primeFactors.card < H.primeFactors.card) := Iff.rfl

/-- Because the prime support of every highly composite number is an initial segment of primes,
strict support shrinkage `H'.primeFactors.card < H.primeFactors.card` between consecutive highly
composite numbers is equivalent to the disappearance of some prime from the support. -/
theorem primeFactors_card_lt_iff_exists_vanishing_prime {H H' : ℕ}
    (h : IsConsecutiveHCN H H') :
    H'.primeFactors.card < H.primeFactors.card ↔
      ∃ p : ℕ, p.Prime ∧ 1 ≤ H.factorization p ∧ H'.factorization p = 0 := by
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  refine ⟨fun hlt ↦ ?_, fun ⟨p, hp, hpH, hpH'⟩ ↦ ?_⟩
  · set k := H'.primeFactors.card
    refine ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k,
      one_le_factorization_nth_of_isHighlyComposite h.left hlt, ?_⟩
    have hnotmem : Nat.nth Nat.Prime k ∉ H'.primeFactors := by
      rw [primeFactors_eq_image_nth_of_isHighlyComposite h.right, Finset.mem_image]
      rintro ⟨j, hj, heq⟩
      have hjeq : j = k := hinj heq
      rw [Finset.mem_range] at hj
      omega
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnotmem
    exact hnotmem
  · by_contra! hle
    have hsub : H.primeFactors ⊆ H'.primeFactors := by
      rw [primeFactors_eq_image_nth_of_isHighlyComposite h.left,
        primeFactors_eq_image_nth_of_isHighlyComposite h.right]
      exact Finset.image_subset_image (Finset.range_mono hle)
    have hp_mem : p ∈ H.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hp_mem' : p ∈ H'.primeFactors := hsub hp_mem
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp_mem'
    exact hp_mem' hpH'

/-- Unconditional upper bound from strict support loss: whenever consecutive highly composite
numbers satisfy `H'.primeFactors.card < H.primeFactors.card`, the mandatory-deletion bound gives
`betaGeo H H' ≤ 1 / 2`. -/
theorem betaGeo_le_one_half_of_primeFactors_card_lt {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hsupp : H'.primeFactors.card < H.primeFactors.card) :
    betaGeo H H' ≤ 1 / 2 := by
  obtain ⟨p, _, hpH, hpH'⟩ := (primeFactors_card_lt_iff_exists_vanishing_prime h).mp hsupp
  exact betaGeo_le_one_half_of_support_loss h (by omega) hpH'

/-- Conditional reverse implication of `EqualityClassificationConjecture`: assuming
`GeodesicHalfEntropyConjecture`, strict support shrinkage forces `betaGeo H H' = 1 / 2`. -/
theorem betaGeo_eq_one_half_of_primeFactors_card_lt (hconj : GeodesicHalfEntropyConjecture)
    {H H' : ℕ} (h : IsConsecutiveHCN H H')
    (hsupp : H'.primeFactors.card < H.primeFactors.card) :
    betaGeo H H' = 1 / 2 :=
  le_antisymm (betaGeo_le_one_half_of_primeFactors_card_lt h hsupp) (hconj H H' h)

/-- Assuming `GeodesicHalfEntropyConjecture`, any prime that disappears from the support in a
consecutive highly composite transition must have exponent exactly `1` in `H`. -/
theorem factorization_eq_one_of_vanishing_of_geodesicHalfEntropy
    (hconj : GeodesicHalfEntropyConjecture) {H H' p : ℕ} (h : IsConsecutiveHCN H H')
    (hp : p.Prime) (hpH : 1 ≤ H.factorization p) (hpH' : H'.factorization p = 0) :
    H.factorization p = 1 := by
  obtain ⟨γ, hadm, hsafe⟩ :=
    (exists_half_safe_geodesic_iff_one_half_le_betaGeo h).mpr (hconj H H' h)
  exact (vanishing_prime_obstruction h hadm hsafe hp (by omega) hpH').1

/-- Assuming `GeodesicHalfEntropyConjecture`, strict support shrinkage is equivalent to the
disappearance of at least one exponent-one support prime. -/
theorem primeFactors_card_lt_iff_exists_exp_one_vanishing_of_geodesicHalfEntropy
    (hconj : GeodesicHalfEntropyConjecture) {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    H'.primeFactors.card < H.primeFactors.card ↔
      ∃ p : ℕ, p.Prime ∧ H.factorization p = 1 ∧ H'.factorization p = 0 := by
  rw [primeFactors_card_lt_iff_exists_vanishing_prime h]
  refine ⟨fun ⟨p, hp, hpH, hpH'⟩ ↦
      ⟨p, hp, factorization_eq_one_of_vanishing_of_geodesicHalfEntropy hconj h hp hpH hpH', hpH'⟩,
    fun ⟨p, hp, hpH, hpH'⟩ ↦ ⟨p, hp, by omega, hpH'⟩⟩

/-- Assuming `GeodesicHalfEntropyConjecture`, at most one prime can disappear from the support in
a consecutive highly composite transition (`H.primeFactors.card ≤ H'.primeFactors.card + 1`). -/
theorem card_primeFactors_le_succ_of_geodesicHalfEntropy
    (hconj : GeodesicHalfEntropyConjecture) {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    H.primeFactors.card ≤ H'.primeFactors.card + 1 := by
  by_contra! hgt
  have hstrict := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set i := H'.primeFactors.card
  set p := Nat.nth Nat.Prime i
  set q := Nat.nth Nat.Prime (i + 1)
  have hp : p.Prime := Nat.prime_nth_prime i
  have hq : q.Prime := Nat.prime_nth_prime (i + 1)
  have hpq : p ≠ q := (hstrict (Nat.lt_succ_self i)).ne
  have hpH : 0 < H.factorization p :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one
      (one_le_factorization_nth_of_isHighlyComposite h.left (by omega))
  have hqH : 0 < H.factorization q :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one
      (one_le_factorization_nth_of_isHighlyComposite h.left hgt)
  have hzero : ∀ k, i ≤ k → H'.factorization (Nat.nth Nat.Prime k) = 0 := by
    intro k hk
    have hnotmem : Nat.nth Nat.Prime k ∉ H'.primeFactors := by
      rw [primeFactors_eq_image_nth_of_isHighlyComposite h.right, Finset.mem_image]
      rintro ⟨j, hj, heq⟩
      have hjk : j = k := hstrict.injective heq
      rw [Finset.mem_range] at hj
      omega
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnotmem
    exact hnotmem
  have hlt := betaGeo_lt_one_half_of_two_vanishing_primes h hp hq hpq hpH (hzero i le_rfl)
    hqH (hzero (i + 1) (Nat.le_succ i))
  exact hlt.not_ge (hconj H H' h)

/-! ### Record Slope–Release Scheduler Conjecture -/

/-- The record slope–release scheduler conjecture asserts that for every consecutive pair `H < H'`
of highly composite numbers, the greedy scheduler `greedyGeodesic H' H H'` produces an
`H'`-admissible geodesic attaining the optimal bottleneck capacity `optimalGeodesicCap H' H H'`. -/
def RecordSlopeReleaseSchedulerConjecture : Prop :=
  ∀ H H' : ℕ, IsConsecutiveHCN H H' →
    IsAdmissibleGeodesic H' H H' (greedyGeodesic H' H H') ∧
      geodesicCap (greedyGeodesic H' H H') = optimalGeodesicCap H' H H'

/-- Definitional equation for `RecordSlopeReleaseSchedulerConjecture`. -/
theorem recordSlopeReleaseSchedulerConjecture_def :
    RecordSlopeReleaseSchedulerConjecture =
      ∀ H H' : ℕ, IsConsecutiveHCN H H' →
        IsAdmissibleGeodesic H' H H' (greedyGeodesic H' H H') ∧
          geodesicCap (greedyGeodesic H' H H') = optimalGeodesicCap H' H H' := rfl

/-- Characterization of `RecordSlopeReleaseSchedulerConjecture`. -/
@[simp, grind =] theorem recordSlopeReleaseSchedulerConjecture_iff :
    RecordSlopeReleaseSchedulerConjecture ↔
      ∀ H H' : ℕ, IsConsecutiveHCN H H' →
        IsAdmissibleGeodesic H' H H' (greedyGeodesic H' H H') ∧
          geodesicCap (greedyGeodesic H' H H') = optimalGeodesicCap H' H H' := Iff.rfl

/-- Since `greedyGeodesic H' H H'` is unconditionally `H'`-admissible on every consecutive highly
composite pair `H < H'`, `RecordSlopeReleaseSchedulerConjecture` reduces to optimality of its
bottleneck capacity. -/
theorem recordSlopeReleaseSchedulerConjecture_iff_cap_eq :
    RecordSlopeReleaseSchedulerConjecture ↔
      ∀ H H' : ℕ, IsConsecutiveHCN H H' →
        geodesicCap (greedyGeodesic H' H H') = optimalGeodesicCap H' H H' :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun h ↦
    and_iff_right h.isAdmissibleGeodesic_greedyGeodesic

/-! ### Concrete Record-Pair Sanity Checks -/

private lemma factorization_two_apply (p : ℕ) :
    (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
  rw [Nat.prime_two.factorization]
  by_cases h : p = 2 <;> simp [h]

private lemma factorization_four_apply (p : ℕ) :
    (4 : ℕ).factorization p = if p = 2 then 2 else 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.Prime.factorization_pow Nat.prime_two]
  by_cases h : p = 2 <;> simp [h]

private lemma factorization_six_apply (p : ℕ) :
    (6 : ℕ).factorization p = if p = 2 then 1 else if p = 3 then 1 else 0 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  split_ifs <;> omega

/-- On the consecutive highly composite pair `(1, 2)`, the greedy slope–release scheduler follows
the single-step insertion path `[1, 2]`. -/
theorem greedyGeodesic_one_two : greedyGeodesic 2 1 2 = [1, 2] := by
  have hins : greedyFeasibleInsertions 2 1 2 = {2} := by
    ext p
    rw [mem_greedyFeasibleInsertions_iff, Finset.mem_singleton, Nat.factorization_one,
      Finsupp.zero_apply, factorization_two_apply]
    split_ifs <;> simp_all
  have hstep : greedyStep 2 2 1 = 2 := by
    rw [greedyStep_of_ins_nonempty (by simp [hins]), hins, selectGreedyIns_singleton, one_mul]
  rw [greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hstep,
    greedyGeodesic_self]

/-- The optimal bottleneck capacity for the consecutive highly composite transition `1 → 2`
equals `1`. -/
theorem optimalGeodesicCap_one_two : optimalGeodesicCap 2 1 2 = 1 := by
  have h := betaGeo_one_two
  rw [betaGeo_def, show (1 : ℕ).divisors.card = 1 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- On the consecutive highly composite pair `(1, 2)`, the greedy scheduler attains the optimal
bottleneck capacity `optimalGeodesicCap 2 1 2 = 1`. -/
theorem geodesicCap_greedyGeodesic_one_two :
    geodesicCap (greedyGeodesic 2 1 2) = optimalGeodesicCap 2 1 2 := by
  rw [greedyGeodesic_one_two, optimalGeodesicCap_one_two]
  decide

/-- On the consecutive highly composite pair `(4, 6)`, the greedy slope–release scheduler deletes
`2` before inserting `3`, producing `[4, 2, 6]`. -/
theorem greedyGeodesic_four_six : greedyGeodesic 6 4 6 = [4, 2, 6] := by
  have hins4 : greedyFeasibleInsertions 6 4 6 = ∅ := by
    ext p
    rw [mem_greedyFeasibleInsertions_iff, factorization_four_apply, factorization_six_apply]
    split_ifs <;> simp_all
  have hdel4 : greedyAvailableDeletions 4 6 = {2} := by
    ext p
    rw [mem_greedyAvailableDeletions_iff, Finset.mem_singleton, factorization_four_apply,
      factorization_six_apply]
    split_ifs <;> simp_all
  have hne4 : (greedyAvailableDeletions 4 6).Nonempty := by simp [hdel4]
  have hstep4 : greedyStep 6 6 4 = 2 := by
    rw [greedyStep_of_ins_empty_of_del_nonempty hins4 hne4]
    simp_rw [hdel4]
    rw [Finset.max'_singleton]
  have hins2 : greedyFeasibleInsertions 6 2 6 = {3} := by
    ext p
    rw [mem_greedyFeasibleInsertions_iff, Finset.mem_singleton, factorization_two_apply,
      factorization_six_apply]
    split_ifs <;> simp_all
  have hstep2 : greedyStep 6 6 2 = 6 := by
    rw [greedyStep_of_ins_nonempty (by simp [hins2]), hins2, selectGreedyIns_singleton]
  rw [greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hstep4,
    greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hstep2,
    greedyGeodesic_self]

/-- The optimal bottleneck capacity for the consecutive highly composite transition `4 → 6`
equals `2`. -/
theorem optimalGeodesicCap_four_six : optimalGeodesicCap 6 4 6 = 2 := by
  have h := betaGeo_four_six
  rw [betaGeo_def, show (4 : ℕ).divisors.card = 3 by decide] at h
  have hmul : (optimalGeodesicCap 6 4 6 : ℚ) = 2 := by linarith
  exact_mod_cast hmul

/-- On the consecutive highly composite pair `(4, 6)`, the greedy scheduler attains the optimal
bottleneck capacity `optimalGeodesicCap 6 4 6 = 2`. -/
theorem geodesicCap_greedyGeodesic_four_six :
    geodesicCap (greedyGeodesic 6 4 6) = optimalGeodesicCap 6 4 6 := by
  rw [greedyGeodesic_four_six, optimalGeodesicCap_four_six]
  decide

/-- Non-vacuity check on the consecutive highly composite pair `(1, 2)`: the pair satisfies the
pointwise conclusions of all three open conjectures. -/
theorem conjectures_consistent_one_two :
    IsConsecutiveHCN 1 2 ∧
      (1 / 2 : ℚ) ≤ betaGeo 1 2 ∧
      (betaGeo 1 2 = 1 / 2 ↔ (2 : ℕ).primeFactors.card < (1 : ℕ).primeFactors.card) ∧
      IsAdmissibleGeodesic 2 1 2 (greedyGeodesic 2 1 2) ∧
      geodesicCap (greedyGeodesic 2 1 2) = optimalGeodesicCap 2 1 2 := by
  refine ⟨isConsecutiveHCN_one_two, ?_, ?_,
    isConsecutiveHCN_one_two.isAdmissibleGeodesic_greedyGeodesic,
    geodesicCap_greedyGeodesic_one_two⟩
  · rw [betaGeo_one_two]; norm_num
  · rw [betaGeo_one_two, Nat.primeFactors_one, Finset.card_empty]
    simp

/-- Non-vacuity check on the consecutive highly composite pair `(4, 6)`: the pair satisfies the
pointwise conclusions of all three open conjectures. -/
theorem conjectures_consistent_four_six :
    IsConsecutiveHCN 4 6 ∧
      (1 / 2 : ℚ) ≤ betaGeo 4 6 ∧
      (betaGeo 4 6 = 1 / 2 ↔ (6 : ℕ).primeFactors.card < (4 : ℕ).primeFactors.card) ∧
      IsAdmissibleGeodesic 6 4 6 (greedyGeodesic 6 4 6) ∧
      geodesicCap (greedyGeodesic 6 4 6) = optimalGeodesicCap 6 4 6 := by
  refine ⟨isConsecutiveHCN_four_six, ?_, ?_,
    isConsecutiveHCN_four_six.isAdmissibleGeodesic_greedyGeodesic,
    geodesicCap_greedyGeodesic_four_six⟩
  · rw [betaGeo_four_six]; norm_num
  · rw [betaGeo_four_six, primeFactors_card_lt_iff_exists_vanishing_prime isConsecutiveHCN_four_six]
    refine ⟨fun h ↦ by norm_num at h, fun ⟨p, _, hp4, hp6⟩ ↦ ?_⟩
    rw [factorization_four_apply] at hp4
    rw [factorization_six_apply] at hp6
    by_cases hp2 : p = 2 <;> simp [hp2] at hp4 hp6

end Papers.arxiv_2608_17045
