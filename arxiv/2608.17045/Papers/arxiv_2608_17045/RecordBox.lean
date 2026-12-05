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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_17045.Basic

/-!
# Record-Box Duality, Tunnelling, and Small-Deletion Divisor Barriers

This module formalizes the record-box reflection duality, the consecutive-record box gap,
record-to-record geodesic tunnelling, mandatory-deletion upper bounds, the vanishing-prime
obstruction, the exact normalized capacity formulas for transitions with at most one prime deletion,
and the consecutive-record predecessor barrier from Marco Mantovanelli, *Prime-Exponent Transition
Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers* (`arXiv:2608.17045`),
under standard Lean axioms.

## Main declarations

- **Closed exponent box**:
  `exponentBox`, `exponentBox_def`, `mem_exponentBox_iff`, `mem_exponentBox_iff_forall`,
  `mem_exponentBox_iff_gcd_dvd_and_dvd_lcm`, `left_mem_exponentBox`, `right_mem_exponentBox`,
  `gcd_mem_exponentBox`, `lcm_mem_exponentBox`, `exponentBox_comm`, `pos_of_mem_exponentBox`,
  `IsExponentGeodesic.mem_exponentBox_of_mem`.
- **Complementary-state reflection**:
  `boxComplement`, `boxComplement_def`, `dvd_mul_of_mem_exponentBox`, `mul_boxComplement`,
  `boxComplement_mem_exponentBox`, `boxComplement_boxComplement`, `log_add_log_boxComplement`,
  `card_divisors_mul_boxComplement_ge`.
- **Record-box gap and record-to-record tunnelling**:
  `record_box_gap`, `disjoint_coe_exponentBox_Ioo`, `IsConsecutiveHCN.le_or_le_of_mem_exponentBox`,
  `IsConsecutiveHCN.le_of_mem_exponentBox_of_lt`, `IsConsecutiveHCN.lt_of_mem_exponentBox_of_lt`,
  `IsConsecutiveHCN.tunnelling_lt_getElem`, `IsConsecutiveHCN.tunnelling_lt_of_mem`,
  `IsConsecutiveHCN.tunnelling_first_step_deletion`,
  `IsConsecutiveHCN.tunnelling_last_step_insertion`,
  `IsConsecutiveHCN.tunnelling_mixed_endpoints`.
- **Mandatory-deletion upper bound and vanishing-prime obstruction**:
  `geodesicCap_le_of_factorization_lt`, `betaGeo_le_of_factorization_lt`,
  `mandatory_deletion_upper_bound`, `betaGeo_le_one_half_of_support_loss`,
  `vanishing_prime_obstruction`, `not_half_safe_of_two_vanishing_primes`,
  `betaGeo_lt_one_half_of_two_vanishing_primes`.
- **Exact capacity for $L_- \le 1$ and predecessor barrier**:
  `zero_deletion_capacity`, `one_deletion_capacity`,
  `IsConsecutiveHCN.card_divisors_le_of_mem_properDivisors`,
  `IsConsecutiveHCN.card_divisors_le_of_dvd_of_ne`,
  `recordJump`, `IsConsecutiveHCN.one_lt_recordJump`,
  `IsConsecutiveHCN.recordJump_le_of_prime_dvd`,
  `IsConsecutiveHCN.recordJump_le_of_insertion_layer`.

## Source correspondence

Section 4 and Subsections 5.1–5.2 of
`hcn_transition_geometry.tex`:
- `\label{eq:record-box-definition}`: `exponentBox`, `mem_exponentBox_iff`,
  `mem_exponentBox_iff_gcd_dvd_and_dvd_lcm`, `IsExponentGeodesic.mem_exponentBox_of_mem`.
- `\label{prop:box-reflection}`,
  `\label{eq:divisor-reflection}`: `boxComplement`, `boxComplement_mem_exponentBox`,
  `boxComplement_boxComplement`, `log_add_log_boxComplement`,
  `card_divisors_mul_boxComplement_ge`.
- `\label{thm:record-box-gap}`, `\label{eq:record-box-gap}`: `record_box_gap`,
  `disjoint_coe_exponentBox_Ioo`, `IsConsecutiveHCN.le_or_le_of_mem_exponentBox`.
- `\label{cor:tunnelling}`, `\label{eq:tunnel-below}`: `IsConsecutiveHCN.tunnelling_lt_getElem`,
  `IsConsecutiveHCN.tunnelling_lt_of_mem`, `IsConsecutiveHCN.tunnelling_first_step_deletion`,
  `IsConsecutiveHCN.tunnelling_last_step_insertion`, `IsConsecutiveHCN.tunnelling_mixed_endpoints`.
- `\label{prop:mandatory-deletion-upper}`,
  `\label{eq:support-loss-upper}`: `geodesicCap_le_of_factorization_lt`,
  `betaGeo_le_of_factorization_lt`, `mandatory_deletion_upper_bound`,
  `betaGeo_le_one_half_of_support_loss`.
- `\label{cor:vanishing-prime-obstruction}`: `vanishing_prime_obstruction`,
  `not_half_safe_of_two_vanishing_primes`, `betaGeo_lt_one_half_of_two_vanishing_primes`.
- `\label{thm:one-deletion}`,
  `\label{eq:one-deletion-capacity}`: `zero_deletion_capacity`, `one_deletion_capacity`.
- `\label{prop:predecessor-barrier}`,
  `\label{eq:record-jump-bound}`: `IsConsecutiveHCN.card_divisors_le_of_mem_properDivisors`,
  `recordJump`, `IsConsecutiveHCN.one_lt_recordJump`,
  `IsConsecutiveHCN.recordJump_le_of_prime_dvd`,
  `IsConsecutiveHCN.recordJump_le_of_insertion_layer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Prime-Step Divisor Multipliers and Geodesic Endpoint Helpers -/

/-- Any index `p` at which `n.factorization p < m.factorization p` is necessarily prime. -/
theorem prime_of_factorization_lt {m n p : ℕ} (h : n.factorization p < m.factorization p) :
    p.Prime := by
  by_contra hnp
  rw [Nat.factorization_eq_zero_of_not_prime m hnp] at h
  exact Nat.not_lt_zero _ h

/-- Multiplying a nonzero integer `u` by a prime `p` replaces the local divisor factor
`u.factorization p + 1` with `u.factorization p + 2`. -/
theorem card_divisors_mul_prime {u p : ℕ} (hu : u ≠ 0) (hp : p.Prime) :
    (u * p).divisors.card * (u.factorization p + 1) =
      u.divisors.card * (u.factorization p + 2) := by
  set S : Finset ℕ := insert p u.primeFactors
  have hpS : p ∈ S := Finset.mem_insert_self p u.primeFactors
  have hu_sub : u.primeFactors ⊆ S := Finset.subset_insert p u.primeFactors
  have hup_ne : u * p ≠ 0 := mul_ne_zero hu hp.ne_zero
  have hup_sub : (u * p).primeFactors ⊆ S := fun q hq ↦ by
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqu | hqp_dvd
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hqp, hqu, hu⟩)
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_dvd))
  rw [card_divisors_eq_prod_of_subset hu hu_sub, card_divisors_eq_prod_of_subset hup_ne hup_sub,
    ← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase S _ hpS]
  have hrest : (∏ q ∈ S.erase p, ((u * p).factorization q + 1)) =
      ∏ q ∈ S.erase p, (u.factorization q + 1) :=
    Finset.prod_congr rfl fun q hq ↦ by
      rw [Nat.factorization_mul hu hp.ne_zero, hp.factorization, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Finset.mem_erase.mp hq).1, add_zero]
  have hp_val : (u * p).factorization p = u.factorization p + 1 := by
    rw [Nat.factorization_mul hu hp.ne_zero, hp.factorization, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same]
  rw [hrest, hp_val]
  ring

/-- Rational divisor-multiplier formula for a prime insertion `u ↦ u * p`. -/
theorem card_divisors_mul_prime_rat {u p : ℕ} (hu : u ≠ 0) (hp : p.Prime) :
    ((u * p).divisors.card : ℚ) =
      (u.divisors.card : ℚ) * ((u.factorization p + 2 : ℚ) / (u.factorization p + 1 : ℚ)) := by
  have hpos : (u.factorization p + 1 : ℚ) ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hpos]
  exact_mod_cast card_divisors_mul_prime hu hp

/-- Rational divisor-multiplier formula for a prime deletion `u ↦ u / p` when `p ∣ u`. -/
theorem card_divisors_div_prime_rat {u p : ℕ} (hu : u ≠ 0) (hp : p.Prime) (hdvd : p ∣ u) :
    ((u / p).divisors.card : ℚ) =
      (u.divisors.card : ℚ) * ((u.factorization p : ℚ) / (u.factorization p + 1 : ℚ)) := by
  set v := u / p
  have huv : v * p = u := Nat.div_mul_cancel hdvd
  have hv_ne : v ≠ 0 := fun hv0 ↦ hu (by rw [← huv, hv0, zero_mul])
  have huf : u.factorization p = v.factorization p + 1 := by
    rw [← huv, Nat.factorization_mul hv_ne hp.ne_zero, hp.factorization, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same]
  have hmul := card_divisors_mul_prime hv_ne hp
  rw [huv] at hmul
  have hpos : (u.factorization p + 1 : ℚ) ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hpos]
  have hnat : v.divisors.card * (u.factorization p + 1) = u.divisors.card * u.factorization p := by
    rw [huf]; linarith
  exact_mod_cast hnat

/-- Multiplying a positive integer `u` by a prime `p` strictly increases its divisor count. -/
theorem card_divisors_lt_mul_prime {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    u.divisors.card < (u * p).divisors.card := by
  have hd_pos : 0 < u.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩
  have hmul := card_divisors_mul_prime hu.ne' hp
  nlinarith

/-- Whenever `0 < m` and `m < n`, at least one prime exponent strictly increases (`L_+ > 0`). -/
theorem insertionDist_pos_of_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    0 < insertionDist m n := by
  by_contra h0
  have hdvd := (insertionDist_eq_zero_iff hm (hm.trans hmn)).mp (Nat.eq_zero_of_not_pos h0)
  exact (Nat.le_of_dvd hm hdvd).not_gt hmn

/-- Every directed exponent-lattice geodesic has positive vertex length. -/
theorem IsExponentGeodesic.length_pos {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) : 0 < γ.length := by
  rw [h.length_eq]; omega

/-- The initial vertex `γ[0]` of a directed exponent-lattice geodesic from `m` to `n` is `m`. -/
theorem IsExponentGeodesic.getElem_zero {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) (h0 : 0 < γ.length) : γ[0] = m := by
  have hd0 := (h.geodesicLength_getElem 0 h0).1
  exact ((geodesicLength_eq_zero_iff h.pos_left (h.pos_of_mem (List.getElem_mem h0))).mp hd0).symm

/-- The terminal vertex `γ[γ.length - 1]` of a directed exponent-lattice geodesic from `m` to `n`
is `n`. -/
theorem IsExponentGeodesic.getElem_length_sub_one {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) (hl : γ.length - 1 < γ.length) : γ[γ.length - 1] = n := by
  have hdl := (h.geodesicLength_getElem (γ.length - 1) hl).2
  have hlen := h.length_eq
  have hd0 : geodesicLength γ[γ.length - 1] n = 0 := by omega
  exact (geodesicLength_eq_zero_iff (h.pos_of_mem (List.getElem_mem hl)) h.pos_right).mp hd0

/-- Every vertex at positive index `0 < i` on a geodesic from `m` to `n` differs from `m`. -/
theorem IsExponentGeodesic.getElem_ne_left {m n i : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) (hi0 : 0 < i) (hi : i < γ.length) : γ[i] ≠ m := by
  intro heq
  have hd := (h.geodesicLength_getElem i hi).1
  rw [heq, geodesicLength_self] at hd
  omega

/-- Every non-terminal vertex `i + 1 < γ.length` on a geodesic from `m` to `n` differs from `n`. -/
theorem IsExponentGeodesic.getElem_ne_right {m n i : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) (hi : i + 1 < γ.length) : γ[i] ≠ n := by
  intro heq
  have hd := (h.geodesicLength_getElem i (by omega)).2
  have hlen := h.length_eq
  rw [heq, geodesicLength_self] at hd
  omega

/-- Along any directed exponent-lattice geodesic from `m` to `n`, if `n.factorization p <
m.factorization p`, there is a prime-deletion step `(γ[i], γ[i + 1])` in coordinate `p` lowering the
`p`-exponent from `n.factorization p + 1` to `n.factorization p`. -/
theorem IsExponentGeodesic.exists_last_deletion_step {m n p : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) (hp : n.factorization p < m.factorization p) :
    ∃ (i : ℕ) (hi : i + 1 < γ.length),
      γ[i] = γ[i + 1] * p ∧
        (γ[i]).factorization p = n.factorization p + 1 ∧
        (γ[i + 1]).factorization p = n.factorization p := by
  have haux : ∀ d k : ℕ, (hk : k < γ.length) → γ.length - 1 - k = d →
      n.factorization p < (γ[k]).factorization p →
      ∃ (i : ℕ) (hi : i + 1 < γ.length),
        γ[i] = γ[i + 1] * p ∧
          (γ[i]).factorization p = n.factorization p + 1 ∧
          (γ[i + 1]).factorization p = n.factorization p := by
    intro d
    induction d with
    | zero =>
      intro k hk hd hfk
      have hkl : k = γ.length - 1 := by omega
      have hkn : γ[k] = n := by
        subst hkl; exact h.getElem_length_sub_one hk
      rw [hkn] at hfk
      exact absurd hfk (lt_irrefl _)
    | succ d ih =>
      intro k hk hd hfk
      have hk1 : k + 1 < γ.length := by omega
      by_cases hnext : n.factorization p < (γ[k + 1]).factorization p
      · exact ih (k + 1) hk1 (by omega) hnext
      · have hmin := (h.factorization_bounds_of_mem (List.getElem_mem hk1) p).1
        have hfk1 : (γ[k + 1]).factorization p = n.factorization p := by omega
        have hstep := (List.isChain_iff_getElem.mp h.isChain_primeStep) k (by omega)
        rw [isPrimeStep_iff] at hstep
        rcases hstep with ⟨huk, hvk, q, hq, hmul | hdiv⟩
        · have hqf : (γ[k + 1]).factorization p = (γ[k]).factorization p + q.factorization p := by
            rw [hmul, Nat.factorization_mul huk.ne' hq.ne_zero, Finsupp.coe_add, Pi.add_apply]
          omega
        · have hqf : (γ[k]).factorization p = (γ[k + 1]).factorization p + q.factorization p := by
            rw [hdiv, Nat.factorization_mul hvk.ne' hq.ne_zero, Finsupp.coe_add, Pi.add_apply]
          by_cases hqp : q = p
          · subst hqp
            rw [hq.factorization, Finsupp.single_eq_same] at hqf
            exact ⟨k, hk1, hdiv, by omega, hfk1⟩
          · rw [hq.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp), add_zero] at hqf
            omega
  have h0 : 0 < γ.length := h.length_pos
  exact haux (γ.length - 1) 0 h0 (by omega) (by rw [h.getElem_zero h0]; exact hp)

/-! ### Closed Exponent Box -/

/-- The closed prime-exponent box $\mathcal{B}(m, n)$ between `m` and `n`, realized as the finite
set of positive divisors of `Nat.lcm m n` divisible by `Nat.gcd m n`. -/
def exponentBox (m n : ℕ) : Finset ℕ :=
  (Nat.lcm m n).divisors.filter fun z ↦ Nat.gcd m n ∣ z

/-- Definitional unfolding of `exponentBox`. -/
theorem exponentBox_def (m n : ℕ) :
    exponentBox m n = (Nat.lcm m n).divisors.filter fun z ↦ Nat.gcd m n ∣ z := rfl

/-- Every integer in `exponentBox m n` is strictly positive. -/
theorem pos_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : 0 < z :=
  Nat.pos_of_mem_divisors (Finset.mem_filter.mp hz).1

/-- Every integer in `exponentBox m n` is nonzero. -/
theorem ne_zero_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : z ≠ 0 :=
  (pos_of_mem_exponentBox hz).ne'

/-- If `exponentBox m n` has an inhabitant `z`, then `0 < m`. -/
theorem pos_left_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : 0 < m := by
  have hlcm_ne : Nat.lcm m n ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hz).1).2
  exact Nat.pos_of_ne_zero fun hm0 ↦ hlcm_ne (by simp [hm0])

/-- If `exponentBox m n` has an inhabitant `z`, then `0 < n`. -/
theorem pos_right_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : 0 < n := by
  have hlcm_ne : Nat.lcm m n ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hz).1).2
  exact Nat.pos_of_ne_zero fun hn0 ↦ hlcm_ne (by simp [hn0])

/-- Every element of `exponentBox m n` is divisible by `Nat.gcd m n`. -/
theorem gcd_dvd_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : Nat.gcd m n ∣ z :=
  (Finset.mem_filter.mp hz).2

/-- Every element of `exponentBox m n` divides `Nat.lcm m n`. -/
theorem dvd_lcm_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : z ∣ Nat.lcm m n :=
  (Nat.mem_divisors.mp (Finset.mem_filter.mp hz).1).1

/-- Divisibility characterization of the closed exponent box for positive `m` and `n`:
`z ∈ exponentBox m n` if and only if `Nat.gcd m n ∣ z` and `z ∣ Nat.lcm m n`. -/
theorem mem_exponentBox_iff_gcd_dvd_and_dvd_lcm {m n z : ℕ} (hm : 0 < m) (hn : 0 < n) :
    z ∈ exponentBox m n ↔ Nat.gcd m n ∣ z ∧ z ∣ Nat.lcm m n := by
  rw [exponentBox_def, Finset.mem_filter, Nat.mem_divisors]
  have hlcm_ne : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero hm.ne' hn.ne'
  exact ⟨fun ⟨⟨hdvd_lcm, _⟩, hg_dvd⟩ ↦ ⟨hg_dvd, hdvd_lcm⟩,
    fun ⟨hg_dvd, hdvd_lcm⟩ ↦ ⟨⟨hdvd_lcm, hlcm_ne⟩, hg_dvd⟩⟩

/-- Coordinatewise factorization characterization of `exponentBox m n` quantified over all
`p : ℕ`. -/
theorem mem_exponentBox_iff_forall {m n z : ℕ} (hm : 0 < m) (hn : 0 < n) :
    z ∈ exponentBox m n ↔
      0 < z ∧ ∀ p : ℕ,
        min (m.factorization p) (n.factorization p) ≤ z.factorization p ∧
          z.factorization p ≤ max (m.factorization p) (n.factorization p) := by
  rw [mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hm hn]
  have hg_ne : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_left hm.ne'
  have hl_ne : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero hm.ne' hn.ne'
  refine ⟨fun ⟨hgd, hzl⟩ ↦ ?_, fun ⟨hz_pos, hbox⟩ ↦ ?_⟩
  · have hz_pos : 0 < z := Nat.pos_of_ne_zero fun hz0 ↦ hl_ne (by simpa [hz0] using hzl)
    rw [← Nat.factorization_le_iff_dvd hg_ne hz_pos.ne', Nat.factorization_gcd hm.ne' hn.ne',
      Finsupp.le_def] at hgd
    rw [← Nat.factorization_le_iff_dvd hz_pos.ne' hl_ne, Nat.factorization_lcm hm.ne' hn.ne',
      Finsupp.le_def] at hzl
    exact ⟨hz_pos, fun p ↦ ⟨hgd p, hzl p⟩⟩
  · rw [← Nat.factorization_le_iff_dvd hg_ne hz_pos.ne', Nat.factorization_gcd hm.ne' hn.ne',
      Finsupp.le_def, ← Nat.factorization_le_iff_dvd hz_pos.ne' hl_ne,
      Nat.factorization_lcm hm.ne' hn.ne', Finsupp.le_def]
    exact ⟨fun p ↦ (hbox p).1, fun p ↦ (hbox p).2⟩

/-- Prime-exponent characterization of the closed exponent box $\mathcal{B}(m, n)$ for positive
`m` and `n`. -/
@[simp, grind =] theorem mem_exponentBox_iff {m n z : ℕ} (hm : 0 < m) (hn : 0 < n) :
    z ∈ exponentBox m n ↔
      0 < z ∧ ∀ p : ℕ, p.Prime →
        min (m.factorization p) (n.factorization p) ≤ z.factorization p ∧
          z.factorization p ≤ max (m.factorization p) (n.factorization p) := by
  rw [mem_exponentBox_iff_forall hm hn]
  refine and_congr_right fun _ ↦ ⟨fun h p _ ↦ h p, fun h p ↦ ?_⟩
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Metric interval characterization of `exponentBox m n` via `geodesicLength`. -/
theorem mem_exponentBox_iff_geodesicLength_add_eq {m n z : ℕ} (hm : 0 < m) (hn : 0 < n) :
    z ∈ exponentBox m n ↔ 0 < z ∧ geodesicLength m z + geodesicLength z n = geodesicLength m n := by
  rw [mem_exponentBox_iff_forall hm hn]
  exact and_congr_right fun _ ↦ geodesicLength_add_eq_iff_box.symm

/-- Every element `z ∈ exponentBox m n` satisfies the prime-exponent bounds between `m` and `n`. -/
theorem factorization_bounds_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) (p : ℕ) :
    min (m.factorization p) (n.factorization p) ≤ z.factorization p ∧
      z.factorization p ≤ max (m.factorization p) (n.factorization p) :=
  ((mem_exponentBox_iff_forall (pos_left_of_mem_exponentBox hz)
    (pos_right_of_mem_exponentBox hz)).mp hz).2 p

/-- Left endpoint membership `m ∈ exponentBox m n` for positive `m, n`. -/
theorem left_mem_exponentBox {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : m ∈ exponentBox m n :=
  (mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hm hn).mpr ⟨Nat.gcd_dvd_left m n, Nat.dvd_lcm_left m n⟩

/-- Right endpoint membership `n ∈ exponentBox m n` for positive `m, n`. -/
theorem right_mem_exponentBox {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : n ∈ exponentBox m n :=
  (mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hm hn).mpr ⟨Nat.gcd_dvd_right m n, Nat.dvd_lcm_right m n⟩

/-- Greatest common divisor corner membership `Nat.gcd m n ∈ exponentBox m n`. -/
theorem gcd_mem_exponentBox {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.gcd m n ∈ exponentBox m n :=
  (mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hm hn).mpr
    ⟨dvd_rfl, (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)⟩

/-- Least common multiple corner membership `Nat.lcm m n ∈ exponentBox m n`. -/
theorem lcm_mem_exponentBox {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.lcm m n ∈ exponentBox m n :=
  (mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hm hn).mpr
    ⟨(Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n), dvd_rfl⟩

/-- Symmetry of the closed exponent box `exponentBox m n = exponentBox n m`. -/
theorem exponentBox_comm (m n : ℕ) : exponentBox m n = exponentBox n m := by
  rw [exponentBox_def, exponentBox_def, Nat.lcm_comm, Nat.gcd_comm]

/-- For positive `m, n`, the closed exponent box `exponentBox m n` is nonempty. -/
theorem exponentBox_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (exponentBox m n).Nonempty :=
  ⟨m, left_mem_exponentBox hm hn⟩

/-- Every vertex along a directed exponent-lattice geodesic from `m` to `n` lies in
`exponentBox m n`. -/
theorem IsExponentGeodesic.mem_exponentBox_of_mem {m n : ℕ} {γ : List ℕ}
    (h : IsExponentGeodesic m n γ) {z : ℕ} (hz : z ∈ γ) : z ∈ exponentBox m n :=
  (mem_exponentBox_iff_gcd_dvd_and_dvd_lcm h.pos_left h.pos_right).mpr
    (h.gcd_dvd_and_dvd_lcm_of_mem hz)

/-! ### Complementary-State Reflection -/

/-- Complementary box reflection $z^\sharp = (m \cdot n) / z$ on the closed exponent box. -/
def boxComplement (m n z : ℕ) : ℕ := (m * n) / z

/-- Definitional unfolding of `boxComplement`. -/
theorem boxComplement_def (m n z : ℕ) : boxComplement m n z = (m * n) / z := rfl

/-- Symmetry of `boxComplement` in the endpoints `m` and `n`. -/
theorem boxComplement_comm (m n z : ℕ) : boxComplement m n z = boxComplement n m z := by
  rw [boxComplement_def, boxComplement_def, mul_comm]

/-- Every state `z ∈ exponentBox m n` divides the product `m * n`. -/
theorem dvd_mul_of_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) : z ∣ m * n :=
  (dvd_lcm_of_mem_exponentBox hz).trans
    ⟨Nat.gcd m n, by rw [← Nat.gcd_mul_lcm m n, mul_comm]⟩

/-- Exact multiplicative pairing `z * boxComplement m n z = m * n` for `z ∈ exponentBox m n`. -/
theorem mul_boxComplement {m n z : ℕ} (hz : z ∈ exponentBox m n) :
    z * boxComplement m n z = m * n :=
  Nat.mul_div_cancel' (dvd_mul_of_mem_exponentBox hz)

/-- Complementary-state closure: if `z ∈ exponentBox m n`, then
`boxComplement m n z ∈ exponentBox m n`. -/
theorem boxComplement_mem_exponentBox {m n z : ℕ} (hz : z ∈ exponentBox m n) :
    boxComplement m n z ∈ exponentBox m n := by
  have hm := pos_left_of_mem_exponentBox hz
  have hn := pos_right_of_mem_exponentBox hz
  have hz_pos := pos_of_mem_exponentBox hz
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨u, hu⟩ := gcd_dvd_of_mem_exponentBox hz
  obtain ⟨v, hv⟩ := dvd_lcm_of_mem_exponentBox hz
  have hmul : z * (Nat.gcd m n * v) = m * n := by
    calc
      z * (Nat.gcd m n * v) = Nat.gcd m n * (z * v) := by ring
      _ = Nat.gcd m n * Nat.lcm m n := by rw [← hv]
      _ = m * n := Nat.gcd_mul_lcm m n
  have hcomp_eq : boxComplement m n z = Nat.gcd m n * v := by
    rw [boxComplement_def, ← hmul, Nat.mul_div_cancel_left _ hz_pos]
  have hdvd_lcm : boxComplement m n z ∣ Nat.lcm m n := by
    refine ⟨u, ?_⟩
    apply Nat.mul_left_cancel hg_pos
    calc
      Nat.gcd m n * Nat.lcm m n = m * n := Nat.gcd_mul_lcm m n
      _ = z * boxComplement m n z := (mul_boxComplement hz).symm
      _ = Nat.gcd m n * (boxComplement m n z * u) := by rw [hu]; ring
  exact (mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hm hn).mpr
    ⟨⟨v, hcomp_eq⟩, hdvd_lcm⟩

/-- Positivity of `boxComplement m n z` for `z ∈ exponentBox m n`. -/
theorem boxComplement_pos {m n z : ℕ} (hz : z ∈ exponentBox m n) : 0 < boxComplement m n z :=
  pos_of_mem_exponentBox (boxComplement_mem_exponentBox hz)

/-- Involutive property `boxComplement m n (boxComplement m n z) = z` on `exponentBox m n`. -/
theorem boxComplement_boxComplement {m n z : ℕ} (hz : z ∈ exponentBox m n) :
    boxComplement m n (boxComplement m n z) = z := by
  rw [boxComplement_def, ← mul_boxComplement hz, Nat.mul_div_left z (boxComplement_pos hz)]

/-- Reflecting `m` across `exponentBox m n` gives `n`. -/
theorem boxComplement_left {m n : ℕ} (hm : 0 < m) : boxComplement m n m = n := by
  rw [boxComplement_def, Nat.mul_div_cancel_left n hm]

/-- Reflecting `n` across `exponentBox m n` gives `m`. -/
theorem boxComplement_right {m n : ℕ} (hn : 0 < n) : boxComplement m n n = m := by
  rw [boxComplement_def, Nat.mul_div_cancel m hn]

/-- Reflecting `Nat.gcd m n` across `exponentBox m n` gives `Nat.lcm m n`. -/
theorem boxComplement_gcd {m n : ℕ} (hm : 0 < m) :
    boxComplement m n (Nat.gcd m n) = Nat.lcm m n := by
  rw [boxComplement_def, ← Nat.gcd_mul_lcm m n,
    Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left n hm)]

/-- Reflecting `Nat.lcm m n` across `exponentBox m n` gives `Nat.gcd m n`. -/
theorem boxComplement_lcm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    boxComplement m n (Nat.lcm m n) = Nat.gcd m n := by
  rw [← boxComplement_gcd hm]
  exact boxComplement_boxComplement (gcd_mem_exponentBox hm hn)

/-- Prime-exponent reflection formula `(boxComplement m n z).factorization p =
m.factorization p + n.factorization p - z.factorization p`. -/
theorem factorization_boxComplement {m n z : ℕ} (hz : z ∈ exponentBox m n) (p : ℕ) :
    (boxComplement m n z).factorization p =
      m.factorization p + n.factorization p - z.factorization p := by
  have hm := (pos_left_of_mem_exponentBox hz).ne'
  have hn := (pos_right_of_mem_exponentBox hz).ne'
  have hz_ne := ne_zero_of_mem_exponentBox hz
  have hc_ne := (boxComplement_pos hz).ne'
  have hmul := congr_arg (fun k : ℕ ↦ k.factorization p) (mul_boxComplement hz)
  rw [Nat.factorization_mul hz_ne hc_ne, Nat.factorization_mul hm hn,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply] at hmul
  omega

/-- Logarithmic pairing identity
$\log z + \log z^\sharp = \log m + \log n$ for `z ∈ exponentBox m n`. -/
theorem log_add_log_boxComplement {m n z : ℕ} (hz : z ∈ exponentBox m n) :
    Real.log (z : ℝ) + Real.log (boxComplement m n z : ℝ) =
      Real.log (m : ℝ) + Real.log (n : ℝ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (pos_left_of_mem_exponentBox hz)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (pos_right_of_mem_exponentBox hz)
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (pos_of_mem_exponentBox hz)
  have hc_pos : (0 : ℝ) < boxComplement m n z := Nat.cast_pos.mpr (boxComplement_pos hz)
  rw [← Real.log_mul hz_pos.ne' hc_pos.ne', ← Real.log_mul hm.ne' hn.ne']
  congr 1
  exact_mod_cast mul_boxComplement hz

/-- Divisor-product concavity inequality $d(m)\,d(n) \le d(z)\,d(z^\sharp)$ for
`z ∈ exponentBox m n`. -/
theorem card_divisors_mul_boxComplement_ge {m n z : ℕ} (hz : z ∈ exponentBox m n) :
    m.divisors.card * n.divisors.card ≤
      z.divisors.card * (boxComplement m n z).divisors.card := by
  have hm := (pos_left_of_mem_exponentBox hz).ne'
  have hn := (pos_right_of_mem_exponentBox hz).ne'
  have hz_ne := ne_zero_of_mem_exponentBox hz
  have hc_mem := boxComplement_mem_exponentBox hz
  have hc_ne := (boxComplement_pos hz).ne'
  set S := m.primeFactors ∪ n.primeFactors
  have hsub_of_box {w : ℕ} (hw : w ∈ exponentBox m n) : w.primeFactors ⊆ S := fun p hp ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans
      (dvd_mul_of_mem_exponentBox hw)) with hpm | hpn
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hprime, hpm, hm⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn⟩)
  rw [card_divisors_eq_prod_of_subset hm Finset.subset_union_left,
    card_divisors_eq_prod_of_subset hn Finset.subset_union_right,
    card_divisors_eq_prod_of_subset hz_ne (hsub_of_box hz),
    card_divisors_eq_prod_of_subset hc_ne (hsub_of_box hc_mem),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  have hbounds := factorization_bounds_of_mem_exponentBox hz p
  have hfc := factorization_boxComplement hz p
  set a := m.factorization p
  set b := n.factorization p
  set e := z.factorization p
  have hsum : e + (boxComplement m n z).factorization p = a + b := by omega
  rcases le_total a b with hab | hba
  · have hae : a ≤ e := by simpa [hab] using hbounds.1
    have heb : e ≤ b := by simpa [hab] using hbounds.2
    nlinarith
  · have hbe : b ≤ e := by simpa [hba] using hbounds.1
    have hea : e ≤ a := by simpa [hba] using hbounds.2
    nlinarith

/-! ### Record-Box Gap Between Consecutive Highly Composite Numbers -/

/-- No state in `exponentBox H H'` lies strictly between consecutive highly composite numbers
`H < H'`. -/
theorem IsConsecutiveHCN.not_mem_Ioo_of_mem_exponentBox {H H' z : ℕ}
    (h : IsConsecutiveHCN H H') (hz : z ∈ exponentBox H H') : ¬ (H < z ∧ z < H') := by
  rintro ⟨hHz, hzH'⟩
  set z' := boxComplement H H' z
  have hmul : z * z' = H * H' := mul_boxComplement hz
  have hHz' : H < z' := by
    have hlt : H * z < z' * z := by nlinarith [h.pos_left]
    exact lt_of_mul_lt_mul_right hlt (Nat.zero_le z)
  have hz'H' : z' < H' := by
    have hlt : z * z' < z * H' := by nlinarith [h.pos_right]
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le z)
  have hdz : z.divisors.card ≤ H.divisors.card := h.card_divisors_le_of_lt hzH'
  have hdz' : z'.divisors.card ≤ H.divisors.card := h.card_divisors_le_of_lt hz'H'
  have hupper : z.divisors.card * z'.divisors.card ≤ H.divisors.card * H.divisors.card :=
    Nat.mul_le_mul hdz hdz'
  have hlower : H.divisors.card * H'.divisors.card ≤ z.divisors.card * z'.divisors.card :=
    card_divisors_mul_boxComplement_ge hz
  have hdH_pos : 0 < H.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩
  have hd_lt := h.card_divisors_lt
  nlinarith

/-- Record-box gap: for consecutive highly composite numbers `H < H'`, the intersection of
`exponentBox H H'` with the open interval `Finset.Ioo H H'` is empty. -/
theorem record_box_gap {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    exponentBox H H' ∩ Finset.Ioo H H' = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [Finset.mem_inter, Finset.mem_Ioo] at hz
  exact h.not_mem_Ioo_of_mem_exponentBox hz.1 hz.2

/-- Finset disjointness form of the record-box gap. -/
theorem disjoint_exponentBox_Ioo {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    Disjoint (exponentBox H H') (Finset.Ioo H H') :=
  Finset.disjoint_iff_inter_eq_empty.mpr (record_box_gap h)

/-- Set disjointness form of the record-box gap:
`Disjoint (exponentBox H H' : Set ℕ) (Set.Ioo H H')`. -/
theorem disjoint_coe_exponentBox_Ioo {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    Disjoint (exponentBox H H' : Set ℕ) (Set.Ioo H H') := by
  rw [Set.disjoint_left]
  intro z hz hIoo
  exact h.not_mem_Ioo_of_mem_exponentBox hz hIoo

/-- Every integer in `exponentBox H H'` for consecutive highly composite numbers `H < H'` satisfies
`z ≤ H` or `H' ≤ z`. -/
theorem IsConsecutiveHCN.le_or_le_of_mem_exponentBox {H H' z : ℕ}
    (h : IsConsecutiveHCN H H') (hz : z ∈ exponentBox H H') : z ≤ H ∨ H' ≤ z := by
  have hnot := h.not_mem_Ioo_of_mem_exponentBox hz
  omega

/-- Every integer `z ∈ exponentBox H H'` strictly below `H'` satisfies `z ≤ H`. -/
theorem IsConsecutiveHCN.le_of_mem_exponentBox_of_lt {H H' z : ℕ}
    (h : IsConsecutiveHCN H H') (hz : z ∈ exponentBox H H') (hlt : z < H') : z ≤ H :=
  (h.le_or_le_of_mem_exponentBox hz).resolve_right hlt.not_ge

/-- Every integer `z ∈ exponentBox H H'` with `z < H'` and `z ≠ H` satisfies `z < H`. -/
theorem IsConsecutiveHCN.lt_of_mem_exponentBox_of_lt {H H' z : ℕ}
    (h : IsConsecutiveHCN H H') (hz : z ∈ exponentBox H H') (hlt : z < H') (hne : z ≠ H) :
    z < H :=
  lt_of_le_of_ne (h.le_of_mem_exponentBox_of_lt hz hlt) hne

/-! ### Record-to-Record Tunnelling -/

/-- In any consecutive highly composite transition `H < H'`, `0 < insertionDist H H'`. -/
theorem IsConsecutiveHCN.insertionDist_pos {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    0 < insertionDist H H' :=
  insertionDist_pos_of_lt h.pos_left h.lt

/-- In any consecutive highly composite transition `H < H'`, `0 < geodesicLength H H'`. -/
theorem IsConsecutiveHCN.geodesicLength_pos {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    0 < geodesicLength H H' := by
  have hins := h.insertionDist_pos
  rw [geodesicLength_def]
  omega

/-- Every directed geodesic between consecutive highly composite numbers `H < H'` has at least two
vertices (`1 < γ.length`). -/
theorem IsConsecutiveHCN.one_lt_length {H H' : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsExponentGeodesic H H' γ) : 1 < γ.length := by
  have hpos := h.geodesicLength_pos
  rw [hγ.length_eq]
  omega

/-- Every mixed geodesic (`0 < deletionDist H H'`) between consecutive highly composite numbers
`H < H'` has at least three vertices (`2 < γ.length`). -/
theorem IsConsecutiveHCN.two_lt_length_of_deletionDist_pos {H H' : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsExponentGeodesic H H' γ)
    (hdel : 0 < deletionDist H H') : 2 < γ.length := by
  have hins := h.insertionDist_pos
  rw [hγ.length_eq, geodesicLength_def]
  omega

/-- Along an `H'`-admissible geodesic from `H` to `H'`, every non-terminal vertex `z ≠ H'` satisfies
`z ≤ H` and `z.divisors.card ≤ H.divisors.card`. -/
theorem IsConsecutiveHCN.tunnelling_le_of_mem_of_ne_right {H H' z : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hz : z ∈ γ) (hzH' : z ≠ H') :
    z ≤ H ∧ z.divisors.card ≤ H.divisors.card := by
  rw [isAdmissibleGeodesic_iff] at hγ
  have hz_lt_H' : z < H' := lt_of_le_of_ne (hγ.2 z hz) hzH'
  have hz_le_H : z ≤ H := h.le_of_mem_exponentBox_of_lt (hγ.1.mem_exponentBox_of_mem hz) hz_lt_H'
  exact ⟨hz_le_H, h.card_divisors_le_of_lt hz_lt_H'⟩

/-- Record-to-record tunnelling (membership form): every interior state `z ∈ γ` (`z ≠ H`, `z ≠ H'`)
of an `H'`-admissible geodesic from `H` to `H'` satisfies `z < H` and
`z.divisors.card < H.divisors.card`. -/
theorem IsConsecutiveHCN.tunnelling_lt_of_mem {H H' z : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hz : z ∈ γ) (hzH : z ≠ H) (hzH' : z ≠ H') :
    z < H ∧ z.divisors.card < H.divisors.card := by
  have hle := (h.tunnelling_le_of_mem_of_ne_right hγ hz hzH').1
  have hz_lt : z < H := lt_of_le_of_ne hle hzH
  rw [isAdmissibleGeodesic_iff] at hγ
  exact ⟨hz_lt, h.left.card_divisors_lt (hγ.1.pos_of_mem hz) hz_lt⟩

/-- Record-to-record tunnelling (index form): every interior vertex `γ[i]` (`0 < i`,
`i + 1 < γ.length`) of an `H'`-admissible geodesic from `H` to `H'` satisfies `γ[i] < H` and
`(γ[i]).divisors.card < H.divisors.card`. -/
theorem IsConsecutiveHCN.tunnelling_lt_getElem {H H' i : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hi0 : 0 < i) (hi : i + 1 < γ.length) :
    γ[i] < H ∧ (γ[i]).divisors.card < H.divisors.card := by
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  have hi_lt : i < γ.length := by omega
  exact h.tunnelling_lt_of_mem hγ (List.getElem_mem hi_lt)
    (hgeo.getElem_ne_left hi0 hi_lt) (hgeo.getElem_ne_right hi)

/-- In any mixed transition (`0 < deletionDist H H'`), the first step along an `H'`-admissible
geodesic from `H` to `H'` is a deletion `H = γ[1] * p` (`γ[1] < H`). -/
theorem IsConsecutiveHCN.tunnelling_first_step_deletion {H H' : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hdel : 0 < deletionDist H H') :
    ∃ (hlen : 2 < γ.length) (p : ℕ),
      p.Prime ∧ H'.factorization p < H.factorization p ∧ H = γ[1] * p ∧ γ[1] < H := by
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  have hlen : 2 < γ.length := h.two_lt_length_of_deletionDist_pos hgeo hdel
  have htun : γ[1] < H := (h.tunnelling_lt_getElem hγ Nat.zero_lt_one (by omega)).1
  have hmo := (List.isChain_iff_getElem.mp hgeo.isChain_monotone) 0 (by omega)
  rw [hgeo.getElem_zero (by omega), isMonotoneStep_iff] at hmo
  rcases hmo with ⟨hH_pos, _, p, hp, ⟨hmul, _⟩ | ⟨hdiv, hfp⟩⟩
  · exfalso
    rw [hmul] at htun
    exact (lt_mul_of_one_lt_right hH_pos hp.one_lt).not_gt htun
  · exact ⟨hlen, p, hp, hfp, hdiv, htun⟩

/-- Along any `H'`-admissible geodesic between consecutive highly composite numbers `H < H'`, the
final step is an insertion `H' = γ[γ.length - 2] * p` (`γ[γ.length - 2] < H'`). -/
theorem IsConsecutiveHCN.tunnelling_last_step_insertion {H H' : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ) :
    ∃ (hlen : 1 < γ.length) (p : ℕ),
      p.Prime ∧ (γ[γ.length - 2]).factorization p < H'.factorization p ∧
        H' = γ[γ.length - 2] * p ∧ γ[γ.length - 2] < H' := by
  obtain ⟨hgeo, hadm⟩ := isAdmissibleGeodesic_iff.mp hγ
  have hlen : 1 < γ.length := h.one_lt_length hgeo
  set k := γ.length - 2
  have hk1 : k + 1 < γ.length := by omega
  have hlast : γ[k + 1] = H' := by
    have heq : k + 1 = γ.length - 1 := by omega
    simpa [heq] using hgeo.getElem_length_sub_one (by omega)
  have hmo := (List.isChain_iff_getElem.mp hgeo.isChain_monotone) k (by omega)
  rw [hlast, isMonotoneStep_iff] at hmo
  rcases hmo with ⟨huk_pos, hH'_pos, p, hp, ⟨hmul, hfp⟩ | ⟨hdiv, _⟩⟩
  · have hlt : γ[k] < H' := by
      rw [hmul]
      exact lt_mul_of_one_lt_right huk_pos hp.one_lt
    exact ⟨hlen, p, hp, hfp, hmul, hlt⟩
  · exfalso
    have hle : γ[k] ≤ H' := hadm γ[k] (List.getElem_mem (by omega))
    rw [hdiv] at hle
    exact (lt_mul_of_one_lt_right hH'_pos hp.one_lt).not_ge hle

/-- Endpoint steps of a mixed transition (`0 < deletionDist H H'` and `0 < insertionDist H H'`):
the first move is a prime deletion `H = γ[1] * p` (`γ[1] < H`) and the final move is a prime
insertion `H' = γ[γ.length - 2] * q` (`γ[γ.length - 2] < H'`). -/
theorem IsConsecutiveHCN.tunnelling_mixed_endpoints {H H' : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hdel : 0 < deletionDist H H') (hins : 0 < insertionDist H H') :
    ∃ hlen : 2 < γ.length,
      (∃ p : ℕ, p.Prime ∧ H = γ[1] * p ∧ γ[1] < H) ∧
        (∃ q : ℕ, q.Prime ∧ H' = γ[γ.length - 2] * q ∧ γ[γ.length - 2] < H') := by
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  have hlen : 2 < γ.length := by
    rw [hgeo.length_eq, geodesicLength_def]
    omega
  obtain ⟨_, p, hp, _, hH_eq, h1_lt⟩ := h.tunnelling_first_step_deletion hγ hdel
  obtain ⟨_, q, hq, _, hH'_eq, hlast_lt⟩ := h.tunnelling_last_step_insertion hγ
  exact ⟨hlen, ⟨p, hp, hH_eq, h1_lt⟩, ⟨q, hq, hH'_eq, hlast_lt⟩⟩

/-! ### Mandatory-Deletion Upper Bound -/

/-- When `0 < deletionDist m n`, the set of prime factors `p` of `m` with
`n.factorization p < m.factorization p` is nonempty. -/
theorem filter_factorization_lt_nonempty_of_deletionDist_pos {m n : ℕ}
    (hd : 0 < deletionDist m n) :
    (m.primeFactors.filter (fun p ↦ n.factorization p < m.factorization p)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rw [deletionDist_eq_sum_filter, hempty, Finset.sum_empty] at hd
  exact (lt_irrefl 0) hd

/-- Integer mandatory-deletion bound on any `H'`-admissible geodesic `γ`: if
`H'.factorization p < H.factorization p`, then
`geodesicCap γ * (H'.factorization p + 2) ≤ H.divisors.card * (H'.factorization p + 1)`. -/
theorem geodesicCap_mul_le_of_factorization_lt {H H' p : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hp : H'.factorization p < H.factorization p) :
    geodesicCap γ * (H'.factorization p + 2) ≤ H.divisors.card * (H'.factorization p + 1) := by
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  have hprime : p.Prime := prime_of_factorization_lt hp
  obtain ⟨i, hi, hdiv, hfi, hfi1⟩ := hgeo.exists_last_deletion_step hp
  have hui_mem : γ[i] ∈ γ := List.getElem_mem (by omega)
  have hvi_mem : γ[i + 1] ∈ γ := List.getElem_mem hi
  have hui_ne_H' : γ[i] ≠ H' := fun heq ↦ by rw [heq] at hfi; omega
  have hdu_le : (γ[i]).divisors.card ≤ H.divisors.card :=
    (h.tunnelling_le_of_mem_of_ne_right hγ hui_mem hui_ne_H').2
  have hcap_le : geodesicCap γ ≤ (γ[i + 1]).divisors.card := geodesicCap_le_of_mem hvi_mem
  have hvi_ne : γ[i + 1] ≠ 0 := (hgeo.pos_of_mem hvi_mem).ne'
  have hmul := card_divisors_mul_prime hvi_ne hprime
  rw [← hdiv, hfi1] at hmul
  calc
    geodesicCap γ * (H'.factorization p + 2)
        ≤ (γ[i + 1]).divisors.card * (H'.factorization p + 2) := Nat.mul_le_mul_right _ hcap_le
    _ = (γ[i]).divisors.card * (H'.factorization p + 1) := hmul.symm
    _ ≤ H.divisors.card * (H'.factorization p + 1) := Nat.mul_le_mul_right _ hdu_le

/-- Path mandatory-deletion upper bound in `ℚ`: for any `H'`-admissible geodesic `γ` and any `p`
with `H'.factorization p < H.factorization p`,
`(geodesicCap γ : ℚ) ≤ H.divisors.card * ((H'.factorization p + 1) / (H'.factorization p + 2))`. -/
theorem geodesicCap_le_of_factorization_lt {H H' p : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hp : H'.factorization p < H.factorization p) :
    (geodesicCap γ : ℚ) ≤
      (H.divisors.card : ℚ) * ((H'.factorization p + 1 : ℚ) / (H'.factorization p + 2 : ℚ)) := by
  have hpos : (0 : ℚ) < (H'.factorization p + 2 : ℚ) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  exact_mod_cast geodesicCap_mul_le_of_factorization_lt h hγ hp

/-- Integer mandatory-deletion bound on `optimalGeodesicCap H' H H'`. -/
theorem optimalGeodesicCap_mul_le_of_factorization_lt {H H' p : ℕ}
    (h : IsConsecutiveHCN H H') (hp : H'.factorization p < H.factorization p) :
    optimalGeodesicCap H' H H' * (H'.factorization p + 2) ≤
      H.divisors.card * (H'.factorization p + 1) := by
  have hne := admissibleGeodesics_nonempty h.pos_left h.pos_right (max_le h.lt.le le_rfl)
  obtain ⟨γ, hγ_mem, hcap_eq⟩ := exists_mem_admissibleGeodesics_geodesicCap_eq hne
  rw [← hcap_eq]
  exact geodesicCap_mul_le_of_factorization_lt h (mem_admissibleGeodesics.mp hγ_mem) hp

/-- Coordinatewise mandatory-deletion upper bound on `betaGeo H H'`: if
`H'.factorization p < H.factorization p`, then
`betaGeo H H' ≤ (H'.factorization p + 1) / (H'.factorization p + 2)`. -/
theorem betaGeo_le_of_factorization_lt {H H' p : ℕ}
    (h : IsConsecutiveHCN H H') (hp : H'.factorization p < H.factorization p) :
    betaGeo H H' ≤ (H'.factorization p + 1 : ℚ) / (H'.factorization p + 2 : ℚ) := by
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  have hden_pos : (0 : ℚ) < (H'.factorization p + 2 : ℚ) := by positivity
  rw [betaGeo_def, div_le_div_iff₀ hdH_pos hden_pos, mul_comm (_ + 1 : ℚ)]
  exact_mod_cast optimalGeodesicCap_mul_le_of_factorization_lt h hp

/-- Mandatory-deletion upper bound across all decreasing prime coordinates: when
`0 < deletionDist H H'`, `betaGeo H H'` is bounded above by the minimum of
`(H'.factorization p + 1) / (H'.factorization p + 2)` over all decreasing primes `p`. -/
theorem mandatory_deletion_upper_bound {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : 0 < deletionDist H H') :
    betaGeo H H' ≤
      (H.primeFactors.filter (fun p ↦ H'.factorization p < H.factorization p)).inf'
        (filter_factorization_lt_nonempty_of_deletionDist_pos hd)
        (fun p ↦ (H'.factorization p + 1 : ℚ) / (H'.factorization p + 2 : ℚ)) := by
  rw [Finset.le_inf'_iff]
  intro p hp
  exact betaGeo_le_of_factorization_lt h (Finset.mem_filter.mp hp).2

/-- Support-loss upper bound: if a prime disappears from the prime support (`0 < H.factorization p`
and `H'.factorization p = 0`), then `betaGeo H H' ≤ 1 / 2`. -/
theorem betaGeo_le_one_half_of_support_loss {H H' p : ℕ}
    (h : IsConsecutiveHCN H H') (hpH : 0 < H.factorization p) (hpH' : H'.factorization p = 0) :
    betaGeo H H' ≤ 1 / 2 := by
  have hle := betaGeo_le_of_factorization_lt h (hpH' ▸ hpH)
  simpa [hpH'] using hle

/-! ### Vanishing-Prime Obstruction -/

/-- Equivalence between the integer bottleneck half-safety condition
`H.divisors.card ≤ 2 * geodesicCap γ` and the pointwise rational half-safety condition
`∀ z ∈ γ, (H.divisors.card : ℚ) / 2 ≤ z.divisors.card` on nonempty vertex lists. -/
theorem le_two_mul_geodesicCap_iff_half_safe {H : ℕ} {γ : List ℕ} (hγ : γ ≠ []) :
    H.divisors.card ≤ 2 * geodesicCap γ ↔
      ∀ z ∈ γ, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ) := by
  refine ⟨fun hle z hz ↦ ?_, fun hsafe ↦ ?_⟩
  · have hz_le : H.divisors.card ≤ 2 * z.divisors.card :=
      hle.trans (Nat.mul_le_mul_left 2 (geodesicCap_le_of_mem hz))
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]
    exact_mod_cast hz_le
  · obtain ⟨z, hz, hcap⟩ := exists_mem_geodesicCap_eq hγ
    have hz_safe := hsafe z hz
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm] at hz_safe
    rw [hcap]
    exact_mod_cast hz_safe

/-- Vanishing-prime obstruction (integer half-safety form): if an `H'`-admissible geodesic `γ` from
`H` to `H'` satisfies `H.divisors.card ≤ 2 * geodesicCap γ` and a prime `p` disappears from the
support (`0 < H.factorization p`, `H'.factorization p = 0`), then `H.factorization p = 1` and the
first move of `γ` is the `p^1 → p^0` deletion `γ[1] = H / p`. -/
theorem vanishing_prime_obstruction_nat {H H' p : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hsafe : H.divisors.card ≤ 2 * geodesicCap γ)
    (hp : p.Prime) (hpH : 0 < H.factorization p) (hpH' : H'.factorization p = 0) :
    H.factorization p = 1 ∧ ∃ hlen : 1 < γ.length, γ[1] = H / p ∧ H = γ[1] * p := by
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  obtain ⟨i, hi, hdiv, hfi, hfi1⟩ := hgeo.exists_last_deletion_step (hpH' ▸ hpH)
  rw [hpH'] at hfi hfi1
  have hui_mem : γ[i] ∈ γ := List.getElem_mem (by omega)
  have hvi_mem : γ[i + 1] ∈ γ := List.getElem_mem hi
  have hvi_pos : 0 < γ[i + 1] := hgeo.pos_of_mem hvi_mem
  have hmul := card_divisors_mul_prime hvi_pos.ne' hp
  rw [← hdiv, hfi1] at hmul
  have hcap_le : geodesicCap γ ≤ (γ[i + 1]).divisors.card := geodesicCap_le_of_mem hvi_mem
  have hdu_ge : H.divisors.card ≤ (γ[i]).divisors.card := by linarith
  have hui_ne_H' : γ[i] ≠ H' := fun heq ↦ by rw [heq, hpH'] at hfi; omega
  have hui_eq_H : γ[i] = H := by
    by_contra hne
    exact ((h.tunnelling_lt_of_mem hγ hui_mem hne hui_ne_H').2).not_ge hdu_ge
  have hi_eq_zero : i = 0 := by
    have hi_dist := (hgeo.geodesicLength_getElem i (by omega)).1
    rw [hui_eq_H, geodesicLength_self] at hi_dist
    exact hi_dist.symm
  subst hi_eq_zero
  rw [hui_eq_H] at hfi hdiv
  refine ⟨hfi, hi, ?_, hdiv⟩
  rw [hdiv, Nat.mul_div_cancel _ hp.pos]

/-- Vanishing-prime obstruction (pointwise rational half-safety form): if an `H'`-admissible
geodesic `γ` from `H` to `H'` has at least `H.divisors.card / 2` divisors at every vertex and a
prime `p` disappears from the support, then `H.factorization p = 1` and `γ[1] = H / p`. -/
theorem vanishing_prime_obstruction {H H' p : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hsafe : ∀ z ∈ γ, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ))
    (hp : p.Prime) (hpH : 0 < H.factorization p) (hpH' : H'.factorization p = 0) :
    H.factorization p = 1 ∧ ∃ hlen : 1 < γ.length, γ[1] = H / p ∧ H = γ[1] * p := by
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  exact vanishing_prime_obstruction_nat h hγ
    ((le_two_mul_geodesicCap_iff_half_safe hgeo.ne_nil).mpr hsafe) hp hpH hpH'

/-- No half-safe `H'`-admissible geodesic exists when two distinct primes `p ≠ q` both disappear
from the support between `H` and `H'`. -/
theorem not_half_safe_of_two_vanishing_primes {H H' p q : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpH : 0 < H.factorization p) (hpH' : H'.factorization p = 0)
    (hqH : 0 < H.factorization q) (hqH' : H'.factorization q = 0) :
    ¬ (∀ z ∈ γ, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ)) := by
  intro hsafe
  obtain ⟨_, hlen, hp1, hp_mul⟩ := vanishing_prime_obstruction h hγ hsafe hp hpH hpH'
  obtain ⟨_, _, _, hq_mul⟩ := vanishing_prime_obstruction h hγ hsafe hq hqH hqH'
  have h1_pos : 0 < γ[1] := (isAdmissibleGeodesic_iff.mp hγ).1.pos_of_mem (List.getElem_mem hlen)
  have heq : γ[1] * p = γ[1] * q := hp_mul.symm.trans hq_mul
  exact hpq (Nat.mul_left_cancel h1_pos heq)

/-- Integer bottleneck form of the two-vanishing-prime obstruction: every `H'`-admissible geodesic
satisfies `2 * geodesicCap γ < H.divisors.card`. -/
theorem two_mul_geodesicCap_lt_of_two_vanishing_primes {H H' p q : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hγ : IsAdmissibleGeodesic H' H H' γ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpH : 0 < H.factorization p) (hpH' : H'.factorization p = 0)
    (hqH : 0 < H.factorization q) (hqH' : H'.factorization q = 0) :
    2 * geodesicCap γ < H.divisors.card := by
  by_contra! hle
  have hgeo : IsExponentGeodesic H H' γ := (isAdmissibleGeodesic_iff.mp hγ).1
  exact not_half_safe_of_two_vanishing_primes h hγ hp hq hpq hpH hpH' hqH hqH'
    ((le_two_mul_geodesicCap_iff_half_safe hgeo.ne_nil).mp hle)

/-- Optimal capacity consequence of the two-vanishing-prime obstruction: if two distinct primes
disappear from the support between consecutive highly composite numbers `H < H'`, then
`betaGeo H H' < 1 / 2`. -/
theorem betaGeo_lt_one_half_of_two_vanishing_primes {H H' p q : ℕ}
    (h : IsConsecutiveHCN H H')
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpH : 0 < H.factorization p) (hpH' : H'.factorization p = 0)
    (hqH : 0 < H.factorization q) (hqH' : H'.factorization q = 0) :
    betaGeo H H' < 1 / 2 := by
  have hne := admissibleGeodesics_nonempty h.pos_left h.pos_right (max_le h.lt.le le_rfl)
  obtain ⟨γ, hγ_mem, hcap_eq⟩ := exists_mem_admissibleGeodesics_geodesicCap_eq hne
  have hlt := two_mul_geodesicCap_lt_of_two_vanishing_primes h
    (mem_admissibleGeodesics.mp hγ_mem) hp hq hpq hpH hpH' hqH hqH'
  rw [hcap_eq] at hlt
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  rw [betaGeo_def, div_lt_div_iff₀ hdH_pos (by norm_num : (0 : ℚ) < 2), one_mul, mul_comm]
  exact_mod_cast hlt

/-! ### Exact Normalized Capacity for Zero and One Deletions -/

/-- If `deletionDist H H' = 0` between consecutive highly composite numbers `H < H'`, then `H'` is a
prime multiple `H * p` of `H`. -/
theorem exists_prime_mul_of_deletionDist_eq_zero {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 0) :
    ∃ p : ℕ, p.Prime ∧ H' = H * p := by
  have hdvd : H ∣ H' := (deletionDist_eq_zero_iff h.pos_left h.pos_right).mp hd
  set k := H' / H
  have hHk : H * k = H' := Nat.mul_div_cancel' hdvd
  have hk_gt_one : 1 < k := by
    by_contra! hle
    have hle_H : H * k ≤ H * 1 := Nat.mul_le_mul_left H hle
    have hlt := h.lt
    omega
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk_gt_one.ne'
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hHp_dvd : H * p ∣ H' := by
    rw [← hHk]
    exact mul_dvd_mul_left H hpk
  have hHp_box : H * p ∈ exponentBox H H' := by
    rw [mem_exponentBox_iff_gcd_dvd_and_dvd_lcm h.pos_left h.pos_right,
      Nat.gcd_eq_left hdvd, Nat.lcm_eq_right hdvd]
    exact ⟨dvd_mul_right H p, hHp_dvd⟩
  have hH_lt_Hp : H < H * p := lt_mul_of_one_lt_right h.pos_left hp.one_lt
  have hHp_le_H' : H * p ≤ H' := Nat.le_of_dvd h.pos_right hHp_dvd
  have hH'_le_Hp : H' ≤ H * p :=
    (h.le_or_le_of_mem_exponentBox hHp_box).resolve_left hH_lt_Hp.not_ge
  exact ⟨p, hp, le_antisymm hH'_le_Hp hHp_le_H'⟩

/-- If `deletionDist H H' = 0` for consecutive highly composite numbers `H < H'`, then
`geodesicLength H H' = 1`. -/
theorem geodesicLength_eq_one_of_deletionDist_eq_zero {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 0) :
    geodesicLength H H' = 1 := by
  obtain ⟨p, hp, hH'_eq⟩ := exists_prime_mul_of_deletionDist_eq_zero h hd
  have hstep : IsPrimeStep H H' :=
    isPrimeStep_iff.mpr ⟨h.pos_left, h.pos_right, p, hp, Or.inl hH'_eq⟩
  exact hstep.geodesicLength_eq_one

/-- If `deletionDist H H' = 0` for consecutive highly composite numbers `H < H'`, then
`insertionDist H H' = 1`. -/
theorem insertionDist_eq_one_of_deletionDist_eq_zero {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 0) :
    insertionDist H H' = 1 := by
  have hlen := geodesicLength_eq_one_of_deletionDist_eq_zero h hd
  rw [geodesicLength_def, hd, zero_add] at hlen
  exact hlen

/-- If `deletionDist H H' = 0` for consecutive highly composite numbers `H < H'`, then
`betaGeo H H' = 1`. -/
theorem betaGeo_eq_one_of_deletionDist_eq_zero {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 0) :
    betaGeo H H' = 1 := by
  have hdvd : H ∣ H' := (deletionDist_eq_zero_iff h.pos_left h.pos_right).mp hd
  have hlow := h.card_divisors_gcd_div_le_betaGeo
  have hdH_ne : (H.divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩).ne'
  rw [Nat.gcd_eq_left hdvd, div_self hdH_ne] at hlow
  exact le_antisymm h.betaGeo_le_one hlow

/-- Exact zero-deletion transition structure and capacity: when `deletionDist H H' = 0`, the
transition consists of a single prime insertion and has normalized geodesic capacity `1`. -/
theorem zero_deletion_capacity {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 0) :
    insertionDist H H' = 1 ∧ geodesicLength H H' = 1 ∧
      (∃ p : ℕ, p.Prime ∧ H' = H * p) ∧ betaGeo H H' = 1 :=
  ⟨insertionDist_eq_one_of_deletionDist_eq_zero h hd,
    geodesicLength_eq_one_of_deletionDist_eq_zero h hd,
    exists_prime_mul_of_deletionDist_eq_zero h hd,
    betaGeo_eq_one_of_deletionDist_eq_zero h hd⟩

/-- Whenever `deletionDist m n = 1`, there is a unique prime `p` with
`n.factorization p < m.factorization p`. -/
theorem existsUnique_of_deletionDist_eq_one {m n : ℕ} (hd : deletionDist m n = 1) :
    ∃! p : ℕ, p.Prime ∧ n.factorization p < m.factorization p := by
  set S := m.primeFactors.filter (fun p ↦ n.factorization p < m.factorization p)
  have hne : S.Nonempty := filter_factorization_lt_nonempty_of_deletionDist_pos (by omega)
  obtain ⟨p, hpS⟩ := hne
  have hp_lt : n.factorization p < m.factorization p := (Finset.mem_filter.mp hpS).2
  have hp_prime : p.Prime := prime_of_factorization_lt hp_lt
  refine ⟨p, ⟨hp_prime, hp_lt⟩, fun q ⟨_, hq_lt⟩ ↦ ?_⟩
  have hm_ne : m ≠ 0 := fun hm0 ↦ by simp [hm0] at hp_lt
  have hq_mem_pf : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq_mem_pf, hq_lt⟩
  by_contra hqp
  have hpair : {p, q} ⊆ S := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrq
    · exact hpS
    · exact (Finset.mem_singleton.mp hrq) ▸ hqS
  have hsum_ge : 2 ≤ ∑ r ∈ S, (m.factorization r - n.factorization r) := by
    calc
      2 = (1 : ℕ) + 1 := rfl
      _ ≤ (m.factorization p - n.factorization p) + (m.factorization q - n.factorization q) := by
        omega
      _ = ∑ r ∈ ({p, q} : Finset ℕ), (m.factorization r - n.factorization r) := by
        rw [Finset.sum_pair (Ne.symm hqp), add_comm]
      _ ≤ ∑ r ∈ S, (m.factorization r - n.factorization r) :=
        Finset.sum_le_sum_of_subset hpair
  rw [← deletionDist_eq_sum_filter, hd] at hsum_ge
  omega

private lemma filter_eq_singleton_of_deletionDist_eq_one {m n p : ℕ}
    (hd : deletionDist m n = 1) (hp : n.factorization p < m.factorization p) :
    m.primeFactors.filter (fun q ↦ n.factorization q < m.factorization q) = {p} := by
  obtain ⟨p₀, _, hp₀_uniq⟩ := existsUnique_of_deletionDist_eq_one hd
  have hpp₀ : p = p₀ := hp₀_uniq p ⟨prime_of_factorization_lt hp, hp⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨_, hq_lt⟩ ↦ (hp₀_uniq q ⟨prime_of_factorization_lt hq_lt, hq_lt⟩).trans hpp₀.symm,
    fun hqp ↦ ?_⟩
  subst hqp
  refine ⟨?_, hp⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

/-- Whenever `deletionDist m n = 1` and `n.factorization p < m.factorization p`, the exponent drop
at `p` is exactly `1`: `m.factorization p = n.factorization p + 1`. -/
theorem factorization_eq_succ_of_deletionDist_eq_one {m n p : ℕ}
    (hd : deletionDist m n = 1) (hp : n.factorization p < m.factorization p) :
    m.factorization p = n.factorization p + 1 := by
  have hsum := deletionDist_eq_sum_filter m n
  rw [hd, filter_eq_singleton_of_deletionDist_eq_one hd hp, Finset.sum_singleton] at hsum
  omega

/-- Exact normalized geodesic capacity for a single-deletion transition (`deletionDist H H' = 1`):
for the unique decreasing prime `p` with `a = H.factorization p = H'.factorization p + 1`,
`betaGeo H H' = a / (a + 1)`. -/
theorem betaGeo_eq_of_deletionDist_eq_one {H H' p : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 1)
    (hp : H'.factorization p < H.factorization p) :
    betaGeo H H' = (H.factorization p : ℚ) / (H.factorization p + 1 : ℚ) := by
  have hap : H.factorization p = H'.factorization p + 1 :=
    factorization_eq_succ_of_deletionDist_eq_one hd hp
  have hnum : (H.factorization p : ℚ) = (H'.factorization p + 1 : ℚ) := by
    rw [hap]; push_cast; rfl
  have hden : (H.factorization p + 1 : ℚ) = (H'.factorization p + 2 : ℚ) := by
    rw [hap]; push_cast; ring
  have hupper := betaGeo_le_of_factorization_lt h hp
  rw [← hden, ← hnum] at hupper
  have hlow := h.card_divisors_gcd_div_le_betaGeo
  rw [card_divisors_gcd_div_eq_prod h.pos_left h.pos_right,
    filter_eq_singleton_of_deletionDist_eq_one hd hp, Finset.prod_singleton, ← hnum] at hlow
  exact le_antisymm hupper hlow

/-- Every single-deletion transition (`deletionDist H H' = 1`) between consecutive highly composite
numbers satisfies `1 / 2 ≤ betaGeo H H'`. -/
theorem one_half_le_betaGeo_of_deletionDist_eq_one {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 1) :
    (1 / 2 : ℚ) ≤ betaGeo H H' := by
  obtain ⟨p, ⟨_, hp_lt⟩, _⟩ := existsUnique_of_deletionDist_eq_one hd
  rw [betaGeo_eq_of_deletionDist_eq_one h hd hp_lt]
  have ha_pos : 1 ≤ H.factorization p := by omega
  have hden_pos : (0 : ℚ) < (H.factorization p + 1 : ℚ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hden_pos]
  have ha_cast : (1 : ℚ) ≤ (H.factorization p : ℚ) := by exact_mod_cast ha_pos
  linarith

/-- Complete exact capacity characterization for `deletionDist H H' = 1`: there is a unique
decreasing prime `p`, its exponent drops from `a = H.factorization p` to `a - 1`, and
`betaGeo H H' = a / (a + 1) ≥ 1 / 2`. -/
theorem one_deletion_capacity {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 1) :
    (∃! p : ℕ, p.Prime ∧ H'.factorization p < H.factorization p) ∧
      ∀ p : ℕ, H'.factorization p < H.factorization p →
        H.factorization p = H'.factorization p + 1 ∧
          betaGeo H H' = (H.factorization p : ℚ) / (H.factorization p + 1 : ℚ) ∧
          (1 / 2 : ℚ) ≤ betaGeo H H' :=
  ⟨existsUnique_of_deletionDist_eq_one hd, fun p hp ↦
    ⟨factorization_eq_succ_of_deletionDist_eq_one (p := p) hd hp,
      betaGeo_eq_of_deletionDist_eq_one (p := p) h hd hp,
      one_half_le_betaGeo_of_deletionDist_eq_one h hd⟩⟩

/-- Combined half-barrier corollary for all transitions with `deletionDist H H' ≤ 1`. -/
theorem one_half_le_betaGeo_of_deletionDist_le_one {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' ≤ 1) :
    (1 / 2 : ℚ) ≤ betaGeo H H' := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hd0 | hd1
  · rw [betaGeo_eq_one_of_deletionDist_eq_zero h hd0]; norm_num
  · exact one_half_le_betaGeo_of_deletionDist_eq_one h hd1

/-! ### Consecutive-Record Predecessor Barrier -/

/-- Every proper divisor `M ∈ H'.properDivisors` of the successor record `H'` has at most
`H.divisors.card` divisors. -/
theorem IsConsecutiveHCN.card_divisors_le_of_mem_properDivisors {H H' M : ℕ}
    (h : IsConsecutiveHCN H H') (hM : M ∈ H'.properDivisors) :
    M.divisors.card ≤ H.divisors.card :=
  h.card_divisors_le_of_lt (Nat.mem_properDivisors.mp hM).2

/-- Every proper divisor `M ∣ H'` with `M ≠ H'` has at most `H.divisors.card` divisors. -/
theorem IsConsecutiveHCN.card_divisors_le_of_dvd_of_ne {H H' M : ℕ}
    (h : IsConsecutiveHCN H H') (hdvd : M ∣ H') (hne : M ≠ H') :
    M.divisors.card ≤ H.divisors.card :=
  h.card_divisors_le_of_lt (lt_of_le_of_ne (Nat.le_of_dvd h.pos_right hdvd) hne)

/-- Consecutive-record divisor jump ratio $J = d(H') / d(H)$. -/
def recordJump (H H' : ℕ) : ℚ := (H'.divisors.card : ℚ) / (H.divisors.card : ℚ)

/-- Definitional unfolding of `recordJump`. -/
theorem recordJump_def (H H' : ℕ) :
    recordJump H H' = (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) := rfl

/-- Evaluation simp lemma for `recordJump`. -/
@[simp, grind =] theorem recordJump_apply (H H' : ℕ) :
    recordJump H H' = (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) := rfl

/-- For consecutive highly composite numbers `H < H'`, `1 < recordJump H H'`. -/
theorem IsConsecutiveHCN.one_lt_recordJump {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    1 < recordJump H H' := by
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  rw [recordJump_def, one_lt_div hdH_pos]
  exact_mod_cast h.card_divisors_lt

/-- Positivity `0 < recordJump H H'` for consecutive highly composite numbers `H < H'`. -/
theorem IsConsecutiveHCN.recordJump_pos {H H' : ℕ} (h : IsConsecutiveHCN H H') :
    0 < recordJump H H' :=
  zero_lt_one.trans h.one_lt_recordJump

/-- Predecessor barrier bound on the divisor jump: for every prime `p ∣ H'`,
`recordJump H H' ≤ (H'.factorization p + 1) / H'.factorization p`. -/
theorem IsConsecutiveHCN.recordJump_le_of_prime_dvd {H H' p : ℕ}
    (h : IsConsecutiveHCN H H') (hp : p.Prime) (hdvd : p ∣ H') :
    recordJump H H' ≤ (H'.factorization p + 1 : ℚ) / (H'.factorization p : ℚ) := by
  have hbp_pos : 1 ≤ H'.factorization p :=
    (hp.dvd_iff_one_le_factorization h.ne_zero_right).mp hdvd
  set M := H' / p
  have hMp : M * p = H' := Nat.div_mul_cancel hdvd
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ h.ne_zero_right (by rw [← hMp, h0, zero_mul])
  have hM_lt : M < H' := by
    rw [← hMp]
    exact lt_mul_of_one_lt_right hM_pos hp.one_lt
  have hM_prop : M ∈ H'.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨p, hMp.symm⟩, hM_lt⟩
  have hdM_le : M.divisors.card ≤ H.divisors.card :=
    h.card_divisors_le_of_mem_properDivisors hM_prop
  have hH'_f : H'.factorization p = M.factorization p + 1 := by
    rw [← hMp, Nat.factorization_mul hM_pos.ne' hp.ne_zero, hp.factorization, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same]
  have hmul := card_divisors_mul_prime hM_pos.ne' hp
  rw [hMp] at hmul
  have hnat : H'.divisors.card * H'.factorization p ≤
      H.divisors.card * (H'.factorization p + 1) := by
    calc
      H'.divisors.card * H'.factorization p
          = H'.divisors.card * (M.factorization p + 1) := by rw [hH'_f]
      _ = M.divisors.card * (M.factorization p + 2) := hmul
      _ = M.divisors.card * (H'.factorization p + 1) := by rw [hH'_f]
      _ ≤ H.divisors.card * (H'.factorization p + 1) := Nat.mul_le_mul_right _ hdM_le
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  have hbp_qpos : (0 : ℚ) < (H'.factorization p : ℚ) := by exact_mod_cast hbp_pos
  rw [recordJump_def, div_le_div_iff₀ hdH_pos hbp_qpos, mul_comm (_ + 1 : ℚ)]
  exact_mod_cast hnat

/-- Variant of `recordJump_le_of_prime_dvd` for `p ∈ H'.primeFactors`. -/
theorem IsConsecutiveHCN.recordJump_le_of_mem_primeFactors {H H' p : ℕ}
    (h : IsConsecutiveHCN H H') (hp : p ∈ H'.primeFactors) :
    recordJump H H' ≤ (H'.factorization p + 1 : ℚ) / (H'.factorization p : ℚ) :=
  h.recordJump_le_of_prime_dvd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- Every required insertion layer `j` (`H.factorization p < j ≤ H'.factorization p`) at a prime `p`
has divisor multiplier `(j + 1) / j` at least `recordJump H H'`. -/
theorem IsConsecutiveHCN.recordJump_le_of_insertion_layer {H H' p j : ℕ}
    (h : IsConsecutiveHCN H H') (hp : p.Prime)
    (hj_gt : H.factorization p < j) (hj_le : j ≤ H'.factorization p) :
    recordJump H H' ≤ (j + 1 : ℚ) / (j : ℚ) := by
  have hj_pos : 1 ≤ j := by omega
  have hbp_pos : 1 ≤ H'.factorization p := hj_pos.trans hj_le
  have hdvd : p ∣ H' := (hp.dvd_iff_one_le_factorization h.ne_zero_right).mpr hbp_pos
  refine (h.recordJump_le_of_prime_dvd hp hdvd).trans ?_
  have hj_qpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj_pos
  have hbp_qpos : (0 : ℚ) < (H'.factorization p : ℚ) := by exact_mod_cast hbp_pos
  rw [div_le_div_iff₀ hbp_qpos hj_qpos]
  have hj_le_q : (j : ℚ) ≤ (H'.factorization p : ℚ) := by exact_mod_cast hj_le
  nlinarith

/-! ### Benchmark Witnesses -/

/-- Zero-deletion benchmark on the consecutive highly composite transition `1 → 2`:
`betaGeo 1 2 = 1`. -/
theorem betaGeo_one_two : betaGeo 1 2 = 1 :=
  betaGeo_eq_one_of_deletionDist_eq_zero isConsecutiveHCN_one_two
    ((deletionDist_eq_zero_iff Nat.zero_lt_one Nat.zero_lt_two).mpr (one_dvd 2))

/-- Single-deletion benchmark on the consecutive highly composite transition `4 → 6`
(`2^2 → 2^1 * 3^1`): `betaGeo 4 6 = 2 / 3`. -/
theorem betaGeo_four_six : betaGeo 4 6 = 2 / 3 := by
  have hd : deletionDist 4 6 = 1 := by
    rw [← primeFactorsList_div_gcd_length (by norm_num) (by norm_num),
      show 4 / Nat.gcd 4 6 = 2 by decide, Nat.primeFactorsList_prime Nat.prime_two]
    rfl
  have h4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  have h6 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have hlt : (6 : ℕ).factorization 2 < (4 : ℕ).factorization 2 := by omega
  rw [betaGeo_eq_of_deletionDist_eq_one isConsecutiveHCN_four_six hd hlt, h4]
  norm_num

end Papers.arxiv_2608_17045
