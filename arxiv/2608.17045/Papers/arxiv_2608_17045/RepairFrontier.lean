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

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2608_17045.TwoDeletion

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Auxiliary Repair-Floor and Prime-Exponent Frontier Certificates

This module formalizes the restricted repair floor, the competitive-repair crossing principle,
prime-exponent frontiers, the no-crossing plateau endpoint lemma, the plateau-frontier catalyst
walk, the frontier-pinning inequality, and the four explicit second-layer frontier bounds from
Appendix C of Marco Mantovanelli, *Prime-Exponent Transition
Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers* (`arXiv:2608.17045`),
under standard Lean axioms.

## Main declarations

- **Restricted repair floors and competitive-repair crossing**:
  `repairFloor`, `repairFloor_def`, `repairFloor_le_of_mem`, `repairFloor_eq_top_iff`,
  `exists_repairFloor_eq`, `leftRepairFloor`, `leftRepairFloor_def`, `leftRepairFloor_le_of_mem`,
  `competitive_repair_crossing`.
- **Prime-exponent frontiers and next prime**:
  `primeFrontier`, `primeFrontier_def`, `prime_primeFrontier`, `factorization_primeFrontier_lt`,
  `primeFrontier_le_of_factorization_lt`, `le_factorization_of_lt_primeFrontier`,
  `primeFrontier_eq_iff`, `nextPrime`, `nextPrime_def`, `prime_nextPrime`, `lt_nextPrime`,
  `nextPrime_le_of_lt`, `nextPrime_eq_iff`.
- **No-crossing plateau endpoint and catalyst walk**:
  `no_crossing_plateau_endpoint`, `frontierCatalystWalk`, `frontierCatalystWalk_def`,
  `plateau_frontier_catalyst`.
- **Frontier-pinning inequality and explicit second-layer frontier bounds**:
  `frontier_pinning`, `primeFrontier_two_le_13`, `primeFrontier_two_le_23_of_8_4_3`,
  `primeFrontier_two_le_23_of_7_5_3`, `primeFrontier_two_le_29_of_8_5_3`,
  `second_layer_frontier_bounds`.

## Source correspondence

Appendix C of
`hcn_transition_geometry.tex`:
- `\label{def:repair-floor}`, `\label{eq:left-repair-floor}`:
  `repairFloor`, `leftRepairFloor`.
- `\label{thm:competitive-repair}`, `\label{eq:competitive-repair-condition}`:
  `competitive_repair_crossing`.
- `\label{def:frontier}`, `\label{eq:frontier-definition}`:
  `primeFrontier`, `prime_primeFrontier`, `factorization_primeFrontier_lt`,
  `le_factorization_of_lt_primeFrontier`.
- `\label{lem:plateau-endpoint}`, `\label{eq:plateau-endpoint}`:
  `nextPrime`, `no_crossing_plateau_endpoint`.
- `\label{prop:frontier-catalyst}`, `\label{eq:frontier-catalyst-walk}`:
  `frontierCatalystWalk`, `plateau_frontier_catalyst`.
- `\label{thm:frontier-pinning}`,
  `\label{eq:frontier-pinning-conclusion}`: `frontier_pinning`.
- `\label{cor:q2-bounds}`, `\label{eq:q2-bounds}`:
  `primeFrontier_two_le_13`, `primeFrontier_two_le_23_of_8_4_3`,
  `primeFrontier_two_le_23_of_7_5_3`, `primeFrontier_two_le_29_of_8_5_3`,
  `second_layer_frontier_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Restricted Repair Floors -/

/-- The restricted repair floor $\mathfrak{L}_{H,g}(\mathcal{P})$ in `ℕ∞`: the least positive
integer `Q` supported on `P` such that `(g * Q).divisors.card > H.divisors.card`, or `⊤` if no
such `Q` exists. -/
noncomputable def repairFloor (H g : ℕ) (P : Set ℕ) : ℕ∞ :=
  sInf (((↑) : ℕ → ℕ∞) '' {Q : ℕ | 0 < Q ∧ (Q.primeFactors : Set ℕ) ⊆ P ∧
    H.divisors.card < (g * Q).divisors.card})

/-- Definitional equation for `repairFloor`. -/
theorem repairFloor_def (H g : ℕ) (P : Set ℕ) :
    repairFloor H g P = sInf (((↑) : ℕ → ℕ∞) '' {Q : ℕ | 0 < Q ∧ (Q.primeFactors : Set ℕ) ⊆ P ∧
      H.divisors.card < (g * Q).divisors.card}) := rfl

/-- Any admissible repair packet `Q` gives an upper bound on `repairFloor H g P`. -/
theorem repairFloor_le_of_mem {H g Q : ℕ} {P : Set ℕ} (hQ : 0 < Q)
    (hP : (Q.primeFactors : Set ℕ) ⊆ P) (hd : H.divisors.card < (g * Q).divisors.card) :
    repairFloor H g P ≤ (Q : ℕ∞) := by
  rw [repairFloor_def]
  exact sInf_le ⟨Q, ⟨hQ, hP, hd⟩, rfl⟩

/-- `repairFloor H g P = ⊤` if and only if no positive integer supported on `P` strictly beats
`H.divisors.card` after multiplying by `g`. -/
theorem repairFloor_eq_top_iff {H g : ℕ} {P : Set ℕ} :
    repairFloor H g P = (⊤ : ℕ∞) ↔
      ∀ Q : ℕ, 0 < Q → (Q.primeFactors : Set ℕ) ⊆ P →
        (g * Q).divisors.card ≤ H.divisors.card := by
  rw [repairFloor_def, sInf_eq_top]
  constructor
  · intro h Q hQ hP
    by_contra! hgt
    exact ENat.natCast_ne_top Q (h (Q : ℕ∞) ⟨Q, ⟨hQ, hP, hgt⟩, rfl⟩)
  · rintro h _ ⟨Q, ⟨hQ, hP, hgt⟩, rfl⟩
    exact ((h Q hQ hP).not_gt hgt).elim

/-- Whenever the admissible repair set is nonempty, `repairFloor H g P` is attained by a minimum
admissible packet `Q`. -/
theorem exists_repairFloor_eq {H g : ℕ} {P : Set ℕ}
    (hne : ∃ Q : ℕ, 0 < Q ∧ (Q.primeFactors : Set ℕ) ⊆ P ∧
      H.divisors.card < (g * Q).divisors.card) :
    ∃ Q : ℕ, 0 < Q ∧ (Q.primeFactors : Set ℕ) ⊆ P ∧
      H.divisors.card < (g * Q).divisors.card ∧ repairFloor H g P = (Q : ℕ∞) := by
  classical
  let S : Set ℕ := {Q : ℕ | 0 < Q ∧ (Q.primeFactors : Set ℕ) ⊆ P ∧
    H.divisors.card < (g * Q).divisors.card}
  have hS : S.Nonempty := hne
  let Q₀ := Nat.find hS
  have hQ₀ : Q₀ ∈ S := Nat.find_spec hS
  refine ⟨Q₀, hQ₀.1, hQ₀.2.1, hQ₀.2.2, ?_⟩
  apply le_antisymm
  · exact repairFloor_le_of_mem hQ₀.1 hQ₀.2.1 hQ₀.2.2
  · rw [repairFloor_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact Nat.cast_le.mpr (Nat.find_min' hS hQ)

/-- The left repair floor
$\mathfrak{L}_{<t}(H; g) := \mathfrak{L}_{H,g}(\{q\text{ prime} : q < t\})$. -/
noncomputable def leftRepairFloor (H g t : ℕ) : ℕ∞ :=
  repairFloor H g {q : ℕ | q.Prime ∧ q < t}

/-- Definitional equation for `leftRepairFloor`. -/
theorem leftRepairFloor_def (H g t : ℕ) :
    leftRepairFloor H g t = repairFloor H g {q : ℕ | q.Prime ∧ q < t} := rfl

/-- Any admissible packet supported on primes `< t` bounds `leftRepairFloor H g t` from above. -/
theorem leftRepairFloor_le_of_mem {H g t Q : ℕ} (hQ : 0 < Q)
    (hsupp : ∀ q ∈ Q.primeFactors, q < t) (hd : H.divisors.card < (g * Q).divisors.card) :
    leftRepairFloor H g t ≤ (Q : ℕ∞) :=
  repairFloor_le_of_mem hQ (fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq, hsupp q hq⟩) hd

/-! ### Competitive-Repair Crossing Principle -/

/-- Competitive-repair crossing principle: for consecutive highly composite numbers `H < H'` with
`g = gcd(H, H')` and threshold `t`, if some integer `D` satisfies `d(g * D) > d(H)` and
`(D : ℕ∞) < leftRepairFloor H g t`, then `H'` must contain a target insertion at some prime
`q ≥ t`. -/
theorem competitive_repair_crossing {H H' t D : ℕ} (h : IsConsecutiveHCN H H')
    (hD_div : H.divisors.card < (Nat.gcd H H' * D).divisors.card)
    (hD_lt : (D : ℕ∞) < leftRepairFloor H (Nat.gcd H H') t) :
    ∃ q : ℕ, q.Prime ∧ t ≤ q ∧ H.factorization q < H'.factorization q := by
  let g := Nat.gcd H H'
  let C := H' / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hH'_eq : g * C = H' := Nat.mul_div_cancel' (Nat.gcd_dvd_right H H')
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hH'_eq
    exact h.ne_zero_right hH'_eq.symm
  by_contra hno
  push Not at hno
  have hsupp : ∀ q ∈ C.primeFactors, q < t := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ C := Nat.dvd_of_mem_primeFactors hq
    have hq_ins : H.factorization q < H'.factorization q :=
      (prime_dvd_div_gcd_iff_factorization_lt h.pos_left h.pos_right hq_prime).mp hq_dvd
    by_contra! htq
    exact (hno q hq_prime htq).not_gt hq_ins
  have hL_le : leftRepairFloor H g t ≤ (C : ℕ∞) :=
    leftRepairFloor_le_of_mem hC_pos hsupp (by rw [hH'_eq]; exact h.card_divisors_lt)
  have hDC_enat : (D : ℕ∞) < (C : ℕ∞) := lt_of_lt_of_le hD_lt hL_le
  have hDC : D < C := Nat.cast_lt.mp hDC_enat
  have hgD_lt : g * D < H' := by
    rw [← hH'_eq]
    exact Nat.mul_lt_mul_of_pos_left hDC hg_pos
  have hH'_le : H' ≤ g * D := h.le_of_card_divisors_gt hD_div
  omega

/-! ### Prime-Exponent Frontiers and Next Prime -/

/-- The `j`-th prime-exponent frontier $q_j(H) := \min\{q \text{ prime} : v_q(H) < j\}$. -/
noncomputable def primeFrontier (H j : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ H.factorization q < j}

/-- Definitional equation for `primeFrontier`. -/
theorem primeFrontier_def (H j : ℕ) :
    primeFrontier H j = sInf {q : ℕ | q.Prime ∧ H.factorization q < j} := rfl

/-- For `j ≥ 1`, the set of primes whose exponent in `H` is strictly below `j` is nonempty. -/
theorem primeFrontier_set_nonempty (H : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    {q : ℕ | q.Prime ∧ H.factorization q < j}.Nonempty := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (H + 1)
  refine ⟨q, hq_prime, ?_⟩
  rcases eq_or_ne H 0 with rfl | hH0
  · rw [Nat.factorization_zero, Finsupp.zero_apply]; omega
  · have hnot_dvd : ¬ q ∣ H := fun hdvd ↦
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hH0) hdvd) (by omega)
    rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]; omega

/-- For `j ≥ 1`, `primeFrontier H j` is prime. -/
theorem prime_primeFrontier (H : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (primeFrontier H j).Prime :=
  (Nat.sInf_mem (primeFrontier_set_nonempty H hj)).1

/-- For `j ≥ 1`, `primeFrontier H j` has exponent strictly below `j` in `H`. -/
theorem factorization_primeFrontier_lt (H : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    H.factorization (primeFrontier H j) < j :=
  (Nat.sInf_mem (primeFrontier_set_nonempty H hj)).2

/-- Any prime `q` with `H.factorization q < j` is at least `primeFrontier H j`. -/
theorem primeFrontier_le_of_factorization_lt {H j q : ℕ} (hq : q.Prime)
    (hqa : H.factorization q < j) : primeFrontier H j ≤ q :=
  Nat.sInf_le ⟨hq, hqa⟩

/-- Every prime strictly below `primeFrontier H j` has exponent at least `j` in `H`. -/
theorem le_factorization_of_lt_primeFrontier {H j q : ℕ} (hq : q.Prime)
    (hqf : q < primeFrontier H j) : j ≤ H.factorization q := by
  by_contra! hlt
  exact (primeFrontier_le_of_factorization_lt hq hlt).not_gt hqf

/-- Exact characterization of `primeFrontier H j = q` for `j ≥ 1`. -/
theorem primeFrontier_eq_iff {H j q : ℕ} (hj : 1 ≤ j) :
    primeFrontier H j = q ↔
      q.Prime ∧ H.factorization q < j ∧ ∀ p : ℕ, p.Prime → p < q → j ≤ H.factorization p := by
  constructor
  · rintro rfl
    exact ⟨prime_primeFrontier H hj, factorization_primeFrontier_lt H hj,
      fun _ hp hlt ↦ le_factorization_of_lt_primeFrontier hp hlt⟩
  · rintro ⟨hq, hqa, hbelow⟩
    apply le_antisymm
    · exact primeFrontier_le_of_factorization_lt hq hqa
    · by_contra! hlt
      have hge := hbelow (primeFrontier H j) (prime_primeFrontier H hj) hlt
      exact (factorization_primeFrontier_lt H hj).not_ge hge

/-- The least prime strictly greater than `t`, denoted $t^+$ in the source. -/
noncomputable def nextPrime (t : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ t < q}

/-- Definitional equation for `nextPrime`. -/
theorem nextPrime_def (t : ℕ) :
    nextPrime t = sInf {q : ℕ | q.Prime ∧ t < q} := rfl

private lemma nextPrime_set_nonempty (t : ℕ) : {q : ℕ | q.Prime ∧ t < q}.Nonempty := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (t + 1)
  exact ⟨q, hq_prime, by omega⟩

/-- `nextPrime t` is always prime. -/
theorem prime_nextPrime (t : ℕ) : (nextPrime t).Prime :=
  (Nat.sInf_mem (nextPrime_set_nonempty t)).1

/-- `nextPrime t` is strictly greater than `t`. -/
theorem lt_nextPrime (t : ℕ) : t < nextPrime t :=
  (Nat.sInf_mem (nextPrime_set_nonempty t)).2

/-- Any prime `q > t` is at least `nextPrime t`. -/
theorem nextPrime_le_of_lt {t q : ℕ} (hq : q.Prime) (htq : t < q) : nextPrime t ≤ q :=
  Nat.sInf_le ⟨hq, htq⟩

/-- No prime lies strictly between `t` and `nextPrime t`. -/
theorem le_of_prime_of_lt_nextPrime {t p : ℕ} (hp : p.Prime) (hp_lt : p < nextPrime t) :
    p ≤ t := by
  by_contra! hgt
  exact (nextPrime_le_of_lt hp hgt).not_gt hp_lt

/-- Exact characterization of `nextPrime t = q`. -/
theorem nextPrime_eq_iff {t q : ℕ} :
    nextPrime t = q ↔ q.Prime ∧ t < q ∧ ∀ p : ℕ, p.Prime → t < p → q ≤ p := by
  constructor
  · rintro rfl
    exact ⟨prime_nextPrime t, lt_nextPrime t, fun _ hp hlt ↦ nextPrime_le_of_lt hp hlt⟩
  · rintro ⟨hq, htq, hmin⟩
    exact le_antisymm (nextPrime_le_of_lt hq htq) (hmin (nextPrime t) (prime_nextPrime t)
      (lt_nextPrime t))

/-! ### No-Crossing Plateau Endpoint and Plateau-Frontier Catalyst -/

/-- No-crossing plateau endpoint: in a consecutive highly composite two-deletion support-loss
transition `H = gcd(H, H') * P * t` removing support prime `P` (`v_P(H) = 1`) and one layer at
`t` (`A = v_t(H) ≥ 2`), if no target insertion occurs at any prime `q ≥ t`, then
`primeFrontier H A = nextPrime t`. -/
theorem no_crossing_plateau_endpoint {H H' P t : ℕ} (h : IsConsecutiveHCN H H')
    (hP : P.Prime) (ht : t.Prime) (hH : H = Nat.gcd H H' * P * t)
    (hP_one : H.factorization P = 1) (ht_ge : 2 ≤ H.factorization t)
    (hnocross : ∀ q : ℕ, q.Prime → t ≤ q → H'.factorization q ≤ H.factorization q) :
    primeFrontier H (H.factorization t) = nextPrime t := by
  set A := H.factorization t
  have hPt_ne : P ≠ t := by intro heq; subst heq; omega
  have htP_lt : t < P := by
    by_contra! hle
    have hP_lt_t : P < t := lt_of_le_of_ne hle hPt_ne
    have hmono := factorization_le_of_isHighlyComposite h.left hP ht hP_lt_t
    omega
  have hfac := factorization_of_eq_gcd_mul_prime_mul_prime h.pos_left h.pos_right hP ht hH
  have hbt : H'.factorization t = A - 1 := by
    have := (hfac.1 hPt_ne).2
    omega
  rw [primeFrontier_eq_iff (by omega : 1 ≤ A)]
  refine ⟨prime_nextPrime t, ?_, fun p hp hp_lt ↦ ?_⟩
  · have hq_prime : (nextPrime t).Prime := prime_nextPrime t
    have hq_le_P : nextPrime t ≤ P := nextPrime_le_of_lt hP htP_lt
    rcases eq_or_lt_of_le hq_le_P with hqP | hq_lt_P
    · rw [hqP, hP_one]; omega
    · have hq_ne_P : nextPrime t ≠ P := hq_lt_P.ne
      have hq_ne_t : nextPrime t ≠ t := (lt_nextPrime t).ne'
      have hle_inc : H.factorization (nextPrime t) ≤ H'.factorization (nextPrime t) :=
        hfac.2.2 (nextPrime t) hq_ne_P hq_ne_t
      have hle_dec : H'.factorization (nextPrime t) ≤ H.factorization (nextPrime t) :=
        hnocross (nextPrime t) hq_prime (lt_nextPrime t).le
      have hmono' : H'.factorization (nextPrime t) ≤ H'.factorization t :=
        factorization_le_of_isHighlyComposite h.right ht hq_prime (lt_nextPrime t)
      omega
  · have hp_le_t : p ≤ t := le_of_prime_of_lt_nextPrime hp hp_lt
    rcases eq_or_lt_of_le hp_le_t with rfl | hp_lt_t
    · exact le_rfl
    · exact factorization_le_of_isHighlyComposite h.left hp ht hp_lt_t

/-- The three-step plateau-frontier catalyst walk $H \to H/P \to Hq/P \to Hq/(Pt)$. -/
def frontierCatalystWalk (H P t q : ℕ) : List ℕ :=
  [H, H / P, H * q / P, H * q / (P * t)]

/-- Definitional equation for `frontierCatalystWalk`. -/
theorem frontierCatalystWalk_def (H P t q : ℕ) :
    frontierCatalystWalk H P t q = [H, H / P, H * q / P, H * q / (P * t)] := rfl

/-- Plateau-frontier catalyst: under the hypotheses of `no_crossing_plateau_endpoint`, with
`q = primeFrontier H (H.factorization t) = nextPrime t`, the three-step prime-step walk
`[H, H / P, H * q / P, H * q / (P * t)]` never exceeds `H` and never has fewer than
`H.divisors.card / 2` divisors. -/
theorem plateau_frontier_catalyst {H H' P t : ℕ} (h : IsConsecutiveHCN H H')
    (hP : P.Prime) (ht : t.Prime) (hH : H = Nat.gcd H H' * P * t)
    (hP_one : H.factorization P = 1) (ht_ge : 2 ≤ H.factorization t)
    (hnocross : ∀ q : ℕ, q.Prime → t ≤ q → H'.factorization q ≤ H.factorization q) :
    let q := primeFrontier H (H.factorization t)
    let γ := frontierCatalystWalk H P t q
    q = nextPrime t ∧ γ.IsChain IsPrimeStep ∧
      ∀ z ∈ γ, z ≤ H ∧ (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ) := by
  set A := H.factorization t
  set q := primeFrontier H A
  have hq_eq : q = nextPrime t :=
    no_crossing_plateau_endpoint h hP ht hH hP_one ht_ge hnocross
  have hq_prime : q.Prime := hq_eq ▸ prime_nextPrime t
  have hPt_ne : P ≠ t := by intro heq; subst heq; omega
  have htP_lt : t < P := by
    by_contra! hle
    have hP_lt_t : P < t := lt_of_le_of_ne hle hPt_ne
    have hmono := factorization_le_of_isHighlyComposite h.left hP ht hP_lt_t
    omega
  have hq_le_P : q ≤ P := hq_eq ▸ nextPrime_le_of_lt hP htP_lt
  have ht_lt_q : t < q := hq_eq ▸ lt_nextPrime t
  have hq_ne_t : q ≠ t := ht_lt_q.ne'
  set g := Nat.gcd H H'
  have hHg : H = g * P * t := hH
  have hP_dvd : P ∣ H := ⟨g * t, by rw [hHg]; ring⟩
  have hPt_dvd : P * t ∣ H := ⟨g, by rw [hHg]; ring⟩
  set v₁ := H / P
  have hv₁_mul : v₁ * P = H := Nat.div_mul_cancel hP_dvd
  have hv₁_pos : 0 < v₁ :=
    Nat.pos_of_ne_zero fun h0 ↦ h.ne_zero_left (by rw [← hv₁_mul, h0, zero_mul])
  set v₂ := v₁ * q
  have hv₂_eq : H * q / P = v₂ := by
    rw [show H * q = (v₁ * P) * q from by rw [hv₁_mul], mul_right_comm,
      Nat.mul_div_cancel _ hP.pos]
  have hv₂_pos : 0 < v₂ := mul_pos hv₁_pos hq_prime.pos
  have ht_dvd_v₁ : t ∣ v₁ := by
    obtain ⟨m, hm⟩ := hPt_dvd
    refine ⟨m, ?_⟩
    have : v₁ * P = (t * m) * P := by rw [hv₁_mul, hm]; ring
    exact Nat.eq_of_mul_eq_mul_right hP.pos this
  have ht_dvd_v₂ : t ∣ v₂ := dvd_mul_of_dvd_left ht_dvd_v₁ q
  set v₃ := v₂ / t
  have hv₃_mul : v₃ * t = v₂ := Nat.div_mul_cancel ht_dvd_v₂
  have hv₃_eq : H * q / (P * t) = v₃ := by
    rw [← Nat.div_div_eq_div_mul, hv₂_eq]
  have hv₃_pos : 0 < v₃ :=
    Nat.pos_of_ne_zero fun h0 ↦ hv₂_pos.ne' (by rw [← hv₃_mul, h0, zero_mul])
  have hv₁_le : v₁ ≤ H := Nat.div_le_self H P
  have hv₂_le : v₂ ≤ H := (Nat.mul_le_mul_left v₁ hq_le_P).trans_eq hv₁_mul
  have hv₃_le : v₃ ≤ H := (Nat.div_le_self v₂ t).trans hv₂_le
  have hchain : (frontierCatalystWalk H P t q).IsChain IsPrimeStep := by
    rw [frontierCatalystWalk_def, hv₂_eq, hv₃_eq]
    refine List.isChain_cons_cons.mpr ⟨⟨h.pos_left, hv₁_pos, P, hP, Or.inr hv₁_mul.symm⟩, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨⟨hv₁_pos, hv₂_pos, q, hq_prime, Or.inl rfl⟩, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨⟨hv₂_pos, hv₃_pos, t, ht, Or.inr hv₃_mul.symm⟩,
      List.isChain_singleton _⟩
  have hv₁_div : (v₁.divisors.card : ℚ) = (H.divisors.card : ℚ) / 2 := by
    have hr := card_divisors_div_prime_rat h.ne_zero_left hP hP_dvd
    rw [hP_one] at hr
    norm_num at hr
    linarith
  have hv₁_fac_q : v₁.factorization q ≤ A - 1 := by
    have hfq_lt : H.factorization q < A := factorization_primeFrontier_lt H (by omega)
    have hsum := Nat.factorization_mul hv₁_pos.ne' hP.ne_zero
    rw [hv₁_mul] at hsum
    have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f q) hsum
    simp only [Finsupp.coe_add, Pi.add_apply] at hval
    omega
  have hv₂_fac_t : v₂.factorization t = A := by
    have hsum1 := Nat.factorization_mul hv₁_pos.ne' hP.ne_zero
    rw [hv₁_mul, hP.factorization] at hsum1
    have ht_v₁ : v₁.factorization t = A := by
      have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f t) hsum1
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hPt_ne.symm,
        add_zero] at hval
      exact hval.symm
    have hsum2 := Nat.factorization_mul hv₁_pos.ne' hq_prime.ne_zero
    rw [hq_prime.factorization] at hsum2
    have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f t) hsum2
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hq_ne_t.symm,
      add_zero] at hval
    rw [show v₁ * q = v₂ from rfl] at hval
    rw [hval, ht_v₁]
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  have hmul_q : ((A : ℚ) + 1) / (A : ℚ) ≤
      ((v₁.factorization q : ℚ) + 2) / ((v₁.factorization q : ℚ) + 1) := by
    have hA_pos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (by omega : 0 < A)
    rw [div_le_div_iff₀ hA_pos (by positivity)]
    have hle_rat : (v₁.factorization q : ℚ) + 1 ≤ (A : ℚ) := by
      exact_mod_cast (by omega : v₁.factorization q + 1 ≤ A)
    nlinarith
  have hv₂_div : (v₂.divisors.card : ℚ) =
      (H.divisors.card : ℚ) / 2 *
        (((v₁.factorization q : ℚ) + 2) / ((v₁.factorization q : ℚ) + 1)) := by
    rw [show v₂ = v₁ * q from rfl, card_divisors_mul_prime_rat hv₁_pos.ne' hq_prime, hv₁_div]
  have hv₃_div : (v₃.divisors.card : ℚ) =
      (v₂.divisors.card : ℚ) * ((A : ℚ) / ((A : ℚ) + 1)) := by
    have hr := card_divisors_div_prime_rat hv₂_pos.ne' ht ht_dvd_v₂
    rw [hv₂_fac_t] at hr
    exact hr
  have hv₃_ge : (H.divisors.card : ℚ) / 2 ≤ (v₃.divisors.card : ℚ) := by
    have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
    have hA1_ne : (A : ℚ) + 1 ≠ 0 := by positivity
    have hfrac_ge : (1 : ℚ) ≤
        (((v₁.factorization q : ℚ) + 2) / ((v₁.factorization q : ℚ) + 1)) *
          ((A : ℚ) / ((A : ℚ) + 1)) := by
      calc (1 : ℚ) = (((A : ℚ) + 1) / (A : ℚ)) * ((A : ℚ) / ((A : ℚ) + 1)) := by
              field_simp [hA_ne, hA1_ne]
        _ ≤ (((v₁.factorization q : ℚ) + 2) / ((v₁.factorization q : ℚ) + 1)) *
              ((A : ℚ) / ((A : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_right hmul_q (by positivity)
    rw [hv₃_div, hv₂_div, mul_assoc]
    nlinarith
  have hv₂_ge : (H.divisors.card : ℚ) / 2 ≤ (v₂.divisors.card : ℚ) := by
    have h1_le : (1 : ℚ) ≤ ((v₁.factorization q : ℚ) + 2) / ((v₁.factorization q : ℚ) + 1) := by
      rw [one_le_div (by positivity)]; linarith
    rw [hv₂_div]
    nlinarith
  refine ⟨hq_eq, hchain, fun z hz ↦ ?_⟩
  rw [frontierCatalystWalk_def, hv₂_eq, hv₃_eq] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨hv₁_le, hv₁_div.ge⟩
  · exact ⟨hv₂_le, hv₂_ge⟩
  · exact ⟨hv₃_le, hv₃_ge⟩

/-! ### Frontier-Pinning Inequality and Explicit Second-Layer Bounds -/

private lemma coprime_prod_right_of_forall {r : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Coprime r p) : Nat.Coprime r (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q t hqt ih =>
    rw [Finset.prod_insert hqt]
    exact (hs q (Finset.mem_insert_self q t)).mul_right
      (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))

private lemma prod_primes_dvd_of_forall_dvd {n : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r.Prime ∧ r ∣ n) : (∏ r ∈ R, r) ∣ n := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    rw [Finset.prod_insert hrs]
    have hr := hR r (Finset.mem_insert_self r s)
    have hs := ih fun p hp ↦ hR p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime r (∏ p ∈ s, p) :=
      coprime_prod_right_of_forall fun p hp ↦
        (Nat.coprime_primes hr.1 (hR p (Finset.mem_insert_of_mem hp)).1).mpr
          (fun heq ↦ hrs (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd hr.2 hs

private lemma factorization_prod_primes {R : Finset ℕ} (hR : ∀ r ∈ R, r.Prime) (p : ℕ) :
    (∏ r ∈ R, r).factorization p = if p ∈ R then 1 else 0 := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    have hr : r.Prime := hR r (Finset.mem_insert_self r s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hR q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs_prime q hq).ne_zero
    rw [Finset.prod_insert hrs, Nat.factorization_mul hr.ne_zero hs_ne,
      Finsupp.coe_add, Pi.add_apply, hr.factorization, ih hs_prime]
    by_cases hpr : p = r
    · subst hpr
      simp [hrs]
    · simp [hpr, Finsupp.single_eq_of_ne hpr]

private lemma finset_prod_le_prod_rat {ι : Type*} {s : Finset ι} {f g : ι → ℚ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hpt_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hgt) hpt_nn (hfa.trans hga)

/-- Frontier-pinning inequality: let `H` be highly composite and `j ≥ 1`. For any finite set `R`
of primes strictly below `primeFrontier H j` and any packet `U` supported away from `R`, if
`targetGain H U ≥ ((j + 1) / j) ^ R.card`, then `∏ r ∈ R, r ≤ U`. -/
theorem frontier_pinning {H j U : ℕ} {R : Finset ℕ} (hH : H.IsHighlyComposite) (hj : 1 ≤ j)
    (hR : ∀ r ∈ R, r.Prime ∧ r < primeFrontier H j) (hdisj : Disjoint R U.primeFactors)
    (hgain : (((j : ℚ) + 1) / (j : ℚ)) ^ R.card ≤ targetGain H U) :
    ∏ r ∈ R, r ≤ U := by
  have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr (by omega)
  have hU_pos : 0 < U := by
    by_contra! hU0
    have hUeq : U = 0 := Nat.eq_zero_of_le_zero hU0
    subst hUeq
    rw [targetGain_def, mul_zero, Nat.divisors_zero, Finset.card_empty, Nat.cast_zero,
      zero_div] at hgain
    have hpow_pos : (0 : ℚ) < (((j : ℚ) + 1) / (j : ℚ)) ^ R.card := by positivity
    linarith
  have hR_exp : ∀ r ∈ R, j ≤ H.factorization r := fun r hr ↦
    le_factorization_of_lt_primeFrontier (hR r hr).1 (hR r hr).2
  have hR_dvd : ∀ r ∈ R, r.Prime ∧ r ∣ H := fun r hr ↦
    ⟨(hR r hr).1, ((hR r hr).1.dvd_iff_one_le_factorization hH.ne_zero).mpr
      (hj.trans (hR_exp r hr))⟩
  set P_R := ∏ r ∈ R, r
  have hPR_pos : 0 < P_R :=
    Finset.prod_pos fun r hr ↦ (hR r hr).1.pos
  have hPR_dvd : P_R ∣ H := prod_primes_dvd_of_forall_dvd hR_dvd
  set K := H / P_R
  have hK_mul : K * P_R = H := Nat.div_mul_cancel hPR_dvd
  have hK_pos : 0 < K :=
    Nat.pos_of_ne_zero fun h0 ↦ hH.ne_zero (by rw [← hK_mul, h0, zero_mul])
  set M := K * U
  have hM_pos : 0 < M := mul_pos hK_pos hU_pos
  have hM_mul : M * P_R = H * U := by
    calc M * P_R = (K * P_R) * U := by ring
      _ = H * U := by rw [hK_mul]
  have hU_fac_R : ∀ r ∈ R, U.factorization r = 0 := by
    intro r hr
    have hnot : r ∉ U.primeFactors := Finset.disjoint_left.mp hdisj hr
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
  have hM_fac : ∀ p : ℕ, (H * U).factorization p =
      M.factorization p + if p ∈ R then 1 else 0 := by
    intro p
    have hsum := Nat.factorization_mul hM_pos.ne' hPR_pos.ne'
    rw [hM_mul] at hsum
    have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hsum
    simp only [Finsupp.coe_add, Pi.add_apply] at hval
    rw [hval, factorization_prod_primes (fun r hr ↦ (hR r hr).1) p]
  have hHU_fac_R : ∀ r ∈ R, (H * U).factorization r = H.factorization r := by
    intro r hr
    rw [Nat.factorization_mul hH.ne_zero hU_pos.ne', Finsupp.coe_add, Pi.add_apply,
      hU_fac_R r hr, add_zero]
  set S : Finset ℕ := (H * U).primeFactors ∪ R
  have hHU_sub : (H * U).primeFactors ⊆ S := Finset.subset_union_left
  have hM_sub : M.primeFactors ⊆ S := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ H * U := (Nat.dvd_of_mem_primeFactors hp).trans ⟨P_R, hM_mul.symm⟩
    exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd,
      mul_ne_zero hH.ne_zero hU_pos.ne'⟩)
  have hR_sub : R ⊆ S := Finset.subset_union_right
  have hdiv_ratio : (M.divisors.card : ℚ) / ((H * U).divisors.card : ℚ) =
      ∏ r ∈ R, (H.factorization r : ℚ) / ((H.factorization r : ℚ) + 1) := by
    rw [card_divisors_eq_prod_of_subset hM_pos.ne' hM_sub,
      card_divisors_eq_prod_of_subset (mul_ne_zero hH.ne_zero hU_pos.ne') hHU_sub]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_subset hR_sub]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hf := hM_fac r
      simp only [hr, ↓reduceIte] at hf
      rw [hHU_fac_R r hr] at hf
      have hHge : 1 ≤ H.factorization r := hj.trans (hR_exp r hr)
      have hM_eq : (M.factorization r : ℚ) + 1 = (H.factorization r : ℚ) := by
        exact_mod_cast (by omega : M.factorization r + 1 = H.factorization r)
      rw [hM_eq, hHU_fac_R r hr]
    · intro p _ hpR
      have hf := hM_fac p
      simp only [hpR, ↓reduceIte, add_zero] at hf
      rw [hf, div_self (by positivity)]
  have hprod_ge : ((j : ℚ) / ((j : ℚ) + 1)) ^ R.card ≤
      (M.divisors.card : ℚ) / ((H * U).divisors.card : ℚ) := by
    rw [hdiv_ratio, ← Finset.prod_const]
    refine finset_prod_le_prod_rat (fun _ _ ↦ by positivity) fun r hr ↦ ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (j : ℚ) ≤ (H.factorization r : ℚ) := Nat.cast_le.mpr (hR_exp r hr)
    nlinarith
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hH.ne_zero⟩)
  have hdHU_pos : (0 : ℚ) < ((H * U).divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨1, Nat.one_mem_divisors.mpr (mul_ne_zero hH.ne_zero hU_pos.ne')⟩)
  have htg_nn : 0 ≤ targetGain H U := by
    rw [targetGain_def]
    positivity
  have hM_ge_H : (H.divisors.card : ℚ) ≤ (M.divisors.card : ℚ) := by
    have h1 : (1 : ℚ) ≤ targetGain H U * ((M.divisors.card : ℚ) / ((H * U).divisors.card : ℚ)) := by
      have hcancel : (((j : ℚ) + 1) / (j : ℚ)) ^ R.card *
          ((j : ℚ) / ((j : ℚ) + 1)) ^ R.card = 1 := by
        rw [← mul_pow]
        have hj1_ne : (j : ℚ) + 1 ≠ 0 := by positivity
        rw [show ((j : ℚ) + 1) / (j : ℚ) * ((j : ℚ) / ((j : ℚ) + 1)) = 1 by
          field_simp [hj_pos.ne', hj1_ne], one_pow]
      calc (1 : ℚ) = (((j : ℚ) + 1) / (j : ℚ)) ^ R.card *
              ((j : ℚ) / ((j : ℚ) + 1)) ^ R.card := hcancel.symm
        _ ≤ targetGain H U * ((M.divisors.card : ℚ) / ((H * U).divisors.card : ℚ)) :=
            mul_le_mul hgain hprod_ge (by positivity) htg_nn
    rw [targetGain_def] at h1
    have hsimp : ((H * U).divisors.card : ℚ) / (H.divisors.card : ℚ) *
        ((M.divisors.card : ℚ) / ((H * U).divisors.card : ℚ)) =
        (M.divisors.card : ℚ) / (H.divisors.card : ℚ) := by
      field_simp [hdH_pos.ne', hdHU_pos.ne']
    rw [hsimp, one_le_div hdH_pos] at h1
    exact h1
  by_contra! hU_lt
  have hM_lt : M < H := by
    calc M = K * U := rfl
      _ < K * P_R := Nat.mul_lt_mul_of_pos_left hU_lt hK_pos
      _ = H := hK_mul
  have hlt_card : (M.divisors.card : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_lt.mpr (hH.card_divisors_lt hM_pos hM_lt)
  linarith

private lemma targetGain_eq_prod_primeFactors {H U : ℕ} (hH : H ≠ 0) (hU : U ≠ 0) :
    targetGain H U =
      ∏ p ∈ U.primeFactors,
        ((H.factorization p + U.factorization p + 1 : ℚ) / (H.factorization p + 1 : ℚ)) := by
  set S : Finset ℕ := H.primeFactors ∪ U.primeFactors
  have hH_sub : H.primeFactors ⊆ S := Finset.subset_union_left
  have hU_sub : U.primeFactors ⊆ S := Finset.subset_union_right
  have hHU_sub : (H * U).primeFactors ⊆ S := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hpH | hpU
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hpH, hH⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hpU, hU⟩)
  rw [targetGain_def, card_divisors_eq_prod_of_subset (mul_ne_zero hH hU) hHU_sub,
    card_divisors_eq_prod_of_subset hH hH_sub]
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.prod_subset hU_sub]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.factorization_mul hH hU, Finsupp.coe_add, Pi.add_apply]
    push_cast
    ring
  · intro p _ hpU
    have h0 : U.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpU
    rw [Nat.factorization_mul hH hU, Finsupp.coe_add, Pi.add_apply, h0, add_zero]
    exact div_self (by positivity)

private lemma primeFactors_108 : (108 : ℕ).primeFactors = {2, 3} := by
  rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 from by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

private lemma primeFactors_360 : (360 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (360 : ℕ) = 2 ^ 3 * (3 ^ 2 * 5) from by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  rfl

private lemma primeFactors_480 : (480 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (480 : ℕ) = 2 ^ 5 * (3 * 5) from by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  rfl

private lemma targetGain_108 {H : ℕ} (hH : H ≠ 0)
    (h2 : H.factorization 2 = 6) (h3 : H.factorization 3 = 3) :
    targetGain H 108 = 9 / 4 := by
  have hf2 : (108 : ℕ).factorization 2 = 2 := by
    rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  have hf3 : (108 : ℕ).factorization 3 = 3 := by
    rw [show (108 : ℕ) = 2 ^ 2 * 3 ^ 3 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  rw [targetGain_eq_prod_primeFactors hH (by norm_num), primeFactors_108,
    Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3), h2, h3, hf2, hf3]
  norm_num

private lemma targetGain_360 {H : ℕ} (hH : H ≠ 0) :
    targetGain H 360 =
      ((H.factorization 2 + 4 : ℚ) / (H.factorization 2 + 1 : ℚ)) *
        (((H.factorization 3 + 3 : ℚ) / (H.factorization 3 + 1 : ℚ)) *
          ((H.factorization 5 + 2 : ℚ) / (H.factorization 5 + 1 : ℚ))) := by
  have hf2 : (360 : ℕ).factorization 2 = 3 := by
    rw [show (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Nat.prime_five.factorization]
    simp
  have hf3 : (360 : ℕ).factorization 3 = 2 := by
    rw [show (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Nat.prime_five.factorization]
    simp
  have hf5 : (360 : ℕ).factorization 5 = 1 := by
    rw [show (360 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Nat.prime_five.factorization]
    simp
  rw [targetGain_eq_prod_primeFactors hH (by norm_num), primeFactors_360,
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 5), hf2, hf3, hf5]
  ring

private lemma targetGain_480 {H : ℕ} (hH : H ≠ 0) :
    targetGain H 480 =
      ((H.factorization 2 + 6 : ℚ) / (H.factorization 2 + 1 : ℚ)) *
        (((H.factorization 3 + 2 : ℚ) / (H.factorization 3 + 1 : ℚ)) *
          ((H.factorization 5 + 2 : ℚ) / (H.factorization 5 + 1 : ℚ))) := by
  have hf2 : (480 : ℕ).factorization 2 = 5 := by
    rw [show (480 : ℕ) = 2 ^ 5 * 3 * 5 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization,
      Nat.prime_five.factorization]
    simp
  have hf3 : (480 : ℕ).factorization 3 = 1 := by
    rw [show (480 : ℕ) = 2 ^ 5 * 3 * 5 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization,
      Nat.prime_five.factorization]
    simp
  have hf5 : (480 : ℕ).factorization 5 = 1 := by
    rw [show (480 : ℕ) = 2 ^ 5 * 3 * 5 from by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization,
      Nat.prime_five.factorization]
    simp
  rw [targetGain_eq_prod_primeFactors hH (by norm_num), primeFactors_480,
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 5), hf2, hf3, hf5]
  ring

/-- Explicit second-layer frontier bound for `(a_2, a_3) = (6, 3)` (in particular `(6, 3, 3)`):
`primeFrontier H 2 ≤ 13`. -/
theorem primeFrontier_two_le_13 {H : ℕ} (hH : H.IsHighlyComposite)
    (h2 : H.factorization 2 = 6) (h3 : H.factorization 3 = 3) :
    primeFrontier H 2 ≤ 13 := by
  by_contra! hgt
  have h17 : 17 ≤ primeFrontier H 2 := by
    have hp := prime_primeFrontier H (by omega : 1 ≤ 2)
    by_contra! hlt
    interval_cases hq : primeFrontier H 2 <;> exact absurd hp (by decide)
  have hpin := frontier_pinning (R := {11, 13}) (U := 108) (j := 2) hH (by omega)
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by omega⟩)
    (by rw [primeFactors_108]; decide)
    (by
      rw [targetGain_108 hH.ne_zero h2 h3, show ({11, 13} : Finset ℕ).card = 2 by decide]
      norm_num)
  have hprod : (∏ r ∈ ({11, 13} : Finset ℕ), r) = 143 := by decide
  omega

/-- Explicit second-layer frontier bound for `(a_2, a_3, a_5) = (8, 4, 3)`:
`primeFrontier H 2 ≤ 23`. -/
theorem primeFrontier_two_le_23_of_8_4_3 {H : ℕ} (hH : H.IsHighlyComposite)
    (h2 : H.factorization 2 = 8) (h3 : H.factorization 3 = 4) (h5 : H.factorization 5 = 3) :
    primeFrontier H 2 ≤ 23 := by
  by_contra! hgt
  have h29 : 29 ≤ primeFrontier H 2 := by
    have hp := prime_primeFrontier H (by omega : 1 ≤ 2)
    by_contra! hlt
    interval_cases hq : primeFrontier H 2 <;> exact absurd hp (by decide)
  have hpin := frontier_pinning (R := {19, 23}) (U := 360) (j := 2) hH (by omega)
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by omega⟩)
    (by rw [primeFactors_360]; decide)
    (by
      rw [targetGain_360 hH.ne_zero, h2, h3, h5, show ({19, 23} : Finset ℕ).card = 2 by decide]
      norm_num)
  have hprod : (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 := by decide
  omega

/-- Explicit second-layer frontier bound for `(a_2, a_3, a_5) = (7, 5, 3)`:
`primeFrontier H 2 ≤ 23`. -/
theorem primeFrontier_two_le_23_of_7_5_3 {H : ℕ} (hH : H.IsHighlyComposite)
    (h2 : H.factorization 2 = 7) (h3 : H.factorization 3 = 5) (h5 : H.factorization 5 = 3) :
    primeFrontier H 2 ≤ 23 := by
  by_contra! hgt
  have h29 : 29 ≤ primeFrontier H 2 := by
    have hp := prime_primeFrontier H (by omega : 1 ≤ 2)
    by_contra! hlt
    interval_cases hq : primeFrontier H 2 <;> exact absurd hp (by decide)
  have hpin := frontier_pinning (R := {19, 23}) (U := 360) (j := 2) hH (by omega)
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by omega⟩)
    (by rw [primeFactors_360]; decide)
    (by
      rw [targetGain_360 hH.ne_zero, h2, h3, h5, show ({19, 23} : Finset ℕ).card = 2 by decide]
      norm_num)
  have hprod : (∏ r ∈ ({19, 23} : Finset ℕ), r) = 437 := by decide
  omega

/-- Explicit second-layer frontier bound for `(a_2, a_3, a_5) = (8, 5, 3)`:
`primeFrontier H 2 ≤ 29`. -/
theorem primeFrontier_two_le_29_of_8_5_3 {H : ℕ} (hH : H.IsHighlyComposite)
    (h2 : H.factorization 2 = 8) (h3 : H.factorization 3 = 5) (h5 : H.factorization 5 = 3) :
    primeFrontier H 2 ≤ 29 := by
  by_contra! hgt
  have h31 : 31 ≤ primeFrontier H 2 := by
    have hp := prime_primeFrontier H (by omega : 1 ≤ 2)
    by_contra! hlt
    interval_cases hq : primeFrontier H 2; exact absurd hp (by decide)
  have hpin := frontier_pinning (R := {23, 29}) (U := 480) (j := 2) hH (by omega)
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by omega⟩)
    (by rw [primeFactors_480]; decide)
    (by
      rw [targetGain_480 hH.ne_zero, h2, h3, h5, show ({23, 29} : Finset ℕ).card = 2 by decide]
      norm_num)
  have hprod : (∏ r ∈ ({23, 29} : Finset ℕ), r) = 667 := by decide
  omega

/-- The four explicit second-layer frontier bounds for a highly composite number `H`, combining
`(6, 3, 3) ↦ q_2 ≤ 13`, `(8, 4, 3) ↦ q_2 ≤ 23`, `(7, 5, 3) ↦ q_2 ≤ 23`, and
`(8, 5, 3) ↦ q_2 ≤ 29`. -/
theorem second_layer_frontier_bounds {H : ℕ} (hH : H.IsHighlyComposite) :
    ((H.factorization 2 = 6 ∧ H.factorization 3 = 3 ∧ H.factorization 5 = 3) →
        primeFrontier H 2 ≤ 13) ∧
      ((H.factorization 2 = 8 ∧ H.factorization 3 = 4 ∧ H.factorization 5 = 3) →
        primeFrontier H 2 ≤ 23) ∧
      ((H.factorization 2 = 7 ∧ H.factorization 3 = 5 ∧ H.factorization 5 = 3) →
        primeFrontier H 2 ≤ 23) ∧
      ((H.factorization 2 = 8 ∧ H.factorization 3 = 5 ∧ H.factorization 5 = 3) →
        primeFrontier H 2 ≤ 29) :=
  ⟨fun ⟨h2, h3, _⟩ ↦ primeFrontier_two_le_13 hH h2 h3,
   fun ⟨h2, h3, h5⟩ ↦ primeFrontier_two_le_23_of_8_4_3 hH h2 h3 h5,
   fun ⟨h2, h3, h5⟩ ↦ primeFrontier_two_le_23_of_7_5_3 hH h2 h3 h5,
   fun ⟨h2, h3, h5⟩ ↦ primeFrontier_two_le_29_of_8_5_3 hH h2 h3 h5⟩

/-! ### Concrete Sanity Checks -/

/-- Next prime after `2` is `3`. -/
theorem nextPrime_two : nextPrime 2 = 3 := by
  rw [nextPrime_eq_iff]
  refine ⟨Nat.prime_three, by norm_num, fun p hp hgt ↦ by omega⟩

/-- The second-layer prime frontier of the highly composite number `12 = 2^2 * 3` is `3`. -/
theorem primeFrontier_twelve_two : primeFrontier 12 2 = 3 := by
  rw [primeFrontier_eq_iff (by omega : 1 ≤ 2)]
  have h12_2 : (12 : ℕ).factorization 2 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
    simp
  have h12_3 : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
    simp
  refine ⟨Nat.prime_three, by omega, fun p hp hlt ↦ ?_⟩
  have hp2 : p = 2 := by
    have := hp.two_le
    omega
  rw [hp2, h12_2]

end Papers.arxiv_2608_17045
