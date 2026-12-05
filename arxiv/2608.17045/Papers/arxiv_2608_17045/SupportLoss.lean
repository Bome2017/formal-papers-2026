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

public import Papers.arxiv_2608_17045.TwoDeletion

import Mathlib.Tactic.Linarith

/-!
# Small-Prime Support-Loss Crossing

This module formalizes the support-prime exponent floor and the universal small-prime support-loss
crossing theorem (`t ≤ 3`) from Subsection 6.3 of Marco
Mantovanelli, *Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive Highly
Composite Numbers* (`arXiv:2608.17045`), under standard Lean axioms. (The compensated deletion
matching theorem of Subsection 6.4 is formalized separately in
`Papers.arxiv_2608_17045.CompensatedMatching`.)

## Main declarations

- `support_prime_exponent_floor`, `small_prime_crossing_two`, `small_prime_crossing_three`,
  `small_prime_support_loss_crossing`.

## Source correspondence

Subsection 6.3 of
`hcn_transition_geometry.tex`:
- `\label{lem:support-prime-floor}`, `\label{eq:support-prime-floor}`:
  `support_prime_exponent_floor`.
- `\label{thm:small-prime-crossing}`, `\label{eq:small-prime-equality}`:
  `small_prime_crossing_two`, `small_prime_crossing_three`, `small_prime_support_loss_crossing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Small-Prime Support-Loss Crossing -/

/-- Support-prime exponent floor: if `H` is highly composite, `P` is any prime factor of `H` with
`H.factorization P = 1`, and `q < P` is a prime, then `P ≤ q ^ (H.factorization q + 1)`.
This strictly generalizes the largest-prime-factor hypothesis. -/
theorem support_prime_exponent_floor {H P q : ℕ} (hH : H.IsHighlyComposite)
    (hP : P ∈ H.primeFactors) (hP_one : H.factorization P = 1)
    (hq : q.Prime) (hqP : q < P) :
    P ≤ q ^ (H.factorization q + 1) := by
  by_contra! hlt
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hP_dvd : P ∣ H := Nat.dvd_of_mem_primeFactors hP
  set K := H / P
  have hKP : K * P = H := Nat.div_mul_cancel hP_dvd
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ hH.ne_zero (by rw [← hKP, h0, zero_mul])
  set a := H.factorization q
  set M := K * q ^ (a + 1)
  have hM_pos : 0 < M := mul_pos hK_pos (pow_pos hq.pos (a + 1))
  have hM_lt : M < H :=
    ((Nat.mul_lt_mul_left hK_pos).mpr hlt).trans_eq hKP
  have hH_mul_div : H.divisors.card = 2 * K.divisors.card := by
    have hmul := card_divisors_mul_prime hK_pos.ne' hP_prime
    have hKP_fac : K.factorization P = 0 := by
      have hsum := Nat.factorization_mul hK_pos.ne' hP_prime.ne_zero
      rw [hKP, hP_prime.factorization] at hsum
      have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f P) hsum
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hval
      omega
    rw [hKP, hKP_fac] at hmul
    linarith
  have hKq_fac : K.factorization q = a := by
    have hsum := Nat.factorization_mul hK_pos.ne' hP_prime.ne_zero
    rw [hKP, hP_prime.factorization] at hsum
    have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f q) hsum
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hqP.ne] at hval
    exact hval.symm
  have hM_div : M.divisors.card = 2 * K.divisors.card := by
    set S : Finset ℕ := insert q K.primeFactors
    have hK_sub : K.primeFactors ⊆ S := Finset.subset_insert q K.primeFactors
    have hM_sub : M.primeFactors ⊆ S := fun r hr ↦ by
      have hrp := Nat.prime_of_mem_primeFactors hr
      rcases hrp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with hrK | hrq
      · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hrp, hrK, hK_pos.ne'⟩)
      · exact Finset.mem_insert.mpr
          (Or.inl ((Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow hrq)))
    have hqS : q ∈ S := Finset.mem_insert_self q K.primeFactors
    have hM_fac_q : M.factorization q = 2 * a + 1 := by
      rw [Nat.factorization_mul hK_pos.ne' (pow_ne_zero _ hq.ne_zero), hq.factorization_pow]
      simp [hKq_fac]; omega
    have hM_fac_ne : ∀ r ∈ S.erase q, M.factorization r = K.factorization r := fun r hr ↦ by
      have hrq := (Finset.mem_erase.mp hr).1
      rw [Nat.factorization_mul hK_pos.ne' (pow_ne_zero _ hq.ne_zero), hq.factorization_pow]
      simp [hrq]
    rw [card_divisors_eq_prod_of_subset hM_pos.ne' hM_sub,
      card_divisors_eq_prod_of_subset hK_pos.ne' hK_sub,
      ← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase S _ hqS]
    have hprod_eq : (∏ r ∈ S.erase q, (M.factorization r + 1)) =
        ∏ r ∈ S.erase q, (K.factorization r + 1) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [hM_fac_ne r hr]
    rw [hprod_eq, hM_fac_q, hKq_fac]
    ring
  have hlt_card : M.divisors.card < H.divisors.card := hH.card_divisors_lt hM_pos hM_lt
  omega

/-- Small-prime support-loss crossing for `t = 2`: if `H < H'` are consecutive highly composite
numbers with `H = gcd(H, H') * P * 2` (`P` prime, `H.factorization P = 1`,
`H'.factorization P = 0`), then a target insertion exists at a prime `q ≥ 2` and
`betaGeo H H' = 1 / 2`. -/
theorem small_prime_crossing_two {H H' P : ℕ} (h : IsConsecutiveHCN H H') (hP : P.Prime)
    (hH : H = Nat.gcd H H' * P * 2) (hP_one : H.factorization P = 1)
    (hP_zero : H'.factorization P = 0) :
    (∃ q : ℕ, q.Prime ∧ 2 ≤ q ∧ H.factorization q < H'.factorization q) ∧
      betaGeo H H' = 1 / 2 := by
  let g := Nat.gcd H H'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hC_pos : 0 < H' / g :=
    Nat.div_pos (Nat.le_of_dvd h.pos_right (Nat.gcd_dvd_right H H')) hg_pos
  have hC_gt_one : 1 < H' / g := by
    by_contra! hle
    have hH'_le : H' ≤ g := by
      have heq : g * (H' / g) = H' := Nat.mul_div_cancel' (Nat.gcd_dvd_right H H')
      nlinarith
    have hg_le : g ≤ H := Nat.le_of_dvd h.pos_left (Nat.gcd_dvd_left H H')
    exact h.lt.not_ge (hH'_le.trans hg_le)
  set q := (H' / g).minFac
  have hq : q.Prime := Nat.minFac_prime hC_gt_one.ne'
  have hq_ins : H.factorization q < H'.factorization q :=
    (prime_dvd_div_gcd_iff_factorization_lt h.pos_left h.pos_right hq).mp (Nat.minFac_dvd _)
  have hhalf := prime_crossing_half_certificate h hP Nat.prime_two hH hq hq.two_le hq_ins
  exact ⟨⟨q, hq, hq.two_le, hq_ins⟩,
    le_antisymm (betaGeo_le_one_half_of_support_loss h (by omega) hP_zero) hhalf⟩

/-- Small-prime support-loss crossing for `t = 3`: if `H < H'` are consecutive highly composite
numbers, `P` is the largest prime factor of `H` with `H.factorization P = 1` and
`H'.factorization P = 0`, and `H = gcd(H, H') * P * 3`, then a target insertion exists at a prime
`q ≥ 3` and `betaGeo H H' = 1 / 2`. -/
theorem small_prime_crossing_three {H H' P : ℕ} (h : IsConsecutiveHCN H H')
    (hP_mem : P ∈ H.primeFactors) (hP_max : ∀ r ∈ H.primeFactors, r ≤ P)
    (hH : H = Nat.gcd H H' * P * 3) (hP_one : H.factorization P = 1)
    (hP_zero : H'.factorization P = 0) :
    (∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ H.factorization q < H'.factorization q) ∧
      betaGeo H H' = 1 / 2 := by
  have hP : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have h3 : (3 : ℕ).Prime := Nat.prime_three
  let g := Nat.gcd H H'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hH'_le_2H : H' ≤ 2 * H := by
    have h2H_gt : H.divisors.card < (2 * H).divisors.card := by
      rw [mul_comm]
      have hmul := card_divisors_mul_prime h.ne_zero_left Nat.prime_two
      have hpos : 0 < H.factorization 2 + 1 := Nat.succ_pos _
      nlinarith [Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩]
    exact h.le_of_card_divisors_gt h2H_gt
  have hcross : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ H.factorization q < H'.factorization q := by
    by_contra hno
    push Not at hno
    set m := H'.factorization 2 - H.factorization 2
    set a := H.factorization 2
    set A := H.factorization 3
    have h2_le_H : H.factorization 2 ≤ H'.factorization 2 := by
      have hP2 : P ≠ 2 := by
        intro hP2_eq
        subst hP2_eq
        have h3_dvd : 3 ∣ H := ⟨g * 2, by rw [hH]; ring⟩
        have h3_mem : 3 ∈ H.primeFactors := Nat.mem_primeFactors.mpr ⟨h3, h3_dvd, h.ne_zero_left⟩
        have := hP_max 3 h3_mem
        omega
      have hg2 : g.factorization 2 = H.factorization 2 := by
        conv_rhs => rw [hH]
        rw [Nat.factorization_mul (mul_pos hg_pos hP.pos).ne' h3.ne_zero,
          Nat.factorization_mul hg_pos.ne' hP.ne_zero, hP.factorization, h3.factorization]
        simp [hP2.symm]
      rw [← hg2]
      exact (Nat.factorization_le_iff_dvd hg_pos.ne' h.ne_zero_right).mpr
        (Nat.gcd_dvd_right H H') 2
    have hH'_fac : ∀ q : ℕ, q ≠ 2 → H'.factorization q = g.factorization q := fun q hq2 ↦ by
      by_cases hqp : q.Prime
      · have hle_g : g.factorization q ≤ H'.factorization q :=
          Nat.factorization_le_iff_dvd hg_pos.ne' h.ne_zero_right |>.mpr
            (Nat.gcd_dvd_right H H') q
        have hnot_lt : H'.factorization q ≤ H.factorization q := by
          have h3q : 3 ≤ q := by
            have := hqp.two_le
            omega
          exact hno q hqp h3q
        rw [Nat.factorization_gcd h.ne_zero_left h.ne_zero_right, Finsupp.inf_apply]
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
    have hH'_eq_g2m : H' = g * 2 ^ m := by
      have hg2m_pos : 0 < g * 2 ^ m := mul_pos hg_pos (pow_pos (by norm_num) m)
      refine Nat.eq_of_factorization_eq h.ne_zero_right hg2m_pos.ne' fun q ↦ ?_
      rw [Nat.factorization_mul hg_pos.ne' (pow_ne_zero m (by norm_num)),
        Nat.prime_two.factorization_pow, Finsupp.coe_add, Pi.add_apply]
      by_cases hq2 : q = 2
      · subst hq2
        have hP2 : P ≠ 2 := fun hP2_eq ↦ by
          subst hP2_eq
          have h3_mem : 3 ∈ H.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨h3, ⟨g * 2, by rw [hH]; ring⟩, h.ne_zero_left⟩
          have := hP_max 3 h3_mem
          omega
        have hg2 : g.factorization 2 = a := by
          change g.factorization 2 = H.factorization 2
          conv_rhs => rw [hH]
          rw [Nat.factorization_mul (mul_pos hg_pos hP.pos).ne' h3.ne_zero,
            Nat.factorization_mul hg_pos.ne' hP.ne_zero, hP.factorization, h3.factorization]
          simp [hP2.symm]
        simp [hg2, m, a]
        omega
      · simp [hq2, hH'_fac q hq2]
    have h2_lt_P : 2 < P := by
      have h3_mem : 3 ∈ H.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨h3, ⟨g * P, by rw [hH]; ring⟩, h.ne_zero_left⟩
      have := hP_max 3 h3_mem
      omega
    have hP_le_2a1 : P ≤ 2 ^ (a + 1) :=
      support_prime_exponent_floor h.left hP_mem hP_one Nat.prime_two h2_lt_P
    have h2m_le_6P : 2 ^ m ≤ 6 * P := by
      have hmul : g * 2 ^ m ≤ g * (6 * P) := by
        calc g * 2 ^ m = H' := hH'_eq_g2m.symm
          _ ≤ 2 * H := hH'_le_2H
          _ = g * (6 * P) := by rw [hH]; ring
      exact Nat.le_of_mul_le_mul_left hmul hg_pos
    have hm_le : m ≤ a + 3 := by
      have h2m_lt : 2 ^ m < 2 ^ (a + 4) := by
        calc 2 ^ m ≤ 6 * P := h2m_le_6P
          _ ≤ 6 * 2 ^ (a + 1) := Nat.mul_le_mul_left 6 hP_le_2a1
          _ < 8 * 2 ^ (a + 1) := by
            have : 0 < 2 ^ (a + 1) := pow_pos (by norm_num) _
            omega
          _ = 2 ^ (a + 4) := by rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]; ring_nf
      exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2m_lt)
    have hA_le_a : A ≤ a :=
      factorization_le_of_isHighlyComposite h.left Nat.prime_two h3 (by decide)
    have hP3 : P ≠ 3 := by
      intro hP3_eq
      subst hP3_eq
      have hA_eq := (factorization_of_eq_gcd_mul_prime_mul_prime
        h.pos_left h.pos_right h3 h3 hH).2.1 rfl
      omega
    have h3_dvd_H : 3 ∣ H := ⟨g * P, by rw [hH]; ring⟩
    have hA_ge_1 : 1 ≤ A := (h3.dvd_iff_one_le_factorization h.ne_zero_left).mp h3_dvd_H
    have hd_rel : (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) =
        ((A : ℚ) / (2 * (A + 1 : ℚ))) * ((a + m + 1 : ℚ) / (a + 1 : ℚ)) := by
      have hδ := (hard_two_deletion_patterns_distinct h.pos_left hP h3 hP3 hH).1
      rw [hP_one] at hδ
      have hg_fac_2 : g.factorization 2 = a := by
        have hP2 : P ≠ 2 := h2_lt_P.ne'
        change g.factorization 2 = H.factorization 2
        conv_rhs => rw [hH]
        rw [Nat.factorization_mul (mul_pos hg_pos hP.pos).ne' h3.ne_zero,
          Nat.factorization_mul hg_pos.ne' hP.ne_zero, hP.factorization, h3.factorization]
        simp [hP2.symm]
      have hH'_div_g : H'.divisors.card * (a + 1) = g.divisors.card * (a + m + 1) := by
        set S : Finset ℕ := insert 2 g.primeFactors
        have hg_sub : g.primeFactors ⊆ S := Finset.subset_insert 2 g.primeFactors
        have hH'_sub : H'.primeFactors ⊆ S := fun r hr ↦ by
          have hrp := Nat.prime_of_mem_primeFactors hr
          rw [hH'_eq_g2m] at hr
          rcases hrp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with hrg | hr2
          · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hrp, hrg, hg_pos.ne'⟩)
          · exact Finset.mem_insert.mpr
              (Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow hr2)))
        have h2S : 2 ∈ S := Finset.mem_insert_self 2 g.primeFactors
        have hH'_fac_2 : H'.factorization 2 = a + m := by omega
        have hrest : (∏ r ∈ S.erase 2, (H'.factorization r + 1)) =
            ∏ r ∈ S.erase 2, (g.factorization r + 1) :=
          Finset.prod_congr rfl fun r hr ↦ by
            rw [hH'_fac r (Finset.mem_erase.mp hr).1]
        rw [card_divisors_eq_prod_of_subset h.ne_zero_right hH'_sub,
          card_divisors_eq_prod_of_subset hg_pos.ne' hg_sub,
          ← Finset.mul_prod_erase S _ h2S, ← Finset.mul_prod_erase S _ h2S,
          hrest, hH'_fac_2, hg_fac_2]
        ring
      have hH'_eq_mul : (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) =
          (((g.divisors.card : ℚ) / (H.divisors.card : ℚ)) *
            ((H'.divisors.card : ℚ) / (g.divisors.card : ℚ))) := by
        have hdg_ne : (g.divisors.card : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg_pos.ne'⟩).ne'
        field_simp [hdg_ne]
      have hrat2 : (H'.divisors.card : ℚ) / (g.divisors.card : ℚ) =
          (a + m + 1 : ℚ) / (a + 1 : ℚ) := by
        have hdg_pos : (0 : ℚ) < (g.divisors.card : ℚ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg_pos.ne'⟩)
        rw [div_eq_div_iff hdg_pos.ne' (by positivity), mul_comm (a + m + 1 : ℚ)]
        exact_mod_cast hH'_div_g
      rw [hH'_eq_mul, hδ, hrat2]
      push_cast; field_simp; ring
    have hjump_gt1 : 1 < (H'.divisors.card : ℚ) / (H.divisors.card : ℚ) := by
      have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
      rw [one_lt_div hdH_pos]
      exact_mod_cast h.card_divisors_lt
    have hnat_bound : (a + m + 1 : ℚ) / (a + 1 : ℚ) ≤ 2 * ((a + 2 : ℚ) / (a + 1 : ℚ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hm_q : (m : ℚ) ≤ (a : ℚ) + 3 := by exact_mod_cast hm_le
      nlinarith
    have hstep1 : ((A : ℚ) / (2 * (A + 1 : ℚ))) * ((a + m + 1 : ℚ) / (a + 1 : ℚ)) ≤
        ((A : ℚ) / (A + 1 : ℚ)) * ((a + 2 : ℚ) / (a + 1 : ℚ)) := by
      calc ((A : ℚ) / (2 * (A + 1 : ℚ))) * ((a + m + 1 : ℚ) / (a + 1 : ℚ))
          ≤ ((A : ℚ) / (2 * (A + 1 : ℚ))) * (2 * ((a + 2 : ℚ) / (a + 1 : ℚ))) :=
        mul_le_mul_of_nonneg_left hnat_bound (by positivity)
        _ = ((A : ℚ) / (A + 1 : ℚ)) * ((a + 2 : ℚ) / (a + 1 : ℚ)) := by
          field_simp
    have hstep2 : ((A : ℚ) / (A + 1 : ℚ)) * ((a + 2 : ℚ) / (a + 1 : ℚ)) ≤
        ((A : ℚ) * (A + 2 : ℚ)) / ((A + 1 : ℚ) ^ 2) := by
      have ha_ge : (A : ℚ) ≤ (a : ℚ) := by exact_mod_cast hA_le_a
      have hdiv_le : (a + 2 : ℚ) / (a + 1 : ℚ) ≤ (A + 2 : ℚ) / (A + 1 : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc ((A : ℚ) / (A + 1 : ℚ)) * ((a + 2 : ℚ) / (a + 1 : ℚ))
          ≤ ((A : ℚ) / (A + 1 : ℚ)) * ((A + 2 : ℚ) / (A + 1 : ℚ)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = ((A : ℚ) * (A + 2 : ℚ)) / ((A + 1 : ℚ) ^ 2) := by
          field_simp
    have hstep3 : ((A : ℚ) * (A + 2 : ℚ)) / ((A + 1 : ℚ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  obtain ⟨q, hq, h3q, hq_ins⟩ := hcross
  have hhalf := prime_crossing_half_certificate h hP h3 hH hq h3q hq_ins
  exact ⟨⟨q, hq, h3q, hq_ins⟩,
    le_antisymm (betaGeo_le_one_half_of_support_loss h (by omega) hP_zero) hhalf⟩

/-- Unified small-prime support-loss crossing theorem: if `H < H'` are consecutive highly
composite numbers with
`H = gcd(H, H') * P * t`, where `P` is the largest prime factor of `H` with `H.factorization P = 1`
and `H'.factorization P = 0`, and `t` is prime with `t ≤ 3`, then a target insertion occurs at
some prime `q ≥ t` and `betaGeo H H' = 1 / 2`. -/
theorem small_prime_support_loss_crossing {H H' P t : ℕ} (h : IsConsecutiveHCN H H')
    (hP_mem : P ∈ H.primeFactors) (hP_max : ∀ r ∈ H.primeFactors, r ≤ P)
    (ht : t.Prime) (ht3 : t ≤ 3)
    (hH : H = Nat.gcd H H' * P * t) (hP_one : H.factorization P = 1)
    (hP_zero : H'.factorization P = 0) :
    (∃ q : ℕ, q.Prime ∧ t ≤ q ∧ H.factorization q < H'.factorization q) ∧
      betaGeo H H' = 1 / 2 := by
  have ht2 := ht.two_le
  have ht_cases : t = 2 ∨ t = 3 := by omega
  rcases ht_cases with rfl | rfl
  · exact small_prime_crossing_two h (Nat.prime_of_mem_primeFactors hP_mem) hH hP_one hP_zero
  · exact small_prime_crossing_three h hP_mem hP_max hH hP_one hP_zero

end Papers.arxiv_2608_17045
