module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "A Delsarte Linear Programming
   Approach to the Erdős--Falconer Distance Problem over Finite Fields", arXiv:2606.29965,
   https://arxiv.org/abs/2606.29965v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29965.Defs

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2606_29965.DelsarteConstraints
import Papers.arxiv_2606_29965.MinimaxCertificates
import Papers.arxiv_2606_29965.QuadraticGaussSums
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Delsarte Linear Programming Bound for Finite Field Distance Sets

This module proves the main Erdős--Falconer distance-set bound and its linear-growth corollaries
from *A Delsarte Linear Programming Approach to the Erdős--Falconer Distance Problem over Finite
Fields* (`arXiv:2606.29965`, `arXiv:2606.29965v1`), formalized under standard Lean axioms.

Combining the Delsarte dual-level linear programming constraints (`DelsarteConstraints`) with the
uniform Kloosterman minimax dual certificates (`MinimaxCertificates`) in both sign regimes
$\varepsilon_Q = 1$ and $\varepsilon_Q = -1$, we establish an upper bound on $|E|$ whenever the
nonzero distance set $T = \Delta_Q(E) \cap \mathbb{F}_q^\times$ satisfies $|T| \le \alpha(q - 1)$,
and deduce by contraposition that $|E| \ge C_\alpha q^{m + 1/3}$ forces
$|\Delta_Q(E)| > 1 + \alpha(q - 1)$.

## Main declarations

* `Papers.arxiv_2606_29965.ncard_le_pow_of_nonzeroDistances_eq_empty`: when no nonzero distances
  occur ($T = \emptyset$), every subset $E \subseteq F^{2m}$ satisfies $|E| \le q^m$.
* `Papers.arxiv_2606_29965.ncard_le_of_card_nonzeroDistances_le`: contrapositive Delsarte LP
  size bound $|E| \le C'_\alpha q^{m + 1/3}$ whenever $|T| \le \alpha(q - 1)$.
* `Papers.arxiv_2606_29965.erdos_falconer_distance_bound`: main theorem proving
  $|\Delta_Q(E)| > 1 + \alpha(q - 1)$ whenever $|E| \ge C_\alpha q^{m + 1/3}$ for any
  nondegenerate quadratic form $Q$ on $F^{2m}$ ($m \ge 1$, odd $q \ge q_\alpha$).
* `Papers.arxiv_2606_29965.erdos_falconer_linear_distance_growth`,
  `Papers.arxiv_2606_29965.erdos_falconer_euclidean_distance_growth`: uniform linear growth
  $|\Delta_Q(E)| \ge c q$ across all odd-order finite fields for general nondegenerate quadratic
  forms and for the Euclidean quadratic form $d(x) = \sum_{i=1}^{2m} x_i^2$.
* `Papers.arxiv_2606_29965.exists_joint_nonvacuity_dim4_both_signs`: intended-domain joint
  satisfiability check in dimension $2m = 4$ witnessing proper non-empty subsets and both sign
  regimes $\varepsilon_Q = 1$ and $\varepsilon_Q = -1$ above threshold $q_\alpha$.

## Source correspondence

* `main.tex` (`arXiv:2606.29965v1`):
  - Theorem `\label{mainthm}` (lines 131--137) and Section 3 proof (lines 850--1068):
    `ncard_le_pow_of_nonzeroDistances_eq_empty`, `ncard_le_of_card_nonzeroDistances_le`,
    `erdos_falconer_distance_bound`.
  - Corollary (lines 141--153): `erdos_falconer_linear_distance_growth`,
    `erdos_falconer_euclidean_distance_growth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29965

/-! ### 1. Fractional power and cube-root helpers -/

private lemma le_of_pow_three_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < a - b := sub_pos.mpr hlt
  have hquad : 0 < a ^ 2 + a * b + b ^ 2 := by
    have hpos : 0 < a := lt_of_le_of_lt hb hlt
    positivity
  have hprod : 0 < (a - b) * (a ^ 2 + a * b + b ^ 2) := mul_pos hdiff hquad
  linarith [show (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 by ring]

private lemma rpow_one_third_cubed {q : ℝ} (hq : 0 ≤ q) :
    (q ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num

private lemma rpow_neg_one_third {q : ℝ} (hq : 0 ≤ q) :
    q ^ (-(1 : ℝ) / 3) = (q ^ ((1 : ℝ) / 3))⁻¹ := by
  have hneg : (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) := by ring
  rw [hneg, Real.rpow_neg hq]

private lemma rpow_nat_add_one_third {q : ℝ} (hq : 0 < q) (m : ℕ) :
    q ^ ((m : ℝ) + (1 : ℝ) / 3) = q ^ m * q ^ ((1 : ℝ) / 3) := by
  rw [Real.rpow_add hq, Real.rpow_natCast]

private lemma pow_sub_one_le_pow {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    q ^ (m - 1) ≤ q ^ m := by
  have hmul : q ^ m = q * q ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ']
  have hnonneg : 0 ≤ q ^ (m - 1) := pow_nonneg ( by linarith ) _
  nlinarith

/-! ### 2. Zero-nonzero-distance case ($T = \emptyset$) -/

/-- Whenever $E \subseteq F^{2m}$ ($m \ge 1$, odd $|F|$) determines no nonzero $Q$-distances
($T = \emptyset$), the Delsarte constraints force $|E| \le |F|^m$ in both sign cases
$\varepsilon_Q = \pm 1$. -/
theorem ncard_le_pow_of_nonzeroDistances_eq_empty {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (hodd : Odd (Fintype.card F)) {m : ℕ} (hm : 1 ≤ m)
    {Q : QuadraticForm F (Fin (2 * m) → F)} (hQ : Q.Nondegenerate)
    {E : Set (Fin (2 * m) → F)} (hT : nonzeroDistances Q E = ∅) :
    (E.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Set.ncard_empty, Nat.cast_zero]
    positivity
  have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast three_le_card_of_odd hodd
  have hpart : (E.ncard : ℝ) = 1 + innerDistZero Q E := by
    have h := ncard_eq_one_add_innerDistZero_add_sum Q hE
    simpa [hT] using h
  rcases formSign_eq_one_or_neg_one hodd hQ with hSign | hSign
  · obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
    have hlp := delsarte_dual_level_constraint hodd hQ hχ E 1
    rw [hSign, hT, Finset.sum_empty, add_zero, one_mul] at hlp
    linarith
  · have hz := innerDistZero_le_pow_sub_one_of_formSign_eq_neg_one hodd hQ hSign E
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
    have hmul_pow : (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (m - 1) =
        (Fintype.card F : ℝ) ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm]
      rw [pow_succ']
    have hq_le_pow : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (Fintype.card F : ℝ)) hm
    have hE_bound : (E.ncard : ℝ) ≤ 1 + (Fintype.card F : ℝ) ^ (m - 1) +
        (E.ncard : ℝ) / (Fintype.card F : ℝ) := by
      linarith
    have hscaled : (Fintype.card F : ℝ) * (E.ncard : ℝ) ≤
        (Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ m + (E.ncard : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hE_bound hq_pos.le
      rw [mul_add, mul_add, mul_one, hmul_pow, mul_div_cancel₀ _ hq_pos.ne'] at h1
      exact h1
    nlinarith

/-! ### 3. Delsarte LP contrapositive bound and Proof of Main Theorem -/

private lemma sum_weights_delsarte_ge_zero {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (E : Set (Fin (2 * m) → F)) (μ : Convexity.StdSimplex ℝ Fˣ) :
    0 ≤ (Fintype.card F : ℝ) ^ m + formSign Q * (-1 - innerDistZero Q E) +
      formSign Q * ∑ t ∈ nonzeroDistances Q E,
        (∑ s : Fˣ, μ.weights s * kloostermanSumVal χ ((s : F) * (t : F))) *
          innerDistVal Q E t := by
  have hnonneg : 0 ≤ ∑ s : Fˣ, μ.weights s *
      ((Fintype.card F : ℝ) ^ m + formSign Q *
        (-1 - innerDistZero Q E +
          ∑ t ∈ nonzeroDistances Q E, kloostermanSumVal χ ((s : F) * (t : F)) *
            innerDistVal Q E t)) := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    exact mul_nonneg (Convexity.StdSimplex.weights_nonneg s)
      (delsarte_dual_level_constraint hodd hQ hχ E s)
  have htot : ∑ s : Fˣ, μ.weights s = 1 := Convexity.StdSimplex.total_of_fintype μ
  have hexpand : ∑ s : Fˣ, μ.weights s *
      ((Fintype.card F : ℝ) ^ m + formSign Q *
        (-1 - innerDistZero Q E +
          ∑ t ∈ nonzeroDistances Q E, kloostermanSumVal χ ((s : F) * (t : F)) *
            innerDistVal Q E t)) =
      (∑ s : Fˣ, μ.weights s) * ((Fintype.card F : ℝ) ^ m +
        formSign Q * (-1 - innerDistZero Q E)) +
        formSign Q * ∑ s : Fˣ, ∑ t ∈ nonzeroDistances Q E,
          μ.weights s * kloostermanSumVal χ ((s : F) * (t : F)) * innerDistVal Q E t := by
    calc
      ∑ s : Fˣ, μ.weights s * ((Fintype.card F : ℝ) ^ m + formSign Q *
          (-1 - innerDistZero Q E +
            ∑ t ∈ nonzeroDistances Q E, kloostermanSumVal χ ((s : F) * (t : F)) *
              innerDistVal Q E t))
        = ∑ s : Fˣ, (μ.weights s * ((Fintype.card F : ℝ) ^ m +
            formSign Q * (-1 - innerDistZero Q E)) +
          formSign Q * (μ.weights s * ∑ t ∈ nonzeroDistances Q E,
            kloostermanSumVal χ ((s : F) * (t : F)) * innerDistVal Q E t)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ring
      _ = (∑ s : Fˣ, μ.weights s) * ((Fintype.card F : ℝ) ^ m +
            formSign Q * (-1 - innerDistZero Q E)) +
          formSign Q * ∑ s : Fˣ, ∑ t ∈ nonzeroDistances Q E,
            μ.weights s * kloostermanSumVal χ ((s : F) * (t : F)) * innerDistVal Q E t := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            ring
  have hswap : ∑ s : Fˣ, ∑ t ∈ nonzeroDistances Q E,
        μ.weights s * kloostermanSumVal χ ((s : F) * (t : F)) * innerDistVal Q E t =
      ∑ t ∈ nonzeroDistances Q E,
        (∑ s : Fˣ, μ.weights s * kloostermanSumVal χ ((s : F) * (t : F))) *
          innerDistVal Q E t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hexpand, htot, one_mul, hswap] at hnonneg
  exact hnonneg

/-- Contrapositive Delsarte linear programming bound: for fixed $0 < \alpha < 1/2$, there exist
$C'_\alpha > 0$ and $q_\alpha$ such that whenever an odd-order finite field $F$ satisfies
$|F| \ge q_\alpha$ and $E \subseteq F^{2m}$ ($m \ge 1$) determines at most $\alpha(|F| - 1)$
nonzero $Q$-distances, one has $|E| \le C'_\alpha |F|^{m + 1/3}$. -/
theorem ncard_le_of_card_nonzeroDistances_le.{u} {α : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ C' > 0, ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Fintype Fˣ],
      Odd (Fintype.card F) → q₀ ≤ Fintype.card F →
      ∀ {m : ℕ}, 1 ≤ m →
      ∀ (Q : QuadraticForm F (Fin (2 * m) → F)), Q.Nondegenerate →
      ∀ (E : Set (Fin (2 * m) → F)),
        ((nonzeroDistances Q E).card : ℝ) ≤ α * ((Fintype.card F : ℝ) - 1) →
        (E.ncard : ℝ) ≤ C' * (Fintype.card F : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 3) := by
  obtain ⟨c, hc, q₁, hcert⟩ := exists_kloosterman_dual_certificates.{u} hα0 hα
  let q₂ : ℕ := max q₁ (max 8 (Nat.ceil (max (c ^ 3) ((4 / c) ^ 3)) + 1))
  let C' : ℝ := max (1 + c⁻¹) (10 / c)
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C', hC'_pos, q₂, ?_⟩
  intro F _ _ _ hodd hq₂ m hm Q hQ E hT_le
  set q : ℝ := (Fintype.card F : ℝ)
  set r : ℝ := q ^ ((1 : ℝ) / 3)
  have hq8 : (8 : ℝ) ≤ q := by
    have h8 : 8 ≤ q₂ := le_trans (le_max_left 8 _) (le_max_right q₁ _)
    dsimp only [q]
    exact_mod_cast le_trans h8 hq₂
  have hq_pos : 0 < q := by linarith
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_cube : r ^ 3 = q := rpow_one_third_cubed hq_pos.le
  have hr_ge_two : 2 ≤ r := by
    refine le_of_pow_three_le hr_nonneg ?_
    rw [hr_cube]
    linarith
  have hr_pos : 0 < r := by linarith
  have hceil_le : max (c ^ 3) ((4 / c) ^ 3) ≤ q := by
    have hnat : Nat.ceil (max (c ^ 3) ((4 / c) ^ 3)) ≤ Fintype.card F := by
      have h1 : Nat.ceil (max (c ^ 3) ((4 / c) ^ 3)) + 1 ≤ q₂ :=
        le_trans (le_max_right 8 _) (le_max_right q₁ _)
      omega
    exact le_trans (Nat.le_ceil _) (by dsimp only [q]; exact_mod_cast hnat)
  have hc_le_r : c ≤ r := by
    refine le_of_pow_three_le hr_nonneg ?_
    rw [hr_cube]
    exact le_trans (le_max_left _ _) hceil_le
  have h4c_le_r : 4 / c ≤ r := by
    refine le_of_pow_three_le hr_nonneg ?_
    rw [hr_cube]
    exact le_trans (le_max_right _ _) hceil_le
  have hcr_inv_le_one : c * r⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hr_pos]
    exact hc_le_r
  have hgap : c / 2 * r⁻¹ ≤ c * r⁻¹ - 2 / q := by
    have hr_le_sq : r ≤ r ^ 2 := by nlinarith
    have h4_le : 4 / c ≤ r ^ 2 := le_trans h4c_le_r hr_le_sq
    have h4_mul : 4 ≤ r ^ 2 * c := (div_le_iff₀ hc).mp h4_le
    rw [← hr_cube]
    field_simp [hr_pos.ne']
    linarith
  rw [rpow_nat_add_one_third hq_pos m]
  have hqm_ge_one : 1 ≤ q ^ m := one_le_pow₀ (by linarith)
  have hqmr_ge_one : 1 ≤ q ^ m * r := by nlinarith
  have hC'_ge_one : 1 ≤ C' := by
    have : 1 ≤ 1 + c⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hc.le)
    exact le_trans this (le_max_left _ _)
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Set.ncard_empty, Nat.cast_zero]
    positivity
  rcases (nonzeroDistances Q E).eq_empty_or_nonempty with hT_empty | hT_ne
  · have hE_pow := ncard_le_pow_of_nonzeroDistances_eq_empty hodd hm hQ hT_empty
    calc
      (E.ncard : ℝ) ≤ q ^ m := hE_pow
      _ ≤ C' * (q ^ m * r) := by nlinarith
  have hT_pos : 1 ≤ (nonzeroDistances Q E).card := Finset.Nonempty.card_pos hT_ne
  have hq₁_le : q₁ ≤ Fintype.card F := le_trans (le_max_left _ _) hq₂
  obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
  obtain ⟨⟨μ_neg, hμ_neg⟩, ⟨μ_pos, hμ_pos⟩⟩ :=
    hcert F hq₁_le hχ (nonzeroDistances Q E) hT_pos hT_le
  have hpart := ncard_eq_one_add_innerDistZero_add_sum Q hE
  have ha0_nonneg : 0 ≤ innerDistZero Q E := innerDistZero_nonneg Q E
  have hsum_nonneg : 0 ≤ ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t :=
    Finset.sum_nonneg fun t _ ↦ innerDistVal_nonneg Q E t
  have hrpow_inv : q ^ (-(1 : ℝ) / 3) = r⁻¹ := rpow_neg_one_third hq_pos.le
  rcases formSign_eq_one_or_neg_one hodd hQ with hSign | hSign
  · -- Case 1: `formSign Q = 1`
    have havg := sum_weights_delsarte_ge_zero hodd hQ hχ E μ_neg
    rw [hSign, one_mul, one_mul] at havg
    have hsum_le : ∑ t ∈ nonzeroDistances Q E,
          (∑ s : Fˣ, μ_neg.weights s * kloostermanSumVal χ ((s : F) * (t : F))) *
            innerDistVal Q E t ≤
        (-c * r⁻¹) * ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_bound := hμ_neg t ht
      rw [hrpow_inv] at ht_bound
      exact mul_le_mul_of_nonneg_right ht_bound (innerDistVal_nonneg Q E t)
    have hineq1 : innerDistZero Q E +
        c * r⁻¹ * ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t ≤ q ^ m - 1 := by
      linarith
    have hineq2 : c * r⁻¹ * ((E.ncard : ℝ) - 1) ≤ q ^ m - 1 := by
      have hE_sub : (E.ncard : ℝ) - 1 =
          innerDistZero Q E + ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t := by
        linarith
      rw [hE_sub, mul_add]
      have ha0_scale : c * r⁻¹ * innerDistZero Q E ≤ innerDistZero Q E :=
        mul_le_of_le_one_left ha0_nonneg hcr_inv_le_one
      linarith
    have hE_sub_le : (E.ncard : ℝ) - 1 ≤ c⁻¹ * (q ^ m * r) := by
      have hmul := mul_le_mul_of_nonneg_left hineq2 (div_nonneg hr_pos.le hc.le)
      have hlhs : r / c * (c * r⁻¹ * ((E.ncard : ℝ) - 1)) = (E.ncard : ℝ) - 1 := by
        field_simp [hc.ne', hr_pos.ne']
      rw [hlhs] at hmul
      have hrhs : r / c * (q ^ m - 1) ≤ c⁻¹ * (q ^ m * r) := by
        have : r / c * (q ^ m - 1) = c⁻¹ * (q ^ m * r) - r / c := by ring
        have hrc_pos : 0 ≤ r / c := by positivity
        linarith
      exact le_trans hmul hrhs
    have hC'_ge : 1 + c⁻¹ ≤ C' := le_max_left _ _
    nlinarith
  · -- Case 2: `formSign Q = -1`
    have havg := sum_weights_delsarte_ge_zero hodd hQ hχ E μ_pos
    rw [hSign] at havg
    have hsum_ge : c * r⁻¹ * ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t ≤
        ∑ t ∈ nonzeroDistances Q E,
          (∑ s : Fˣ, μ_pos.weights s * kloostermanSumVal χ ((s : F) * (t : F))) *
            innerDistVal Q E t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_bound := hμ_pos t ht
      rw [hrpow_inv] at ht_bound
      exact mul_le_mul_of_nonneg_right ht_bound (innerDistVal_nonneg Q E t)
    have hineq1 : c * r⁻¹ * ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t ≤
        q ^ m + 1 + innerDistZero Q E := by
      linarith
    have hineq2 : c * r⁻¹ * ((E.ncard : ℝ) - 1) ≤ q ^ m + 1 + 2 * innerDistZero Q E := by
      have hE_sub : (E.ncard : ℝ) - 1 =
          innerDistZero Q E + ∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t := by
        linarith
      rw [hE_sub, mul_add]
      have ha0_scale : c * r⁻¹ * innerDistZero Q E ≤ innerDistZero Q E :=
        mul_le_of_le_one_left ha0_nonneg hcr_inv_le_one
      linarith
    have hz : innerDistZero Q E ≤ q ^ (m - 1) + (E.ncard : ℝ) / q :=
      innerDistZero_le_pow_sub_one_of_formSign_eq_neg_one hodd hQ hSign E
    have hineq3 : (c * r⁻¹ - 2 / q) * (E.ncard : ℝ) ≤
        q ^ m + 1 + 2 * q ^ (m - 1) + c * r⁻¹ := by
      have hsub : c * r⁻¹ * ((E.ncard : ℝ) - 1) = c * r⁻¹ * (E.ncard : ℝ) - c * r⁻¹ := by ring
      have hdiv : 2 * ((E.ncard : ℝ) / q) = 2 / q * (E.ncard : ℝ) := by ring
      linarith
    have hrhs_le : q ^ m + 1 + 2 * q ^ (m - 1) + c * r⁻¹ ≤ 5 * q ^ m := by
      have hpow_sub := pow_sub_one_le_pow (by linarith : 1 ≤ q) hm
      linarith
    have hlhs_ge : c / 2 * r⁻¹ * (E.ncard : ℝ) ≤ (c * r⁻¹ - 2 / q) * (E.ncard : ℝ) :=
      mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
    have hmain_ineq : c / 2 * r⁻¹ * (E.ncard : ℝ) ≤ 5 * q ^ m :=
      le_trans hlhs_ge (le_trans hineq3 hrhs_le)
    have hE_le : (E.ncard : ℝ) ≤ 10 / c * (q ^ m * r) := by
      have hmul := mul_le_mul_of_nonneg_left hmain_ineq (by positivity : 0 ≤ 2 * r / c)
      have hlhs : 2 * r / c * (c / 2 * r⁻¹ * (E.ncard : ℝ)) = (E.ncard : ℝ) := by
        field_simp [hc.ne', hr_pos.ne']
      have hrhs : 2 * r / c * (5 * q ^ m) = 10 / c * (q ^ m * r) := by ring
      rw [hlhs, hrhs] at hmul
      exact hmul
    have hC'_ge : 10 / c ≤ C' := le_max_right _ _
    nlinarith

/-- Finite field Erdős--Falconer distance bound via Delsarte linear programming: for every
$0 < \alpha < 1/2$, there exist $C_\alpha > 0$ and $q_\alpha \in \mathbb{N}$ such that for every
finite field $F$ of odd cardinality $|F| \ge q_\alpha$, every $m \ge 1$, every nondegenerate
quadratic form $Q$ on $F^{2m}$, and every subset $E \subseteq F^{2m}$ with
$|E| \ge C_\alpha |F|^{m + 1/3}$, one has $|\Delta_Q(E)| > 1 + \alpha(|F| - 1)$. -/
theorem erdos_falconer_distance_bound.{u} {α : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∃ C > 0, ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F],
      Odd (Fintype.card F) → q₀ ≤ Fintype.card F →
      ∀ {m : ℕ}, 1 ≤ m →
      ∀ (Q : QuadraticForm F (Fin (2 * m) → F)), Q.Nondegenerate →
      ∀ (E : Set (Fin (2 * m) → F)),
        C * (Fintype.card F : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 3) ≤ (E.ncard : ℝ) →
        1 + α * ((Fintype.card F : ℝ) - 1) < ((distanceSet Q E).ncard : ℝ) := by
  obtain ⟨C', hC'_pos, q₀, hcontra⟩ := ncard_le_of_card_nonzeroDistances_le.{u} hα0 hα
  refine ⟨C' + 1, by positivity, q₀, ?_⟩
  intro F _ _ hodd hq₀ m hm Q hQ E hE_large
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := three_le_card_of_odd hodd
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hrpow_pos : 0 < (Fintype.card F : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hq_pos _
  have hE_pos_real : (0 : ℝ) < (E.ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) hE_large
  have hE_ne : E.Nonempty := by
    refine (Set.ncard_pos (Set.toFinite E)).mp ?_
    exact_mod_cast hE_pos_real
  have hT_gt : α * ((Fintype.card F : ℝ) - 1) < ((nonzeroDistances Q E).card : ℝ) := by
    by_contra hle
    push Not at hle
    have hupper := hcontra F hodd hq₀ hm Q hQ E hle
    linarith [mul_lt_mul_of_pos_right (lt_add_one C') hrpow_pos]
  have hdist := ncard_distanceSet_eq_one_add_card_nonzeroDistances Q hE_ne
  have hdist_real : ((distanceSet Q E).ncard : ℝ) =
      1 + ((nonzeroDistances Q E).card : ℝ) := by
    exact_mod_cast hdist
  linarith

/-! ### 4. Uniform linear growth corollaries across all odd-order finite fields -/

/-- Uniform linear distance-set growth for arbitrary nondegenerate quadratic forms in even
dimension: there exist universal constants $C > 0$ and $c > 0$ such that for every odd-order
finite field $F$, every $m \ge 1$, every nondegenerate quadratic form $Q$ on $F^{2m}$, and every
$E \subseteq F^{2m}$ with $|E| \ge C |F|^{m + 1/3}$, one has $|\Delta_Q(E)| \ge c |F|$. -/
theorem erdos_falconer_linear_distance_growth.{u} :
    ∃ C > 0, ∃ c > 0, ∀ (F : Type u) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      ∀ {m : ℕ}, 1 ≤ m →
      ∀ (Q : QuadraticForm F (Fin (2 * m) → F)), Q.Nondegenerate →
      ∀ (E : Set (Fin (2 * m) → F)),
        C * (Fintype.card F : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 3) ≤ (E.ncard : ℝ) →
        c * (Fintype.card F : ℝ) ≤ ((distanceSet Q E).ncard : ℝ) := by
  obtain ⟨C₁, hC₁, q₀, hmain⟩ :=
    erdos_falconer_distance_bound.{u} (α := 1 / 4) (by norm_num) (by norm_num)
  let C : ℝ := max C₁ 2
  let M : ℝ := max (q₀ : ℝ) 3
  let c : ℝ := min (1 / 4) (2 / M)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), c, hc_pos, ?_⟩
  intro F _ _ hodd m hm Q hQ E hE_large
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq3 : 3 ≤ q := by dsimp only [q]; exact_mod_cast three_le_card_of_odd hodd
  have hq_pos : 0 < q := by linarith
  by_cases hq₀ : q₀ ≤ Fintype.card F
  · have hC₁_le : C₁ * q ^ ((m : ℝ) + (1 : ℝ) / 3) ≤ (E.ncard : ℝ) := by
      refine le_trans ?_ hE_large
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hgt := hmain F hodd hq₀ hm Q hQ E hC₁_le
    have hc_le : c ≤ 1 / 4 := min_le_left _ _
    have h1 : c * q ≤ 1 / 4 * q := mul_le_mul_of_nonneg_right hc_le hq_pos.le
    linarith
  · push Not at hq₀
    have hq_le_M : q ≤ M := by
      have hlt : q < (q₀ : ℝ) := by dsimp only [q]; exact_mod_cast hq₀
      exact le_trans hlt.le (le_max_left _ _)
    have hr_ge_one : 1 ≤ q ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hqm_pos : 0 < q ^ m := by positivity
    have h2_le : 2 * q ^ m ≤ (E.ncard : ℝ) := by
      calc
        2 * q ^ m ≤ 2 * (q ^ m * q ^ ((1 : ℝ) / 3)) := by nlinarith
        _ = 2 * q ^ ((m : ℝ) + (1 : ℝ) / 3) := by rw [← rpow_nat_add_one_third hq_pos m]
        _ ≤ C * q ^ ((m : ℝ) + (1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ (E.ncard : ℝ) := hE_large
    have hE_ne : E.Nonempty := by
      refine (Set.ncard_pos (Set.toFinite E)).mp ?_
      have : (0 : ℝ) < (E.ncard : ℝ) := by linarith
      exact_mod_cast this
    have hT_ne : (nonzeroDistances Q E).Nonempty := by
      by_contra hT_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
      have hle := ncard_le_pow_of_nonzeroDistances_eq_empty hodd hm hQ hT_empty
      linarith
    have hT_pos : 1 ≤ (nonzeroDistances Q E).card := Finset.Nonempty.card_pos hT_ne
    have hdist := ncard_distanceSet_eq_one_add_card_nonzeroDistances Q hE_ne
    have hdist_ge_two : (2 : ℝ) ≤ ((distanceSet Q E).ncard : ℝ) := by
      have : 2 ≤ (distanceSet Q E).ncard := by omega
      exact_mod_cast this
    have hc_le : c ≤ 2 / M := min_le_right _ _
    have hcq_le_two : c * q ≤ 2 := by
      calc
        c * q ≤ 2 / M * q := mul_le_mul_of_nonneg_right hc_le hq_pos.le
        _ ≤ 2 / M * M := mul_le_mul_of_nonneg_left hq_le_M (by positivity)
        _ = 2 := div_mul_cancel₀ 2 hM_pos.ne'
    exact le_trans hcq_le_two hdist_ge_two

/-- Uniform linear distance-set growth for the standard Euclidean quadratic form
$d(x) = \sum_{i=1}^{2m} x_i^2$ on $F^{2m}$ across all odd-order finite fields. -/
theorem erdos_falconer_euclidean_distance_growth.{u} :
    ∃ C > 0, ∃ c > 0, ∀ (F : Type u) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      ∀ {m : ℕ}, 1 ≤ m →
      ∀ (E : Set (Fin (2 * m) → F)),
        C * (Fintype.card F : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 3) ≤ (E.ncard : ℝ) →
        c * (Fintype.card F : ℝ) ≤ ((distanceSet (euclideanForm F (2 * m)) E).ncard : ℝ) := by
  obtain ⟨C, hC, c, hc, hgen⟩ := erdos_falconer_linear_distance_growth.{u}
  refine ⟨C, hC, c, hc, fun F _ _ hodd m hm E hE ↦ ?_⟩
  exact hgen F hodd hm (euclideanForm F (2 * m)) (euclideanForm_nondegenerate hodd (2 * m)) E hE

/-! ### 5. Intended-domain joint satisfiability in dimension $4$ for both sign regimes -/

/-- Joint intended-domain non-vacuity witness in dimension $2m = 4$ ($m = 2$): for any parameters
$C > 0$ and $q_0 \in \mathbb{N}$ (in particular the constants of `erdos_falconer_distance_bound`),
there exist an odd prime $p \ge q_0$, two nondegenerate quadratic forms $Q_+, Q_-$ on
$\mathbb{F}_p^4$ with opposite signs $\varepsilon_{Q_+} = 1$ and $\varepsilon_{Q_-} = -1$, and a
proper nonempty subset $E \subsetneq \mathbb{F}_p^4$ satisfying $|E| \ge C p^{2 + 1/3}$. -/
theorem exists_joint_nonvacuity_dim4_both_signs (C : ℝ) (hC : 0 < C) (q₀ : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      Odd (Fintype.card (ZMod p)) ∧
      q₀ ≤ Fintype.card (ZMod p) ∧
      ∃ (Q_pos Q_neg : QuadraticForm (ZMod p) (Fin (2 * 2) → ZMod p))
        (E : Set (Fin (2 * 2) → ZMod p)),
        Q_pos.Nondegenerate ∧
        Q_neg.Nondegenerate ∧
        formSign Q_pos = 1 ∧
        formSign Q_neg = -1 ∧
        E.Nonempty ∧
        E ≠ Set.univ ∧
        C * (Fintype.card (ZMod p) : ℝ) ^ ((2 : ℝ) + (1 : ℝ) / 3) ≤ (E.ncard : ℝ) := by
  let N : ℕ := max (max q₀ 5) (2 * Nat.ceil C + 2)
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes N
  let _ : Fact p.Prime := ⟨hpPrime⟩
  have hp5 : 5 ≤ p := le_trans (le_max_right q₀ 5) (le_trans (le_max_left _ _) hpN)
  have hq₀_le : q₀ ≤ p := le_trans (le_max_left q₀ 5) (le_trans (le_max_left _ _) hpN)
  have hp_odd : Odd p := hpPrime.odd_of_ne_two (by omega)
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hodd : Odd (Fintype.card (ZMod p)) := by simpa [hcard] using hp_odd
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_of_odd_card hodd)
  -- Construct `Q_pos` as the standard 4D Euclidean form (`formSign = 1`).
  let Q_pos : QuadraticForm (ZMod p) (Fin (2 * 2) → ZMod p) := euclideanForm (ZMod p) (2 * 2)
  have hQ_pos : Q_pos.Nondegenerate := euclideanForm_nondegenerate hodd (2 * 2)
  have hSign_pos : formSign Q_pos = 1 := by
    have hdiscr : Q_pos.discr' = 1 := by
      dsimp only [Q_pos]
      rw [euclideanForm_def, QuadraticForm.discr'_weightedSumSquares]
      simp
    rw [formSign_eq, hdiscr, map_one, Int.cast_one, one_mul, ← Int.cast_pow,
      quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), Int.cast_one]
  -- Construct `Q_neg` using a non-square `u ∈ (ZMod p)ˣ` so `formSign Q_neg = -1`.
  obtain ⟨u, hu_not_sq⟩ := FiniteField.exists_nonsquare (ringChar_ne_two_of_odd_card hodd)
  have hu_ne : u ≠ 0 := by
    rintro rfl
    exact hu_not_sq ⟨0, by simp⟩
  let w : Fin (2 * 2) → ZMod p := fun i ↦ if i = 0 then u else 1
  let Q_neg : QuadraticForm (ZMod p) (Fin (2 * 2) → ZMod p) :=
    QuadraticMap.weightedSumSquares (ZMod p) w
  have hQ_neg : Q_neg.Nondegenerate := by
    refine QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_
    dsimp only [w]
    split_ifs
    · exact hu_ne.isUnit.isRegular
    · exact isRegular_one
  have hSign_neg : formSign Q_neg = -1 := by
    have hdiscr : Q_neg.discr' = u := by
      dsimp only [Q_neg]
      rw [QuadraticForm.discr'_weightedSumSquares]
      simp [w]
    have hchar_u : quadraticChar (ZMod p) u = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hu_not_sq
    rw [formSign_eq, hdiscr, hchar_u, ← Int.cast_pow,
      quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
    norm_num
  -- Construct proper nonempty subset `E = {x | x 0 ≠ 0}` of cardinality `(p - 1) * p^3`.
  let E : Set (Fin (2 * 2) → ZMod p) := {x | x 0 ≠ 0}
  have hE_ne : E.Nonempty := ⟨fun _ ↦ 1, one_ne_zero⟩
  have hE_proper : E ≠ Set.univ := by
    intro huniv
    have hmem : (0 : Fin (2 * 2) → ZMod p) ∈ E := by rw [huniv]; trivial
    exact hmem rfl
  have hE_card : E.ncard = (p - 1) * p ^ 3 := by
    let Ec : Set (Fin (2 * 2) → ZMod p) := {x | x 0 = 0}
    have hcompl : Ec = Eᶜ := by
      ext x
      simp [E, Ec]
    have hEc_card : Ec.ncard = p ^ 3 := by
      let e : (Fin 3 → ZMod p) ≃ Ec :=
        { toFun := fun y ↦ ⟨Fin.cons 0 y, by simp [Ec]⟩
          invFun := fun x ↦ Fin.tail x.1
          left_inv := fun y ↦ by simp
          right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            have hx0 : x 0 = 0 := hx
            simpa [hx0] using Fin.cons_self_tail x) }
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card,
        Fintype.card_fun, hcard, Fintype.card_fin]
    have htotal : E.ncard + Eᶜ.ncard = p ^ 4 := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card,
        Fintype.card_fun, hcard, Fintype.card_fin]
    rw [← hcompl, hEc_card] at htotal
    have hp4 : p ^ 4 = (p - 1) * p ^ 3 + p ^ 3 := by
      have hp1 : p - 1 + 1 = p := by omega
      calc
        p ^ 4 = p * p ^ 3 := by ring
        _ = (p - 1 + 1) * p ^ 3 := by rw [hp1]
        _ = (p - 1) * p ^ 3 + p ^ 3 := by ring
    omega
  have hE_large :
      C * (Fintype.card (ZMod p) : ℝ) ^ ((2 : ℝ) + (1 : ℝ) / 3) ≤ (E.ncard : ℝ) := by
    rw [hcard, hE_card]
    push_cast [Nat.one_le_of_lt (by omega : 0 < p)]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_ge : 2 * C + 1 ≤ (p : ℝ) := by
      have hceil_nat : 2 * Nat.ceil C + 2 ≤ p := le_trans (le_max_right _ _) hpN
      have hceil_real : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have hcast : (2 : ℝ) * (Nat.ceil C : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hceil_nat
      linarith
    have hr_le_p : (p : ℝ) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hrpow2 : (p : ℝ) ^ ((2 : ℝ) + (1 : ℝ) / 3) =
        (p : ℝ) ^ 2 * (p : ℝ) ^ ((1 : ℝ) / 3) := by
      simpa using rpow_nat_add_one_third hp_pos 2
    rw [hrpow2]
    have hC_p : C * ((p : ℝ) ^ 2 * (p : ℝ) ^ ((1 : ℝ) / 3)) ≤ C * (p : ℝ) ^ 3 := by
      have h1 : (p : ℝ) ^ 2 * (p : ℝ) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left h1 hC.le
    have h2 : C * (p : ℝ) ^ 3 ≤ ((p : ℝ) - 1) * (p : ℝ) ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    exact le_trans hC_p h2
  exact ⟨p, ⟨hpPrime⟩, hodd, by simpa [hcard] using hq₀_le, Q_pos, Q_neg, E,
    hQ_pos, hQ_neg, hSign_pos, hSign_neg, hE_ne, hE_proper, hE_large⟩

end Papers.arxiv_2606_29965
