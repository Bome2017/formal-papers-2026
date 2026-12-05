module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "Sparse $k$-AP
   Covering Sets and the Arithmetic Kakeya Conjecture", arXiv:2609.02041,
   https://arxiv.org/abs/2609.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ArithmeticKakeya
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_02041.Defs

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relation Between Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture

This module proves that the Katz–Tao Arithmetic Kakeya Conjecture implies that every $k$-AP
covering set has density exponent tending to $1$ as $k \to \infty$, following Section 4 of
Pitchayut Saengrungkongka, *Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture*
(`arXiv:2609.02041`), formalized under standard Lean axioms.

## Main declarations

* `thm_arithmetic_kakeya`: assuming `Int.ArithmeticKakeyaConjecture`, for every `ε > 0` there
  exists `k₀` such that for every `k > k₀` and every `k`-AP covering set `A ⊆ ℕ`,
  `|A ∩ {0, ..., n}| > n ^ (1 - ε)` for all sufficiently large `n`.

## Source correspondence

* `ap_covering_paper.tex`, Section ,
  Theorem : `thm_arithmetic_kakeya`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02041

section KakeyaRelation

private lemma exists_pos_one_div_add_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 1 - ε < 1 / (1 + δ) := by
  by_cases h : 1 ≤ ε
  · refine ⟨1, one_pos, ?_⟩
    linarith
  · have h1ε : 0 < 1 - ε := by linarith
    refine ⟨ε / (2 * (1 - ε)), by positivity, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    have hmul : (1 - ε) * (1 + ε / (2 * (1 - ε))) = 1 - ε / 2 := by
      field_simp [h1ε.ne']
      ring
    linarith

private lemma exists_nat_rpow_lt_sub_rpow (n_cov : ℕ) {p q : ℝ} (hp : 0 < p) (hqp : q < p) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      n_cov < n ∧ (n : ℝ) ^ q < ((n : ℝ) - (n_cov : ℝ)) ^ p := by
  have hdiff : 0 < p - q := sub_pos.mpr hqp
  obtain ⟨M, hM⟩ := exists_nat_gt (((2 : ℝ) ^ p) ^ (1 / (p - q)))
  refine ⟨max (2 * n_cov) M, fun n hn ↦ ?_⟩
  have hn_cov2 : 2 * n_cov < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnM : M < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn_cov : n_cov < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hn_cov, ?_⟩
  have hhalf_le : (n : ℝ) / 2 ≤ (n : ℝ) - (n_cov : ℝ) := by
    have hle : (2 * n_cov : ℕ) ≤ n := hn_cov2.le
    have hcast : ((2 * n_cov : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
    push_cast at hcast
    linarith
  have hpow_gt : (2 : ℝ) ^ p < (n : ℝ) ^ (p - q) := by
    have hMn : ((2 : ℝ) ^ p) ^ (1 / (p - q)) < (n : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.mpr hnM.le)
    calc
      (2 : ℝ) ^ p = (((2 : ℝ) ^ p) ^ (1 / (p - q))) ^ (p - q) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
      _ < (n : ℝ) ^ (p - q) :=
        Real.rpow_lt_rpow (by positivity) hMn hdiff
  have hdiv_lt : (n : ℝ) ^ q < ((n : ℝ) / 2) ^ p := by
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have h1 : (n : ℝ) ^ q < ((2 : ℝ) ^ p)⁻¹ * ((n : ℝ) ^ (p - q) * (n : ℝ) ^ q) := by
      have hmul : (1 : ℝ) < ((2 : ℝ) ^ p)⁻¹ * (n : ℝ) ^ (p - q) := by
        rw [← div_eq_inv_mul, lt_div_iff₀ h2p_pos, one_mul]
        exact hpow_gt
      have hnq_pos : (0 : ℝ) < (n : ℝ) ^ q := Real.rpow_pos_of_pos hn_pos q
      calc
        (n : ℝ) ^ q = 1 * (n : ℝ) ^ q := (one_mul _).symm
        _ < (((2 : ℝ) ^ p)⁻¹ * (n : ℝ) ^ (p - q)) * (n : ℝ) ^ q :=
            mul_lt_mul_of_pos_right hmul hnq_pos
        _ = ((2 : ℝ) ^ p)⁻¹ * ((n : ℝ) ^ (p - q) * (n : ℝ) ^ q) := mul_assoc _ _ _
    have h2 : ((2 : ℝ) ^ p)⁻¹ * ((n : ℝ) ^ (p - q) * (n : ℝ) ^ q) = ((n : ℝ) / 2) ^ p := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel]
      have hinv : ((2 : ℝ) ^ p)⁻¹ = (1 / 2 : ℝ) ^ p := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hinv, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hn_pos.le, one_div,
        inv_mul_eq_div]
    exact h1.trans_eq h2
  have hmono : ((n : ℝ) / 2) ^ p ≤ ((n : ℝ) - (n_cov : ℝ)) ^ p :=
    Real.rpow_le_rpow (by positivity) hhalf_le hp.le
  exact lt_of_lt_of_le hdiv_lt hmono

/-- Conditional on the Arithmetic Kakeya Conjecture, for every `ε > 0` there exists `k₀` such
that for every `k > k₀` and every `k`-AP covering set `A ⊆ ℕ`, we have
`|A ∩ {0, ..., n}| > n ^ (1 - ε)` for all sufficiently large `n`. -/
theorem thm_arithmetic_kakeya (hAK : Int.ArithmeticKakeyaConjecture)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ A : Set ℕ, IsAPCovering k A →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
        (n : ℝ) ^ (1 - ε) < ((A ∩ Set.Icc 0 n).ncard : ℝ) := by
  classical
  obtain ⟨δ, hδ_pos, hexp_lt⟩ := exists_pos_one_div_add_gt hε
  obtain ⟨ℓ, r, _, hr_gt, hr_bound⟩ := Int.exists_rat_gt_neg_one_of_arithmeticKakeya hAK hδ_pos
  let L : ℕ := Finset.univ.lcm fun i : Fin ℓ ↦ (r i).den
  have hL_pos : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    intro hL0
    rw [Finset.lcm_eq_zero_iff] at hL0
    obtain ⟨i, _, hi⟩ := hL0
    exact (r i).pos.ne' hi
  have hden_dvd : ∀ i : Fin ℓ, (r i).den ∣ L :=
    fun i ↦ Finset.dvd_lcm (Finset.mem_univ i)
  let m : Fin ℓ → ℕ := fun i ↦ (L / (r i).den) * ((r i).num + ((r i).den : ℤ)).toNat
  have hnum_pos : ∀ i : Fin ℓ, 0 < (r i).num + ((r i).den : ℤ) := by
    intro i
    have hnum_pos_q : (0 : ℚ) < ((r i).num : ℚ) + ((r i).den : ℚ) := by
      have hden_pos : (0 : ℚ) < ((r i).den : ℚ) := Nat.cast_pos.mpr (r i).pos
      have hmul : -((r i).den : ℚ) < r i * ((r i).den : ℚ) := by
        have := mul_lt_mul_of_pos_right (hr_gt i) hden_pos
        linarith
      rw [Rat.mul_den_eq_num] at hmul
      linarith
    exact_mod_cast hnum_pos_q
  have hm_pos : ∀ i : Fin ℓ, 1 ≤ m i := fun i ↦
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hL_pos (hden_dvd i)) (r i).pos)
      (by have := hnum_pos i; omega)
  have hm_cast : ∀ i : Fin ℓ, (m i : ℚ) = (L : ℚ) * (r i + 1) := by
    intro i
    have hnum_den : (((r i).num + ((r i).den : ℤ)).toNat : ℤ) = (r i).num + ((r i).den : ℤ) :=
      Int.toNat_of_nonneg (hnum_pos i).le
    have hnum_den_q :
        (((r i).num + ((r i).den : ℤ)).toNat : ℚ) = ((r i).num : ℚ) + ((r i).den : ℚ) := by
      rw [← Int.cast_natCast, hnum_den]
      push_cast
      rfl
    have hq_mul : (L / (r i).den) * (r i).den = L := Nat.div_mul_cancel (hden_dvd i)
    have hr_mul : r i * ((r i).den : ℚ) = ((r i).num : ℚ) := Rat.mul_den_eq_num (r i)
    dsimp [m]
    rw [Nat.cast_mul, hnum_den_q]
    calc
      ((L / (r i).den : ℕ) : ℚ) * (((r i).num : ℚ) + ((r i).den : ℚ))
          = ((L / (r i).den : ℕ) : ℚ) * (r i * ((r i).den : ℚ) + ((r i).den : ℚ)) := by
            rw [hr_mul]
      _ = ((L / (r i).den * (r i).den : ℕ) : ℚ) * (r i + 1) := by
            push_cast
            ring
      _ = (L : ℚ) * (r i + 1) := by rw [hq_mul]
  refine ⟨Finset.univ.sup m, fun k hk A hA ↦ ?_⟩
  have hm_mem : ∀ i : Fin ℓ, m i ∈ Finset.Ico 1 k := fun i ↦
    Finset.mem_Ico.mpr ⟨hm_pos i, lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hk⟩
  obtain ⟨n_cov, hcov⟩ := hA
  have hcov_all : ∀ x : ℕ, ∃ d : ℕ,
      n_cov < x → ∀ j ∈ Finset.Ico 1 k, j * d ≤ x ∧ x - j * d ∈ A := by
    intro x
    by_cases hx : n_cov < x
    · obtain ⟨d, hd⟩ := hcov x hx
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose dFn hdFn using hcov_all
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hp_pos : 0 < 1 / (1 + δ) := one_div_pos.mpr h1δ_pos
  obtain ⟨n₀, hn₀⟩ := exists_nat_rpow_lt_sub_rpow n_cov hp_pos hexp_lt
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hn_cov, hrpow_lt⟩ := hn₀ n hn
  let B : Finset (ℤ × ℤ) :=
    (Finset.Ioc n_cov n).image fun x : ℕ ↦
      ((x : ℤ) - (L : ℤ) * (dFn x : ℤ), -((L : ℤ) * (dFn x : ℤ)))
  have hsub_neg1 :
      (Finset.Ioc n_cov n).image (fun x : ℕ ↦ (x : ℚ)) ⊆
        Int.kakeyaProj ((-1 : ℚ) : WithTop ℚ) B := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [Int.mem_kakeyaProj_coe_iff]
    refine ⟨((x : ℤ) - (L : ℤ) * (dFn x : ℤ), -((L : ℤ) * (dFn x : ℤ))),
      Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    push_cast
    ring
  have hcard_neg1 : n - n_cov ≤ (Int.kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card := by
    calc
      n - n_cov = (Finset.Ioc n_cov n).card := (Nat.card_Ioc n_cov n).symm
      _ = ((Finset.Ioc n_cov n).image (fun x : ℕ ↦ (x : ℚ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ (Int.kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card :=
          Finset.card_le_card hsub_neg1
  have hcard_ri : ∀ i : Fin ℓ,
      (Int.kakeyaProj (r i : WithTop ℚ) B).card ≤ (A ∩ Set.Icc 0 n).ncard := by
    intro i
    let S := (Finset.Icc 0 n).filter (· ∈ A)
    have hsub_ri :
        Int.kakeyaProj (r i : WithTop ℚ) B ⊆ S.image (fun a : ℕ ↦ (a : ℚ)) := by
      intro z hz
      rw [Int.mem_kakeyaProj_coe_iff] at hz
      obtain ⟨p, hpB, rfl⟩ := hz
      rw [Finset.mem_image] at hpB
      obtain ⟨x, hx_Ioc, rfl⟩ := hpB
      rw [Finset.mem_Ioc] at hx_Ioc
      obtain ⟨hle, hmemA⟩ := hdFn x hx_Ioc.1 (m i) (hm_mem i)
      refine Finset.mem_image.mpr ⟨x - m i * dFn x, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
        exact ⟨by omega, hmemA⟩
      · rw [Nat.cast_sub hle, Nat.cast_mul, hm_cast i]
        push_cast
        ring
    calc
      (Int.kakeyaProj (r i : WithTop ℚ) B).card
          ≤ (S.image (fun a : ℕ ↦ (a : ℚ))).card := Finset.card_le_card hsub_ri
      _ ≤ S.card := Finset.card_image_le
      _ = (A ∩ Set.Icc 0 n).ncard := (ncard_inter_Icc_zero_eq A n).symm
  have hsup_le :
      Finset.univ.sup (fun i ↦ (Int.kakeyaProj (r i : WithTop ℚ) B).card) ≤
        (A ∩ Set.Icc 0 n).ncard :=
    Finset.sup_le fun i _ ↦ hcard_ri i
  have hr_ineq :
      (n : ℝ) - (n_cov : ℝ) ≤ ((A ∩ Set.Icc 0 n).ncard : ℝ) ^ (1 + δ) := by
    have h1 : (n : ℝ) - (n_cov : ℝ) ≤ ((n - n_cov : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn_cov.le]
    have h2 : ((n - n_cov : ℕ) : ℝ) ≤
        ((Int.kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ) :=
      Nat.cast_le.mpr hcard_neg1
    have h3 : ((Finset.univ.sup (fun i ↦ (Int.kakeyaProj (r i : WithTop ℚ) B).card) : ℕ) : ℝ) ^
        (1 + δ) ≤ ((A ∩ Set.Icc 0 n).ncard : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hsup_le) h1δ_pos.le
    exact le_trans (h1.trans h2) ((hr_bound B).trans h3)
  have h_sub_le_ncard :
      ((n : ℝ) - (n_cov : ℝ)) ^ (1 / (1 + δ)) ≤ ((A ∩ Set.Icc 0 n).ncard : ℝ) := by
    have hpow := Real.rpow_le_rpow (sub_nonneg.mpr (Nat.cast_le.mpr hn_cov.le)) hr_ineq
      (one_div_nonneg.mpr h1δ_pos.le)
    have hcancel : (((A ∩ Set.Icc 0 n).ncard : ℝ) ^ (1 + δ)) ^ (1 / (1 + δ)) =
        ((A ∩ Set.Icc 0 n).ncard : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel h1δ_pos.ne', Real.rpow_one]
    exact hpow.trans_eq hcancel
  exact lt_of_lt_of_le hrpow_lt h_sub_le_ncard

end KakeyaRelation

end Papers.arxiv_2609_02041
