module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

/-!
# Quadratic Pair Split and Odd Divisor Bijections for `c_ψ(n) (mod 2)`

Divisor bijections identifying quadratic pair sets `(p, j)` with odd divisors of `N`
split by divisibility by `3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `card_s3_s4_eq_divisors_odd_not_dvd_three`: odd divisors of `N` not divisible by `3`.
* `card_r2_split_eq`: splitting `3r^2 + r(2j+1) = 2N` by `(2j+1) % 3` and matching the
  `(2j+1) % 3 = 0` piece with odd divisors of `N` divisible by `3`.

## Source correspondence

Supporting divisor-splitting lemmas for Section 2 (`\label{thm:d}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

/-- Odd divisors of `N` not divisible by `3` equal the `6j + 5` and `6j + 1` pair counts. -/
lemma card_s3_s4_eq_divisors_odd_not_dvd_three {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦ p.1 * (6 * p.2 + 5) = N).card +
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦ p.1 * (6 * p.2 + 1) = N).card =
      (N.divisors.filter fun d ↦ Odd d ∧ ¬ 3 ∣ d).card := by
  have hS3 : ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
      p.1 * (6 * p.2 + 5) = N).card = (N.divisors.filter fun d ↦ d % 6 = 5).card := by
    refine Finset.card_nbij' (fun p ↦ 6 * p.2 + 5) (fun d ↦ (N / d, d / 6)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨p.1, by linarith⟩, by omega⟩, by omega⟩)
    · intro d hd
      obtain ⟨hd_mem, hd6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
      have hd_le : d ≤ N := Nat.le_of_dvd (by omega) hd_dvd
      have hmul : N / d * (6 * (d / 6) + 5) = N := by
        rw [show 6 * (d / 6) + 5 = d by omega, Nat.div_mul_cancel hd_dvd]
      have hq1 : 1 ≤ N / d := Nat.div_pos hd_le (by omega)
      have hqN : N / d ≤ N := Nat.div_le_self N d
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN⟩,
          Finset.mem_range.mpr (by omega)⟩, hmul⟩)
    · intro p hp
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      ext <;> dsimp only
      · rw [← heq, Nat.mul_div_cancel _ (by omega)]
      · omega
    · intro d hd
      have hd6 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
      dsimp only; omega
  have hS4 : ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
      p.1 * (6 * p.2 + 1) = N).card = (N.divisors.filter fun d ↦ d % 6 = 1).card := by
    refine Finset.card_nbij' (fun p ↦ 6 * p.2 + 1) (fun d ↦ (N / d, d / 6)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨p.1, by linarith⟩, by omega⟩, by omega⟩)
    · intro d hd
      obtain ⟨hd_mem, hd6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
      have hd_le : d ≤ N := Nat.le_of_dvd (by omega) hd_dvd
      have hmul : N / d * (6 * (d / 6) + 1) = N := by
        rw [show 6 * (d / 6) + 1 = d by omega, Nat.div_mul_cancel hd_dvd]
      have hq1 : 1 ≤ N / d := Nat.div_pos hd_le (by omega)
      have hqN : N / d ≤ N := Nat.div_le_self N d
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN⟩,
          Finset.mem_range.mpr (by omega)⟩, hmul⟩)
    · intro p hp
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      ext <;> dsimp only
      · rw [← heq, Nat.mul_div_cancel _ (by omega)]
      · omega
    · intro d hd
      have hd6 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
      dsimp only; omega
  rw [hS3, hS4, ← Finset.card_union_of_disjoint]
  · congr 1
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Nat.odd_iff]
    constructor
    · rintro (⟨hd, h5⟩ | ⟨hd, h1⟩) <;> exact ⟨hd, by omega, by omega⟩
    · rintro ⟨hd, h2, h3⟩
      rcases (by omega : d % 6 = 5 ∨ d % 6 = 1) with h5 | h1
      · exact Or.inl ⟨hd, h5⟩
      · exact Or.inr ⟨hd, h1⟩
  · rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

/-- Decomposition of `3 * r^2 + r * (2j + 1) = 2 * N` according to `(2j + 1) % 3`, matching
the `0 (mod 3)` class with odd divisors of `N` divisible by `3`. -/
lemma card_r2_split_eq {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N).card =
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (6 * p.2 + 1) = 2 * N).card +
      ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (6 * p.2 + 5) = 2 * N).card +
      (N.divisors.filter fun d ↦ Odd d ∧ 3 ∣ d).card := by
  set R2 := (Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
    3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N
  set R1 := R2.filter fun p ↦ (2 * p.2 + 1) % 3 = 1
  set R2' := R2.filter fun p ↦ (2 * p.2 + 1) % 3 = 2
  set R0 := R2.filter fun p ↦ (2 * p.2 + 1) % 3 = 0
  have hunion : R2 = (R1 ∪ R2') ∪ R0 := by
    ext p
    simp only [R1, R2', R0, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, by rintro ((h | h) | h) <;> exact h.1⟩
    rcases (by omega : (2 * p.2 + 1) % 3 = 1 ∨ (2 * p.2 + 1) % 3 = 2 ∨
        (2 * p.2 + 1) % 3 = 0) with h | h | h
    · exact Or.inl (Or.inl ⟨hp, h⟩)
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr ⟨hp, h⟩
  have hd1 : Disjoint R1 R2' := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [R1, R2', Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (R1 ∪ R2') R0 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [R1, R2', R0, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hR1 : R1.card = ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
      3 * p.1 ^ 2 + p.1 * (6 * p.2 + 1) = 2 * N).card := by
    refine Finset.card_nbij' (fun p ↦ (p.1, p.2 / 3)) (fun q ↦ (q.1, 3 * q.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpR, hmod⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp hpR
      obtain ⟨hp1_box, hp2_box⟩ := Finset.mem_product.mp hp_box
      have hj_lt := Finset.mem_range.mp hp2_box
      have h2j : 2 * p.2 + 1 = 6 * (p.2 / 3) + 1 := by omega
      rw [h2j] at heq
      have hdiv3 : p.2 / 3 < N := by omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp1_box, Finset.mem_range.mpr hdiv3⟩, heq⟩)
    · intro q hq
      obtain ⟨hq_box, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hq1_box, _⟩ := Finset.mem_product.mp hq_box
      have hq1 := (Finset.mem_Icc.mp hq1_box).1
      have h3j_lt : 3 * q.2 < N := by
        have : q.1 * (6 * q.2 + 1) ≤ 2 * N := by nlinarith
        have : 6 * q.2 + 1 ≤ 2 * N := by
          have : 1 * (6 * q.2 + 1) ≤ q.1 * (6 * q.2 + 1) := Nat.mul_le_mul_right _ hq1
          nlinarith
        omega
      have heq' : 3 * q.1 ^ 2 + q.1 * (2 * (3 * q.2) + 1) = 2 * N := by
        linarith [show 2 * (3 * q.2) + 1 = 6 * q.2 + 1 by ring]
      have hmod1 : (2 * (3 * q.2) + 1) % 3 = 1 := by omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq1_box, Finset.mem_range.mpr h3j_lt⟩, heq'⟩, hmod1⟩)
    · intro p hp
      have hmod := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact Prod.ext rfl (by dsimp only; omega)
    · intro q _; exact Prod.ext rfl (by dsimp only; omega)
  have hR2' : R2'.card = ((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
      3 * p.1 ^ 2 + p.1 * (6 * p.2 + 5) = 2 * N).card := by
    refine Finset.card_nbij' (fun p ↦ (p.1, p.2 / 3)) (fun q ↦ (q.1, 3 * q.2 + 2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpR, hmod⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp hpR
      obtain ⟨hp1_box, hp2_box⟩ := Finset.mem_product.mp hp_box
      have hj_lt := Finset.mem_range.mp hp2_box
      have h2j : 2 * p.2 + 1 = 6 * (p.2 / 3) + 5 := by omega
      rw [h2j] at heq
      have hdiv3 : p.2 / 3 < N := by omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp1_box, Finset.mem_range.mpr hdiv3⟩, heq⟩)
    · intro q hq
      obtain ⟨hq_box, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hq1_box, _⟩ := Finset.mem_product.mp hq_box
      have hq1 := (Finset.mem_Icc.mp hq1_box).1
      have h3j_lt : 3 * q.2 + 2 < N := by
        have : q.1 * (6 * q.2 + 5) ≤ 2 * N := by nlinarith
        have : 6 * q.2 + 5 ≤ 2 * N := by
          have : 1 * (6 * q.2 + 5) ≤ q.1 * (6 * q.2 + 5) := Nat.mul_le_mul_right _ hq1
          nlinarith
        omega
      have heq' : 3 * q.1 ^ 2 + q.1 * (2 * (3 * q.2 + 2) + 1) = 2 * N := by
        linarith [show 2 * (3 * q.2 + 2) + 1 = 6 * q.2 + 5 by ring]
      have hmod2 : (2 * (3 * q.2 + 2) + 1) % 3 = 2 := by omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq1_box, Finset.mem_range.mpr h3j_lt⟩, heq'⟩, hmod2⟩)
    · intro p hp
      have hmod := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact Prod.ext rfl (by dsimp only; omega)
    · intro q _; exact Prod.ext rfl (by dsimp only; omega)
  have hR0 : R0.card = (N.divisors.filter fun d ↦ Odd d ∧ 3 ∣ d).card := by
    refine Finset.card_nbij'
      (fun p ↦ 3 * (if Odd p.1 then p.1 else p.1 + (2 * p.2 + 1) / 3))
      (fun d ↦ if d / 3 < 2 * (N / d) then
          (d / 3, 3 * ((2 * (N / d) - d / 3 - 1) / 2) + 1)
        else (2 * (N / d), 3 * ((d / 3 - 2 * (N / d) - 1) / 2) + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpR, hmod⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp hpR
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp_box).1).1
      set m := (2 * p.2 + 1) / 3
      have hm_odd : Odd m := ⟨p.2 / 3, by omega⟩
      have hm_eq : 2 * p.2 + 1 = 3 * m := by omega
      have hfac : 3 * p.1 * (p.1 + m) = 2 * N := by
        rw [hm_eq] at heq
        linarith [show 3 * p.1 * (p.1 + m) = 3 * p.1 ^ 2 + p.1 * (3 * m) by ring]
      dsimp only
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, ?_,
        dvd_mul_right 3 _⟩)
      · split_ifs with hp_odd
        · obtain ⟨k, hk⟩ := hm_odd
          obtain ⟨a, ha⟩ := id hp_odd
          have hsum_ev : p.1 + m = 2 * (a + k + 1) := by omega
          have hmul : 3 * p.1 * (p.1 + m) = 2 * (3 * p.1 * (a + k + 1)) := by
            rw [hsum_ev]; ring
          exact ⟨a + k + 1, by linarith⟩
        · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hp_odd
          have h2a : p.1 = 2 * a := by omega
          have hmul : 3 * p.1 * (p.1 + m) = 2 * (3 * (p.1 + m) * a) := by
            rw [h2a]; ring
          have hN_eq : N = 3 * (p.1 + m) * a := by linarith
          exact ⟨a, hN_eq⟩
      · split_ifs with hp_odd
        · exact Odd.mul ⟨1, rfl⟩ hp_odd
        · have h_odd : Odd (p.1 + m) := (Nat.not_odd_iff_even.mp hp_odd).add_odd hm_odd
          exact Odd.mul ⟨1, rfl⟩ h_odd
    · intro d hd
      obtain ⟨hd_mem, hd_odd, h3d⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      obtain ⟨hd_dvd, hN0⟩ := Nat.mem_divisors.mp hd_mem
      set c := d / 3
      set e := 2 * (N / d)
      have hc_eq : 3 * c = d := Nat.mul_div_cancel' h3d
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hN0)
      have hd_le : d ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd_dvd
      have hN_div : 1 ≤ N / d := Nat.div_pos hd_le hd_pos
      have hce_eq : 3 * c * e = 2 * N := by
        have : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
        linarith [show 3 * c * e = 2 * (d * (N / d)) by
          rw [hc_eq]; dsimp [e]; ring]
      have hc_odd : Odd c := by
        obtain ⟨k, hk⟩ := hd_odd
        exact ⟨k - c, by omega⟩
      have he_ev : Even e := ⟨N / d, by dsimp [e]; omega⟩
      have hne : c ≠ e := fun h ↦ (Nat.not_even_iff_odd.mpr hc_odd) (h ▸ he_ev)
      have hc1 : 1 ≤ c := by obtain ⟨k, hk⟩ := hc_odd; omega
      have he1 : 1 ≤ e := by dsimp [e]; omega
      dsimp only
      split_ifs with hlt
      · have hdiff_odd : Odd (e - c) := by
          obtain ⟨a, ha⟩ := hc_odd; obtain ⟨b, hb⟩ := he_ev; exact ⟨b - a - 1, by omega⟩
        set j := 3 * ((e - c - 1) / 2) + 1
        have h2j : 2 * j + 1 = 3 * (e - c) := by obtain ⟨k, hk⟩ := hdiff_odd; dsimp [j]; omega
        have heq_p : 3 * c ^ 2 + c * (2 * j + 1) = 2 * N := by
          rw [h2j]
          have hce_le : c ≤ e := hlt.le
          have : 3 * c ^ 2 + c * (3 * (e - c)) = 3 * c * e := by
            zify [hce_le]; ring
          rw [this, hce_eq]
        have hcN : c ≤ N := by omega
        have hj_lt : j < N := by
          have : c * (2 * j + 1) + 3 ≤ 2 * N := by nlinarith
          have : 1 * (2 * j + 1) ≤ c * (2 * j + 1) := Nat.mul_le_mul_right _ hc1
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hcN⟩,
            Finset.mem_range.mpr hj_lt⟩, heq_p⟩, by omega⟩)
      · have hgt : e < c := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hdiff_odd : Odd (c - e) := by
          obtain ⟨a, ha⟩ := hc_odd; obtain ⟨b, hb⟩ := he_ev; exact ⟨a - b, by omega⟩
        set j := 3 * ((c - e - 1) / 2) + 1
        have h2j : 2 * j + 1 = 3 * (c - e) := by obtain ⟨k, hk⟩ := hdiff_odd; dsimp [j]; omega
        have heq_p : 3 * e ^ 2 + e * (2 * j + 1) = 2 * N := by
          rw [h2j]
          have hec_le : e ≤ c := hgt.le
          have : 3 * e ^ 2 + e * (3 * (c - e)) = 3 * c * e := by
            zify [hec_le]; ring
          rw [this, hce_eq]
        have heN : e ≤ N := by omega
        have hj_lt : j < N := by
          have : e * (2 * j + 1) + 3 ≤ 2 * N := by nlinarith
          have : 1 * (2 * j + 1) ≤ e * (2 * j + 1) := Nat.mul_le_mul_right _ he1
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1, heN⟩,
            Finset.mem_range.mpr hj_lt⟩, heq_p⟩, by omega⟩)
    · intro p hp
      obtain ⟨hpR, hmod⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hp_box, heq⟩ := Finset.mem_filter.mp hpR
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp_box).1).1
      set m := (2 * p.2 + 1) / 3
      have hm_odd : Odd m := ⟨p.2 / 3, by omega⟩
      have hm_eq : 2 * p.2 + 1 = 3 * m := by omega
      have hfac : 3 * p.1 * (p.1 + m) = 2 * N := by
        rw [hm_eq] at heq
        linarith [show 3 * p.1 * (p.1 + m) = 3 * p.1 ^ 2 + p.1 * (3 * m) by ring]
      dsimp only
      by_cases hp_odd : Odd p.1
      · obtain ⟨a, ha⟩ := id hp_odd
        obtain ⟨b, hb⟩ := hm_odd
        have hmul : 3 * p.1 * (p.1 + m) = 2 * (3 * p.1 * (a + b + 1)) := by
          rw [ha, hb]; ring
        have hN_eq : N = 3 * p.1 * (a + b + 1) := by omega
        have hquo : 2 * (N / (3 * p.1)) = p.1 + m := by
          rw [hN_eq, Nat.mul_div_cancel_left _ (by omega)]; omega
        have hdiv : 3 * p.1 / 3 = p.1 := by omega
        have hlt : 3 * p.1 / 3 < 2 * (N / (3 * p.1)) := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp_odd h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hdiv, hquo]
        exact Prod.ext rfl (by omega)
      · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hp_odd
        have hmul : 3 * p.1 * (p.1 + m) = 2 * (3 * (p.1 + m) * a) := by
          rw [ha]; ring
        have hN_eq : N = 3 * (p.1 + m) * a := by omega
        have hquo : 2 * (N / (3 * (p.1 + m))) = p.1 := by
          rw [hN_eq, Nat.mul_div_cancel_left _ (by omega)]; omega
        have hdiv : 3 * (p.1 + m) / 3 = p.1 + m := by omega
        have hlt : ¬ 3 * (p.1 + m) / 3 < 2 * (N / (3 * (p.1 + m))) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_odd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), hdiv, hquo]
        exact Prod.ext rfl (by obtain ⟨b, hb⟩ := hm_odd; omega)
    · intro d hd
      obtain ⟨hd_mem, hd_odd, h3d⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      set c := d / 3
      set e := 2 * (N / d)
      have hc_eq : 3 * c = d := Nat.mul_div_cancel' h3d
      have hc_odd : Odd c := by obtain ⟨k, hk⟩ := hd_odd; exact ⟨k - c, by omega⟩
      have he_ev : Even e := ⟨N / d, by dsimp [e]; omega⟩
      have hne : c ≠ e := fun h ↦ (Nat.not_even_iff_odd.mpr hc_odd) (h ▸ he_ev)
      dsimp only
      by_cases hlt : c < e
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc_odd h)]
        exact hc_eq
      · have hgt : e < c := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hnot_odd_e : ¬ Odd e := Nat.not_odd_iff_even.mpr he_ev
        have hdiff_odd : Odd (c - e) := by
          obtain ⟨a, ha⟩ := hc_odd; obtain ⟨b, hb⟩ := he_ev; exact ⟨a - b, by omega⟩
        obtain ⟨k, hk⟩ := hdiff_odd
        have hmid : e + (2 * (3 * ((c - e - 1) / 2) + 1) + 1) / 3 = c := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_odd_e), hmid]
        exact hc_eq
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hR1, hR2', hR0]

end Papers.arxiv_2610_20135
