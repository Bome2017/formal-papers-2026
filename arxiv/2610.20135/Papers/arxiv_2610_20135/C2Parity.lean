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

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2610_20135.QuadraticPrelims
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Parity Characterization for $c_2(n)$

Formalization of the coefficient parity characterization of Section 4 (`\label{lem:h}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `lem_h` and `odd_c2_iff_mem_S2Set`: parity characterization
  `Odd (c2 n).natAbs ↔ 24 * n + 5 ∈ S2SetEps 1` (and `∈ S2Set`) via Euler's pentagonal product
  identity and Jacobi's two-square divisor-sum formula (`lem5`).

## Main declarations

* `lem_h`, `odd_c2_iff_mem_S2Set`: parity classification of `c2 n`.

## Source correspondence

Section 4 (`\label{lem:h}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology NumberTheorySymbols

/-! ### Parity Characterization of `c_2(n)` (`\label{lem:h}`) -/

private noncomputable def X4Set (n : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := (24 * n + 5 : ℕ)
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p : ℤ × ℤ ↦
    pentagonal p.1 + 4 * pentagonal p.2 = n

private noncomputable def X5Set (n : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := (24 * n + 5 : ℕ)
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p : ℤ × ℤ ↦
    p.1 ^ 2 + 4 * p.2 ^ 2 = B

private noncomputable def X6Set (n : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := (24 * n + 5 : ℕ)
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p : ℤ × ℤ ↦
    p.1 ^ 2 + p.2 ^ 2 = B

private theorem u_v_mod_six_of_sq_add_four_sq {u v : ℤ} {n : ℕ}
    (huv : u ^ 2 + 4 * v ^ 2 = (24 * n + 5 : ℕ)) :
    (u % 6 = 1 ∨ u % 6 = 5) ∧ (v % 6 = 1 ∨ v % 6 = 5) := by
  push_cast at huv
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have hu4 := int_sq_mod_four u
  have hu_odd : u % 2 = 1 := int_odd_of_sq_mod_four_eq_one (by omega)
  have hu8 := int_sq_mod_eight_of_odd hu_odd
  have hv4 := int_sq_mod_four v
  have hv_odd : v % 2 = 1 := int_odd_of_sq_mod_four_eq_one (by omega)
  have hu3 := int_sq_mod_three u
  have hv3 := int_sq_mod_three v
  have hu_nd3 : u % 3 = 1 ∨ u % 3 = 2 := int_not_dvd_three_of_sq_mod_three_eq_one (by omega)
  have hv_nd3 : v % 3 = 1 ∨ v % 3 = 2 := int_not_dvd_three_of_sq_mod_three_eq_one (by omega)
  exact ⟨by omega, by omega⟩

private theorem card_X5Set_eq_four_mul_card_X4Set (n : ℕ) :
    (X5Set n).card = 4 * (X4Set n).card := by
  classical
  let B : ℤ := (24 * n + 5 : ℕ)
  have hto_pos : ∀ t : ℤ, toPentIdx (6 * t - 1) = t := fun t ↦ by
    rw [toPentIdx_apply, ite_eq_left_iff.mpr (by omega)]; omega
  have hto_neg : ∀ t : ℤ, toPentIdx (-(6 * t - 1)) = t := fun t ↦ by
    rw [toPentIdx_apply, ite_eq_right_iff.mpr (by omega)]; omega
  refine card_eq_four_mul_of_pm_fibers (X5Set n) (X4Set n)
    (fun p ↦ (toPentIdx p.1, toPentIdx p.2))
    (fun q ↦ 6 * q.1 - 1) (fun q ↦ 6 * q.2 - 1)
    ?_ (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [X5Set, X4Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨hu6, hv6⟩ := u_v_mod_six_of_sq_add_four_sq hp.2
    have h1 := twenty_four_mul_pentagonal_add_one (toPentIdx u)
    have h2 := twenty_four_mul_pentagonal_add_one (toPentIdx v)
    rw [six_mul_toPentIdx_sub_one_sq hu6] at h1; rw [six_mul_toPentIdx_sub_one_sq hv6] at h2
    have hsum : (pentagonal (toPentIdx u) : ℤ) + 4 * (pentagonal (toPentIdx v) : ℤ) = (n : ℤ) := by
      have huv := hp.2; push_cast at huv; linarith
    have heq : pentagonal (toPentIdx u) + 4 * pentagonal (toPentIdx v) = n := by exact_mod_cast hsum
    exact ⟨⟨abs_le_of_pentagonal_le (by omega), abs_le_of_pentagonal_le (by omega)⟩, heq⟩
  · rintro ⟨r, s⟩ hq
    simp only [X4Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    have hquad : (6 * r - 1) ^ 2 + 4 * (6 * s - 1) ^ 2 = B := by
      have h1 := twenty_four_mul_pentagonal_add_one r
      have h2 := twenty_four_mul_pentagonal_add_one s
      have hq' : (pentagonal r : ℤ) + 4 * (pentagonal s : ℤ) = (n : ℤ) := by exact_mod_cast hq.2
      dsimp only [B]; push_cast; linarith
    have hB1 : (1 : ℤ) ≤ B := by dsimp only [B]; omega
    have hu_bd : -B ≤ 6 * r - 1 ∧ 6 * r - 1 ≤ B := by
      have : (6 * r - 1) ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (6 * s - 1)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hv_bd : -B ≤ 6 * s - 1 ∧ 6 * s - 1 ≤ B := by
      have : (6 * s - 1) ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (6 * r - 1)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hmem : ∀ {u v : ℤ}, u ^ 2 = (6 * r - 1) ^ 2 → v ^ 2 = (6 * s - 1) ^ 2 →
        -B ≤ u ∧ u ≤ B → -B ≤ v ∧ v ≤ B → (u, v) ∈ X5Set n := fun hu hv hbu hbv ↦ by
      simp only [X5Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hbu, hbv⟩, by linarith⟩
    refine ⟨hmem rfl rfl hu_bd hv_bd, Prod.ext (hto_pos r) (hto_pos s),
      hmem rfl (by ring) hu_bd ⟨by omega, by omega⟩, Prod.ext (hto_pos r) (hto_neg s),
      hmem (by ring) rfl ⟨by omega, by omega⟩ hv_bd, Prod.ext (hto_neg r) (hto_pos s),
      hmem (by ring) (by ring) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
      Prod.ext (hto_neg r) (hto_neg s)⟩
  · rintro ⟨r, s⟩ _ ⟨u, v⟩ hp hπ
    simp only [X5Set, Finset.mem_filter] at hp
    obtain ⟨hu6, hv6⟩ := u_v_mod_six_of_sq_add_four_sq hp.2
    have h1 : toPentIdx u = r := congrArg Prod.fst hπ
    have h2 : toPentIdx v = s := congrArg Prod.snd hπ
    rw [toPentIdx_apply] at h1 h2
    refine ⟨?_, ?_⟩
    · rcases hu6 with h | h
      · right; rw [ite_eq_right_iff.mpr (by omega)] at h1; omega
      · left; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')] at h1; omega
    · rcases hv6 with h | h
      · right; rw [ite_eq_right_iff.mpr (by omega)] at h2; omega
      · left; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')] at h2; omega

private theorem r2_twenty_four_mul_add_five_eq (n : ℕ) :
    (r2 (24 * n + 5) : ℤ) = 8 * (X4Set n).card := by
  let B : ℤ := (24 * n + 5 : ℕ)
  have hr2_eq : r2 (24 * n + 5) = (X6Set n).card := rfl
  set S_ev2 := (X6Set n).filter fun p : ℤ × ℤ ↦ Even p.2
  set S_ev1 := (X6Set n).filter fun p : ℤ × ℤ ↦ Even p.1
  have hpart : X6Set n = S_ev2 ∪ S_ev1 := by
    ext ⟨a, b⟩; simp only [X6Set, S_ev2, S_ev1, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ ?_, by rintro (h | h) <;> exact h.1⟩
    by_cases hb : Even b
    · exact Or.inl ⟨h, hb⟩
    · right; refine ⟨h, ?_⟩
      obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hb
      have hab := h.2; push_cast at hab
      rcases Int.even_or_odd a with ha | ⟨s, hs⟩
      · exact ha
      · exfalso; rw [hs, hr] at hab; ring_nf at hab; omega
  have hdisj : Disjoint S_ev2 S_ev1 := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h2 h1
    simp only [X6Set, S_ev2, S_ev1, Finset.mem_filter] at h2 h1
    obtain ⟨r, hr⟩ := h2.2; obtain ⟨s, hs⟩ := h1.2
    have hab := h2.1.2; push_cast at hab
    rw [hs, hr] at hab; ring_nf at hab; omega
  have hswap : S_ev1.card = S_ev2.card := by
    refine Finset.card_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) <;>
    · intro ⟨a, b⟩ hp
      simp only [X6Set, S_ev2, S_ev1, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by linarith [hp.1.2]⟩, hp.2⟩
  have hX5_eq : (X5Set n).card = S_ev2.card := by
    refine Finset.card_nbij' (fun p ↦ (p.1, 2 * p.2)) (fun p ↦ (p.1, p.2 / 2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [X5Set, X6Set, S_ev2, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨hu1, hu2⟩, _⟩, huv⟩ := hp
      have hB1 : (1 : ℤ) ≤ B := by dsimp only [B]; omega
      have hv2_bd : -B ≤ 2 * v ∧ 2 * v ≤ B := by
        have : (2 * v) ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg u]
        exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨⟨⟨⟨hu1, hu2⟩, hv2_bd⟩, by linarith⟩, ⟨v, by ring⟩⟩
    · intro ⟨a, b⟩ hp
      simp only [X5Set, X6Set, S_ev2, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hab⟩ := hp.1
      obtain ⟨k, hk⟩ := hp.2; have hb_div : b / 2 = k := by omega
      rw [hb_div]; refine ⟨⟨⟨ha1, ha2⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      linarith [hab, show b ^ 2 = 4 * k ^ 2 by rw [hk]; ring]
    · intro ⟨u, v⟩ _; dsimp only; exact Prod.ext rfl (by omega)
    · intro ⟨a, b⟩ hp
      simp only [S_ev2, Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨k, hk⟩ := hp.2; dsimp only; exact Prod.ext rfl (by omega)
  have hcard : r2 (24 * n + 5) = 8 * (X4Set n).card := by
    rw [hr2_eq, hpart, Finset.card_union_of_disjoint hdisj, hswap, ← two_mul, ← hX5_eq,
      card_X5Set_eq_four_mul_card_X4Set]; ring
  exact_mod_cast hcard

private theorem sum_divisors_chiNeg4_twenty_four_mul_add_five (n : ℕ) :
    (∑ d ∈ (24 * n + 5).divisors, chiNeg4 d) = 2 * (X4Set n).card := by
  have h1 := lem5 (show 1 ≤ 24 * n + 5 by omega)
  have h2 := r2_twenty_four_mul_add_five_eq n
  omega

private theorem c2_modEq_card_X4Set (n : ℕ) :
    c2 n ≡ ((X4Set n).card : ℤ) [ZMOD 2] := by
  let B : ℤ := (24 * n + 5 : ℕ)
  exact zmod2_coeff_mul_eq_card_filter (Finset.Icc (-B) B) (Finset.Icc (-B) B)
    pentagonal (fun s ↦ 4 * pentagonal s) _ _ n
    (fun m _ ↦ coeff_pentagonalSeries_zmod2_card fun r hr ↦
      abs_le_of_pentagonal_le (by omega))
    (fun m _ ↦ coeff_expand4_zmod2_card (Finset.Icc (-B) B) pentagonal (pentagonalSeries ℤ)
      fun r hr ↦ coeff_pentagonalSeries_zmod2_card fun s hs ↦
        abs_le_of_pentagonal_le (by omega))

/-- Lemma `lem:h` (`\label{lem:h}`, lines 622–695): for every `n : ℕ`, `c_2(n)` is odd if and
only if `24n + 5 ∈ S_2^{[1]}`. -/
theorem lem_h (n : ℕ) : Odd (c2 n).natAbs ↔ 24 * n + 5 ∈ S2SetEps 1 := by
  have hmod8 : (24 * n + 5) % 8 = 5 := by omega
  rw [← sum_divisors_chiNeg4_modEq_two_iff_of_mod8_five hmod8,
    sum_divisors_chiNeg4_twenty_four_mul_add_five, Int.natAbs_odd, Int.odd_iff]
  have hmod2 : c2 n % 2 = ((X4Set n).card : ℤ) % 2 := c2_modEq_card_X4Set n
  rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul,
    show ((2 : ℤ) : ZMod 4) = (2 : ZMod 4) by decide,
    zmod4_two_mul_eq_two_iff, zmod4_eq_one_or_three_iff_odd, Int.natAbs_odd, Int.odd_iff]
  omega

/-- Equivalent `S_2` formulation of Lemma `lem:h` (`24n + 5` is odd, so `24n + 5 ∉ S_2^{[2]}`). -/
lemma odd_c2_iff_mem_S2Set (n : ℕ) : Odd (c2 n).natAbs ↔ 24 * n + 5 ∈ S2Set := by
  rw [lem_h n, mem_S2Set_iff_mem_S2SetEps_one ⟨12 * n + 2, by omega⟩]

end Papers.arxiv_2610_20135
