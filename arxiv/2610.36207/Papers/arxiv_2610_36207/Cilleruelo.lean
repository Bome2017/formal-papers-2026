/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.GolombRuler

import Mathlib.Algebra.Order.Chebyshev

/-!
# Cilleruelo's Explicit Sidon Discrepancy Bound

Unconditional proof under standard Lean axioms of Cilleruelo's explicit uniform-distribution
discrepancy bound for dense additive Sidon sets in `{1, …, N}`: if `A ⊆ Finset.Icc 1 N` (`1 ≤ N`)
is an additive Sidon set with `(#A : ℝ) = √N - L`, then for every real interval `I` of length
`δ * N` (`0 ≤ δ ≤ 1`) contained in `[0, N + 1]`, the discrepancy `E_I = |(A ∩ I)| - δ * #A`
satisfies

$$|E_I| \le 52 N^{1/4} (1 + \delta^{1/2} N^{1/8}) (1 + L_+^{1/2} N^{-1/8}),
\qquad L_+ = \max\{0, L\}.$$

The proof combines discrete sliding-window first- and second-moment bounds on
`Finset.range (N + m - 1)` at window scale `m = ⌈N^{3/4}⌉₊` with one-sided discrete
Beurling--Selberg window sandwiching over `Finset.Ico p (q + m - 1)` and
`Finset.Ico (p + m - 1) q`, yielding the sharpened leading constant `16` (and hence `52`).

## Main declarations

* `Papers.arxiv_2610_36207.card_lt_sqrt_add_rpow_quarter_add_one_of_subset_Icc`,
  `Papers.arxiv_2610_36207.card_le_three_mul_sqrt_of_subset_Icc`: Erdős--Turán upper bounds for
  additive Sidon subsets of integer intervals `Finset.Icc c (c + N - 1)`.
* `Papers.arxiv_2610_36207.sidonWindow`, `Papers.arxiv_2610_36207.sidon_window_sum_eq`,
  `Papers.arxiv_2610_36207.sidon_window_sum_sq_le`: discrete sliding-window counts and exact
  first- and second-moment bounds for Sidon subsets of `Finset.range N`.
* `Papers.arxiv_2610_36207.cilleruelo_sidon_discrepancy_sixteen`,
  `Papers.arxiv_2610_36207.cilleruelo_sidon_discrepancy`,
  `Papers.arxiv_2610_36207.cilleruelo_golomb_one_discrepancy`: Cilleruelo's discrepancy theorem
  for any interval `I : Set ℝ` with `Set.Ioo a b ⊆ I ⊆ Set.Icc a b` on `Set.IsAddSidon` and
  `IsAddGolomb 1`.
* `Papers.arxiv_2610_36207.cilleruelo_sidon_discrepancy_Icc`,
  `Papers.arxiv_2610_36207.cilleruelo_sidon_discrepancy_Ioc`,
  `Papers.arxiv_2610_36207.cilleruelo_sidon_discrepancy_Ico`,
  `Papers.arxiv_2610_36207.cilleruelo_sidon_discrepancy_Ioo`: decidable `Finset.filter`
  corollaries for closed, half-open, and open real intervals.
* `Papers.arxiv_2610_36207.exists_cilleruelo_sidon_witness`: infinite family of dense parabola
  Sidon sets jointly witnessing all hypotheses and the conclusion of
  `cilleruelo_sidon_discrepancy`.

## Source correspondence

Corresponds to Cilleruelo's Sidon discrepancy theorem (unnumbered Theorem in Subsection 1.3)
of `main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open Finset

section IntegerToNatSidonBridge

private lemma image_sub_toNat_subset_range {N : ℕ} {c : ℤ} {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc c (c + (N : ℤ) - 1)) :
    A.image (fun x : ℤ ↦ (x - c).toNat) ⊆ Finset.range N := by
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨x, hxA, rfl⟩
  exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp (hAN hxA); omega)

private lemma sub_toNat_injOn {N : ℕ} {c : ℤ} {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc c (c + (N : ℤ) - 1)) :
    (A : Set ℤ).InjOn (fun x : ℤ ↦ (x - c).toNat) := by
  intro x hx y hy hxy
  have hxI := Finset.mem_Icc.mp (hAN hx); have hyI := Finset.mem_Icc.mp (hAN hy)
  dsimp only at hxy; omega

private lemma card_image_sub_toNat {N : ℕ} {c : ℤ} {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc c (c + (N : ℤ) - 1)) :
    #(A.image fun x : ℤ ↦ (x - c).toNat) = #A :=
  Finset.card_image_of_injOn (sub_toNat_injOn hAN)

private lemma isAddSidon_image_sub_toNat {N : ℕ} {c : ℤ} {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc c (c + (N : ℤ) - 1)) (hS : Set.IsAddSidon (A : Set ℤ)) :
    Set.IsAddSidon ((A.image fun x : ℤ ↦ (x - c).toNat : Finset ℕ) : Set ℕ) := by
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
  rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, rfl⟩
  rcases Finset.mem_image.mp hx₃ with ⟨y₃, hy₃, rfl⟩
  rcases Finset.mem_image.mp hx₄ with ⟨y₄, hy₄, rfl⟩
  have h₁ := Finset.mem_Icc.mp (hAN hy₁); have h₂ := Finset.mem_Icc.mp (hAN hy₂)
  have h₃ := Finset.mem_Icc.mp (hAN hy₃); have h₄ := Finset.mem_Icc.mp (hAN hy₄)
  rcases hS hy₁ hy₂ hy₃ hy₄ (by omega : y₁ + y₂ = y₃ + y₄) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

private lemma card_le_three_mul_sqrt_of_subset_range {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hSN : S ⊆ Finset.range N) (hS : Set.IsAddSidon (S : Set ℕ)) :
    (#S : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := by
  have hlt := Finset.card_lt_sqrt_add_rpow_quarter_add_one hN hSN hS
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt hN1
  have hq_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  linarith

/-- Erdős--Turán upper bound on the cardinality of an additive Sidon subset of an integer
interval `Finset.Icc c (c + N - 1)` of length `N ≥ 1`. -/
theorem card_lt_sqrt_add_rpow_quarter_add_one_of_subset_Icc {N : ℕ} (hN : 1 ≤ N) {c : ℤ}
    {A : Finset ℤ} (hAN : A ⊆ Finset.Icc c (c + (N : ℤ) - 1))
    (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) < Real.sqrt (N : ℝ) + (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  rw [← card_image_sub_toNat hAN]
  exact Finset.card_lt_sqrt_add_rpow_quarter_add_one hN (image_sub_toNat_subset_range hAN)
    (isAddSidon_image_sub_toNat hAN hS)

/-- Coarse `3 * √N` Erdős--Turán upper bound for an additive Sidon subset of
`Finset.Icc c (c + N - 1)` when `1 ≤ N`. -/
theorem card_le_three_mul_sqrt_of_subset_Icc {N : ℕ} (hN : 1 ≤ N) {c : ℤ} {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc c (c + (N : ℤ) - 1)) (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := by
  rw [← card_image_sub_toNat hAN]
  exact card_le_three_mul_sqrt_of_subset_range hN (image_sub_toNat_subset_range hAN)
    (isAddSidon_image_sub_toNat hAN hS)

end IntegerToNatSidonBridge

section SlidingWindowMoments

/-- Discrete sliding window `{s ∈ S | s ≤ t ∧ t < s + m}` of width `m` ending at `t`. -/
@[nolint defsWithUnderscore]
def sidonWindow (S : Finset ℕ) (m t : ℕ) : Finset ℕ :=
  S.filter fun s ↦ s ≤ t ∧ t < s + m

/-- Definitional unfolding of `sidonWindow`. -/
theorem sidonWindow_def (S : Finset ℕ) (m t : ℕ) :
    sidonWindow S m t = S.filter fun s ↦ s ≤ t ∧ t < s + m := by
  rfl

/-- Membership characterization for `sidonWindow`. -/
@[simp, grind =]
theorem mem_sidonWindow_iff {S : Finset ℕ} {m t s : ℕ} :
    s ∈ sidonWindow S m t ↔ s ∈ S ∧ s ≤ t ∧ t < s + m := by
  simp [sidonWindow]

private lemma sq_card_eq_card_add_two_mul_card_lt_nat (W : Finset ℕ) :
    #W ^ 2 = #W + 2 * #{x ∈ W ×ˢ W | x.1 < x.2} := by
  set u : Finset (ℕ × ℕ) := {x ∈ W ×ˢ W | x.1 < x.2}
  set v : Finset (ℕ × ℕ) := {x ∈ W ×ˢ W | x.2 < x.1}
  have disj : Disjoint u v := by grind [Finset.disjoint_left]
  have union : u.disjUnion v disj = W.offDiag := by grind
  have swap : #u = #v := Finset.card_equiv (Equiv.prodComm ℕ ℕ) (by grind)
  have hcard : #u + #v = #W * #W - #W := by
    rw [← Finset.card_disjUnion u v disj, union, Finset.offDiag_card]
  have hle : #W ≤ #W * #W := Nat.le_mul_self #W
  have hsq : #W ^ 2 = #W * #W := sq #W
  omega

/-- Exact first moment of discrete sliding-window counts over `Finset.range (N + m - 1)` for any
subset `S ⊆ Finset.range N` and window width `m ≥ 1`. -/
theorem sidon_window_sum_eq {N m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hSN : S ⊆ Finset.range N) :
    ∑ t ∈ Finset.range (N + m - 1), #(sidonWindow S m t) = m * #S := by
  have h_per_s : ∀ s ∈ S, #{t ∈ Finset.range (N + m - 1) | s ≤ t ∧ t < s + m} = m := by
    intro s hs
    have hsN : s < N := Finset.mem_range.mp (hSN hs)
    have h_eq : {t ∈ Finset.range (N + m - 1) | s ≤ t ∧ t < s + m} = Finset.Ico s (s + m) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h_eq, Nat.card_Ico, Nat.add_sub_cancel_left]
  simp_rw [sidonWindow_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  rw [Finset.sum_congr rfl h_per_s, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Second-moment upper bound for discrete sliding-window counts of an additive Sidon subset
`S ⊆ Finset.range N` at window width `m ≥ 1`. -/
theorem sidon_window_sum_sq_le {N m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (hSN : S ⊆ Finset.range N) (hS : Set.IsAddSidon (S : Set ℕ)) :
    ∑ t ∈ Finset.range (N + m - 1), #(sidonWindow S m t) ^ 2 ≤ m * (#S + m - 1) := by
  let T := N + m - 1
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ p.2 < p.1 + m
  have h_pairs_t (t : ℕ) :
      {x ∈ sidonWindow S m t ×ˢ sidonWindow S m t | x.1 < x.2} =
        {p ∈ P | p.2 ≤ t ∧ t < p.1 + m} := by
    ext ⟨a, b⟩
    simp only [mem_sidonWindow_iff, P, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨ha, _, htam⟩, hb, hbt, _⟩, hab⟩ ↦ ⟨⟨⟨ha, hb⟩, hab, by omega⟩, hbt, htam⟩,
      fun ⟨⟨⟨ha, hb⟩, hab, _⟩, hbt, htam⟩ ↦ ⟨⟨⟨ha, by omega, htam⟩, hb, hbt, by omega⟩, hab⟩⟩
  have h_per_p : ∀ p ∈ P, #{t ∈ Finset.range T | p.2 ≤ t ∧ t < p.1 + m} = p.1 + m - p.2 := by
    rintro ⟨a, b⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have haN : a < N := Finset.mem_range.mp (hSN hp.1.1)
    have h_eq : {t ∈ Finset.range T | b ≤ t ∧ t < a + m} = Finset.Ico b (a + m) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h_eq, Nat.card_Ico]
  have h_sum_pairs :
      ∑ t ∈ Finset.range T, #{x ∈ sidonWindow S m t ×ˢ sidonWindow S m t | x.1 < x.2} =
        ∑ p ∈ P, (p.1 + m - p.2) := by
    simp_rw [h_pairs_t, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter]
    exact Finset.sum_congr rfl h_per_p
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 + m - p.2
  have hf_inj : (P : Set (ℕ × ℕ)).InjOn f := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hfeq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    simp only [f] at hfeq
    rcases hS hp.1.1 hq.1.2 hq.1.1 hp.1.2 (by omega : a + d = c + b) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  have hf_sub : P.image f ⊆ Finset.range m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨a, b⟩, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    simp only [f, Finset.mem_range]; omega
  have h_two_sum : 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ m * (m - 1) := by
    have h1 : ∑ p ∈ P, (p.1 + m - p.2) = ∑ r ∈ P.image f, r :=
      (Finset.sum_image (f := id) hf_inj).symm
    have h2 : ∑ r ∈ P.image f, r ≤ ∑ r ∈ Finset.range m, r := Finset.sum_le_sum_of_subset hf_sub
    have h3 := Finset.sum_range_id_mul_two m
    omega
  simp_rw [sq_card_eq_card_add_two_mul_card_lt_nat]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sidon_window_sum_eq hm hSN, h_sum_pairs]
  calc
    m * #S + 2 * ∑ p ∈ P, (p.1 + m - p.2) ≤ m * #S + m * (m - 1) :=
      Nat.add_le_add_left h_two_sum (m * #S)
    _ = m * (#S + m - 1) := by rw [← mul_add, Nat.add_sub_assoc hm]

private lemma sidon_window_variance_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {S : Finset ℕ}
    (hSN : S ⊆ Finset.range N) (hS : Set.IsAddSidon (S : Set ℕ))
    {L : ℝ} (hL : (#S : ℝ) = Real.sqrt (N : ℝ) - L) :
    let μ : ℝ := (m : ℝ) * (#S : ℝ) / ((N + m - 1 : ℕ) : ℝ)
    ∑ t ∈ Finset.range (N + m - 1), ((#(sidonWindow S m t) : ℝ) - μ) ^ 2 ≤
      3 * (m : ℝ) * Real.sqrt (N : ℝ) +
        2 * (m : ℝ) ^ 2 * max 0 L / Real.sqrt (N : ℝ) + (m : ℝ) ^ 3 / (N : ℝ) := by
  intro μ
  set T : ℕ := N + m - 1
  let m₁ : ℝ := (m : ℝ) - 1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hm1_nn : 0 ≤ m₁ := sub_nonneg.mpr (by exact_mod_cast hm)
  have hT_cast : (T : ℝ) = (N : ℝ) + m₁ := by
    have hTm : T = N + (m - 1) := by omega
    rw [hTm, Nat.cast_add, Nat.cast_sub hm, Nat.cast_one]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hk_le : (#S : ℝ) ≤ 3 * Real.sqrt (N : ℝ) :=
    card_le_three_mul_sqrt_of_subset_range hN hSN hS
  have h_sum_w : ∑ t ∈ Finset.range T, (#(sidonWindow S m t) : ℝ) = (m : ℝ) * (#S : ℝ) := by
    exact_mod_cast sidon_window_sum_eq hm hSN
  have h_sum_sq :
      ∑ t ∈ Finset.range T, (#(sidonWindow S m t) : ℝ) ^ 2 ≤ (m : ℝ) * ((#S : ℝ) + m₁) := by
    have hnat := sidon_window_sum_sq_le hm hSN hS
    rw [Nat.add_sub_assoc hm #S] at hnat
    have hreal : ((∑ t ∈ Finset.range T, #(sidonWindow S m t) ^ 2 : ℕ) : ℝ) ≤
        ((m * (#S + (m - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hm, m₁] using hreal
  have h_expand :
      ∑ t ∈ Finset.range T, ((#(sidonWindow S m t) : ℝ) - μ) ^ 2 =
        (∑ t ∈ Finset.range T, (#(sidonWindow S m t) : ℝ) ^ 2) - (T : ℝ) * μ ^ 2 := by
    have h1 : ∀ t : ℕ, ((#(sidonWindow S m t) : ℝ) - μ) ^ 2 =
        (#(sidonWindow S m t) : ℝ) ^ 2 - (2 * μ * (#(sidonWindow S m t) : ℝ) - μ ^ 2) :=
      fun _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h_sum_w,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hμT : (T : ℝ) * μ = (m : ℝ) * (#S : ℝ) := mul_div_cancel₀ _ hT_pos.ne'
    rw [← hμT]; ring
  have hN_sub_k2 : (N : ℝ) - (#S : ℝ) ^ 2 ≤ 2 * max 0 L * Real.sqrt (N : ℝ) := by
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
    have h1 : (N : ℝ) - (#S : ℝ) ^ 2 = 2 * L * Real.sqrt (N : ℝ) - L ^ 2 := by
      calc (N : ℝ) - (#S : ℝ) ^ 2 = Real.sqrt (N : ℝ) ^ 2 - (Real.sqrt (N : ℝ) - L) ^ 2 := by
            rw [hsq, hL]
        _ = 2 * L * Real.sqrt (N : ℝ) - L ^ 2 := by ring
    have h2 : 2 * L * Real.sqrt (N : ℝ) ≤ 2 * max 0 L * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 L]) hsqrt_pos.le
    linarith [sq_nonneg L]
  have hTV :
      (T : ℝ) * (∑ t ∈ Finset.range T, ((#(sidonWindow S m t) : ℝ) - μ) ^ 2) ≤
        (T : ℝ) * (3 * (m : ℝ) * Real.sqrt (N : ℝ)) +
          (2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) + (m : ℝ) ^ 3) := by
    rw [h_expand, mul_sub]
    have hTμ2 : (T : ℝ) * ((T : ℝ) * μ ^ 2) = (m : ℝ) ^ 2 * (#S : ℝ) ^ 2 := by
      rw [show μ = (m : ℝ) * (#S : ℝ) / (T : ℝ) from rfl]; field_simp [hT_pos.ne']
    rw [hTμ2]
    have h_alg :
        (T : ℝ) * ((m : ℝ) * ((#S : ℝ) + m₁)) - (m : ℝ) ^ 2 * (#S : ℝ) ^ 2 =
          (T : ℝ) * ((m : ℝ) * (#S : ℝ)) + (m : ℝ) ^ 2 * ((N : ℝ) - (#S : ℝ) ^ 2) +
            (m : ℝ) * (m₁ ^ 2 - (N : ℝ)) := by
      rw [hT_cast]; dsimp [m₁]; ring
    have hm1_sq : m₁ ^ 2 - (N : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hsq_le : m₁ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hm1_nn (by dsimp [m₁]; linarith) 2
      linarith
    calc
      (T : ℝ) * ∑ t ∈ Finset.range T, (#(sidonWindow S m t) : ℝ) ^ 2 -
          (m : ℝ) ^ 2 * (#S : ℝ) ^ 2
        ≤ (T : ℝ) * ((m : ℝ) * ((#S : ℝ) + m₁)) - (m : ℝ) ^ 2 * (#S : ℝ) ^ 2 := by gcongr
      _ = (T : ℝ) * ((m : ℝ) * (#S : ℝ)) + (m : ℝ) ^ 2 * ((N : ℝ) - (#S : ℝ) ^ 2) +
            (m : ℝ) * (m₁ ^ 2 - (N : ℝ)) := h_alg
      _ ≤ (T : ℝ) * ((m : ℝ) * (3 * Real.sqrt (N : ℝ))) +
            (m : ℝ) ^ 2 * (2 * max 0 L * Real.sqrt (N : ℝ)) + (m : ℝ) * (m : ℝ) ^ 2 := by gcongr
      _ = (T : ℝ) * (3 * (m : ℝ) * Real.sqrt (N : ℝ)) +
            (2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) + (m : ℝ) ^ 3) := by ring
  have hdiv :
      ∑ t ∈ Finset.range T, ((#(sidonWindow S m t) : ℝ) - μ) ^ 2 ≤
        3 * (m : ℝ) * Real.sqrt (N : ℝ) +
          (2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) + (m : ℝ) ^ 3) / (T : ℝ) := by
    have hdiv0 := div_le_div_of_nonneg_right hTV hT_pos.le
    rwa [mul_div_cancel_left₀ _ hT_pos.ne', add_div,
      mul_div_cancel_left₀ _ hT_pos.ne'] at hdiv0
  have hfrac_le :
      (2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) + (m : ℝ) ^ 3) / (T : ℝ) ≤
        (2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) + (m : ℝ) ^ 3) / (N : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith)
  have h_split :
      (2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) + (m : ℝ) ^ 3) / (N : ℝ) =
        2 * (m : ℝ) ^ 2 * max 0 L / Real.sqrt (N : ℝ) + (m : ℝ) ^ 3 / (N : ℝ) := by
    rw [add_div]; congr 1
    rw [div_eq_div_iff hN_pos.ne' hsqrt_pos.ne']
    calc 2 * (m : ℝ) ^ 2 * max 0 L * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
        = 2 * (m : ℝ) ^ 2 * max 0 L * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 2 * (m : ℝ) ^ 2 * max 0 L * (N : ℝ) := by rw [Real.mul_self_sqrt hN0]
  linarith

private lemma abs_sum_sidonWindow_sub_card_mul_le {T m : ℕ} {S U : Finset ℕ}
    (hUT : U ⊆ Finset.range T) (μ : ℝ) :
    |(∑ t ∈ U, (#(sidonWindow S m t) : ℝ)) - (#U : ℝ) * μ| ≤
      Real.sqrt ((#U : ℝ) * ∑ t ∈ Finset.range T, ((#(sidonWindow S m t) : ℝ) - μ) ^ 2) := by
  have hsub : (∑ t ∈ U, (#(sidonWindow S m t) : ℝ)) - (#U : ℝ) * μ =
      ∑ t ∈ U, ((#(sidonWindow S m t) : ℝ) - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsub]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (1 : ℕ → ℝ)
    (fun t ↦ (#(sidonWindow S m t) : ℝ) - μ)
  simp only [Pi.one_apply, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg hUT
    (fun t _ _ ↦ sq_nonneg ((#(sidonWindow S m t) : ℝ) - μ))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg #U)))

private lemma mul_card_inter_Ico_le_sum_sidonWindow {m p q : ℕ} (hm : 1 ≤ m) (S : Finset ℕ) :
    m * #(S ∩ Finset.Ico p q) ≤ ∑ t ∈ Finset.Ico p (q + m - 1), #(sidonWindow S m t) := by
  simp_rw [sidonWindow_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  calc
    m * #(S ∩ Finset.Ico p q) = ∑ _s ∈ S ∩ Finset.Ico p q, m := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ s ∈ S ∩ Finset.Ico p q, #{t ∈ Finset.Ico p (q + m - 1) | s ≤ t ∧ t < s + m} := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsI := Finset.mem_Ico.mp (Finset.mem_inter.mp hs).2
        have h_eq :
            {t ∈ Finset.Ico p (q + m - 1) | s ≤ t ∧ t < s + m} = Finset.Ico s (s + m) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [h_eq, Nat.card_Ico, Nat.add_sub_cancel_left]
    _ ≤ ∑ s ∈ S, #{t ∈ Finset.Ico p (q + m - 1) | s ≤ t ∧ t < s + m} :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_left

private lemma sum_sidonWindow_le_mul_card_inter_Ico {m p q : ℕ} (S : Finset ℕ) :
    ∑ t ∈ Finset.Ico (p + m - 1) q, #(sidonWindow S m t) ≤ m * #(S ∩ Finset.Ico p q) := by
  simp_rw [sidonWindow_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter]
  have h_zero : ∀ s ∈ S, s ∉ S ∩ Finset.Ico p q →
      #{t ∈ Finset.Ico (p + m - 1) q | s ≤ t ∧ t < s + m} = 0 := by
    intro s hs hnot
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht ⟨hst, htsm⟩
    have htI := Finset.mem_Ico.mp ht
    exact hnot (Finset.mem_inter.mpr ⟨hs, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)
  rw [← Finset.sum_subset Finset.inter_subset_left h_zero]
  calc
    ∑ s ∈ S ∩ Finset.Ico p q, #{t ∈ Finset.Ico (p + m - 1) q | s ≤ t ∧ t < s + m}
      ≤ ∑ _s ∈ S ∩ Finset.Ico p q, m := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hsub :
              {t ∈ Finset.Ico (p + m - 1) q | s ≤ t ∧ t < s + m} ⊆ Finset.Ico s (s + m) :=
            fun t ht ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
          exact (Finset.card_le_card hsub).trans_eq
            (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
    _ = m * #(S ∩ Finset.Ico p q) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end SlidingWindowMoments

section IntegerIntervalReduction

private lemma exists_Ico_eq_and_abs_card_sub_le {N : ℕ} {a b δ : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hlen : b - a = δ * (N : ℝ))
    {I : Set ℝ} [DecidablePred (· ∈ I)] (hI_lo : Set.Ioo a b ⊆ I) (hI_hi : I ⊆ Set.Icc a b) :
    ∃ p q : ℕ, p ≤ q ∧ q ≤ N ∧
      ((Finset.range N).filter fun s : ℕ ↦ ((s : ℝ) + 1) ∈ I) = Finset.Ico p q ∧
      |((q - p : ℕ) : ℝ) - δ * (N : ℝ)| ≤ 1 := by
  set J₀ : Finset ℕ := (Finset.range N).filter fun s : ℕ ↦ ((s : ℝ) + 1) ∈ I
  have hba_nn : 0 ≤ b - a := hlen ▸ mul_nonneg hδ0 (Nat.cast_nonneg N)
  have h_ord : ∀ ⦃s₁ s₂ s₃ : ℕ⦄, s₁ ∈ J₀ → s₃ ∈ J₀ → s₁ ≤ s₂ → s₂ ≤ s₃ → s₂ ∈ J₀ := by
    intro s₁ s₂ s₃ hs₁ hs₃ h12 h23
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · exact hs₁
    · rcases eq_or_lt_of_le h23 with rfl | hlt23
      · exact hs₃
      · simp only [J₀, Finset.mem_filter, Finset.mem_range] at hs₁ hs₃ ⊢
        have hs₁I := hI_hi hs₁.2
        have hs₃I := hI_hi hs₃.2
        have hlt1 : (s₁ : ℝ) + 1 < (s₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt12
        have hlt2 : (s₂ : ℝ) + 1 < (s₃ : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt23
        exact ⟨Nat.lt_trans hlt23 hs₃.1, hI_lo ⟨by linarith [hs₁I.1], by linarith [hs₃I.2]⟩⟩
  have h_lower : b - a - 1 ≤ (#J₀ : ℝ) := by
    let c : ℤ := ⌊a⌋ + 1
    let d : ℤ := ⌈b⌉ - 1
    let K : Finset ℤ := Finset.Icc c d
    have hc1 : 1 ≤ c := by have := Int.floor_nonneg.mpr ha; omega
    have hdN : d ≤ (N : ℤ) := by
      have hceil : ⌈b⌉ ≤ (N : ℤ) + 1 := Int.ceil_le.mpr (by push_cast; exact hb)
      omega
    have hK_img : K.image (fun z : ℤ ↦ (z - 1).toNat) ⊆ J₀ := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨z, hzK, rfl⟩
      have hz := Finset.mem_Icc.mp hzK
      have hz1 : 1 ≤ z := le_trans hc1 hz.1
      have hzN : z ≤ (N : ℤ) := le_trans hz.2 hdN
      have hcast : (((z - 1).toNat : ℝ) + 1) = (z : ℝ) := by
        exact_mod_cast (by omega : ((z - 1).toNat : ℤ) + 1 = z)
      simp only [J₀, Finset.mem_filter, Finset.mem_range, hcast]
      have hcz : (⌊a⌋ : ℝ) + 1 ≤ (z : ℝ) := by
        have : (c : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz.1
        have hcr : (c : ℝ) = (⌊a⌋ : ℝ) + 1 := by dsimp [c]; push_cast; rfl
        linarith
      have hzd : (z : ℝ) ≤ (⌈b⌉ : ℝ) - 1 := by
        have : (z : ℝ) ≤ (d : ℝ) := by exact_mod_cast hz.2
        have hdr : (d : ℝ) = (⌈b⌉ : ℝ) - 1 := by dsimp [d]; push_cast; rfl
        linarith
      exact ⟨by omega, hI_lo ⟨by linarith [Int.lt_floor_add_one a],
        by linarith [Int.ceil_lt_add_one b]⟩⟩
    have hK_inj : (K : Set ℤ).InjOn (fun z : ℤ ↦ (z - 1).toNat) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h₁ := le_trans hc1 (Finset.mem_Icc.mp hz₁).1
      have h₂ := le_trans hc1 (Finset.mem_Icc.mp hz₂).1
      dsimp only at heq; omega
    have hcard_le : (#K : ℝ) ≤ (#J₀ : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hK_inj ▸ Finset.card_le_card hK_img)
    have hK_card : (#K : ℝ) = ((d + 1 - c).toNat : ℝ) := by rw [Int.card_Icc]
    have htoNat_ge : ((d + 1 - c : ℤ) : ℝ) ≤ ((d + 1 - c).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat (d + 1 - c)
    have hcd_eq : ((d + 1 - c : ℤ) : ℝ) = (⌈b⌉ : ℝ) - (⌊a⌋ : ℝ) - 1 := by
      dsimp [c, d]; push_cast; ring
    linarith [Int.floor_le a, Int.le_ceil b]
  by_cases hJ : J₀.Nonempty
  · let p : ℕ := J₀.min' hJ
    let umax : ℕ := J₀.max' hJ
    let q : ℕ := umax + 1
    have hp_mem : p ∈ J₀ := Finset.min'_mem J₀ hJ
    have humax_mem : umax ∈ J₀ := Finset.max'_mem J₀ hJ
    have hp_le_umax : p ≤ umax := Finset.min'_le J₀ umax humax_mem
    have hpq : p ≤ q := Nat.le_succ_of_le hp_le_umax
    have hqN : q ≤ N := Finset.mem_range.mp (Finset.mem_filter.mp humax_mem).1
    have hJ_eq : J₀ = Finset.Ico p q := by
      ext s; rw [Finset.mem_Ico]
      exact ⟨fun hs ↦ ⟨Finset.min'_le J₀ s hs, Nat.lt_succ_of_le (Finset.le_max' J₀ s hs)⟩,
        fun ⟨hps, hsq⟩ ↦ h_ord hp_mem humax_mem hps (Nat.le_of_lt_succ hsq)⟩
    have hcard_J : #J₀ = q - p := by rw [hJ_eq, Nat.card_Ico]
    have hpI := hI_hi (Finset.mem_filter.mp hp_mem).2
    have humaxI := hI_hi (Finset.mem_filter.mp humax_mem).2
    have hqp_cast : ((q - p : ℕ) : ℝ) = (umax : ℝ) - (p : ℝ) + 1 := by
      rw [show q - p = umax - p + 1 by omega, Nat.cast_add, Nat.cast_sub hp_le_umax, Nat.cast_one]
    refine ⟨p, q, hpq, hqN, hJ_eq, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [← hlen, ← hcard_J]; linarith
    · rw [← hlen]; linarith [hpI.1, humaxI.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨0, 0, le_rfl, Nat.zero_le N, by rw [hJ]; simp, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [hJ, Finset.card_empty, Nat.cast_zero] at h_lower
      simp only [Nat.sub_self, Nat.cast_zero]; rw [← hlen]; linarith
    · simp only [Nat.sub_self, Nat.cast_zero]; linarith

end IntegerIntervalReduction

section CillerueloDiscrepancy

private lemma sidon_range_Ico_discrepancy_le {N p q : ℕ} (hN : 1 ≤ N) (hpq : p ≤ q)
    (hqN : q ≤ N) {S : Finset ℕ} (hSN : S ⊆ Finset.range N) (hS : Set.IsAddSidon (S : Set ℕ))
    {L δ : ℝ} (hL : (#S : ℝ) = Real.sqrt (N : ℝ) - L) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM_approx : |((q - p : ℕ) : ℝ) - δ * (N : ℝ)| ≤ 1) :
    |(#(S ∩ Finset.Ico p q) : ℝ) - δ * (#S : ℝ)| ≤
      16 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  set M : ℕ := q - p
  set u : ℝ := Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)
  set v : ℝ := Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))
  set m : ℕ := ⌈(N : ℝ) ^ (3 / 4 : ℝ)⌉₊
  set T : ℕ := N + m - 1
  set m₁ : ℝ := (m : ℝ) - 1
  set μ : ℝ := (m : ℝ) * (#S : ℝ) / (T : ℝ)
  set V : ℝ := ∑ t ∈ Finset.range T, ((#(sidonWindow S m t) : ℝ) - μ) ^ 2
  set B : ℝ := (N : ℝ) ^ (1 / 4 : ℝ) * (1 + u) * (1 + v)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := by positivity
  have hN34_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hm_lo : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_hi : (m : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ))]
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) := le_trans hN34_ge1 hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_nat : 1 ≤ m := by exact_mod_cast hm1_ge
  have hm1_nn : 0 ≤ m₁ := sub_nonneg.mpr hm1_ge
  have hT_cast : (T : ℝ) = (N : ℝ) + m₁ := by
    rw [show T = N + (m - 1) by omega, Nat.cast_add, Nat.cast_sub hm_nat, Nat.cast_one]
  have hT_ge_N : (N : ℝ) ≤ (T : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hk_nn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg #S
  have hk_le : (#S : ℝ) ≤ 3 * Real.sqrt (N : ℝ) :=
    card_le_three_mul_sqrt_of_subset_range hN hSN hS
  have hN14_le_B : (N : ℝ) ^ (1 / 4 : ℝ) ≤ B := by
    have huv := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + u) (by linarith : 1 ≤ 1 + v)
    simpa [mul_assoc, B] using
      mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ))
  have hmk_div_N : (m : ℝ) * (#S : ℝ) / (N : ℝ) ≤ 6 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hnum : (m : ℝ) * (#S : ℝ) ≤ 6 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      linarith [mul_le_mul hm_hi hk_le hk_nn (by positivity : 0 ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ))]
    have hrpow :
        (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add_one hN_pos.ne']; norm_num
    rw [hrpow] at hnum; rw [div_le_iff₀ hN_pos]; linarith
  have hMm_le : (M : ℝ) + (m : ℝ) ≤ 3 * (1 + u) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hu2_N34 : u ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) = δ * (N : ℝ) := by
      rw [show u = Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ) from rfl, mul_pow, Real.sq_sqrt hδ0,
        mul_assoc, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hN0,
        ← Real.rpow_add hN_pos]; norm_num
    have hM_hi : (M : ℝ) ≤ u ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) + 1 := by
      linarith [(abs_le.mp hM_approx).2, hu2_N34]
    have h_poly : u ^ 2 + 1 + 2 ≤ 3 * (1 + u) ^ 2 := by
      linarith [show 3 * (1 + u) ^ 2 - (u ^ 2 + 1 + 2) = 2 * u ^ 2 + 6 * u by ring,
        (by positivity : 0 ≤ 2 * u ^ 2 + 6 * u)]
    have hsum : (M : ℝ) + (m : ℝ) ≤ (u ^ 2 + 1 + 2) * (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right h_poly (by positivity))
  have hV_div_m2 : V / (m : ℝ) ^ 2 ≤ 5 * (1 + v) ^ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hV_bound : V ≤ 3 * (m : ℝ) * Real.sqrt (N : ℝ) +
        2 * (m : ℝ) ^ 2 * max 0 L / Real.sqrt (N : ℝ) + (m : ℝ) ^ 3 / (N : ℝ) :=
      sidon_window_variance_le hN hm_nat hSN hS hL
    have h_div : V / (m : ℝ) ^ 2 ≤ 3 * Real.sqrt (N : ℝ) / (m : ℝ) +
        2 * max 0 L / Real.sqrt (N : ℝ) + (m : ℝ) / (N : ℝ) := by
      have h0 := div_le_div_of_nonneg_right hV_bound (sq_nonneg (m : ℝ))
      rwa [show (3 * (m : ℝ) * Real.sqrt (N : ℝ) +
            2 * (m : ℝ) ^ 2 * max 0 L / Real.sqrt (N : ℝ) + (m : ℝ) ^ 3 / (N : ℝ)) /
          (m : ℝ) ^ 2 = 3 * Real.sqrt (N : ℝ) / (m : ℝ) +
            2 * max 0 L / Real.sqrt (N : ℝ) + (m : ℝ) / (N : ℝ) by field_simp [hm_pos.ne']] at h0
    have ht1 : 3 * Real.sqrt (N : ℝ) / (m : ℝ) ≤ 3 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h1 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ 3 * Real.sqrt (N : ℝ)) (by positivity) hm_lo
      have h2 :
          3 * Real.sqrt (N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ) = 3 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hN_pos]; norm_num
      linarith
    have ht2 : 2 * max 0 L / Real.sqrt (N : ℝ) = 2 * v ^ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hv2_N14 : v ^ 2 * (N : ℝ) ^ (1 / 4 : ℝ) = max 0 L := by
        rw [show v = Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ)) from rfl, mul_pow,
          Real.sq_sqrt (le_max_left 0 L), mul_assoc,
          ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul hN0,
          ← Real.rpow_add hN_pos]; norm_num
      rw [← hv2_N14, Real.sqrt_eq_rpow, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub hN_pos]
      norm_num
    have ht3 : (m : ℝ) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hm_hi hN0
      have h2 : 2 * (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) = 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hN_pos.ne']; norm_num
      linarith
    have h_poly : 3 + 2 * v ^ 2 + 2 ≤ 5 * (1 + v) ^ 2 := by
      linarith [show 5 * (1 + v) ^ 2 - (3 + 2 * v ^ 2 + 2) = 3 * v ^ 2 + 10 * v by ring,
        (by positivity : 0 ≤ 3 * v ^ 2 + 10 * v)]
    linarith [mul_le_mul_of_nonneg_right h_poly (by positivity : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)))]
  have h_cs_term : ∀ U : Finset ℕ, (#U : ℝ) ≤ (M : ℝ) + (m : ℝ) →
      Real.sqrt ((#U : ℝ) * V) / (m : ℝ) ≤ 4 * B := by
    intro U hU_le
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdiv_eq : Real.sqrt ((#U : ℝ) * V) / (m : ℝ) =
        Real.sqrt ((#U : ℝ) * (V / (m : ℝ) ^ 2)) := by
      calc Real.sqrt ((#U : ℝ) * V) / (m : ℝ)
          = Real.sqrt ((#U : ℝ) * V) / Real.sqrt ((m : ℝ) ^ 2) := by rw [Real.sqrt_sq hm_pos.le]
        _ = Real.sqrt ((#U : ℝ) * V / (m : ℝ) ^ 2) := by
              rw [← Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hV_nn)]
        _ = Real.sqrt ((#U : ℝ) * (V / (m : ℝ) ^ 2)) := by rw [mul_div_assoc]
    rw [hdiv_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * B)]
    refine Real.sqrt_le_sqrt ?_
    have hrpow_prod :
        (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hN0]; norm_num
    calc (#U : ℝ) * (V / (m : ℝ) ^ 2)
        ≤ ((M : ℝ) + (m : ℝ)) * (V / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hU_le (div_nonneg hV_nn (sq_nonneg _))
      _ ≤ (3 * (1 + u) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ)) *
            (5 * (1 + v) ^ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul hMm_le hV_div_m2 (div_nonneg hV_nn (sq_nonneg _)) (by positivity)
      _ = 15 * (((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) *
            (1 + u) ^ 2 * (1 + v) ^ 2) := by ring
      _ = 15 * B ^ 2 := by rw [hrpow_prod]; dsimp [B]; ring
      _ ≤ (4 * B) ^ 2 := by linarith [sq_nonneg B, show (4 * B) ^ 2 = 16 * B ^ 2 by ring]
  rw [show 16 * (N : ℝ) ^ (1 / 4 : ℝ) * (1 + u) * (1 + v) = 16 * B by dsimp [B]; ring, abs_le]
  refine ⟨?_, ?_⟩
  · by_cases hMm : M < m - 1
    · have hM_lt : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ m)
      have hδN_le : δ * (N : ℝ) ≤ (m : ℝ) := by linarith [(abs_le.mp hM_approx).1]
      have hδk_le : δ * (#S : ℝ) ≤ 6 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : δ * (#S : ℝ) = (δ * (N : ℝ)) * (#S : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδN_le hk_nn) hN0
        linarith
      linarith [(Nat.cast_nonneg #(S ∩ Finset.Ico p q) : (0 : ℝ) ≤ _), (by positivity : 0 ≤ B)]
    · push Not at hMm
      let U_lo : Finset ℕ := Finset.Ico (p + m - 1) q
      have hU_lo_sub : U_lo ⊆ Finset.range T := fun t ht ↦
        Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega)
      have hU_lo_card : (#U_lo : ℝ) = (M : ℝ) - m₁ := by
        rw [show #U_lo = M - (m - 1) by dsimp [U_lo, M]; rw [Nat.card_Ico]; omega,
          Nat.cast_sub hMm, Nat.cast_sub hm_nat, Nat.cast_one]
      have hU_lo_le : (#U_lo : ℝ) ≤ (M : ℝ) + (m : ℝ) := by rw [hU_lo_card]; linarith
      have h_sand : (∑ t ∈ U_lo, (#(sidonWindow S m t) : ℝ)) / (m : ℝ) ≤
          (#(S ∩ Finset.Ico p q) : ℝ) := by
        rw [div_le_iff₀ hm_pos, mul_comm]
        exact_mod_cast sum_sidonWindow_le_mul_card_inter_Ico (m := m) (p := p) (q := q) S
      have h_cs := abs_sum_sidonWindow_sub_card_mul_le (S := S) (m := m) hU_lo_sub μ
      have h_dev : (#U_lo : ℝ) * μ / (m : ℝ) - Real.sqrt ((#U_lo : ℝ) * V) / (m : ℝ) ≤
          (∑ t ∈ U_lo, (#(sidonWindow S m t) : ℝ)) / (m : ℝ) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h_cs).1]) hm_pos.le
      have h_mean_diff :
          δ * (#S : ℝ) - (#U_lo : ℝ) * μ / (m : ℝ) ≤ 12 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hμm : (#U_lo : ℝ) * μ / (m : ℝ) = ((M : ℝ) - m₁) * (#S : ℝ) / (T : ℝ) := by
          rw [hU_lo_card]; dsimp [μ]; field_simp [hm_pos.ne']
        have h_id : δ * (#S : ℝ) - ((M : ℝ) - m₁) * (#S : ℝ) / (T : ℝ) =
            ((δ * (N : ℝ) - (M : ℝ)) * (#S : ℝ) + (1 + δ) * m₁ * (#S : ℝ)) / (T : ℝ) := by
          rw [hT_cast]; field_simp [hT_pos.ne']; ring
        rw [hμm, h_id]
        have h1k := mul_le_mul_of_nonneg_right
          (by linarith [(abs_le.mp hM_approx).1] : δ * (N : ℝ) - (M : ℝ) ≤ 1) hk_nn
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hδ1] : 1 + δ ≤ 2) hm1_nn) hk_nn
        have hm_k : (1 + 2 * m₁) * (#S : ℝ) ≤ 2 * (m : ℝ) * (#S : ℝ) :=
          mul_le_mul_of_nonneg_right (by have : m₁ = (m : ℝ) - 1 := rfl; linarith) hk_nn
        have h3 : (δ * (N : ℝ) - (M : ℝ)) * (#S : ℝ) + (1 + δ) * m₁ * (#S : ℝ) ≤
            2 * (m : ℝ) * (#S : ℝ) := by linarith
        have ha := div_le_div_of_nonneg_right h3 hT_pos.le
        have hb := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ 2 * (m : ℝ) * (#S : ℝ)) hN_pos hT_ge_N
        linarith [show 2 * (m : ℝ) * (#S : ℝ) / (N : ℝ) =
          2 * ((m : ℝ) * (#S : ℝ) / (N : ℝ)) by ring]
      linarith [h_cs_term U_lo hU_lo_le]
  · let U_hi : Finset ℕ := Finset.Ico p (q + m - 1)
    have hU_hi_sub : U_hi ⊆ Finset.range T := fun t ht ↦
      Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega)
    have hU_hi_card : (#U_hi : ℝ) = (M : ℝ) + m₁ := by
      rw [show #U_hi = M + (m - 1) by dsimp [U_hi, M]; rw [Nat.card_Ico]; omega,
        Nat.cast_add, Nat.cast_sub hm_nat, Nat.cast_one]
    have hU_hi_le : (#U_hi : ℝ) ≤ (M : ℝ) + (m : ℝ) := by
      rw [hU_hi_card]; have : m₁ = (m : ℝ) - 1 := rfl; linarith
    have h_sand : (#(S ∩ Finset.Ico p q) : ℝ) ≤
        (∑ t ∈ U_hi, (#(sidonWindow S m t) : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact_mod_cast mul_card_inter_Ico_le_sum_sidonWindow (p := p) (q := q) hm_nat S
    have h_cs := abs_sum_sidonWindow_sub_card_mul_le (S := S) (m := m) hU_hi_sub μ
    have h_dev : (∑ t ∈ U_hi, (#(sidonWindow S m t) : ℝ)) / (m : ℝ) ≤
        (#U_hi : ℝ) * μ / (m : ℝ) + Real.sqrt ((#U_hi : ℝ) * V) / (m : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp h_cs).2]) hm_pos.le
    have h_mean_diff :
        (#U_hi : ℝ) * μ / (m : ℝ) - δ * (#S : ℝ) ≤ 6 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hμm : (#U_hi : ℝ) * μ / (m : ℝ) = ((M : ℝ) + m₁) * (#S : ℝ) / (T : ℝ) := by
        rw [hU_hi_card]; dsimp [μ]; field_simp [hm_pos.ne']
      have h_id : ((M : ℝ) + m₁) * (#S : ℝ) / (T : ℝ) - δ * (#S : ℝ) =
          (((M : ℝ) - δ * (N : ℝ)) * (#S : ℝ) + (1 - δ) * m₁ * (#S : ℝ)) / (T : ℝ) := by
        rw [hT_cast]; field_simp [hT_pos.ne']; ring
      rw [hμm, h_id]
      have h1k := mul_le_mul_of_nonneg_right (abs_le.mp hM_approx).2 hk_nn
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hm1_nn (by linarith [hδ0] : 1 - δ ≤ 1)) hk_nn
      have hm_k : (1 + m₁) * (#S : ℝ) = (m : ℝ) * (#S : ℝ) := by
        have : m₁ = (m : ℝ) - 1 := rfl
        rw [this]; ring
      have h3 : ((M : ℝ) - δ * (N : ℝ)) * (#S : ℝ) + (1 - δ) * m₁ * (#S : ℝ) ≤
          (m : ℝ) * (#S : ℝ) := by linarith
      have ha := div_le_div_of_nonneg_right h3 hT_pos.le
      have hb := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ (m : ℝ) * (#S : ℝ)) hN_pos hT_ge_N
      linarith
    linarith [h_cs_term U_hi hU_hi_le, (by positivity : 0 ≤ B)]

/-- **Sharpened Cilleruelo Sidon discrepancy theorem** (with leading constant `16` in place of
`52`): for any integer `N ≥ 1`, any additive Sidon set `A ⊆ Finset.Icc 1 N` with
`(#A : ℝ) = √N - L`, and any real set `I` sandwiched between `(a, b)` and `[a, b]` inside
`[0, N + 1]` of length `b - a = δ * N` (`0 ≤ δ ≤ 1`), the count of elements of `A` lying in `I`
differs from `δ * #A` by at most
`16 * N ^ (1 / 4) * (1 + √δ * N ^ (1 / 8)) * (1 + √(max 0 L) * N ^ (-(1 / 8)))`. -/
theorem cilleruelo_sidon_discrepancy_sixteen {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hS : Set.IsAddSidon (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) {I : Set ℝ}
    (hI_lo : Set.Ioo a b ⊆ I) (hI_hi : I ⊆ Set.Icc a b) :
    |(Set.ncard {x ∈ (A : Set ℤ) | (x : ℝ) ∈ I} : ℝ) - δ * (#A : ℝ)| ≤
      16 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  classical
  have hAN' : A ⊆ Finset.Icc (1 : ℤ) ((1 : ℤ) + (N : ℤ) - 1) := by simpa using hAN
  let S : Finset ℕ := A.image fun x : ℤ ↦ (x - 1).toNat
  have hS_card : #S = #A := card_image_sub_toNat hAN'
  obtain ⟨p, q, hpq, hqN, hJ_eq, hM_approx⟩ :=
    exists_Ico_eq_and_abs_card_sub_le ha hb hδ0 hlen hI_lo hI_hi
  have hncard_eq : Set.ncard {x ∈ (A : Set ℤ) | (x : ℝ) ∈ I} = #(S ∩ Finset.Ico p q) := by
    let A_I : Finset ℤ := A.filter fun x : ℤ ↦ (x : ℝ) ∈ I
    rw [show {x ∈ (A : Set ℤ) | (x : ℝ) ∈ I} = (A_I : Set ℤ) by ext x; simp [A_I],
      Set.ncard_coe_finset, ← hJ_eq]
    have himg : A_I.image (fun x : ℤ ↦ (x - 1).toNat) =
        S ∩ (Finset.range N).filter (fun s : ℕ ↦ ((s : ℝ) + 1) ∈ I) := by
      ext s
      simp only [A_I, S, Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hxA, hxI⟩, rfl⟩
        have hx1N := Finset.mem_Icc.mp (hAN hxA)
        have hcast : (((x - 1).toNat : ℝ) + 1) = (x : ℝ) := by
          exact_mod_cast (by omega : ((x - 1).toNat : ℤ) + 1 = x)
        exact ⟨⟨x, hxA, rfl⟩, by omega, by rwa [hcast]⟩
      · rintro ⟨⟨x, hxA, rfl⟩, _, hsI⟩
        have hx1N := Finset.mem_Icc.mp (hAN hxA)
        have hcast : (((x - 1).toNat : ℝ) + 1) = (x : ℝ) := by
          exact_mod_cast (by omega : ((x - 1).toNat : ℤ) + 1 = x)
        exact ⟨x, ⟨hxA, by rwa [← hcast]⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn
      ((sub_toNat_injOn hAN').mono (fun _ hx ↦ (Finset.mem_filter.mp hx).1))]
  rw [hncard_eq, ← hS_card]
  exact sidon_range_Ico_discrepancy_le hN hpq hqN (image_sub_toNat_subset_range hAN')
    (isAddSidon_image_sub_toNat hAN' hS) (by rw [hS_card]; exact hL) hδ0 hδ1 hM_approx

/-- **Cilleruelo's explicit Sidon discrepancy theorem**: for any integer `N ≥ 1`, any additive
Sidon set `A ⊆ Finset.Icc 1 N` with `(#A : ℝ) = √N - L`, and any real interval `I` sandwiched
between `(a, b)` and `[a, b]` inside `[0, N + 1]` of length `b - a = δ * N` (`0 ≤ δ ≤ 1`), the
count of elements of `A` lying in `I` differs from `δ * #A` by at most
`52 * N ^ (1 / 4) * (1 + √δ * N ^ (1 / 8)) * (1 + √(max 0 L) * N ^ (-(1 / 8)))`. -/
theorem cilleruelo_sidon_discrepancy {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hS : Set.IsAddSidon (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) {I : Set ℝ}
    (hI_lo : Set.Ioo a b ⊆ I) (hI_hi : I ⊆ Set.Icc a b) :
    |(Set.ncard {x ∈ (A : Set ℤ) | (x : ℝ) ∈ I} : ℝ) - δ * (#A : ℝ)| ≤
      52 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have h16 := cilleruelo_sidon_discrepancy_sixteen hN hAN hS hL ha hb hδ0 hδ1 hlen hI_lo hI_hi
  have hfac_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
      (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by positivity
  linarith

/-- Formulation of Cilleruelo's Sidon discrepancy theorem on `IsAddGolomb 1`. -/
theorem cilleruelo_golomb_one_discrepancy {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hG : IsAddGolomb 1 (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) {I : Set ℝ}
    (hI_lo : Set.Ioo a b ⊆ I) (hI_hi : I ⊆ Set.Icc a b) :
    |(Set.ncard {x ∈ (A : Set ℤ) | (x : ℝ) ∈ I} : ℝ) - δ * (#A : ℝ)| ≤
      52 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) :=
  cilleruelo_sidon_discrepancy hN hAN ((isAddGolomb_one_iff_isAddSidon (A : Set ℤ)).mp hG)
    hL ha hb hδ0 hδ1 hlen hI_lo hI_hi

/-- Closed-interval (`Set.Icc a b`) `Finset.filter` specialization of Cilleruelo's Sidon
discrepancy theorem. -/
theorem cilleruelo_sidon_discrepancy_Icc {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hS : Set.IsAddSidon (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) :
    |(#(A.filter fun x : ℤ ↦ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) : ℝ) - δ * (#A : ℝ)| ≤
      52 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have hset : {x ∈ (A : Set ℤ) | (x : ℝ) ∈ Set.Icc a b} =
      ((A.filter fun x : ℤ ↦ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) : Set ℤ) := by ext x; simp
  have h := cilleruelo_sidon_discrepancy hN hAN hS hL ha hb hδ0 hδ1 hlen
    Set.Ioo_subset_Icc_self Set.Subset.rfl
  rwa [hset, Set.ncard_coe_finset] at h

/-- Left-open, right-closed (`Set.Ioc a b`) `Finset.filter` specialization of Cilleruelo's Sidon
discrepancy theorem. -/
theorem cilleruelo_sidon_discrepancy_Ioc {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hS : Set.IsAddSidon (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) :
    |(#(A.filter fun x : ℤ ↦ a < (x : ℝ) ∧ (x : ℝ) ≤ b) : ℝ) - δ * (#A : ℝ)| ≤
      52 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have hset : {x ∈ (A : Set ℤ) | (x : ℝ) ∈ Set.Ioc a b} =
      ((A.filter fun x : ℤ ↦ a < (x : ℝ) ∧ (x : ℝ) ≤ b) : Set ℤ) := by ext x; simp
  have h := cilleruelo_sidon_discrepancy hN hAN hS hL ha hb hδ0 hδ1 hlen
    Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  rwa [hset, Set.ncard_coe_finset] at h

/-- Left-closed, right-open (`Set.Ico a b`) `Finset.filter` specialization of Cilleruelo's Sidon
discrepancy theorem. -/
theorem cilleruelo_sidon_discrepancy_Ico {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hS : Set.IsAddSidon (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) :
    |(#(A.filter fun x : ℤ ↦ a ≤ (x : ℝ) ∧ (x : ℝ) < b) : ℝ) - δ * (#A : ℝ)| ≤
      52 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have hset : {x ∈ (A : Set ℤ) | (x : ℝ) ∈ Set.Ico a b} =
      ((A.filter fun x : ℤ ↦ a ≤ (x : ℝ) ∧ (x : ℝ) < b) : Set ℤ) := by ext x; simp
  have h := cilleruelo_sidon_discrepancy hN hAN hS hL ha hb hδ0 hδ1 hlen
    Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self
  rwa [hset, Set.ncard_coe_finset] at h

/-- Open-interval (`Set.Ioo a b`) `Finset.filter` specialization of Cilleruelo's Sidon
discrepancy theorem. -/
theorem cilleruelo_sidon_discrepancy_Ioo {N : ℕ} (hN : 1 ≤ N) {A : Finset ℤ}
    (hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hS : Set.IsAddSidon (A : Set ℤ))
    {L : ℝ} (hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlen : b - a = δ * (N : ℝ)) :
    |(#(A.filter fun x : ℤ ↦ a < (x : ℝ) ∧ (x : ℝ) < b) : ℝ) - δ * (#A : ℝ)| ≤
      52 * (N : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.sqrt δ * (N : ℝ) ^ (1 / 8 : ℝ)) *
        (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  have hset : {x ∈ (A : Set ℤ) | (x : ℝ) ∈ Set.Ioo a b} =
      ((A.filter fun x : ℤ ↦ a < (x : ℝ) ∧ (x : ℝ) < b) : Set ℤ) := by ext x; simp
  have h := cilleruelo_sidon_discrepancy hN hAN hS hL ha hb hδ0 hδ1 hlen
    Set.Subset.rfl Set.Ioo_subset_Icc_self
  rwa [hset, Set.ncard_coe_finset] at h

/-- Infinite-family non-vacuity witness for `cilleruelo_sidon_discrepancy`: for every odd prime
`p`, Erdős's parabola Sidon set shifted into `Finset.Icc 1 (2 * p ^ 2)` has cardinality `p ≥ 3`
and satisfies all hypotheses and the half-interval discrepancy bound of
`cilleruelo_sidon_discrepancy`. -/
theorem exists_cilleruelo_sidon_witness {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (N : ℕ) (A : Finset ℤ) (L : ℝ),
      1 ≤ N ∧ 3 ≤ #A ∧ A ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧ Set.IsAddSidon (A : Set ℤ) ∧
        (#A : ℝ) = Real.sqrt (N : ℝ) - L ∧
        |(#(A.filter fun x : ℤ ↦ (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (p ^ 2 : ℝ)) : ℝ) -
            (1 / 2 : ℝ) * (#A : ℝ)| ≤
          52 * (N : ℝ) ^ (1 / 4 : ℝ) *
            (1 + Real.sqrt (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) *
            (1 + Real.sqrt (max 0 L) * (N : ℝ) ^ (-(1 / 8 : ℝ))) := by
  let N : ℕ := 2 * p ^ 2
  let P : Finset ℕ := Finset.erdosParabolaSidon p
  let A : Finset ℤ := P.image fun n : ℕ ↦ (n : ℤ) + 1
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  have hA_card : #A = p := by
    rw [Finset.card_image_of_injective P (fun x y hxy ↦ by omega), Finset.card_erdosParabolaSidon]
  have hAN : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hnP, rfl⟩
    have hnN : n < N := Finset.mem_range.mp (Finset.erdosParabolaSidon_subset_range p hnP)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA_sidon : Set.IsAddSidon (A : Set ℤ) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
    rcases Finset.mem_image.mp hx₁ with ⟨n₁, hn₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨n₂, hn₂, rfl⟩
    rcases Finset.mem_image.mp hx₃ with ⟨n₃, hn₃, rfl⟩
    rcases Finset.mem_image.mp hx₄ with ⟨n₄, hn₄, rfl⟩
    rcases Finset.isAddSidon_erdosParabolaSidon hp2 hn₁ hn₂ hn₃ hn₄
        (by omega : n₁ + n₂ = n₃ + n₄) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  let L : ℝ := Real.sqrt (N : ℝ) - (#A : ℝ)
  have hL : (#A : ℝ) = Real.sqrt (N : ℝ) - L := by dsimp [L]; ring
  have hb_le : (p ^ 2 : ℝ) ≤ (N : ℝ) + 1 := by dsimp [N]; push_cast; nlinarith
  have hlen : (p ^ 2 : ℝ) - 0 = (1 / 2 : ℝ) * (N : ℝ) := by dsimp [N]; push_cast; ring
  exact ⟨N, A, L, hN1, by omega, hAN, hA_sidon, hL,
    cilleruelo_sidon_discrepancy_Icc hN1 hAN hA_sidon hL le_rfl hb_le
      (by norm_num) (by norm_num) hlen⟩

end CillerueloDiscrepancy

end Papers.arxiv_2610_36207
