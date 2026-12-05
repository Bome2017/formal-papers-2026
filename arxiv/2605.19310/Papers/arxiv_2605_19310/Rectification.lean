module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Lewko, "A Fourier-Free
   Density-Increment Proof of Roth's Theorem", arXiv:2605.19310,
   https://arxiv.org/abs/2605.19310v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19310.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectification of Modular Progressions (arXiv:2605.19310)

This module proves Lemma `lem:rect`: a density increment for the balanced function `balancedFn` on
a long modular arithmetic progression in `ZMod m` (`4 * N < m < 8 * N` prime) yields a density
increment on a genuine integer arithmetic progression inside `Finset.range N`.

## Main declarations

* `exists_arithProg_of_large_progSum`: passes from a large modular progression sum
  `η * ℓ ≤ progSum (balancedFn N m A) ℓ d x` with `6400 * η ^ (-2 : ℤ) ≤ ℓ` to a genuine integer
  arithmetic progression `Finset.arithProg a₀ r L ⊆ Finset.range N` of length
  `(1 / 80) * η * Real.sqrt ℓ ≤ L` on which `A` has density at least `A.card / N + η`.

## Source correspondence

* Section 6, `lem:rect` (`main_3.tex:354-415`) of `arXiv:2605.19310`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_19310

open Finset
open scoped BigOperators

section Rectification

private lemma exists_small_step_mul_of_prime {m : ℕ} [NeZero m] (hm : m.Prime)
    {L₀ : ℕ} (hL₀_pos : 0 < L₀) (hL₀m : L₀ < m) {d : ZMod m} (hd : d ≠ 0) :
    ∃ q : ℕ, ∃ s : ℤ, 1 ≤ q ∧ q ≤ L₀ ∧ s ≠ 0 ∧
      (s : ZMod m) = (q : ZMod m) * d ∧ |s| * (L₀ : ℤ) < (m : ℤ) := by
  have hm_pos : 0 < m := hm.pos
  let f : ℕ → ℕ := fun i ↦ (L₀ * ((i : ZMod m) * d).val) / m
  have hmaps : ∀ i ∈ Finset.range (L₀ + 1), f i ∈ Finset.range L₀ := by
    intro i _
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hm_pos]
    nlinarith [ZMod.val_lt ((i : ZMod m) * d)]
  have hcard : (Finset.range L₀).card < (Finset.range (L₀ + 1)).card := by
    simp only [Finset.card_range]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hpair : ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ ≤ L₀ ∧ f j₁ = f j₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i₁, i₂, hlt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂), hfeq⟩
    · exact ⟨i₂, i₁, hgt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁), hfeq.symm⟩
  obtain ⟨j₁, j₂, hjlt, hj₂L₀, hjeq⟩ := hpair
  let q : ℕ := j₂ - j₁
  let v₁ : ℕ := ((j₁ : ZMod m) * d).val
  let v₂ : ℕ := ((j₂ : ZMod m) * d).val
  let s : ℤ := (v₂ : ℤ) - (v₁ : ℤ)
  have hq₁ : 1 ≤ q := Nat.sub_pos_of_lt hjlt
  have hqL₀ : q ≤ L₀ := (Nat.sub_le j₂ j₁).trans hj₂L₀
  have hcast_s : (s : ZMod m) = (q : ZMod m) * d := by
    dsimp only [s, v₁, v₂, q]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Nat.cast_sub hjlt.le, sub_mul]
  have hqd_ne : (q : ZMod m) * d ≠ 0 := by
    intro hzero
    have hmul : ((q * d.val : ℕ) : ZMod m) = 0 := by
      push_cast
      rwa [ZMod.natCast_zmod_val]
    have hdvd : m ∣ q * d.val := (ZMod.natCast_eq_zero_iff (q * d.val) m).mp hmul
    rcases hm.dvd_mul.mp hdvd with hdvd_q | hdvd_d
    · exact absurd (Nat.le_of_dvd hq₁ hdvd_q) (not_le_of_gt (lt_of_le_of_lt hqL₀ hL₀m))
    · have hdval_pos : 0 < d.val := by
        rw [Nat.pos_iff_ne_zero]
        intro hdval0
        apply hd
        rw [← ZMod.natCast_zmod_val d, hdval0, Nat.cast_zero]
      exact absurd (Nat.le_of_dvd hdval_pos hdvd_d) (not_le_of_gt (ZMod.val_lt d))
  have hs_ne : s ≠ 0 := fun hs0 ↦ hqd_ne (by rw [← hcast_s, hs0, Int.cast_zero])
  have hbound : |s| * (L₀ : ℤ) < (m : ℤ) := by
    let k : ℕ := f j₁
    have hk1 : m * k ≤ L₀ * v₁ ∧ L₀ * v₁ < m * k + m := by
      have hdm := Nat.div_add_mod (L₀ * v₁) m
      have hmod := Nat.mod_lt (L₀ * v₁) hm_pos
      change m * k + (L₀ * v₁) % m = L₀ * v₁ at hdm
      omega
    have hk2 : m * k ≤ L₀ * v₂ ∧ L₀ * v₂ < m * k + m := by
      have hdm := Nat.div_add_mod (L₀ * v₂) m
      have hmod := Nat.mod_lt (L₀ * v₂) hm_pos
      have hk_eq : (L₀ * v₂) / m = k := hjeq.symm
      rw [hk_eq] at hdm
      omega
    have hmul_abs : |(L₀ : ℤ) * s| < (m : ℤ) := by
      have h1 : (m : ℤ) * (k : ℤ) ≤ (L₀ : ℤ) * (v₁ : ℤ) := by exact_mod_cast hk1.1
      have h2 : (L₀ : ℤ) * (v₁ : ℤ) < (m : ℤ) * (k : ℤ) + (m : ℤ) := by exact_mod_cast hk1.2
      have h3 : (m : ℤ) * (k : ℤ) ≤ (L₀ : ℤ) * (v₂ : ℤ) := by exact_mod_cast hk2.1
      have h4 : (L₀ : ℤ) * (v₂ : ℤ) < (m : ℤ) * (k : ℤ) + (m : ℤ) := by exact_mod_cast hk2.2
      have heq : (L₀ : ℤ) * s = (L₀ : ℤ) * (v₂ : ℤ) - (L₀ : ℤ) * (v₁ : ℤ) := by
        dsimp only [s]; ring
      rw [heq, abs_lt]
      constructor <;> omega
    have hL₀_abs : (L₀ : ℤ) = |(L₀ : ℤ)| := (abs_of_nonneg (Nat.cast_nonneg L₀)).symm
    calc |s| * (L₀ : ℤ) = |(L₀ : ℤ)| * |s| := by rw [← hL₀_abs, mul_comm]
      _ = |(L₀ : ℤ) * s| := (abs_mul _ _).symm
      _ < (m : ℤ) := hmul_abs
  exact ⟨q, s, hq₁, hqL₀, hs_ne, hcast_s, hbound⟩

private lemma sum_range_eq_sum_blocks {ℓ q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (hKM : ∀ r < q, K ≤ (ℓ - 1 - r) / q + 1) (hqℓ : q ≤ ℓ) (φ : ℕ → ℝ) :
    ∑ i ∈ Finset.range ℓ, φ i =
      ∑ r ∈ Finset.range q,
        ∑ b ∈ Finset.range (((ℓ - 1 - r) / q + 1) / K),
          ∑ t ∈ Finset.range
            (if b + 1 < ((ℓ - 1 - r) / q + 1) / K then K
              else ((ℓ - 1 - r) / q + 1) - b * K),
            φ (r + (b * K + t) * q) := by
  let M : ℕ → ℕ := fun r ↦ (ℓ - 1 - r) / q + 1
  let Q : ℕ → ℕ := fun r ↦ M r / K
  let len : ℕ → ℕ → ℕ := fun r b ↦ if b + 1 < Q r then K else M r - b * K
  have hstep1 : ∑ i ∈ Finset.range ℓ, φ i =
      ∑ r ∈ Finset.range q, ∑ j ∈ Finset.range (M r), φ (r + j * q) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1 + p.2 * q) ?_ ?_ ?_ ?_
    · intro ⟨r, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      have hrℓ : r < ℓ := lt_of_lt_of_le hp.1 hqℓ
      have hmul : j * q ≤ ℓ - 1 - r := (Nat.le_div_iff_mul_le hq).mp (Nat.lt_succ_iff.mp hp.2)
      omega
    · intro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
      dsimp only at hp₁ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hr₁₂ : r₁ = r₂ := by
        have hmod := congrArg (· % q) heq
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hr₁₂
      have hj₁₂ : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hq (by omega)
      subst hj₁₂; rfl
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨⟨i % q, i / q⟩, ?_, Nat.mod_add_div' i q⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      have hri : i % q < ℓ := lt_of_lt_of_le (Nat.mod_lt i hq) hqℓ
      have hdivmod := Nat.mod_add_div' i q
      exact ⟨Nat.mod_lt i hq, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hq).mpr (by omega))⟩
    · intro _ _; rfl
  rw [hstep1]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrq : r < q := Finset.mem_range.mp hr
  have hQ_pos : 1 ≤ Q r := Nat.div_pos (hKM r hrq) hK
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * K + p.2) ?_ ?_ ?_ ?_
  · intro ⟨b, t⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    change b < Q r ∧ t < len r b at hp
    dsimp only [len] at hp
    split_ifs at hp with hb
    · have hle : (b + 1) * K ≤ Q r * K := Nat.mul_le_mul_right K hb.le
      have hQK : Q r * K ≤ M r := Nat.div_mul_le_self (M r) K
      nlinarith
    · have hb_le : b * K ≤ M r := (Nat.mul_le_mul_right K hp.1.le).trans (Nat.div_mul_le_self _ _)
      omega
  · intro ⟨b₁, t₁⟩ hp₁ ⟨b₂, t₂⟩ hp₂ heq
    dsimp only at hp₁ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    change b₁ < Q r ∧ t₁ < len r b₁ at hp₁
    change b₂ < Q r ∧ t₂ < len r b₂ at hp₂
    have hb₁₂ : b₁ = b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltQ : b₁ + 1 < Q r := lt_of_le_of_lt hlt hp₂.1
        have ht₁ : t₁ < K := by
          have := hp₁.2; dsimp only [len] at this; split_ifs at this; exact this
        have h1 : b₁ * K + t₁ < (b₁ + 1) * K := by nlinarith
        have h2 : (b₁ + 1) * K ≤ b₂ * K := Nat.mul_le_mul_right K hlt
        omega
      · have hltQ : b₂ + 1 < Q r := lt_of_le_of_lt hgt hp₁.1
        have ht₂ : t₂ < K := by
          have := hp₂.2; dsimp only [len] at this; split_ifs at this; exact this
        have h1 : b₂ * K + t₂ < (b₂ + 1) * K := by nlinarith
        have h2 : (b₂ + 1) * K ≤ b₁ * K := Nat.mul_le_mul_right K hgt
        omega
    subst hb₁₂
    have ht₁₂ : t₁ = t₂ := by omega
    subst ht₁₂; rfl
  · intro j hj
    simp only [Finset.mem_range] at hj
    by_cases hjb : j < (Q r - 1) * K
    · refine ⟨⟨j / K, j % K⟩, ?_, Nat.div_add_mod' j K⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      change j / K < Q r ∧ j % K < len r (j / K)
      have hbQ : j / K < Q r - 1 := (Nat.div_lt_iff_lt_mul hK).mpr hjb
      have hbQ1 : j / K + 1 < Q r := Nat.add_lt_of_lt_sub hbQ
      refine ⟨lt_of_lt_of_le hbQ (Nat.sub_le _ _), ?_⟩
      dsimp only [len]
      split_ifs
      exact Nat.mod_lt j hK
    · have hj_ge : (Q r - 1) * K ≤ j := not_lt.mp hjb
      refine ⟨⟨Q r - 1, j - (Q r - 1) * K⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        change Q r - 1 < Q r ∧ j - (Q r - 1) * K < len r (Q r - 1)
        refine ⟨Nat.sub_lt hQ_pos Nat.one_pos, ?_⟩
        dsimp only [len]
        split_ifs
        · omega
        · have hle : (Q r - 1) * K ≤ M r :=
            (Nat.mul_le_mul_right K (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
          exact Nat.sub_lt_left_of_lt_add hj_ge (by rw [Nat.add_sub_of_le hle]; exact hj)
      · dsimp only
        exact Nat.add_sub_of_le hj_ge
  · intro _ _; rfl

private lemma exists_block_large_progSum {m ℓ L₀ : ℕ}
    (h80 : 80 ≤ L₀) (hL₀_sq : L₀ * L₀ ≤ ℓ)
    {q : ℕ} (hq₁ : 1 ≤ q) (hqL₀ : q ≤ L₀)
    {s : ℤ} {d x : ZMod m} (hcast : (s : ZMod m) = (q : ZMod m) * d)
    {g : ZMod m → ℝ} {η : ℝ} (hx : η * (ℓ : ℝ) ≤ progSum g ℓ d x) :
    ∃ L_blk : ℕ, ∃ x_blk : ZMod m,
      L₀ / 40 ≤ L_blk ∧ L_blk < 2 * (L₀ / 40) ∧
        η * (L_blk : ℝ) ≤ ∑ t ∈ Finset.range L_blk, g (x_blk + (t : ZMod m) * (s : ZMod m)) := by
  let K : ℕ := L₀ / 40
  have hK_pos : 0 < K := by omega
  have hL₀ℓ : L₀ ≤ ℓ := le_trans (Nat.le_mul_self L₀) hL₀_sq
  have hqℓ : q ≤ ℓ := hqL₀.trans hL₀ℓ
  let M : ℕ → ℕ := fun r ↦ (ℓ - 1 - r) / q + 1
  let Q : ℕ → ℕ := fun r ↦ M r / K
  let len : ℕ → ℕ → ℕ := fun r b ↦ if b + 1 < Q r then K else M r - b * K
  have hKM : ∀ r < q, K ≤ M r := by
    intro r hrq
    have hmul : (L₀ - 1) * q ≤ ℓ - 1 - r := by
      have h1 : (L₀ - 1) * q + r < L₀ * q := by
        have : (L₀ - 1) * q + q = L₀ * q := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      have h2 : L₀ * q ≤ ℓ := (Nat.mul_le_mul_left L₀ hqL₀).trans hL₀_sq
      omega
    have hdiv : L₀ - 1 ≤ (ℓ - 1 - r) / q := (Nat.le_div_iff_mul_le hq₁).mpr hmul
    exact (Nat.div_le_self L₀ 40).trans (by dsimp only [M]; omega)
  have hsum_g : progSum g ℓ d x =
      ∑ r ∈ Finset.range q, ∑ b ∈ Finset.range (Q r),
        ∑ t ∈ Finset.range (len r b),
          g (x + ((r + (b * K + t) * q : ℕ) : ZMod m) * d) := by
    rw [progSum_apply]
    exact sum_range_eq_sum_blocks hq₁ hK_pos hKM hqℓ (fun i ↦ g (x + (i : ZMod m) * d))
  have hsum_len : (ℓ : ℝ) =
      ∑ r ∈ Finset.range q, ∑ b ∈ Finset.range (Q r), (len r b : ℝ) := by
    have h1 := sum_range_eq_sum_blocks hq₁ hK_pos hKM hqℓ (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    exact h1
  let B : Finset (Σ r : ℕ, ℕ) := (Finset.range q).sigma (fun r ↦ Finset.range (Q r))
  have hB_ne : B.Nonempty := by
    have hQ0 : 0 < Q 0 := Nat.div_pos (hKM 0 hq₁) hK_pos
    exact ⟨⟨0, 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq₁, Finset.mem_range.mpr hQ0⟩⟩
  have hle_sum :
      ∑ p ∈ B, η * (len p.1 p.2 : ℝ) ≤
        ∑ p ∈ B, ∑ t ∈ Finset.range (len p.1 p.2),
          g (x + ((p.1 + (p.2 * K + t) * q : ℕ) : ZMod m) * d) := by
    have hLHS : ∑ p ∈ B, η * (len p.1 p.2 : ℝ) = η * (ℓ : ℝ) := by
      dsimp only [B]; rw [Finset.sum_sigma]; dsimp only; simp_rw [← Finset.mul_sum]
      congr 1; rw [hsum_len]
    have hRHS :
        ∑ p ∈ B, ∑ t ∈ Finset.range (len p.1 p.2),
            g (x + ((p.1 + (p.2 * K + t) * q : ℕ) : ZMod m) * d) =
          progSum g ℓ d x := by
      dsimp only [B]; rw [Finset.sum_sigma]; dsimp only; rw [hsum_g]
    linarith
  obtain ⟨⟨r, b⟩, hrb, hblk_sum⟩ := Finset.exists_le_of_sum_le hB_ne hle_sum
  have hbQ : b < Q r := Finset.mem_range.mp (Finset.mem_sigma.mp hrb).2
  have hlen_bounds : K ≤ len r b ∧ len r b < 2 * K := by
    dsimp only [len]
    split_ifs with hb
    · exact ⟨le_rfl, by omega⟩
    · have h4 : Q r = b + 1 := by omega
      have h1 : (b + 1) * K ≤ M r := h4 ▸ Nat.div_mul_le_self (M r) K
      have h3 : M r < K * (b + 1 + 1) := by
        have := Nat.lt_mul_div_succ (M r) hK_pos
        change M r < K * (Q r + 1) at this; rwa [h4] at this
      have h1' : b * K + K ≤ M r := by nlinarith
      have h3' : M r < b * K + 2 * K := by nlinarith
      exact ⟨by omega, by omega⟩
  let x_blk : ZMod m := x + ((r + b * K * q : ℕ) : ZMod m) * d
  have hrewrite :
      ∑ t ∈ Finset.range (len r b), g (x + ((r + (b * K + t) * q : ℕ) : ZMod m) * d) =
        ∑ t ∈ Finset.range (len r b), g (x_blk + (t : ZMod m) * (s : ZMod m)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1; dsimp only [x_blk]; rw [hcast]; push_cast; ring
  rw [hrewrite] at hblk_sum
  exact ⟨len r b, x_blk, hlen_bounds.1, hlen_bounds.2, hblk_sum⟩

private lemma exists_int_lift_of_small_step {N m L_blk : ℕ} [NeZero m]
    (hNm : N < m) (x_blk : ZMod m) {s : ℤ} (hs : s ≠ 0)
    (hstep : (N : ℤ) + (L_blk : ℤ) * |s| < (m : ℤ)) :
    ∃ y₀ : ℤ,
      ∀ t < L_blk,
        (0 ≤ y₀ + (t : ℤ) * s ∧ y₀ + (t : ℤ) * s < (N : ℤ) →
          (x_blk + (t : ZMod m) * (s : ZMod m)).val = (y₀ + (t : ℤ) * s).toNat) ∧
        (¬ (0 ≤ y₀ + (t : ℤ) * s ∧ y₀ + (t : ℤ) * s < (N : ℤ)) →
          N ≤ (x_blk + (t : ZMod m) * (s : ZMod m)).val) := by
  let x₀ : ℤ := (x_blk.val : ℤ)
  have hx₀_nonneg : 0 ≤ x₀ := Nat.cast_nonneg _
  have hx₀_lt : x₀ < (m : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt x_blk)
  have hx₀_cast : (x₀ : ZMod m) = x_blk := by
    dsimp only [x₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let y₀ : ℤ := if 0 < s then (if x₀ < (N : ℤ) then x₀ else x₀ - (m : ℤ)) else x₀
  have hy₀_cast : (y₀ : ZMod m) = x_blk := by
    dsimp only [y₀]; split_ifs <;> simp [hx₀_cast]
  have hy₀_bounds : ∀ t < L_blk,
      (N : ℤ) - (m : ℤ) ≤ y₀ + (t : ℤ) * s ∧ y₀ + (t : ℤ) * s < (m : ℤ) := by
    intro t ht
    have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg t
    have ht_lt : (t : ℤ) < (L_blk : ℤ) := Int.ofNat_lt.mpr ht
    dsimp only [y₀]
    split_ifs with hs_pos hx₀N
    · have hts_nonneg : 0 ≤ (t : ℤ) * s := mul_nonneg ht_nonneg hs_pos.le
      have hts_lt : (t : ℤ) * s < (L_blk : ℤ) * |s| := by
        rw [abs_of_pos hs_pos]; exact mul_lt_mul_of_pos_right ht_lt hs_pos
      have hNm_z : (N : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr hNm
      constructor <;> linarith
    · have hx₀_ge : (N : ℤ) ≤ x₀ := not_lt.mp hx₀N
      have hts_nonneg : 0 ≤ (t : ℤ) * s := mul_nonneg ht_nonneg hs_pos.le
      have hts_lt : (t : ℤ) * s < (L_blk : ℤ) * |s| := by
        rw [abs_of_pos hs_pos]; exact mul_lt_mul_of_pos_right ht_lt hs_pos
      constructor <;> linarith
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs
      have hts_le : (t : ℤ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hs_neg.le
      have hts_gt : -((L_blk : ℤ) * |s|) < (t : ℤ) * s := by
        rw [abs_of_neg hs_neg]; nlinarith
      constructor <;> linarith
  refine ⟨y₀, fun t ht ↦ ?_⟩
  have hzb := hy₀_bounds t ht
  have hz_cast : ((y₀ + (t : ℤ) * s : ℤ) : ZMod m) = x_blk + (t : ZMod m) * (s : ZMod m) := by
    push_cast; rw [hy₀_cast]
  have hval_of_nonneg : ∀ z : ℤ, 0 ≤ z → z < (m : ℤ) → ((z : ℤ) : ZMod m).val = z.toNat := by
    intro z hz0 hzm
    have hzn : ((z : ℤ) : ZMod m) = ((z.toNat : ℕ) : ZMod m) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
    rw [hzn, ZMod.val_natCast_of_lt]
    exact Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hz0])
  constructor
  · rintro ⟨hz0, _⟩
    rw [← hz_cast]
    exact hval_of_nonneg (y₀ + (t : ℤ) * s) hz0 hzb.2
  · intro hnot
    by_cases hz0 : 0 ≤ y₀ + (t : ℤ) * s
    · have hzN : (N : ℤ) ≤ y₀ + (t : ℤ) * s := by
        by_contra hlt
        exact hnot ⟨hz0, not_le.mp hlt⟩
      rw [← hz_cast, hval_of_nonneg (y₀ + (t : ℤ) * s) hz0 hzb.2]
      exact (Int.le_toNat hz0).mpr hzN
    · have hz_neg : y₀ + (t : ℤ) * s < 0 := not_le.mp hz0
      have hshift_ge : (N : ℤ) ≤ y₀ + (t : ℤ) * s + (m : ℤ) := by linarith [hzb.1]
      have hshift_nonneg : 0 ≤ y₀ + (t : ℤ) * s + (m : ℤ) :=
        le_trans (Nat.cast_nonneg N) hshift_ge
      have hshift_lt : y₀ + (t : ℤ) * s + (m : ℤ) < (m : ℤ) := by linarith
      have hz_shift : ((y₀ + (t : ℤ) * s + (m : ℤ) : ℤ) : ZMod m) =
          x_blk + (t : ZMod m) * (s : ZMod m) := by
        push_cast; rw [ZMod.natCast_self, add_zero, hy₀_cast]
      rw [← hz_shift, hval_of_nonneg (y₀ + (t : ℤ) * s + (m : ℤ)) hshift_nonneg hshift_lt]
      exact (Int.le_toNat hshift_nonneg).mpr hshift_ge

private lemma exists_arithProg_of_int_lift {N m L_blk : ℕ}
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hL_blk : 1 ≤ L_blk)
    (x_blk : ZMod m) {s y₀ : ℤ} (hs : s ≠ 0)
    (hy₀ : ∀ t < L_blk,
      (0 ≤ y₀ + (t : ℤ) * s ∧ y₀ + (t : ℤ) * s < (N : ℤ) →
        (x_blk + (t : ZMod m) * (s : ZMod m)).val = (y₀ + (t : ℤ) * s).toNat) ∧
      (¬ (0 ≤ y₀ + (t : ℤ) * s ∧ y₀ + (t : ℤ) * s < (N : ℤ)) →
        N ≤ (x_blk + (t : ZMod m) * (s : ZMod m)).val))
    {η : ℝ} (hη₀ : 0 < η)
    (hblk : η * (L_blk : ℝ) ≤
      ∑ t ∈ Finset.range L_blk, balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m))) :
    ∃ a₀ r L : ℕ, 0 < r ∧ 1 ≤ L ∧ (∀ j < L, a₀ + j * r < N) ∧
      η * (L_blk : ℝ) ≤ (L : ℝ) ∧
      ((A.card : ℝ) / (N : ℝ)) + η ≤
        ((A ∩ Finset.arithProg a₀ r L).card : ℝ) / (L : ℝ) := by
  classical
  let P : ℕ → Prop := fun t ↦ 0 ≤ y₀ + (t : ℤ) * s ∧ y₀ + (t : ℤ) * s < (N : ℤ)
  let T : Finset ℕ := (Finset.range L_blk).filter P
  have hsum_T :
      ∑ t ∈ Finset.range L_blk, balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m)) =
        ∑ t ∈ T, balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L_blk) P]
    have hzero :
        ∑ t ∈ (Finset.range L_blk).filter (fun t ↦ ¬ P t),
            balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m)) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨htL, hnotP⟩ := Finset.mem_filter.mp ht
      exact balancedFn_eq_zero_of_ge hAN ((hy₀ t (Finset.mem_range.mp htL)).2 hnotP)
    rw [hzero, add_zero]
  have hT_card_real : η * (L_blk : ℝ) ≤ (T.card : ℝ) := by
    calc η * (L_blk : ℝ)
        ≤ ∑ t ∈ T, balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m)) := by linarith
      _ ≤ ∑ _t ∈ T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ balancedFn_le_one _
      _ = (T.card : ℝ) := by simp
  have hT_pos : 0 < T.card := by
    have hL_blk_pos : (0 : ℝ) < (L_blk : ℝ) := Nat.cast_pos.mpr hL_blk
    exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hη₀ hL_blk_pos) hT_card_real)
  have hT_ne : T.Nonempty := Finset.card_pos.mp hT_pos
  let t₁ : ℕ := T.min' hT_ne
  let t₂ : ℕ := T.max' hT_ne + 1
  have ht₁_mem : t₁ ∈ T := T.min'_mem hT_ne
  have ht₂_sub_mem : t₂ - 1 ∈ T := by
    change T.max' hT_ne + 1 - 1 ∈ T; rw [Nat.add_sub_cancel]; exact T.max'_mem hT_ne
  have hT_eq_Ico : T = Finset.Ico t₁ t₂ := by
    ext t
    constructor
    · intro ht; exact Finset.mem_Ico.mpr ⟨T.min'_le t ht, Nat.lt_succ_of_le (T.le_max' t ht)⟩
    · intro ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
      have ht_le_max : t ≤ T.max' hT_ne := Nat.lt_succ_iff.mp ht2
      have htL : t < L_blk :=
        lt_of_le_of_lt ht_le_max (Finset.mem_range.mp (Finset.mem_filter.mp ht₂_sub_mem).1)
      have hP1 : P t₁ := (Finset.mem_filter.mp ht₁_mem).2
      have hP2 : P (T.max' hT_ne) := (Finset.mem_filter.mp (T.max'_mem hT_ne)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htL, ?_⟩
      have ht1_z : (t₁ : ℤ) ≤ (t : ℤ) := Int.ofNat_le.mpr ht1
      have ht2_z : (t : ℤ) ≤ (T.max' hT_ne : ℤ) := Int.ofNat_le.mpr ht_le_max
      rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
      · exact ⟨by nlinarith [hP2.1], by nlinarith [hP1.2]⟩
      · exact ⟨by nlinarith [hP1.1], by nlinarith [hP2.2]⟩
  let L : ℕ := T.card
  have hL_le_blk : L ≤ L_blk := by
    have := Finset.card_le_card (Finset.filter_subset P (Finset.range L_blk))
    rwa [Finset.card_range] at this
  let r : ℕ := s.natAbs
  have hr_pos : 0 < r := Int.natAbs_pos.mpr hs
  let a₀ : ℕ :=
    if 0 < s then (y₀ + (t₁ : ℤ) * s).toNat else (y₀ + ((t₂ - 1 : ℕ) : ℤ) * s).toNat
  let φ : ℕ → ℕ := fun j ↦ if 0 < s then t₁ + j else t₂ - 1 - j
  have hL_eq : L = t₂ - t₁ := by dsimp only [L]; rw [hT_eq_Ico, Nat.card_Ico]
  have hφ_mem : ∀ j < L, φ j ∈ T := by
    intro j hj
    rw [hL_eq] at hj; rw [hT_eq_Ico, Finset.mem_Ico]; dsimp only [φ]; split_ifs <;> omega
  have hφ_inj : ∀ j₁ ∈ Finset.range L, ∀ j₂ ∈ Finset.range L, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_range, hL_eq] at hj₁ hj₂; dsimp only [φ] at hEq; split_ifs at hEq <;> omega
  have hφ_surj : ∀ t ∈ T, ∃ j, ∃ (_ : j ∈ Finset.range L), φ j = t := by
    intro t ht
    rw [hT_eq_Ico, Finset.mem_Ico] at ht
    by_cases hs_pos : 0 < s
    · refine ⟨t - t₁, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [φ]; split_ifs; omega
    · refine ⟨t₂ - 1 - t, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [φ]; split_ifs; omega
  have hφ_val : ∀ j < L,
      a₀ + j * r < N ∧
        (x_blk + ((φ j : ℕ) : ZMod m) * (s : ZMod m)).val = a₀ + j * r := by
    intro j hj
    rw [hL_eq] at hj
    obtain ⟨htL, hP⟩ := Finset.mem_filter.mp (hφ_mem j (hL_eq ▸ hj))
    have ht_lt : φ j < L_blk := Finset.mem_range.mp htL
    have heq_z : (a₀ : ℤ) + (j : ℤ) * (r : ℤ) = y₀ + ((φ j : ℕ) : ℤ) * s := by
      rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
      · have hP2 : P (t₂ - 1) := (Finset.mem_filter.mp ht₂_sub_mem).2
        have ha₀_z : (a₀ : ℤ) = y₀ + ((t₂ - 1 : ℕ) : ℤ) * s := by
          dsimp only [a₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs_neg.le)]
          exact Int.toNat_of_nonneg hP2.1
        have hr_z : (r : ℤ) = -s := Int.ofNat_natAbs_of_nonpos hs_neg.le
        have hφ_eq : ((φ j : ℕ) : ℤ) = ((t₂ - 1 : ℕ) : ℤ) - (j : ℤ) := by
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs_neg.le)]
          exact Nat.cast_sub (by omega)
        rw [ha₀_z, hr_z, hφ_eq]; ring
      · have hP1 : P t₁ := (Finset.mem_filter.mp ht₁_mem).2
        have ha₀_z : (a₀ : ℤ) = y₀ + (t₁ : ℤ) * s := by
          dsimp only [a₀]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_pos h]
          exact Int.toNat_of_nonneg hP1.1
        have hr_z : (r : ℤ) = s := Int.natAbs_of_nonneg hs_pos.le
        have hφ_eq : ((φ j : ℕ) : ℤ) = (t₁ : ℤ) + (j : ℤ) := by
          dsimp only [φ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_pos h]
          exact Nat.cast_add t₁ j
        rw [ha₀_z, hr_z, hφ_eq]; ring
    have hltN : a₀ + j * r < N := Int.ofNat_lt.mp (by push_cast; rw [heq_z]; exact hP.2)
    have hval := (hy₀ (φ j) ht_lt).1 hP
    rw [show (y₀ + ((φ j : ℕ) : ℤ) * s).toNat = a₀ + j * r from
      by rw [← heq_z]; exact Int.toNat_natCast _] at hval
    exact ⟨hltN, hval⟩
  have hsum_range :
      ∑ t ∈ T, balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m)) =
        ((A ∩ Finset.arithProg a₀ r L).card : ℝ) - (L : ℝ) * ((A.card : ℝ) / (N : ℝ)) := by
    have hbij :
        ∑ t ∈ T, balancedFn N m A (x_blk + (t : ZMod m) * (s : ZMod m)) =
          ∑ j ∈ Finset.range L,
            balancedFn N m A (x_blk + ((φ j : ℕ) : ZMod m) * (s : ZMod m)) := by
      symm
      exact Finset.sum_bij (fun j _ ↦ φ j) (fun j hj ↦ hφ_mem j (Finset.mem_range.mp hj))
        hφ_inj hφ_surj (fun _ _ ↦ rfl)
    rw [hbij]
    have hpt :
        ∑ j ∈ Finset.range L,
            balancedFn N m A (x_blk + ((φ j : ℕ) : ZMod m) * (s : ZMod m)) =
          ∑ j ∈ Finset.range L,
            ((if a₀ + j * r ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hltN, hval⟩ := hφ_val j (Finset.mem_range.mp hj)
      rw [balancedFn_eq_of_lt (hval.symm ▸ hltN), hval]
    rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_rescale A a₀ hr_pos L]
  have hdens :
      ((A.card : ℝ) / (N : ℝ)) + η ≤ ((A ∩ Finset.arithProg a₀ r L).card : ℝ) / (L : ℝ) := by
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hT_pos
    have hηL : η * (L : ℝ) ≤ η * (L_blk : ℝ) := by
      have : (L : ℝ) ≤ (L_blk : ℝ) := Nat.cast_le.mpr hL_le_blk
      nlinarith
    have hdiff : η * (L : ℝ) ≤
        ((A ∩ Finset.arithProg a₀ r L).card : ℝ) - (L : ℝ) * ((A.card : ℝ) / (N : ℝ)) := by
      linarith
    rw [le_div_iff₀ hL_pos_r]; linarith
  exact ⟨a₀, r, L, hr_pos, hT_pos, fun j hj ↦ (hφ_val j hj).1, hT_card_real, hdens⟩

/-- Existence of a dense integer arithmetic progression (`lem:rect`, `main_3.tex:360-371`):
if a modular arithmetic progression of length `ℓ` in `ZMod m` (`4 * N < m < 8 * N` prime)
satisfies `η * ℓ ≤ progSum (balancedFn N m A) ℓ d x` with `0 < η ≤ 1` and
`6400 * η ^ (-2 : ℤ) ≤ ℓ`, then there exists an integer arithmetic progression
`Finset.arithProg a₀ r L ⊆ Finset.range N` with `0 < r`, `1 ≤ L`,
`(1 / 80) * η * Real.sqrt ℓ ≤ L`, and `A.card / N + η ≤ (A ∩ Finset.arithProg a₀ r L).card / L`.
-/
theorem exists_arithProg_of_large_progSum
    {N m ℓ : ℕ} (hm : m.Prime) (hN : 0 < N) (h4N : 4 * N < m) (hm8N : m < 8 * N)
    {A : Finset ℕ} (hAN : A ⊆ Finset.range N) (hℓ₁ : 1 ≤ ℓ) (hℓm : ℓ < m / 2)
    {d x : ZMod m} (hd : d ≠ 0) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hx : η * (ℓ : ℝ) ≤ progSum (balancedFn N m A) ℓ d x)
    (hℓ_lb : 6400 * η ^ (-2 : ℤ) ≤ (ℓ : ℝ)) :
    ∃ a₀ r L : ℕ, 0 < r ∧ 1 ≤ L ∧ Finset.arithProg a₀ r L ⊆ Finset.range N ∧
      (1 / 80 : ℝ) * η * Real.sqrt (ℓ : ℝ) ≤ (L : ℝ) ∧
      ((A.card : ℝ) / (N : ℝ)) + η ≤
        ((A ∩ Finset.arithProg a₀ r L).card : ℝ) / (L : ℝ) := by
  have : NeZero m := ⟨hm.ne_zero⟩
  have hη_sq_pos : 0 < η ^ (2 : ℤ) := zpow_pos hη₀ 2
  have hη_inv_ge : (1 : ℝ) ≤ η ^ (-2 : ℤ) := by
    rw [zpow_neg, one_le_inv₀ hη_sq_pos, zpow_two]; nlinarith
  have hℓ_6400 : 6400 ≤ ℓ := by exact_mod_cast (by linarith : (6400 : ℝ) ≤ (ℓ : ℝ))
  let L₀ : ℕ := Nat.sqrt ℓ
  have h80 : 80 ≤ L₀ := Nat.le_sqrt.mpr (by omega)
  have hL₀_pos : 0 < L₀ := Nat.sqrt_pos.mpr hℓ₁
  have hL₀_sq : L₀ * L₀ ≤ ℓ := Nat.sqrt_le ℓ
  have hℓ_lt_sq : ℓ < (L₀ + 1) * (L₀ + 1) := Nat.lt_succ_sqrt ℓ
  have hL₀_lt_m : L₀ < m :=
    lt_of_le_of_lt ((Nat.le_mul_self L₀).trans hL₀_sq) (lt_of_lt_of_le hℓm (Nat.div_le_self m 2))
  obtain ⟨q, s, hq₁, hqL₀, hs_ne, hcast, hbound⟩ :=
    exists_small_step_mul_of_prime hm hL₀_pos hL₀_lt_m hd
  obtain ⟨L_blk, x_blk, hK_le, hL_blk_lt, hblk⟩ :=
    exists_block_large_progSum h80 hL₀_sq hq₁ hqL₀ hcast hx
  have hL_blk_pos : 1 ≤ L_blk := by omega
  have hblk_lt_N : (L_blk : ℤ) * |s| < (N : ℤ) := by
    have h20 : 20 * (L_blk : ℤ) ≤ (L₀ : ℤ) := by exact_mod_cast (by omega : 20 * L_blk ≤ L₀)
    have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
    have hm8N_z : (m : ℤ) < 8 * (N : ℤ) := by exact_mod_cast hm8N
    nlinarith
  have hstep : (N : ℤ) + (L_blk : ℤ) * |s| < (m : ℤ) := by
    have h4N_z : 4 * (N : ℤ) < (m : ℤ) := by exact_mod_cast h4N
    have hN_z : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    linarith
  have hNm : N < m :=
    lt_trans ((Nat.lt_mul_iff_one_lt_left hN).mpr (by decide : 1 < 4)) (mul_comm 4 N ▸ h4N)
  obtain ⟨y₀, hy₀⟩ := exists_int_lift_of_small_step hNm x_blk hs_ne hstep
  obtain ⟨a₀, r, L, hr_pos, hL_pos, hprog, hL_blk_L, hdens⟩ :=
    exists_arithProg_of_int_lift hAN hL_blk_pos x_blk hs_ne hy₀ hη₀ hblk
  have hsqrt_le : (1 / 80 : ℝ) * Real.sqrt (ℓ : ℝ) ≤ (L_blk : ℝ) := by
    have hsqrt_lt : Real.sqrt (ℓ : ℝ) < (L₀ : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hreal : (ℓ : ℝ) < ((L₀ + 1 : ℕ) : ℝ) * ((L₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hℓ_lt_sq
      push_cast at hreal; nlinarith
    have h80_le : (L₀ : ℝ) + 1 ≤ 80 * (L_blk : ℝ) := by
      exact_mod_cast (by omega : L₀ + 1 ≤ 80 * L_blk)
    linarith
  have hL_len : (1 / 80 : ℝ) * η * Real.sqrt (ℓ : ℝ) ≤ (L : ℝ) := by
    calc (1 / 80 : ℝ) * η * Real.sqrt (ℓ : ℝ)
        = η * ((1 / 80 : ℝ) * Real.sqrt (ℓ : ℝ)) := by ring
      _ ≤ η * (L_blk : ℝ) := by nlinarith
      _ ≤ (L : ℝ) := hL_blk_L
  have hP_sub : Finset.arithProg a₀ r L ⊆ Finset.range N := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_arithProg.mp hy
    exact Finset.mem_range.mpr (hprog j hj)
  exact ⟨a₀, r, L, hr_pos, hL_pos, hP_sub, hL_len, hdens⟩

end Rectification

end Papers.arxiv_2605_19310
