module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Monotone convergence
   theorems equivalent to Markov's principle", arXiv:2606.08863,
   https://arxiv.org/abs/2606.08863. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.BishopReal.Omniscience

import Mathlib.Tactic.Ring

/-!
# Provisional Convergence to Zero and Equivalence with Markov's Principle

This module formalizes lines 138–266 of Douglas S. Bridges, *"Monotone convergence theorems
equivalent to Markov's principle"* (`arXiv:2606.08863`), on `BishopReal` under standard Lean
axioms (strictly constructively, without `Classical.choice`).

## Main declarations

- `Papers.arxiv_2606_08863.IsProvisionallyConvergentZero`: provisional convergence to `0`,
  with equivalence congruence, shift invariance, and negation invariance.
- `Papers.arxiv_2606_08863.ConvergesTo.isProvisionallyConvergentZero`,
  `Papers.arxiv_2606_08863.equiv_zero_of_convergesTo_of_provisional`,
  `Papers.arxiv_2606_08863.convergesTo_zero_iff_isConvergent_and_provisional`: Proposition 1.
- `Papers.arxiv_2606_08863.eventuallyBoundedAway_sub_zero_of_isSpeckerSeq`,
  `Papers.arxiv_2606_08863.not_convergesTo_sub_zero_of_isSpeckerSeq`,
  `Papers.arxiv_2606_08863.abs_gt_half_of_sub_abs_lt_half`,
  `Papers.arxiv_2606_08863.not_isProvisionallyConvergentZero_one_sub_of_isSpeckerSeq`,
  `Papers.arxiv_2606_08863.not_isProvisionallyConvergentZero_zero_sub_of_isSpeckerSeq`,
  `Papers.arxiv_2606_08863.zeroOneAltSeq`, `Papers.arxiv_2606_08863.interleaveSymmSeq`:
  Specker-sequence non-convergence, endpoint repairs, and midpoint counterexamples.
- `Papers.arxiv_2606_08863.isProvisionallyConvergentZero_pow_succ`,
  `Papers.arxiv_2606_08863.lt_one_of_convergesTo_pow_succ_zero`,
  `Papers.arxiv_2606_08863.pow_succ_isProvisionallyConvergentZero_and_lt_one`: Lemma 1.
- `Papers.arxiv_2606_08863.MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_provisional`,
  `Papers.arxiv_2606_08863.markovPrinciple_of_provisional_monotone_convergence`,
  `Papers.arxiv_2606_08863.markovPrinciple_iff_provisional_monotone_convergence`: Proposition 2.

## Source correspondence

- `MP_and_provisional_convergence_080626.tex`:
  - Lines 138–143: `IsProvisionallyConvergentZero`.
  - Proposition 1 (`\label{1}`, lines 145–170):
    `convergesTo_zero_iff_isConvergent_and_provisional`.
  - Lines 178–189: `not_convergesTo_sub_zero_of_isSpeckerSeq`,
    `abs_gt_half_of_sub_abs_lt_half`,
    `not_isProvisionallyConvergentZero_one_sub_of_isSpeckerSeq`,
    `not_isProvisionallyConvergentZero_zero_sub_of_isSpeckerSeq`,
    `zeroOneAltSeq`, `interleaveSymmSeq`.
  - Lemma 1 (`\label{130511a3}`, lines 190–204):
    `pow_succ_isProvisionallyConvergentZero_and_lt_one`.
  - Proposition 2 (`\label{2}`, lines 206–266):
    `markovPrinciple_iff_provisional_monotone_convergence`.

## Formalization Notes

All numbered results hold verbatim. In the prose
remark at lines 183–189, for a Specker sequence `s` in `[0, 1]` and `x ∈ [0, 1]`, `(x - s_n)`
fails to converge to `0` for all `x ∈ [0, 1]` and fails to be provisionally convergent to `0` at
`x = 1` and `x = 0`, whereas at the midpoint `x = 1 / 2`, symmetrizing any Specker sequence `w`
via `interleaveSymmSeq w` yields a Specker sequence for which `(1 / 2 - s_n)` *is* provisionally
convergent to `0` by symmetric oscillation across `0`.
-/

public section

namespace Papers.arxiv_2606_08863

open PaperLib
open BishopReal
open scoped BishopReal BishopRat

/-! ### Private constructive arithmetic helpers on `BishopReal` -/

private theorem add_sub_cancel_equiv (a b : BishopReal) : b + (a - b) ≈ a := by
  rw [BishopReal.add_comm b (a - b), BishopReal.sub_eq_add_neg]
  exact equiv_trans (add_assoc_equiv a (-b) b)
    (equiv_trans (add_equiv_congr_right (neg_add_cancel_equiv b)) (add_zero_equiv a))

private theorem sub_add_cancel_equiv (a b : BishopReal) : (a - b) + b ≈ a := by
  rw [BishopReal.add_comm (a - b) b]; exact add_sub_cancel_equiv a b

private theorem sub_sub_equiv (a b c : BishopReal) : a - (b - c) ≈ (a - b) + c := by
  rw [BishopReal.sub_eq_add_neg a (b - c), BishopReal.sub_eq_add_neg b c, BishopReal.neg_add,
    BishopReal.neg_neg, BishopReal.sub_eq_add_neg]
  exact equiv_symm (add_assoc_equiv a (-b) c)

private theorem one_sub_mem_Icc {u : BishopReal} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - u ∧ 1 - u ≤ 1 :=
  ⟨sub_nonneg_iff_le.mpr hu1,
    (le_equiv_congr (equiv_refl (1 - u)) (sub_zero_equiv 1)).mp
      (BishopReal.sub_le_sub (le_refl 1) hu0)⟩

private theorem one_sub_one_sub_equiv (u : BishopReal) : 1 - (1 - u) ≈ u :=
  equiv_trans (sub_sub_equiv 1 1 u)
    (equiv_trans (add_equiv_congr_left (sub_self_equiv 1)) (zero_add_equiv u))

private theorem abs_le_add_abs_sub (u t : BishopReal) : u.abs ≤ (u - t).abs + t.abs :=
  (le_equiv_congr (abs_equiv_congr (sub_add_cancel_equiv u t)) (equiv_refl _)).mp
    (abs_add_le (u - t) t)

private theorem natCast_succ (k : Nat) : ((k + 1 : Nat) : BishopReal) = (k : BishopReal) + 1 := by
  rw [← ofRat_natCast (k + 1), BishopRat.natCast_add k 1, ofRat_add, ofRat_natCast]; rfl

/-! ### Definition and invariance of provisional convergence to `0` (lines 138–143) -/

/-- A sequence `x : Nat → BishopReal` is **provisionally convergent to `0`** if for all
`t, ε : BishopReal` with `Apart t 0` and `0 < ε`, eventual `(x n - t).abs < ε` implies
`t.abs ≤ ε`. -/
def IsProvisionallyConvergentZero (x : Nat → BishopReal) : Prop :=
  ∀ t ε : BishopReal, Apart t 0 → 0 < ε →
    (∃ N : Nat, ∀ n ≥ N, (x n - t).abs < ε) → t.abs ≤ ε

/-- Definitional expansion of `IsProvisionallyConvergentZero`. -/
theorem isProvisionallyConvergentZero_def (x : Nat → BishopReal) :
    IsProvisionallyConvergentZero x =
      (∀ t ε : BishopReal, Apart t 0 → 0 < ε →
        (∃ N : Nat, ∀ n ≥ N, (x n - t).abs < ε) → t.abs ≤ ε) := by rfl

/-- Logical characterization of `IsProvisionallyConvergentZero`. -/
@[simp, grind =] theorem isProvisionallyConvergentZero_iff {x : Nat → BishopReal} :
    IsProvisionallyConvergentZero x ↔
      ∀ t ε : BishopReal, Apart t 0 → 0 < ε →
        (∃ N : Nat, ∀ n ≥ N, (x n - t).abs < ε) → t.abs ≤ ε := by rfl

private theorem isProvisionallyConvergentZero_of_equiv {x y : Nat → BishopReal}
    (hxy : ∀ n, x n ≈ y n) (hx : IsProvisionallyConvergentZero x) :
    IsProvisionallyConvergentZero y := by
  rw [isProvisionallyConvergentZero_iff] at hx ⊢; intro t ε hap hε ⟨N, hN⟩
  exact hx t ε hap hε ⟨N, fun n hn ↦
    (lt_equiv_congr (abs_equiv_congr (sub_equiv_congr_left (equiv_symm (hxy n))))
      (equiv_refl ε)).mp (hN n hn)⟩

/-- Pointwise sequence equivalence preserves `IsProvisionallyConvergentZero`. -/
theorem isProvisionallyConvergentZero_equiv_congr {x y : Nat → BishopReal}
    (hxy : ∀ n, x n ≈ y n) :
    IsProvisionallyConvergentZero x ↔ IsProvisionallyConvergentZero y :=
  ⟨isProvisionallyConvergentZero_of_equiv hxy,
    isProvisionallyConvergentZero_of_equiv fun n ↦ equiv_symm (hxy n)⟩

/-- Shifting a sequence by `k` on the right preserves `IsProvisionallyConvergentZero`. -/
theorem isProvisionallyConvergentZero_shift_iff (x : Nat → BishopReal) (k : Nat) :
    IsProvisionallyConvergentZero (fun n ↦ x (n + k)) ↔ IsProvisionallyConvergentZero x := by
  rw [isProvisionallyConvergentZero_iff, isProvisionallyConvergentZero_iff]
  refine ⟨fun hshift t ε hap hε ⟨N, hN⟩ ↦
      hshift t ε hap hε ⟨N, fun n hn ↦ hN (n + k) (Nat.le_trans hn (Nat.le_add_right n k))⟩,
    fun hx t ε hap hε ⟨N, hN⟩ ↦ hx t ε hap hε ⟨k + N, fun m hm ↦ ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show k + N + d = (N + d) + k by omega]; exact hN (N + d) (Nat.le_add_right N d)

/-- Shifting a sequence by `k` on the left preserves `IsProvisionallyConvergentZero`. -/
theorem isProvisionallyConvergentZero_add_left_iff (x : Nat → BishopReal) (k : Nat) :
    IsProvisionallyConvergentZero (fun n ↦ x (k + n)) ↔ IsProvisionallyConvergentZero x := by
  rw [show (fun n ↦ x (k + n)) = fun n ↦ x (n + k) from
    funext fun n ↦ congrArg x (Nat.add_comm k n)]
  exact isProvisionallyConvergentZero_shift_iff x k

/-- Negating a sequence termwise preserves `IsProvisionallyConvergentZero`. -/
theorem isProvisionallyConvergentZero_neg_iff (x : Nat → BishopReal) :
    IsProvisionallyConvergentZero (fun n ↦ -x n) ↔ IsProvisionallyConvergentZero x := by
  have haux : ∀ z : Nat → BishopReal,
      IsProvisionallyConvergentZero z → IsProvisionallyConvergentZero (fun n ↦ -z n) := by
    intro z hz; rw [isProvisionallyConvergentZero_iff] at hz ⊢; intro t ε hap hε ⟨N, hN⟩
    have hap_neg : Apart (-t) 0 := hap.elim (fun h ↦ Or.inr (neg_pos_iff.mpr h))
      (fun h ↦ Or.inl ((neg_lt_neg_iff 0 t).mpr (by simpa only [BishopReal.neg_zero] using h)))
    have hle : (-t).abs ≤ ε := hz (-t) ε hap_neg hε ⟨N, fun n hn ↦ by
      rw [show z n - (-t) = -(-z n - t) by
        rw [BishopReal.sub_eq_add_neg (-z n) t, BishopReal.neg_add, BishopReal.neg_neg,
          BishopReal.sub_eq_add_neg], BishopReal.abs_neg]
      exact hN n hn⟩
    rwa [BishopReal.abs_neg] at hle
  refine ⟨fun h ↦ ?_, haux x⟩
  simpa only [show (fun n ↦ -(-x n)) = x from funext fun n ↦ BishopReal.neg_neg (x n)] using
    haux (fun n ↦ -x n) h

/-! ### Characterization of convergence to `0` via provisional convergence -/

/-- Every sequence converging to `0` is provisionally convergent to `0`. -/
theorem ConvergesTo.isProvisionallyConvergentZero {x : Nat → BishopReal}
    (hx : ConvergesTo x 0) : IsProvisionallyConvergentZero x := by
  rw [isProvisionallyConvergentZero_iff]; intro t ε _ _ ⟨N₁, hN₁⟩ hlt
  obtain ⟨N₂, hN₂⟩ := convergesTo_iff.mp hx (t.abs - ε) (sub_pos_iff_lt.mpr hlt)
  let n := max N₁ N₂
  have h1 : (t - x n).abs < ε := by
    rw [BishopReal.abs_sub_comm]; exact hN₁ n (Nat.le_max_left N₁ N₂)
  have htri : t.abs ≤ (t - x n).abs + (x n - 0).abs :=
    (le_equiv_congr (abs_equiv_congr (sub_zero_equiv t)) (equiv_refl _)).mp (abs_sub_le t (x n) 0)
  have hsum : (t - x n).abs + (x n - 0).abs < t.abs :=
    (lt_equiv_congr (equiv_refl _) (add_sub_cancel_equiv t.abs ε)).mp
      (BishopReal.add_lt_add h1 (hN₂ n (Nat.le_max_right N₁ N₂)))
  exact lt_irrefl t.abs (lt_of_le_of_lt htri hsum)

/-- If `x` converges to `t` and is provisionally convergent to `0`, then `t ≈ 0`. -/
theorem equiv_zero_of_convergesTo_of_provisional {x : Nat → BishopReal} {t : BishopReal}
    (hconv : ConvergesTo x t) (hprov : IsProvisionallyConvergentZero x) : t ≈ 0 := by
  refine equiv_of_not_apart fun hap ↦ ?_
  have habs_pos : 0 < t.abs := (abs_pos_iff_apart_zero t).mpr hap
  have hhalf_pos : 0 < t.abs * half := mul_half_pos habs_pos
  obtain ⟨N, hN⟩ := convergesTo_iff.mp hconv (t.abs * half) hhalf_pos
  exact isProvisionallyConvergentZero_iff.mp hprov t (t.abs * half) hap hhalf_pos ⟨N, hN⟩
    (mul_half_lt habs_pos)

/-- A sequence in `BishopReal` converges to `0` if and only if it converges to a limit and is
provisionally convergent to `0`. -/
theorem convergesTo_zero_iff_isConvergent_and_provisional {x : Nat → BishopReal} :
    ConvergesTo x 0 ↔ IsConvergent x ∧ IsProvisionallyConvergentZero x := by
  refine ⟨fun hx ↦ ⟨hx.isConvergent, ConvergesTo.isProvisionallyConvergentZero hx⟩, ?_⟩
  rintro ⟨hconv_ex, hprov⟩
  obtain ⟨t, hconv⟩ := isConvergent_iff.mp hconv_ex
  exact (convergesTo_equiv_congr (fun n ↦ equiv_refl (x n))
    (equiv_zero_of_convergesTo_of_provisional hconv hprov)).mp hconv

/-! ### Specker sequences, endpoint repairs, and midpoint counterexamples -/

private theorem eventuallyBoundedAway_sub_zero_of_away {s : Nat → BishopReal} {x : BishopReal}
    (h : EventuallyBoundedAway s x) : EventuallyBoundedAway (fun n ↦ x - s n) 0 := by
  obtain ⟨ε, hε, N, hN⟩ := eventuallyBoundedAway_iff.mp h
  refine eventuallyBoundedAway_iff.mpr ⟨ε, hε, N, fun n hn ↦ ?_⟩
  have heq : (s n - x).abs ≈ ((x - s n) - 0).abs := by
    rw [BishopReal.abs_sub_comm (s n) x]
    exact equiv_symm (abs_equiv_congr (sub_zero_equiv (x - s n)))
  exact (lt_equiv_congr (equiv_refl ε) heq).mp (hN n hn)

/-- For every Specker sequence `s` in `[0, 1]` and `x ∈ [0, 1]`, `n ↦ x - s n` is eventually
bounded away from `0`. -/
theorem eventuallyBoundedAway_sub_zero_of_isSpeckerSeq {s : Nat → BishopReal}
    (hs : IsSpeckerSeq s) {x : BishopReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    EventuallyBoundedAway (fun n ↦ x - s n) 0 :=
  eventuallyBoundedAway_sub_zero_of_away ((isSpeckerSeq_iff.mp hs).2 x hx0 hx1)

/-- For every Specker sequence `s` in `[0, 1]` and `x ∈ [0, 1]`, `n ↦ x - s n` does not converge
to `0`. -/
theorem not_convergesTo_sub_zero_of_isSpeckerSeq {s : Nat → BishopReal}
    (hs : IsSpeckerSeq s) {x : BishopReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ¬ ConvergesTo (fun n ↦ x - s n) 0 :=
  not_convergesTo_of_eventuallyBoundedAway
    (eventuallyBoundedAway_sub_zero_of_isSpeckerSeq hs hx0 hx1)

/-- Triangle lower bound: if `ε < u.abs` and `(u - t).abs < ε * half`, then `ε * half < t.abs`.
-/
theorem abs_gt_half_of_sub_abs_lt_half {u t ε : BishopReal}
    (hu : ε < u.abs) (hut : (u - t).abs < ε * half) : ε * half < t.abs :=
  (add_lt_add_iff_left (ε * half) t.abs (ε * half)).mp
    ((lt_equiv_congr (equiv_symm (mul_half_add_mul_half_equiv ε)) (equiv_refl _)).mp
      (lt_trans (lt_of_lt_of_le hu (abs_le_add_abs_sub u t))
        (BishopReal.add_lt_add_right hut t.abs)))

private theorem rat_midpoint_one_gap_pos {q : BishopRat} (hq : 0 < q) :
    BishopRat.halfPow 1 < (1 + q) * BishopRat.halfPow 1 ∧
      -BishopRat.halfPow 1 < q - (1 + q) * BishopRat.halfPow 1 ∧
      1 - (1 + q) * BishopRat.halfPow 1 < BishopRat.halfPow 1 := by
  let h := BishopRat.halfPow 1; let t := (1 + q) * h
  have hqh : 0 < q * h := BishopRat.mul_pos hq (BishopRat.halfPow_pos 1)
  have heq : (q * h ≈ᵣ t - h) ∧ (q * h ≈ᵣ (q - t) - (-h)) ∧ (q * h ≈ᵣ h - (1 - t)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [t, h, BishopRat.equiv_iff, BishopRat.num_sub, BishopRat.den_sub,
        BishopRat.num_mul, BishopRat.den_mul, BishopRat.num_add, BishopRat.den_add,
        BishopRat.num_neg, BishopRat.den_neg, BishopRat.num_one, BishopRat.den_one,
        BishopRat.num_halfPow, BishopRat.den_halfPow]; ring)
  exact ⟨BishopRat.sub_pos.mp ((BishopRat.lt_equiv_congr (BishopRat.equiv_refl 0) heq.1).mp hqh),
    BishopRat.sub_pos.mp ((BishopRat.lt_equiv_congr (BishopRat.equiv_refl 0) heq.2.1).mp hqh),
    BishopRat.sub_pos.mp ((BishopRat.lt_equiv_congr (BishopRat.equiv_refl 0) heq.2.2).mp hqh)⟩

/-- Endpoint `x = 1` witness: for every Specker sequence `s` in `[0, 1]`, `n ↦ 1 - s n` is *not*
provisionally convergent to `0`. -/
theorem not_isProvisionallyConvergentZero_one_sub_of_isSpeckerSeq {s : Nat → BishopReal}
    (hs : IsSpeckerSeq s) : ¬ IsProvisionallyConvergentZero (fun n ↦ 1 - s n) := by
  obtain ⟨hs_mem, hs_away⟩ := isSpeckerSeq_iff.mp hs
  obtain ⟨ε, hε, N, hN⟩ :=
    eventuallyBoundedAway_iff.mp (hs_away 1 (le_of_lt zero_lt_one) (le_refl 1))
  obtain ⟨k, hk⟩ := exists_halfPow_lt_of_pos hε
  let q := BishopRat.halfPow k; let h := BishopRat.halfPow 1; let tRat := (1 + q) * h
  obtain ⟨hht, hlow_rat, hhigh_rat⟩ := rat_midpoint_one_gap_pos (BishopRat.halfPow_pos k)
  let t := ofRat tRat; let δ := ofRat h
  have hδ_pos : 0 < δ := (ofRat_lt_ofRat_iff 0 h).mpr (BishopRat.halfPow_pos 1)
  have hδ_lt_t : δ < t := (ofRat_lt_ofRat_iff h tRat).mpr hht
  intro hprov
  have hle : t.abs ≤ δ := isProvisionallyConvergentZero_iff.mp hprov t δ
    (Or.inr (lt_trans hδ_pos hδ_lt_t)) hδ_pos ⟨N, fun n hn ↦ by
      obtain ⟨h0u, hu1⟩ := one_sub_mem_Icc (hs_mem n).1 (hs_mem n).2
      have habs_u : (s n - 1).abs ≈ 1 - s n := by
        rw [BishopReal.abs_sub_comm (s n) 1]; exact abs_of_nonneg h0u
      have hq_lt_u : ofRat q < 1 - s n :=
        lt_trans hk ((lt_equiv_congr (equiv_refl ε) habs_u).mp (hN n hn))
      rw [abs_lt_iff]
      refine ⟨lt_trans (by rw [← ofRat_neg]; exact (ofRat_lt_ofRat_iff _ _).mpr hlow_rat) ?_,
        lt_of_le_of_lt ?_ ((ofRat_lt_ofRat_iff _ _).mpr hhigh_rat)⟩
      · rw [ofRat_sub]; exact BishopReal.add_lt_add_right hq_lt_u (-t)
      · rw [ofRat_sub, ofRat_one]; exact BishopReal.sub_le_sub hu1 (le_refl t)⟩
  exact hle (lt_of_lt_of_le hδ_lt_t (le_abs_self t))

private theorem one_sub_sub_equiv (u y : BishopReal) : (1 - u) - y ≈ (1 - y) - u := by
  rw [BishopReal.sub_eq_add_neg (1 - u) y, BishopReal.sub_eq_add_neg 1 u,
    BishopReal.sub_eq_add_neg (1 - y) u, BishopReal.sub_eq_add_neg 1 y]
  calc (1 + -u) + -y ≈ 1 + (-u + -y) := add_assoc_equiv 1 (-u) (-y)
    _ = 1 + (-y + -u) := by rw [BishopReal.add_comm (-u) (-y)]
    _ ≈ (1 + -y) + -u := equiv_symm (add_assoc_equiv 1 (-y) (-u))

/-- Reflecting a Specker sequence via `n ↦ 1 - s n` preserves `IsSpeckerSeq`. -/
theorem IsSpeckerSeq.one_sub {s : Nat → BishopReal} (hs : IsSpeckerSeq s) :
    IsSpeckerSeq (fun n ↦ 1 - s n) := by
  obtain ⟨hs_mem, hs_away⟩ := isSpeckerSeq_iff.mp hs
  refine isSpeckerSeq_iff.mpr
    ⟨fun n ↦ one_sub_mem_Icc (hs_mem n).1 (hs_mem n).2, fun y hy0 hy1 ↦ ?_⟩
  obtain ⟨h0y, hy1'⟩ := one_sub_mem_Icc hy0 hy1
  obtain ⟨ε, hε, N, hN⟩ := eventuallyBoundedAway_iff.mp (hs_away (1 - y) h0y hy1')
  refine eventuallyBoundedAway_iff.mpr ⟨ε, hε, N, fun n hn ↦ ?_⟩
  have heq : (s n - (1 - y)).abs ≈ ((1 - s n) - y).abs := by
    rw [BishopReal.abs_sub_comm (s n) (1 - y)]
    exact abs_equiv_congr (equiv_symm (one_sub_sub_equiv (s n) y))
  exact (lt_equiv_congr (equiv_refl ε) heq).mp (hN n hn)

/-- Every Specker sequence `s` in `[0, 1]` fails to be provisionally convergent to `0`. -/
theorem not_isProvisionallyConvergentZero_of_isSpeckerSeq {s : Nat → BishopReal}
    (hs : IsSpeckerSeq s) : ¬ IsProvisionallyConvergentZero s := fun hprov ↦
  not_isProvisionallyConvergentZero_one_sub_of_isSpeckerSeq (IsSpeckerSeq.one_sub hs)
    ((isProvisionallyConvergentZero_equiv_congr
      (fun n ↦ equiv_symm (one_sub_one_sub_equiv (s n)))).mp hprov)

/-- Endpoint `x = 0` witness: for every Specker sequence `s` in `[0, 1]`, `n ↦ 0 - s n` is *not*
provisionally convergent to `0`. -/
theorem not_isProvisionallyConvergentZero_zero_sub_of_isSpeckerSeq {s : Nat → BishopReal}
    (hs : IsSpeckerSeq s) : ¬ IsProvisionallyConvergentZero (fun n ↦ 0 - s n) := fun hprov ↦
  not_isProvisionallyConvergentZero_of_isSpeckerSeq hs
    ((isProvisionallyConvergentZero_neg_iff s).mp
      ((isProvisionallyConvergentZero_equiv_congr (fun n ↦ zero_sub_equiv (s n))).mp hprov))

private theorem isProvisionallyConvergentZero_of_odd_equiv_neg {z : Nat → BishopReal}
    (hz : ∀ k : Nat, z (2 * k + 1) ≈ -z (2 * k)) : IsProvisionallyConvergentZero z := by
  rw [isProvisionallyConvergentZero_iff]; intro t ε _ _ ⟨N, hN⟩
  have h1 : (t - z (2 * N)).abs < ε := by
    rw [BishopReal.abs_sub_comm]; exact hN (2 * N) (by omega)
  have h2 : (z (2 * N) - (-t)).abs < ε := by
    rw [show z (2 * N) - (-t) = -(-z (2 * N) - t) by
      rw [BishopReal.sub_eq_add_neg (-z (2 * N)) t, BishopReal.neg_add, BishopReal.neg_neg,
        BishopReal.sub_eq_add_neg], BishopReal.abs_neg]
    exact (lt_equiv_congr (abs_equiv_congr (sub_equiv_congr_left (hz N))) (equiv_refl ε)).mp
      (hN (2 * N + 1) (by omega))
  have h2t : (t + t).abs < ε + ε := by
    have htri := lt_of_le_of_lt (abs_sub_le t (z (2 * N)) (-t)) (BishopReal.add_lt_add h1 h2)
    rwa [BishopReal.sub_eq_add_neg t (-t), BishopReal.neg_neg] at htri
  have hlhs : (t + t).abs * half ≈ t.abs :=
    calc (t + t).abs * half
        ≈ (t + t).abs * half.abs := mul_equiv_congr_right (equiv_symm (abs_of_nonneg half_nonneg))
      _ ≈ ((t + t) * half).abs := equiv_symm (abs_mul_equiv (t + t) half)
      _ ≈ (t * half + t * half).abs := abs_equiv_congr (add_mul_equiv t t half)
      _ ≈ t.abs := abs_equiv_congr (mul_half_add_mul_half_equiv t)
  have hrhs : (ε + ε) * half ≈ ε :=
    equiv_trans (add_mul_equiv ε ε half) (mul_half_add_mul_half_equiv ε)
  exact le_of_lt ((lt_equiv_congr hlhs hrhs).mp (mul_lt_mul_of_pos_right h2t half_pos))

private theorem half_sub_one_sub_equiv_neg (u : BishopReal) :
    half - (1 - u) ≈ -(half - u) := by
  have hhalf1 : half - 1 ≈ -half :=
    calc half - 1 ≈ half - (half + half) := sub_equiv_congr_right (equiv_symm half_add_half_equiv)
      _ = half + (-half + -half) := by rw [BishopReal.sub_eq_add_neg, BishopReal.neg_add]
      _ ≈ (half + -half) + -half := equiv_symm (add_assoc_equiv half (-half) (-half))
      _ ≈ 0 + -half := add_equiv_congr_left (add_neg_cancel_equiv half)
      _ ≈ -half := zero_add_equiv (-half)
  calc half - (1 - u) ≈ (half - 1) + u := sub_sub_equiv half 1 u
    _ ≈ -half + u := add_equiv_congr_left hhalf1
    _ = -(half - u) := by
        rw [BishopReal.neg_sub, BishopReal.add_comm (-half) u, BishopReal.sub_eq_add_neg]

/-- Alternating `{0, 1}`-valued sequence `0, 1, 0, 1, …` in `BishopReal`. -/
def zeroOneAltSeq (n : Nat) : BishopReal := if n % 2 = 0 then 0 else 1

/-- Definitional expansion of `zeroOneAltSeq`. -/
theorem zeroOneAltSeq_def : zeroOneAltSeq = fun n ↦ if n % 2 = 0 then 0 else 1 := by rfl

/-- Evaluation simp lemma for `zeroOneAltSeq`. -/
@[simp] theorem zeroOneAltSeq_apply (n : Nat) :
    zeroOneAltSeq n = if n % 2 = 0 then 0 else 1 := by rfl

/-- Every term of `zeroOneAltSeq` lies in `[0, 1]`. -/
theorem zeroOneAltSeq_mem_Icc (n : Nat) : 0 ≤ zeroOneAltSeq n ∧ zeroOneAltSeq n ≤ 1 := by
  rw [zeroOneAltSeq_apply]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [h0]; exact ⟨le_refl 0, le_of_lt zero_lt_one⟩
  · rw [h1]; exact ⟨le_of_lt zero_lt_one, le_refl 1⟩

/-- `zeroOneAltSeq` is eventually bounded away from `half`. -/
theorem eventuallyBoundedAway_zeroOneAltSeq_half :
    EventuallyBoundedAway zeroOneAltSeq half := by
  refine eventuallyBoundedAway_iff.mpr ⟨half * half, mul_half_pos half_pos, 0, fun n _ ↦ ?_⟩
  have hlt : half * half < half := mul_half_lt half_pos
  rw [zeroOneAltSeq_apply]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [h0]; change half * half < (0 - half).abs; rw [BishopReal.abs_sub_comm 0 half]
    exact (lt_equiv_congr (equiv_refl _)
      (equiv_symm (equiv_trans (abs_equiv_congr (sub_zero_equiv half))
        (abs_of_nonneg half_nonneg)))).mp hlt
  · rw [h1]; change half * half < (1 - half).abs
    have h1h : 1 - half ≈ half :=
      calc 1 - half ≈ (half + half) - half :=
            sub_equiv_congr_left (equiv_symm half_add_half_equiv)
        _ ≈ half + (half + -half) := add_assoc_equiv half half (-half)
        _ ≈ half := equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv half))
              (add_zero_equiv half)
    exact (lt_equiv_congr (equiv_refl _)
      (equiv_symm (equiv_trans (abs_equiv_congr h1h) (abs_of_nonneg half_nonneg)))).mp hlt

/-- The shifted alternating sequence `n ↦ half - zeroOneAltSeq n` does not converge to `0`. -/
theorem not_convergesTo_half_sub_zeroOneAltSeq_zero :
    ¬ ConvergesTo (fun n ↦ half - zeroOneAltSeq n) 0 :=
  not_convergesTo_of_eventuallyBoundedAway
    (eventuallyBoundedAway_sub_zero_of_away eventuallyBoundedAway_zeroOneAltSeq_half)

/-- The shifted alternating sequence `n ↦ half - zeroOneAltSeq n` *is* provisionally convergent
to `0`. -/
theorem isProvisionallyConvergentZero_half_sub_zeroOneAltSeq :
    IsProvisionallyConvergentZero (fun n ↦ half - zeroOneAltSeq n) := by
  refine isProvisionallyConvergentZero_of_odd_equiv_neg fun k ↦ ?_
  rw [zeroOneAltSeq_apply, zeroOneAltSeq_apply,
    show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
  exact equiv_trans (sub_equiv_congr_right (equiv_symm (sub_zero_equiv 1)))
    (half_sub_one_sub_equiv_neg 0)

/-- Symmetrized interleaving `w_0, 1 - w_0, w_1, 1 - w_1, …` of `w : Nat → BishopReal` around
`1 / 2`. -/
def interleaveSymmSeq (w : Nat → BishopReal) (n : Nat) : BishopReal :=
  if n % 2 = 0 then w (n / 2) else 1 - w (n / 2)

/-- Definitional expansion of `interleaveSymmSeq`. -/
theorem interleaveSymmSeq_def (w : Nat → BishopReal) :
    interleaveSymmSeq w = fun n ↦ if n % 2 = 0 then w (n / 2) else 1 - w (n / 2) := by rfl

/-- Evaluation simp lemma for `interleaveSymmSeq`. -/
@[simp] theorem interleaveSymmSeq_apply (w : Nat → BishopReal) (n : Nat) :
    interleaveSymmSeq w n = if n % 2 = 0 then w (n / 2) else 1 - w (n / 2) := by rfl

/-- If `w` is a Specker sequence in `[0, 1]`, then `interleaveSymmSeq w` is also a Specker
sequence in `[0, 1]`. -/
theorem IsSpeckerSeq.interleaveSymmSeq {w : Nat → BishopReal} (hw : IsSpeckerSeq w) :
    IsSpeckerSeq (interleaveSymmSeq w) := by
  obtain ⟨hw_mem, hw_away⟩ := isSpeckerSeq_iff.mp hw
  refine isSpeckerSeq_iff.mpr ⟨fun n ↦ ?_, fun y hy0 hy1 ↦ ?_⟩
  · rw [interleaveSymmSeq_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · rw [h0]; exact hw_mem (n / 2)
    · rw [h1]; exact one_sub_mem_Icc (hw_mem (n / 2)).1 (hw_mem (n / 2)).2
  · obtain ⟨h0y, hy1'⟩ := one_sub_mem_Icc hy0 hy1
    obtain ⟨ε₁, hε₁, N₁, hN₁⟩ := eventuallyBoundedAway_iff.mp (hw_away y hy0 hy1)
    obtain ⟨ε₂, hε₂, N₂, hN₂⟩ := eventuallyBoundedAway_iff.mp (hw_away (1 - y) h0y hy1')
    obtain ⟨k₁, hk₁⟩ := exists_halfPow_lt_of_pos hε₁
    obtain ⟨k₂, hk₂⟩ := exists_halfPow_lt_of_pos hε₂
    let k := max k₁ k₂; let ε := ofRat (BishopRat.halfPow k)
    have hε_lt₁ : ε < ε₁ := lt_of_le_of_lt
      ((ofRat_le_ofRat_iff _ _).mpr (BishopRat.halfPow_mono (Nat.le_max_left k₁ k₂))) hk₁
    have hε_lt₂ : ε < ε₂ := lt_of_le_of_lt
      ((ofRat_le_ofRat_iff _ _).mpr (BishopRat.halfPow_mono (Nat.le_max_right k₁ k₂))) hk₂
    refine eventuallyBoundedAway_iff.mpr
      ⟨ε, (ofRat_lt_ofRat_iff 0 _).mpr (BishopRat.halfPow_pos k), 2 * max N₁ N₂, fun n hn ↦ ?_⟩
    have hdiv : max N₁ N₂ ≤ n / 2 := by omega
    rw [interleaveSymmSeq_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · rw [h0]; exact lt_trans hε_lt₁ (hN₁ (n / 2) (Nat.le_trans (Nat.le_max_left N₁ N₂) hdiv))
    · rw [h1]
      have h2 := lt_trans hε_lt₂ (hN₂ (n / 2) (Nat.le_trans (Nat.le_max_right N₁ N₂) hdiv))
      have heq : (w (n / 2) - (1 - y)).abs ≈ ((1 - w (n / 2)) - y).abs := by
        rw [BishopReal.abs_sub_comm (w (n / 2)) (1 - y)]
        exact abs_equiv_congr (equiv_symm (one_sub_sub_equiv (w (n / 2)) y))
      exact (lt_equiv_congr (equiv_refl ε) heq).mp h2

/-- Midpoint symmetry witness: for every `w : Nat → BishopReal`, `n ↦ half - interleaveSymmSeq w n`
is provisionally convergent to `0`. -/
theorem isProvisionallyConvergentZero_half_sub_interleaveSymmSeq (w : Nat → BishopReal) :
    IsProvisionallyConvergentZero (fun n ↦ half - interleaveSymmSeq w n) := by
  refine isProvisionallyConvergentZero_of_odd_equiv_neg fun k ↦ ?_
  rw [interleaveSymmSeq_apply, interleaveSymmSeq_apply,
    show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  exact half_sub_one_sub_equiv_neg (w k)

/-- If `w` is a Specker sequence, `n ↦ half - interleaveSymmSeq w n` is provisionally convergent
to `0` yet does not converge to `0`. -/
theorem not_convergesTo_half_sub_interleaveSymmSeq_zero {w : Nat → BishopReal}
    (hw : IsSpeckerSeq w) : ¬ ConvergesTo (fun n ↦ half - interleaveSymmSeq w n) 0 :=
  not_convergesTo_sub_zero_of_isSpeckerSeq (IsSpeckerSeq.interleaveSymmSeq hw)
    half_nonneg (le_of_lt half_lt_one)

/-! ### Provisional convergence of geometric powers -/

/-- If `x ∈ [0, 1]` satisfies `¬ (x ≈ 1)`, then `n ↦ x ^ (n + 1)` is provisionally convergent
to `0`. -/
theorem isProvisionallyConvergentZero_pow_succ {x : BishopReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne1 : ¬ (x ≈ 1)) :
    IsProvisionallyConvergentZero (fun n ↦ x ^ (n + 1)) := by
  rw [isProvisionallyConvergentZero_iff]; intro t ε hap hε hex hlt
  refine hne1 (equiv_of_not_apart fun hap_x1 ↦ ?_)
  exact isProvisionallyConvergentZero_iff.mp
    (ConvergesTo.isProvisionallyConvergentZero
      (convergesTo_pow_succ_zero hx0 (hap_x1.resolve_right hx1))) t ε hap hε hex hlt

/-- If `x ∈ [0, 1]` and `n ↦ x ^ (n + 1)` converges to `0`, then `x < 1`. -/
theorem lt_one_of_convergesTo_pow_succ_zero {x : BishopReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hconv : ConvergesTo (fun n ↦ x ^ (n + 1)) 0) : x < 1 := by
  obtain ⟨N, hN⟩ := convergesTo_iff.mp hconv 1 zero_lt_one
  have habs_eq : (x ^ (N + 1) - 0).abs ≈ x ^ (N + 1) :=
    equiv_trans (abs_equiv_congr (sub_zero_equiv (x ^ (N + 1))))
      (abs_of_nonneg (pow_nonneg hx0 (N + 1)))
  exact lt_one_of_pow_lt_one hx0 hx1
    ((lt_equiv_congr habs_eq (equiv_refl 1)).mp (hN N (Nat.le_refl N)))

/-- For `x ∈ [0, 1]` with `¬ (x ≈ 1)`, `n ↦ x ^ (n + 1)` is provisionally convergent to `0`, and
if it converges to `0` then `x < 1`. -/
theorem pow_succ_isProvisionallyConvergentZero_and_lt_one {x : BishopReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne1 : ¬ (x ≈ 1)) :
    IsProvisionallyConvergentZero (fun n ↦ x ^ (n + 1)) ∧
      (ConvergesTo (fun n ↦ x ^ (n + 1)) 0 → x < 1) :=
  ⟨isProvisionallyConvergentZero_pow_succ hx0 hx1 hne1,
    lt_one_of_convergesTo_pow_succ_zero hx0 hx1⟩

/-- Zero-indexed geometric provisional convergence for `x ∈ [0, 1]` with `¬ (x ≈ 1)`. -/
theorem isProvisionallyConvergentZero_pow {x : BishopReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne1 : ¬ (x ≈ 1)) :
    IsProvisionallyConvergentZero (fun n ↦ x ^ n) :=
  (isProvisionallyConvergentZero_shift_iff (fun n ↦ x ^ n) 1).mp
    (isProvisionallyConvergentZero_pow_succ hx0 hx1 hne1)

/-- Zero-indexed converse: if `x ∈ [0, 1]` and `n ↦ x ^ n` converges to `0`, then `x < 1`. -/
theorem lt_one_of_convergesTo_pow_zero {x : BishopReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hconv : ConvergesTo (fun n ↦ x ^ n) 0) : x < 1 :=
  lt_one_of_convergesTo_pow_succ_zero hx0 hx1
    ((convergesTo_shift_iff (fun n ↦ x ^ n) 0 1).mpr hconv)

/-! ### Equivalence of Markov's principle with provisional monotone convergence -/

private def jumpStepBit (x : Nat → BishopReal) (ε : BishopReal) (hε : 0 < ε) (k : Nat) : Bool :=
  !(cotransSplit ((x k - x 0).abs) (ε * half) ε (mul_half_lt hε)).val

private theorem jumpStepBit_eq_false {x : Nat → BishopReal} {ε : BishopReal} (hε : 0 < ε)
    {k : Nat} (hk : jumpStepBit x ε hε k = false) : (x k - x 0).abs < ε := by
  dsimp only [jumpStepBit] at hk
  exact cotransSplit_eq_true (by
    cases h : (cotransSplit ((x k - x 0).abs) (ε * half) ε (mul_half_lt hε)).val <;>
      simp [h] at hk ⊢)

private theorem jumpStepBit_eq_true {x : Nat → BishopReal} {ε : BishopReal} (hε : 0 < ε)
    {k : Nat} (hk : jumpStepBit x ε hε k = true) : ε * half < (x k - x 0).abs := by
  dsimp only [jumpStepBit] at hk
  exact cotransSplit_eq_false (by
    cases h : (cotransSplit ((x k - x 0).abs) (ε * half) ε (mul_half_lt hε)).val <;>
      simp [h] at hk ⊢)

private def jumpBinarySeq (x : Nat → BishopReal) (ε : BishopReal) (hε : 0 < ε) : Nat → Bool
  | 0 => jumpStepBit x ε hε 0
  | n + 1 => jumpBinarySeq x ε hε n || jumpStepBit x ε hε (n + 1)

private theorem jumpBinarySeq_eq_false_forall_le {x : Nat → BishopReal} {ε : BishopReal}
    (hε : 0 < ε) {n : Nat} (hn : jumpBinarySeq x ε hε n = false) :
    ∀ k ≤ n, (x k - x 0).abs < ε := by
  induction n with
  | zero =>
    intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
    exact jumpStepBit_eq_false hε hn
  | succ m ih =>
    simp only [jumpBinarySeq] at hn
    have hm : jumpBinarySeq x ε hε m = false := by
      cases h : jumpBinarySeq x ε hε m <;> simp [h] at hn ⊢
    rw [hm, Bool.false_or] at hn; intro k hk
    rcases Nat.of_le_succ hk with hkm | rfl
    · exact ih hm k hkm
    · exact jumpStepBit_eq_false hε hn

private theorem exists_jump_of_jumpBinarySeq_eq_true {x : Nat → BishopReal} {ε : BishopReal}
    (hε : 0 < ε) {n : Nat} (hn : jumpBinarySeq x ε hε n = true) :
    ∃ k ≤ n, ε * half < (x k - x 0).abs := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, jumpStepBit_eq_true hε hn⟩
  | succ m ih =>
    simp only [jumpBinarySeq] at hn
    cases hm : jumpBinarySeq x ε hε m
    · rw [hm, Bool.false_or] at hn; exact ⟨m + 1, Nat.le_refl (m + 1), jumpStepBit_eq_true hε hn⟩
    · obtain ⟨k, hkm, hk⟩ := ih hm; exact ⟨k, Nat.le_succ_of_le hkm, hk⟩

/-- Single-step jump extraction under `MarkovPrinciple`: for a decreasing sequence `x`
provisionally convergent to `0` with `0 < ε < x 0`, there exists `n₁ > 0` such that
`ε * half < (x n₁ - x 0).abs` and `x n₁ + ε * half < x 0`. -/
theorem MarkovPrinciple.exists_jump_of_isDecreasing_of_provisional (hMP : MarkovPrinciple)
    {x : Nat → BishopReal} (hx_dec : IsDecreasing x) (hprov : IsProvisionallyConvergentZero x)
    {ε : BishopReal} (hε : 0 < ε) (hx0 : ε < x 0) :
    ∃ n₁ : Nat, 0 < n₁ ∧ ε * half < (x n₁ - x 0).abs ∧ x n₁ + ε * half < x 0 := by
  have hnot_all_false : ¬ (∀ n : Nat, jumpBinarySeq x ε hε n = false) := fun hall ↦
    isProvisionallyConvergentZero_iff.mp hprov (x 0) ε (Or.inr (lt_trans hε hx0)) hε
      ⟨0, fun k _ ↦ jumpBinarySeq_eq_false_forall_le hε (hall k) k (Nat.le_refl k)⟩
      (lt_of_lt_of_le hx0 (le_abs_self (x 0)))
  obtain ⟨N, hN⟩ := markovPrinciple_iff.mp hMP (jumpBinarySeq x ε hε) hnot_all_false
  obtain ⟨n₁, _, hn₁_jump⟩ := exists_jump_of_jumpBinarySeq_eq_true hε hN
  have hn₁_pos : 0 < n₁ := by
    cases n₁ with
    | zero =>
      have hz : (x 0 - x 0).abs ≈ 0 :=
        equiv_trans (abs_equiv_congr (sub_self_equiv (x 0))) abs_zero_equiv
      exact absurd (lt_trans (mul_half_pos hε) ((lt_equiv_congr (equiv_refl _) hz).mp hn₁_jump))
        (lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  have habs_eq : (x n₁ - x 0).abs ≈ x 0 - x n₁ := by
    rw [BishopReal.abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg_iff_le.mpr (isDecreasing_iff.mp hx_dec (Nat.zero_le n₁)))
  have hgap : ε * half < x 0 - x n₁ := (lt_equiv_congr (equiv_refl _) habs_eq).mp hn₁_jump
  exact ⟨n₁, hn₁_pos, hn₁_jump,
    (lt_equiv_congr (equiv_refl _) (add_sub_cancel_equiv (x 0) (x n₁))).mp
      (BishopReal.add_lt_add_left hgap (x n₁))⟩

/-- Iterated jump chain under `MarkovPrinciple`: if `x` is decreasing, provisionally convergent to
`0`, and remains strictly above `ε > 0`, then for every `K : Nat` there exists a strictly
increasing chain `idx : Fin (K + 1) → Nat` starting at `0` with successive jumps exceeding
`ε * half` and `x (idx (Fin.last K)) + K * (ε * half) ≤ x 0`. -/
theorem MarkovPrinciple.exists_jump_chain_of_isDecreasing_of_provisional (hMP : MarkovPrinciple)
    {ε : BishopReal} (hε : 0 < ε) (K : Nat) {x : Nat → BishopReal} (hx_dec : IsDecreasing x)
    (hprov : IsProvisionallyConvergentZero x) (hx_gt : ∀ n : Nat, ε < x n) :
    ∃ idx : Fin (K + 1) → Nat,
      (∀ ⦃a b : Fin (K + 1)⦄, a < b → idx a < idx b) ∧ idx 0 = 0 ∧
      (∀ j : Fin K, ε * half < (x (idx j.succ) - x (idx j.castSucc)).abs) ∧
      x (idx (Fin.last K)) + (K : BishopReal) * (ε * half) ≤ x 0 := by
  induction K generalizing x with
  | zero =>
    refine ⟨fun _ ↦ 0, fun a b hab ↦
        absurd (Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)) (Nat.not_lt_zero a.val),
      rfl, fun j ↦ Fin.elim0 j,
      le_of_equiv (equiv_trans (add_equiv_congr_right (zero_mul_equiv _)) (add_zero_equiv (x 0)))⟩
  | succ m ih =>
    obtain ⟨n₁, hn₁_pos, hn₁_jump, hn₁_step⟩ :=
      MarkovPrinciple.exists_jump_of_isDecreasing_of_provisional hMP hx_dec hprov hε (hx_gt 0)
    obtain ⟨idx, hmono, h0, hjump, hsum⟩ := ih (hx_dec.shift n₁)
      ((isProvisionallyConvergentZero_shift_iff x n₁).mpr hprov) (fun k ↦ hx_gt (k + n₁))
    let idx' : Fin (m + 2) → Nat := fun
      | ⟨0, _⟩ => 0
      | ⟨k + 1, hk⟩ => idx ⟨k, Nat.lt_of_succ_lt_succ hk⟩ + n₁
    refine ⟨idx', ?_, rfl, ?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      cases b with
      | zero => exact absurd hab (Nat.not_lt_zero a)
      | succ b' =>
        cases a with
        | zero => exact Nat.lt_add_left (idx _) hn₁_pos
        | succ a' =>
          exact Nat.add_lt_add_right
            (hmono (show (⟨a', _⟩ : Fin (m + 1)) < ⟨b', _⟩ from Nat.lt_of_succ_lt_succ hab)) n₁
    · rintro ⟨j, hj⟩
      cases j with
      | zero =>
        change ε * half < (x (idx 0 + n₁) - x 0).abs
        rwa [h0, Nat.zero_add]
      | succ k =>
        exact hjump ⟨k, Nat.lt_of_succ_lt_succ hj⟩
    · let δ := ε * half
      rw [Nat.zero_add] at hsum
      have hrearr :
          x (idx (Fin.last m) + n₁) + ((m + 1 : Nat) : BishopReal) * δ ≈
            (x (idx (Fin.last m) + n₁) + (m : BishopReal) * δ) + δ := by
        rw [natCast_succ m]
        have hmul : ((m : BishopReal) + 1) * δ ≈ (m : BishopReal) * δ + δ :=
          equiv_trans (add_mul_equiv _ 1 δ) (add_equiv_congr_right (one_mul_equiv δ))
        exact equiv_trans (add_equiv_congr_right hmul)
          (equiv_symm (add_assoc_equiv (x (idx (Fin.last m) + n₁)) ((m : BishopReal) * δ) δ))
      exact le_trans ((le_equiv_congr (equiv_symm hrearr) (equiv_refl _)).mp
        (BishopReal.add_le_add_right hsum δ)) (BishopReal.le_of_lt hn₁_step)

/-- Under `MarkovPrinciple`, a decreasing nonnegative sequence provisionally convergent to `0`
cannot remain strictly above `ε > 0` at every index. -/
theorem MarkovPrinciple.not_forall_gt_of_isDecreasing_of_provisional (hMP : MarkovPrinciple)
    {x : Nat → BishopReal} (hx_dec : IsDecreasing x) (hx_nonneg : ∀ n : Nat, 0 ≤ x n)
    (hprov : IsProvisionallyConvergentZero x) {ε : BishopReal} (hε : 0 < ε) :
    ¬ (∀ n : Nat, ε < x n) := by
  intro hx_gt
  let δ := ε * half; have hδ : 0 < δ := mul_half_pos hε; let invδ := invOfPos δ hδ
  obtain ⟨K, hK⟩ := exists_natCast_gt (x 0 * invδ)
  have hx0_lt : x 0 < (K : BishopReal) * δ := by
    have hlhs : (x 0 * invδ) * δ ≈ x 0 :=
      calc (x 0 * invδ) * δ ≈ x 0 * (invδ * δ) := mul_assoc_equiv (x 0) invδ δ
        _ ≈ x 0 * 1 := mul_equiv_congr_right (invOfPos_mul_equiv δ hδ)
        _ ≈ x 0 := mul_one_equiv (x 0)
    exact (lt_equiv_congr hlhs (equiv_refl _)).mp (mul_lt_mul_of_pos_right hK hδ)
  obtain ⟨idx, _, _, _, hsum⟩ :=
    MarkovPrinciple.exists_jump_chain_of_isDecreasing_of_provisional hMP hε K hx_dec hprov hx_gt
  have hlt_sum : x (idx (Fin.last K)) + (K : BishopReal) * δ < 0 + (K : BishopReal) * δ :=
    (lt_equiv_congr (equiv_refl _) (equiv_symm (zero_add_equiv ((K : BishopReal) * δ)))).mp
      (lt_of_le_of_lt hsum hx0_lt)
  exact hx_nonneg (idx (Fin.last K))
    ((add_lt_add_iff_right (x (idx (Fin.last K))) 0 ((K : BishopReal) * δ)).mp hlt_sum)

/-- Under `MarkovPrinciple`, every decreasing sequence of nonnegative Bishop reals provisionally
convergent to `0` converges to `0`. -/
theorem MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_provisional (hMP : MarkovPrinciple)
    {x : Nat → BishopReal} (hx_dec : IsDecreasing x) (hx_nonneg : ∀ n : Nat, 0 ≤ x n)
    (hprov : IsProvisionallyConvergentZero x) : ConvergesTo x 0 := by
  rw [convergesTo_iff]; intro η hη
  let ε := η * half; have hε : 0 < ε := mul_half_pos hη
  have hε2 : ε < ε + ε :=
    (lt_equiv_congr (add_zero_equiv ε) (equiv_refl (ε + ε))).mp
      (BishopReal.add_lt_add_left hε ε)
  let c : Nat → Bool := fun n ↦ (cotransSplit (x n) ε (ε + ε) hε2).val
  have hnot_false : ¬ (∀ n : Nat, c n = false) := fun hc ↦
    MarkovPrinciple.not_forall_gt_of_isDecreasing_of_provisional hMP hx_dec hx_nonneg hprov hε
      fun n ↦ cotransSplit_eq_false (hc n)
  obtain ⟨ν, hν⟩ := markovPrinciple_iff.mp hMP c hnot_false
  have hxν_lt : x ν < η :=
    (lt_equiv_congr (equiv_refl (x ν)) (mul_half_add_mul_half_equiv η)).mp
      (cotransSplit_eq_true hν)
  refine ⟨ν, fun n hn ↦ ?_⟩
  have habs : x n ≈ (x n - 0).abs :=
    equiv_symm (equiv_trans (abs_equiv_congr (sub_zero_equiv (x n)))
      (abs_of_nonneg (hx_nonneg n)))
  exact (lt_equiv_congr habs (equiv_refl η)).mp
    (lt_of_le_of_lt (isDecreasing_iff.mp hx_dec hn) hxν_lt)

private theorem pos_of_not_equiv_zero_Icc_of_provisional_monotone_convergence
    (hii : ∀ x : Nat → BishopReal,
      IsDecreasing x → (∀ n : Nat, 0 ≤ x n) → IsProvisionallyConvergentZero x → ConvergesTo x 0)
    {a : BishopReal} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne0 : ¬ (a ≈ 0)) : 0 < a := by
  obtain ⟨hr0, hr1⟩ := one_sub_mem_Icc ha0 ha1
  have hr_ne1 : ¬ (1 - a ≈ 1) := fun hr1_eq ↦ hne0
    (calc a ≈ 1 - (1 - a) := equiv_symm (one_sub_one_sub_equiv a)
      _ ≈ 1 - 1 := sub_equiv_congr_right hr1_eq
      _ ≈ 0 := sub_self_equiv 1)
  have hlt1 : 1 - a < 1 := lt_one_of_convergesTo_pow_succ_zero hr0 hr1
    (hii (fun n ↦ (1 - a) ^ (n + 1)) (isDecreasing_pow_succ hr0 hr1)
      (fun n ↦ pow_nonneg hr0 (n + 1)) (isProvisionallyConvergentZero_pow_succ hr0 hr1 hr_ne1))
  exact (add_lt_add_iff_left 0 a 1).mp
    ((lt_equiv_congr (equiv_trans (sub_add_cancel_equiv 1 a) (equiv_symm (add_zero_equiv 1)))
      (equiv_refl (1 + a))).mp (BishopReal.add_lt_add_right hlt1 a))

/-- If every decreasing nonnegative sequence provisionally convergent to `0` converges to `0`, then
`MarkovPrinciple` holds. -/
theorem markovPrinciple_of_provisional_monotone_convergence
    (hii : ∀ x : Nat → BishopReal,
      IsDecreasing x → (∀ n : Nat, 0 ≤ x n) → IsProvisionallyConvergentZero x → ConvergesTo x 0) :
    MarkovPrinciple := by
  rw [markovPrinciple_iff_apart_zero_of_not_equiv]; intro y hy_ne0
  obtain ⟨N, hN⟩ := exists_natCast_gt y.abs
  let M : BishopReal := ((N + 1 : Nat) : BishopReal)
  have hM_pos : 0 < M :=
    (ofRat_lt_ofRat_iff 0 _).mpr ((BishopRat.natCast_lt_iff 0 (N + 1)).mpr (Nat.succ_pos N))
  have hy_le_M : y.abs ≤ M := by
    have hNM : (N : BishopReal) < M := by
      change (N : BishopReal) < ((N + 1 : Nat) : BishopReal); rw [natCast_succ N]
      exact (lt_equiv_congr (add_zero_equiv (N : BishopReal)) (equiv_refl _)).mp
        (BishopReal.add_lt_add_left zero_lt_one (N : BishopReal))
    exact le_of_lt (lt_trans hN hNM)
  let invM := invOfPos M hM_pos; have hinvM_pos : 0 < invM := invOfPos_pos M hM_pos
  let a := y.abs * invM
  have ha0 : 0 ≤ a := mul_nonneg (abs_nonneg y) (le_of_lt hinvM_pos)
  have ha1 : a ≤ 1 := (le_equiv_congr (equiv_refl a) (mul_invOfPos_equiv M hM_pos)).mp
    (mul_le_mul_of_nonneg_right hy_le_M (le_of_lt hinvM_pos))
  have ha_ne0 : ¬ (a ≈ 0) := fun ha_eq0 ↦ by
    have hyabs_eq0 : y.abs ≈ 0 :=
      calc y.abs ≈ y.abs * 1 := equiv_symm (mul_one_equiv y.abs)
        _ ≈ y.abs * (invM * M) := mul_equiv_congr_right (equiv_symm (invOfPos_mul_equiv M hM_pos))
        _ ≈ (y.abs * invM) * M := equiv_symm (mul_assoc_equiv y.abs invM M)
        _ ≈ 0 * M := mul_equiv_congr_left ha_eq0
        _ ≈ 0 := zero_mul_equiv M
    exact hy_ne0 (equiv_of_not_apart fun hap ↦ lt_irrefl 0
      ((lt_equiv_congr (equiv_refl 0) hyabs_eq0).mp ((abs_pos_iff_apart_zero y).mpr hap)))
  have ha_pos : 0 < a :=
    pos_of_not_equiv_zero_Icc_of_provisional_monotone_convergence hii ha0 ha1 ha_ne0
  have hrhs : (y.abs * invM) * M ≈ y.abs :=
    calc (y.abs * invM) * M ≈ y.abs * (invM * M) := mul_assoc_equiv y.abs invM M
      _ ≈ y.abs * 1 := mul_equiv_congr_right (invOfPos_mul_equiv M hM_pos)
      _ ≈ y.abs := mul_one_equiv y.abs
  exact (abs_pos_iff_apart_zero y).mp
    ((lt_equiv_congr (zero_mul_equiv M) hrhs).mp (mul_lt_mul_of_pos_right ha_pos hM_pos))

/-- Over constructive mathematics (`BISH`), Markov's Principle is equivalent to the statement that
every decreasing sequence of nonnegative real numbers provisionally convergent to `0` converges to
`0`. -/
theorem markovPrinciple_iff_provisional_monotone_convergence :
    MarkovPrinciple ↔
      ∀ x : Nat → BishopReal, IsDecreasing x → (∀ n : Nat, 0 ≤ x n) →
        IsProvisionallyConvergentZero x → ConvergesTo x 0 :=
  ⟨fun hMP _ hx_dec hx_nonneg hprov ↦
      MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_provisional hMP hx_dec hx_nonneg hprov,
    markovPrinciple_of_provisional_monotone_convergence⟩

end Papers.arxiv_2606_08863

end
