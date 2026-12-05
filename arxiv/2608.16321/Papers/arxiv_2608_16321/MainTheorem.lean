module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zicheng Han, Xiande Zhang, and Yuhao Zhao,
   "Supersaturation for Eventown via Generator Switching", arXiv:2608.16321 (v1),
   https://arxiv.org/abs/2608.16321v1. Original paper copyright (c) 2026 Zicheng Han, Xiande Zhang,
   and Yuhao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2608_16321.SwitchingFourier

import PaperLib.Combinatorics.SetFamily.EventownFourier
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Layer Decomposition, Main Eventown Supersaturation Theorem, Sharpness, and Averaging

This module proves the main linear-proportion eventown supersaturation theorem, formalizes O'Neill's
overlapping paired-block sharpness construction on `Fin (4 * ℓ)` with intended-domain joint
non-vacuity, and derives the general-excess averaging lower bound:

1. **Coherent greedy eventown layer decomposition**: recursively extracts maximum eventown layers
   `greedyLayer ℱ k` from remainders `greedyRem ℱ k`, establishing antitone layer sizes, finite
   termination `greedyRem ℱ #ℱ = ∅` inside `evenVecSubspace n`, and the exact cross-edge partition.
2. **Main eventown supersaturation theorem (`s ≤ 2 ^ ⌊n / 2⌋ / 26`)**: combines the small-remainder
   bound, the half-generator and `(5 / 8)`-generator switching–Fourier corollaries, and the
   stopping-index layer-mass estimate to prove `s * 2 ^ (n / 2 - 1) ≤ e(ℱ)`, verifying
   `Finset.ONeillEventownConjectureAt n s` throughout `s ≤ 2 ^ (n / 2) / 26`.
3. **O'Neill's `4 * ℓ` sharpness construction and non-vacuity**: constructs the paired-block
   generators `oNeillGenA ℓ` and `oNeillGenB ℓ` on `Fin (4 * ℓ)` with set difference of size
   `2 ^ (2 * ℓ) - 2 ^ ℓ`, attaining `oddInterPairs ℱ = s * 2 ^ (2 * ℓ - 1)` across the full range
   `s ≤ 2 ^ (2 * ℓ) - 2 ^ ℓ` and witnessing joint non-vacuity and sharpness for all `ℓ ≥ 3`.
4. **Averaging lower bound for arbitrary excess**: double counts `(2 ^ ⌊n / 2⌋ + r)`-subfamilies at
   `r = min s (2 ^ (n / 2) / 26)` to derive the denominator-cleared natural-number bound and, for
   `2 ≤ n`, the fractional lower bound and its maximum with `s * (2 ^ (n / 2) + s) / 4`.

## Main declarations

* `Papers.arxiv_2608_16321.greedyRem`, `Papers.arxiv_2608_16321.greedyLayer`,
  `Papers.arxiv_2608_16321.card_greedyLayer_antitone`,
  `Papers.arxiv_2608_16321.greedyRem_card_eq_empty`,
  `Papers.arxiv_2608_16321.oddVecEdges_eq_sum_oddVecCrossEdges`.
* `Papers.arxiv_2608_16321.oddVecEdges_ge_of_le_div_twentySix`,
  `Papers.arxiv_2608_16321.oddVecEdges_ge_of_le_div_twentySix_real`,
  `Papers.arxiv_2608_16321.eventown_supersaturation_main`,
  `Papers.arxiv_2608_16321.eventown_supersaturation_of_fintype`,
  `Papers.arxiv_2608_16321.oNeillEventownConjectureAt_of_le_div_twentySix`.
* `Papers.arxiv_2608_16321.oNeillGenA`, `Papers.arxiv_2608_16321.oNeillGenB`,
  `Papers.arxiv_2608_16321.oNeillSetFamilyA`, `Papers.arxiv_2608_16321.oNeillSetFamilyB`,
  `Papers.arxiv_2608_16321.exists_sharp_eventown_supersaturation_four_mul`,
  `Papers.arxiv_2608_16321.exists_sharp_main_theorem_four_mul`,
  `Papers.arxiv_2608_16321.exists_sharp_main_theorem_twelve`.
* `Papers.arxiv_2608_16321.oddVecEdges_mul_ge_averaging_nat`,
  `Papers.arxiv_2608_16321.oddVecEdges_ge_averaging`,
  `Papers.arxiv_2608_16321.oddVecEdges_ge_max_averaging`,
  `Papers.arxiv_2608_16321.oddInterPairs_ge_averaging`,
  `Papers.arxiv_2608_16321.oddInterPairs_ge_max_averaging`.

## Source correspondence

Corresponds to `eventown.tex` (`arXiv:2608.16321v1`), Introduction
(lines 108–150), `\label{rem:sharpness}` (lines 323–334), and Section `\label{sec:main-proof}`
(lines 623–857):
* Greedy decomposition (`\label{sec:main-proof}`, lines 628–656;
  `\label{eq:layer-monotonicity}`): `greedyRem`, `greedyLayer`,
  `isMaxVecEventownSubfamily_greedyLayer`,
  `greedyRem_subset_succ`, `greedyRem_subset`, `card_greedyLayer_succ_le`,
  `card_greedyLayer_antitone`, `sum_card_greedyLayer_add_card_greedyRem`,
  `greedyRem_card_eq_empty`, `oddVecEdges_eq_sum_oddVecCrossEdges_add_greedyRem`,
  `oddVecEdges_eq_sum_oddVecCrossEdges`.
* Main theorem and conjecture range (`\label{thm:main}`, lines 144–149, 625–762;
  `\label{conj:oneill}`, lines 124–130): `oddVecEdges_ge_of_le_div_twentySix`,
  `oddVecEdges_ge_of_le_div_twentySix_real`, `eventown_supersaturation_main`,
  `eventown_supersaturation_of_fintype`, `oNeillEventownConjectureAt_of_le_div_twentySix`.
* Sharpness and non-vacuity (lines 108–121; `\label{rem:sharpness}`, lines 323–334): `oNeillGenA`,
  `oNeillGenB`, `isGenerator_oNeillGenA`, `isGenerator_oNeillGenB`,
  `card_sdiff_oNeillGenB_oNeillGenA`, `oNeillSetFamilyA`, `oNeillSetFamilyB`,
  `isSetGenerator_oNeillSetFamilyA`, `isSetGenerator_oNeillSetFamilyB`,
  `exists_sharp_eventown_supersaturation_four_mul`, `exists_sharp_main_theorem_four_mul`,
  `exists_sharp_main_theorem_twelve`.
* Averaging bound (`\label{prop:averaging}`, lines 780–856):
  `oddVecEdges_mul_ge_averaging_nat`, `oddVecEdges_ge_averaging`, `oddVecEdges_ge_max_averaging`,
  `oddInterPairs_ge_averaging`, `oddInterPairs_ge_max_averaging`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16321

open Finset

/-! ### Part 1: Coherent greedy eventown layer decomposition -/

/-- Remainder family after `k` steps of the greedy maximum-eventown layer decomposition of `ℱ`,
starting at `greedyRem ℱ 0 = ℱ` and removing a chosen maximum eventown subfamily at each step. -/
noncomputable def greedyRem {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) :
    ℕ → Finset (Fin n → ZMod 2)
  | 0 => ℱ
  | k + 1 => greedyRem ℱ k \ (exists_isMaxVecEventownSubfamily (greedyRem ℱ k)).choose

/-- Maximum eventown layer chosen from `greedyRem ℱ k` at step `k` of the greedy decomposition of
`ℱ`, coherently matching the subfamily removed in `greedyRem ℱ (k + 1)`. -/
noncomputable def greedyLayer {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    Finset (Fin n → ZMod 2) :=
  (exists_isMaxVecEventownSubfamily (greedyRem ℱ k)).choose

/-- Explicit unfolding of `greedyLayer`. -/
theorem greedyLayer_def {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    greedyLayer ℱ k = (exists_isMaxVecEventownSubfamily (greedyRem ℱ k)).choose := rfl

@[simp]
theorem greedyRem_zero {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) : greedyRem ℱ 0 = ℱ := rfl

@[simp]
theorem greedyRem_succ {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    greedyRem ℱ (k + 1) = greedyRem ℱ k \ greedyLayer ℱ k := rfl

/-- At every step `k`, `greedyLayer ℱ k` is a maximum eventown subfamily of `greedyRem ℱ k`. -/
theorem isMaxVecEventownSubfamily_greedyLayer {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    IsMaxVecEventownSubfamily (greedyLayer ℱ k) (greedyRem ℱ k) :=
  (exists_isMaxVecEventownSubfamily (greedyRem ℱ k)).choose_spec

/-- Stepwise remainder inclusion `greedyRem ℱ (k + 1) ⊆ greedyRem ℱ k`. -/
theorem greedyRem_subset_succ {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    greedyRem ℱ (k + 1) ⊆ greedyRem ℱ k := sdiff_subset

/-- Every greedy remainder `greedyRem ℱ k` is a subset of the initial family `ℱ`. -/
theorem greedyRem_subset {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    greedyRem ℱ k ⊆ ℱ :=
  antitone_nat_of_succ_le (greedyRem_subset_succ ℱ) (Nat.zero_le k)

private lemma disjoint_greedyLayer_greedyRem_succ {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    Disjoint (greedyLayer ℱ k) (greedyRem ℱ (k + 1)) := disjoint_sdiff_self_right

private lemma greedyLayer_union_greedyRem_succ {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    greedyLayer ℱ k ∪ greedyRem ℱ (k + 1) = greedyRem ℱ k :=
  union_sdiff_of_subset (isMaxVecEventownSubfamily_greedyLayer ℱ k).subset

private lemma card_greedyLayer_add_card_greedyRem_succ {n : ℕ}
    (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    #(greedyLayer ℱ k) + #(greedyRem ℱ (k + 1)) = #(greedyRem ℱ k) := by
  rw [← card_union_of_disjoint (disjoint_greedyLayer_greedyRem_succ ℱ k),
    greedyLayer_union_greedyRem_succ]

/-- Stepwise layer monotonicity `#(greedyLayer ℱ (k + 1)) ≤ #(greedyLayer ℱ k)`. -/
theorem card_greedyLayer_succ_le {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    #(greedyLayer ℱ (k + 1)) ≤ #(greedyLayer ℱ k) :=
  (isMaxVecEventownSubfamily_greedyLayer ℱ k).card_le
    ((isMaxVecEventownSubfamily_greedyLayer ℱ (k + 1)).subset.trans (greedyRem_subset_succ ℱ k))
    (isMaxVecEventownSubfamily_greedyLayer ℱ (k + 1)).isVecEventown

/-- Layer-size monotonicity: `k ↦ #(greedyLayer ℱ k)` is antitone on `ℕ`. -/
theorem card_greedyLayer_antitone {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) :
    Antitone (fun k ↦ #(greedyLayer ℱ k)) :=
  antitone_nat_of_succ_le (card_greedyLayer_succ_le ℱ)

/-- Telescoping cardinality partition `(∑ j ∈ range k, #(greedyLayer ℱ j)) + #(greedyRem ℱ k) = #ℱ`
after `k` greedy steps. -/
theorem sum_card_greedyLayer_add_card_greedyRem {n : ℕ} (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    (∑ j ∈ range k, #(greedyLayer ℱ j)) + #(greedyRem ℱ k) = #ℱ := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, add_assoc, card_greedyLayer_add_card_greedyRem_succ, ih]

private lemma card_greedyRem_le_sub {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (k : ℕ) :
    #(greedyRem ℱ k) ≤ #ℱ - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases (greedyRem ℱ k).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · have h1 := (isMaxVecEventownSubfamily_greedyLayer ℱ k).one_le_card
        (fun x hx ↦ hℱ x (greedyRem_subset ℱ k hx)) hne
      have hstep := card_greedyLayer_add_card_greedyRem_succ ℱ k
      omega

/-- Finite termination of the greedy layer decomposition: for any family `ℱ` in
`evenVecSubspace n`, the `#ℱ`-th remainder `greedyRem ℱ #ℱ` is empty. -/
theorem greedyRem_card_eq_empty {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) :
    greedyRem ℱ #ℱ = ∅ := by
  have hle := card_greedyRem_le_sub hℱ #ℱ
  rwa [Nat.sub_self, Nat.le_zero, card_eq_zero] at hle

/-- Partial cross-edge telescoping identity: for every `k : ℕ`, `oddVecEdges ℱ` equals the sum of
cross-edge counts between the first `k` greedy layers and their remainders plus
`oddVecEdges (greedyRem ℱ k)`. -/
theorem oddVecEdges_eq_sum_oddVecCrossEdges_add_greedyRem {n : ℕ}
    (ℱ : Finset (Fin n → ZMod 2)) (k : ℕ) :
    oddVecEdges ℱ =
      (∑ j ∈ range k, oddVecCrossEdges (greedyLayer ℱ j) (greedyRem ℱ (j + 1))) +
        oddVecEdges (greedyRem ℱ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : oddVecEdges (greedyRem ℱ k) =
        oddVecCrossEdges (greedyLayer ℱ k) (greedyRem ℱ (k + 1)) +
          oddVecEdges (greedyRem ℱ (k + 1)) := by
      conv_lhs => rw [← greedyLayer_union_greedyRem_succ ℱ k]
      rw [oddVecEdges_union_of_disjoint (disjoint_greedyLayer_greedyRem_succ ℱ k),
        (isMaxVecEventownSubfamily_greedyLayer ℱ k).isVecEventown.oddVecEdges_eq_zero, zero_add]
    rw [ih, hstep, sum_range_succ, add_assoc]

/-- Exact cross-edge partition of `oddVecEdges ℱ` across the greedy eventown layers when `ℱ` lies
in `evenVecSubspace n`. -/
theorem oddVecEdges_eq_sum_oddVecCrossEdges {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) :
    oddVecEdges ℱ =
      ∑ j ∈ range #ℱ, oddVecCrossEdges (greedyLayer ℱ j) (greedyRem ℱ (j + 1)) := by
  rw [oddVecEdges_eq_sum_oddVecCrossEdges_add_greedyRem ℱ #ℱ, greedyRem_card_eq_empty hℱ,
    oddVecEdges_empty, add_zero]

/-! ### Part 2: Main linear-proportion supersaturation theorem and O'Neill's conjecture range -/

private lemma four_le_div_two_of_le_div_twentySix {n s : ℕ} (hs_lower : 1 ≤ s)
    (hs_upper : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26) :
    4 ≤ n / 2 := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_lower
  have h26_nat : 26 ≤ 2 ^ (n / 2) := by exact_mod_cast (by linarith : (26 : ℝ) ≤ (2 : ℝ) ^ (n / 2))
  by_contra! hlt
  have hpow : 2 ^ (n / 2) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Main Eventown Supersaturation Theorem (vector-space natural-number form)**: if `ℱ` is a
finite subset of `evenVecSubspace n` of size `#ℱ = 2 ^ (n / 2) + s` with `1 ≤ s` and
`s ≤ 2 ^ (n / 2) / 26`, then `s * 2 ^ (n / 2 - 1) ≤ oddVecEdges ℱ`. -/
theorem oddVecEdges_ge_of_le_div_twentySix {n s : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2) + s)
    (hs_lower : 1 ≤ s) (hs_upper : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26) :
    s * 2 ^ (n / 2 - 1) ≤ oddVecEdges ℱ := by
  classical
  have hn4 : 4 ≤ n / 2 := four_le_div_two_of_le_div_twentySix hs_lower hs_upper
  let P : ℝ := (2 : ℝ) ^ (n / 2)
  have hP_pos : 0 < P := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_lower
  have hP_ge : 26 * (s : ℝ) ≤ P := by dsimp [P]; linarith
  have hdiv_z : (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
  have hpow1_nat : ((2 ^ (n / 2 - 1) : ℕ) : ℝ) = P / 2 := by
    have hmul : 2 * 2 ^ (n / 2 - 1) = 2 ^ (n / 2) := by
      rw [← pow_succ', show n / 2 - 1 + 1 = n / 2 by omega]
    have hmul_real : (2 : ℝ) * ((2 ^ (n / 2 - 1) : ℕ) : ℝ) = P := by dsimp [P]; exact_mod_cast hmul
    linarith
  have hzpow1 : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) = P / 2 := by
    rw [zpow_sub₀ (by norm_num), hdiv_z, zpow_natCast, zpow_one]
  have hzpow4 : (2 : ℝ) ^ ((n / 2 : ℤ) - 4) = P / 16 := by
    rw [zpow_sub₀ (by norm_num), hdiv_z, zpow_natCast]; dsimp [P]; norm_num
  by_contra! hlt_nat
  have hlt : (oddVecEdges ℱ : ℝ) < (s : ℝ) * (P / 2) := by
    rwa [← hpow1_nat, ← Nat.cast_mul, Nat.cast_lt]
  -- Step 1: Small-remainder regime `#(greedyRem ℱ 1) ≤ 2 ^ (n / 2 - 1)` is impossible.
  have hR1_gt_half_nat : 2 ^ (n / 2 - 1) < #(greedyRem ℱ 1) := by
    by_contra! hle
    exact hlt_nat.not_ge (small_remainder_oddVecEdges_ge hℱ hcard
      (isMaxVecEventownSubfamily_greedyLayer ℱ 0) (by simpa using hle))
  have hR1_gt_half : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) < (#(greedyRem ℱ 1) : ℝ) := by
    rw [hzpow1, ← hpow1_nat]; exact_mod_cast hR1_gt_half_nat
  -- Step 2: Intermediate regime `#(greedyRem ℱ 1) ≤ (5 / 8) * P` is impossible.
  have hR1_gt_five_eighths : (5 / 8 : ℝ) * P < (#(greedyRem ℱ 1) : ℝ) := by
    by_contra! hR1_le
    have hcross := oddVecCrossEdges_gt_of_half_lt hℱ (card_pos.mp (by rw [hcard]; positivity))
      (isMaxVecEventownSubfamily_greedyLayer ℱ 0) (by simpa using hR1_gt_half)
    rw [hzpow4] at hcross
    have htel := oddVecEdges_eq_sum_oddVecCrossEdges_add_greedyRem ℱ 1
    rw [sum_range_one, greedyRem_succ, greedyRem_zero] at htel
    have hcross_le :
        (oddVecCrossEdges (greedyLayer ℱ 0) (ℱ \ greedyLayer ℱ 0) : ℝ) ≤ (oddVecEdges ℱ : ℝ) := by
      exact_mod_cast Nat.le.intro htel.symm
    have hnat := card_greedyLayer_add_card_greedyRem_succ ℱ 0
    rw [greedyRem_zero, hcard] at hnat
    have hpart0 : (#(greedyLayer ℱ 0) : ℝ) + (#(greedyRem ℱ 1) : ℝ) = P + (s : ℝ) := by
      dsimp [P]; exact_mod_cast hnat
    nlinarith [show 8 * (s : ℝ) < (#(greedyLayer ℱ 0) : ℝ) by linarith]
  -- Step 3: Stopping index `i₀ ≥ 1` where `#(greedyRem ℱ (i₀ + 1)) ≤ (5 / 8) * P`.
  have hex_stop : ∃ m : ℕ, (#(greedyRem ℱ m) : ℝ) ≤ (5 / 8 : ℝ) * P :=
    ⟨#ℱ, by rw [greedyRem_card_eq_empty hℱ, card_empty, Nat.cast_zero]; positivity⟩
  let m := Nat.find hex_stop
  have hm_spec : (#(greedyRem ℱ m) : ℝ) ≤ (5 / 8 : ℝ) * P := Nat.find_spec hex_stop
  have hm_ne_zero : m ≠ 0 := fun hm0 ↦ by
    have h0 : (#ℱ : ℝ) ≤ (5 / 8 : ℝ) * P := by simpa [hm0] using hm_spec
    have hF_real : (#ℱ : ℝ) = P + (s : ℝ) := by dsimp [P]; exact_mod_cast hcard
    linarith
  have hm_ne_one : m ≠ 1 := fun hm1 ↦ by
    linarith [show (#(greedyRem ℱ 1) : ℝ) ≤ (5 / 8 : ℝ) * P by simpa [hm1] using hm_spec]
  let i₀ : ℕ := m - 1
  have hm_eq : i₀ + 1 = m := by omega
  have hrem_i₀_succ : (#(greedyRem ℱ (i₀ + 1)) : ℝ) ≤ (5 / 8 : ℝ) * P := by rwa [hm_eq]
  -- Step 4: Apply the `(5 / 8)`-threshold cross-edge bound to each layer `j ∈ range i₀`.
  have hlayer_cross : ∀ j ∈ range i₀, (3 / 32 : ℝ) * P * (#(greedyLayer ℱ j) : ℝ) <
      (oddVecCrossEdges (greedyLayer ℱ j) (greedyRem ℱ (j + 1)) : ℝ) := fun j hj ↦ by
    have hrem_gt : (5 / 8 : ℝ) * P < (#(greedyRem ℱ (j + 1)) : ℝ) :=
      lt_of_not_ge (Nat.find_min hex_stop (by rw [mem_range] at hj; omega))
    have hrem_pos : (0 : ℝ) < (#(greedyRem ℱ (j + 1)) : ℝ) := by linarith
    simpa [P] using oddVecCrossEdges_gt_of_five_eighths_lt
      (fun x hx ↦ hℱ x (greedyRem_subset ℱ j hx))
      ((card_pos.mp (by exact_mod_cast hrem_pos)).mono (greedyRem_subset_succ ℱ j))
      (isMaxVecEventownSubfamily_greedyLayer ℱ j) (by simpa [P] using hrem_gt)
  let S : ℕ := ∑ j ∈ range i₀, #(greedyLayer ℱ j)
  have hsum_cross_gt : (3 / 32 : ℝ) * P * (S : ℝ) < (oddVecEdges ℱ : ℝ) := by
    have hlt_sum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) hlayer_cross
    rw [← mul_sum, ← Nat.cast_sum] at hlt_sum
    have htel := oddVecEdges_eq_sum_oddVecCrossEdges_add_greedyRem ℱ i₀
    refine hlt_sum.trans_le ?_
    rw [← Nat.cast_sum]; exact_mod_cast Nat.le.intro htel.symm
  -- Step 5: Lower-bound the accumulated layer mass `S = ∑ j ∈ range i₀, #(greedyLayer ℱ j)`.
  have hai₀_le_S : #(greedyLayer ℱ i₀) ≤ S :=
    (card_greedyLayer_antitone ℱ (show i₀ - 1 ≤ i₀ by omega)).trans
      (single_le_sum (f := fun j ↦ #(greedyLayer ℱ j)) (fun _ _ ↦ Nat.zero_le _)
        (mem_range.mpr (by omega)))
  have hnat_i₀ := sum_card_greedyLayer_add_card_greedyRem ℱ (i₀ + 1)
  rw [sum_range_succ, hcard] at hnat_i₀
  have hpart_i₀ : (S : ℝ) + (#(greedyLayer ℱ i₀) : ℝ) + (#(greedyRem ℱ (i₀ + 1)) : ℝ) =
      P + (s : ℝ) := by dsimp [S, P]; exact_mod_cast hnat_i₀
  have hai₀_le_S_real : (#(greedyLayer ℱ i₀) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hai₀_le_S
  nlinarith [show (16 / 3 : ℝ) * (s : ℝ) < (S : ℝ) by linarith]

/-- **Main Eventown Supersaturation Theorem (real `zpow` form)**: real-valued cast of
`oddVecEdges_ge_of_le_div_twentySix` with integer exponent `(n / 2 : ℤ) - 1`. -/
theorem oddVecEdges_ge_of_le_div_twentySix_real {n s : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2) + s)
    (hs_lower : 1 ≤ s) (hs_upper : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26) :
    (s : ℝ) * (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (oddVecEdges ℱ : ℝ) := by
  have hn4 : 4 ≤ n / 2 := four_le_div_two_of_le_div_twentySix hs_lower hs_upper
  have hpow_eq : ((2 ^ (n / 2 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; congr 1; omega
  rw [← hpow_eq, ← Nat.cast_mul]
  exact_mod_cast oddVecEdges_ge_of_le_div_twentySix hℱ hcard hs_lower hs_upper

/-- **Main Eventown Supersaturation Theorem**: every family `ℱ` of `2 ^ (n / 2) + s` even-sized
subsets of `Fin n` with `1 ≤ s` and `s ≤ 2 ^ (n / 2) / 26` contains at least
`s * 2 ^ (n / 2 - 1)` unordered pairs with odd-sized intersection. -/
theorem eventown_supersaturation_main {n s : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2) + s)
    (hs_lower : 1 ≤ s) (hs_upper : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26) :
    s * 2 ^ (n / 2 - 1) ≤ Finset.oddInterPairs ℱ := by
  rw [← oddVecEdges_toVecFamily]
  exact oddVecEdges_ge_of_le_div_twentySix
    ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven)
    (by rw [card_toVecFamily, hcard]) hs_lower hs_upper

/-- Universe-polymorphic finite ground-set form of `eventown_supersaturation_main`: on any finite
type `α`, a family `ℱ` of `2 ^ (Fintype.card α / 2) + s` even-sized subsets with `1 ≤ s` and
`s ≤ 2 ^ (Fintype.card α / 2) / 26` has at least `s * 2 ^ (Fintype.card α / 2 - 1)`
odd-intersection pairs. -/
theorem eventown_supersaturation_of_fintype {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hEven : ∀ A ∈ ℱ, Even #A)
    (hcard : #ℱ = 2 ^ (Fintype.card α / 2) + s) (hs_lower : 1 ≤ s)
    (hs_upper : (s : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α / 2) / 26) :
    s * 2 ^ (Fintype.card α / 2 - 1) ≤ Finset.oddInterPairs ℱ := by
  let e : α ↪ Fin (Fintype.card α) := (Fintype.equivFin α).toEmbedding
  let ℱ' : Finset (Finset (Fin (Fintype.card α))) := ℱ.image fun A ↦ A.map e
  have hinj : Function.Injective (fun A : Finset α ↦ A.map e) := fun A B h ↦ by
    ext x; simpa using congrArg (fun S : Finset (Fin (Fintype.card α)) ↦ e x ∈ S) h
  have hEven' : ∀ A' ∈ ℱ', Even #A' := fun A' hA' ↦ by
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩; simpa using hEven A hA
  rw [← Finset.oddInterPairs_image_map e ℱ]
  exact eventown_supersaturation_main hEven' (by rw [card_image_of_injective ℱ hinj, hcard])
    hs_lower hs_upper

/-- Verification of O'Neill's eventown supersaturation conjecture
`Finset.ONeillEventownConjectureAt` for every `(n, s)` in the linear-proportion regime
`s ≤ 2 ^ (n / 2) / 26`. -/
theorem oNeillEventownConjectureAt_of_le_div_twentySix {n s : ℕ}
    (hs : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26) :
    Finset.ONeillEventownConjectureAt n s := by
  rw [Finset.oNeillEventownConjectureAt_iff]
  exact fun hs1 _ _ hEven hcard ↦ eventown_supersaturation_main hEven hcard hs1 hs

/-! ### Part 3: O'Neill's `4 * ℓ` sharpness construction and intended-domain non-vacuity -/

private def finFourMulEquiv (ℓ : ℕ) : Fin ℓ × Fin 4 ≃ Fin (4 * ℓ) where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun j := (⟨j.1 / 4, by omega⟩, ⟨j.1 % 4, by omega⟩)
  left_inv p := by rcases p with ⟨i, r⟩; ext <;> dsimp <;> omega
  right_inv j := by ext; dsimp; omega

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 :=
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private def blockPairMap (ℓ : ℕ) (sel : Fin 4 → Bool) :
    (Fin ℓ × Bool → ZMod 2) →ₗ[ZMod 2] (Fin (4 * ℓ) → ZMod 2) where
  toFun c j := c (⟨j.1 / 4, by omega⟩, sel ⟨j.1 % 4, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma blockPairMap_finFourMulEquiv {ℓ : ℕ} (sel : Fin 4 → Bool)
    (c : Fin ℓ × Bool → ZMod 2) (i : Fin ℓ) (r : Fin 4) :
    blockPairMap ℓ sel c (finFourMulEquiv ℓ (i, r)) = c (i, sel r) :=
  congrArg c (Prod.ext (Fin.ext (by dsimp [finFourMulEquiv]; omega))
    (congrArg sel (Fin.ext (by dsimp [finFourMulEquiv]; omega))))

private lemma blockPairMap_injective (ℓ : ℕ) (sel : Fin 4 → Bool) (r₀ r₁ : Fin 4)
    (hr₀ : sel r₀ = false) (hr₁ : sel r₁ = true) :
    Function.Injective (blockPairMap ℓ sel) := by
  intro c₁ c₂ h
  ext ⟨i, b⟩
  cases b
  · have h0 := congrFun h (finFourMulEquiv ℓ (i, r₀))
    rwa [blockPairMap_finFourMulEquiv, blockPairMap_finFourMulEquiv, hr₀] at h0
  · have h1 := congrFun h (finFourMulEquiv ℓ (i, r₁))
    rwa [blockPairMap_finFourMulEquiv, blockPairMap_finFourMulEquiv, hr₁] at h1

private lemma isGenerator_range_blockPairMap (ℓ : ℕ) (sel : Fin 4 → Bool) (r₀ r₁ : Fin 4)
    (hr₀ : sel r₀ = false) (hr₁ : sel r₁ = true)
    (hsum : ∀ x y : ZMod 2, ∑ r : Fin 4, (if sel r then y else x) = 0) :
    IsGenerator (4 * ℓ) (LinearMap.range (blockPairMap ℓ sel)) := by
  rw [isGenerator_iff_finrank_eq]
  refine ⟨(isTotallyIsotropicInEven_iff_le_orthogonal _).mpr ?_, ?_⟩
  · rintro _ ⟨c₂, rfl⟩
    rw [mem_orthogonal_stdBilin_iff]
    rintro _ ⟨c₁, rfl⟩
    simp only [dotProduct]
    rw [← (finFourMulEquiv ℓ).sum_comp, Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ ↦ ?_
    have hterm : ∀ r : Fin 4,
        blockPairMap ℓ sel c₁ (finFourMulEquiv ℓ (i, r)) *
          blockPairMap ℓ sel c₂ (finFourMulEquiv ℓ (i, r)) =
          if sel r then c₁ (i, true) * c₂ (i, true) else c₁ (i, false) * c₂ (i, false) := by
      intro r
      rw [blockPairMap_finFourMulEquiv, blockPairMap_finFourMulEquiv]
      cases sel r <;> rfl
    simp_rw [hterm]
    exact hsum _ _
  · rw [LinearMap.finrank_range_of_inj (blockPairMap_injective ℓ sel r₀ r₁ hr₀ hr₁),
      Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

/-- O'Neill's first paired-block generator subspace on `Fin (4 * ℓ)`, spanned by the adjacent
block indicators `{4 * i, 4 * i + 1}` and `{4 * i + 2, 4 * i + 3}` for `i : Fin ℓ`. -/
def oNeillGenA (ℓ : ℕ) : Submodule (ZMod 2) (Fin (4 * ℓ) → ZMod 2) :=
  LinearMap.range
    ({ toFun := fun c j ↦ c (⟨j.1 / 4, by omega⟩, decide (2 ≤ j.1 % 4))
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      (Fin ℓ × Bool → ZMod 2) →ₗ[ZMod 2] (Fin (4 * ℓ) → ZMod 2))

/-- O'Neill's second paired-block generator subspace on `Fin (4 * ℓ)`, spanned by the nested/outer
block indicators `{4 * i, 4 * i + 3}` and `{4 * i + 1, 4 * i + 2}` for `i : Fin ℓ`. -/
def oNeillGenB (ℓ : ℕ) : Submodule (ZMod 2) (Fin (4 * ℓ) → ZMod 2) :=
  LinearMap.range
    ({ toFun := fun c j ↦ c (⟨j.1 / 4, by omega⟩, decide (j.1 % 4 = 1 ∨ j.1 % 4 = 2))
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      (Fin ℓ × Bool → ZMod 2) →ₗ[ZMod 2] (Fin (4 * ℓ) → ZMod 2))

/-- O'Neill's first paired-block subspace `oNeillGenA ℓ` is a generator of
`evenVecSubspace (4 * ℓ)`. -/
theorem isGenerator_oNeillGenA (ℓ : ℕ) : IsGenerator (4 * ℓ) (oNeillGenA ℓ) := by
  refine isGenerator_range_blockPairMap ℓ (fun r ↦ decide (2 ≤ r.1)) 0 2 rfl rfl fun x y ↦ ?_
  rw [Fin.sum_univ_four]
  change x + x + y + y = 0
  rw [zmod_two_add_self, zero_add, zmod_two_add_self]

/-- O'Neill's second paired-block subspace `oNeillGenB ℓ` is a generator of
`evenVecSubspace (4 * ℓ)`. -/
theorem isGenerator_oNeillGenB (ℓ : ℕ) : IsGenerator (4 * ℓ) (oNeillGenB ℓ) := by
  refine isGenerator_range_blockPairMap ℓ (fun r ↦ decide (r.1 = 1 ∨ r.1 = 2)) 0 1 rfl rfl
    fun x y ↦ ?_
  rw [Fin.sum_univ_four]
  change x + y + y + x = 0
  rw [show x + y + y + x = (x + x) + (y + y) by ring, zmod_two_add_self, zmod_two_add_self,
    add_zero]

/-- The set difference `subspaceFinset (oNeillGenB ℓ) \ subspaceFinset (oNeillGenA ℓ)` has exact
cardinality `2 ^ (2 * ℓ) - 2 ^ ℓ`. -/
theorem card_sdiff_oNeillGenB_oNeillGenA (ℓ : ℕ) :
    #(subspaceFinset (oNeillGenB ℓ) \ subspaceFinset (oNeillGenA ℓ)) = 2 ^ (2 * ℓ) - 2 ^ ℓ := by
  let selA : Fin 4 → Bool := fun r ↦ decide (2 ≤ r.1)
  let selB : Fin 4 → Bool := fun r ↦ decide (r.1 = 1 ∨ r.1 = 2)
  let diag : (Fin ℓ → ZMod 2) → (Fin (4 * ℓ) → ZMod 2) :=
    fun u ↦ blockPairMap ℓ selB (fun p ↦ u p.1)
  have hinjB := blockPairMap_injective ℓ selB 0 1 rfl rfl
  have hdiag_inj : Function.Injective diag := fun _ _ h ↦ funext fun i ↦ congrFun (hinjB h)
    (i, false)
  have hinter_eq :
      subspaceFinset (oNeillGenB ℓ) ∩ subspaceFinset (oNeillGenA ℓ) = univ.image diag := by
    ext x
    rw [mem_inter, mem_subspaceFinset, mem_subspaceFinset]
    change (x ∈ LinearMap.range (blockPairMap ℓ selB) ∧ x ∈ LinearMap.range (blockPairMap ℓ selA))
      ↔ x ∈ univ.image diag
    simp only [LinearMap.mem_range, mem_image, mem_univ, true_and, diag]
    refine ⟨?_, fun ⟨u, h⟩ ↦ ⟨⟨fun p ↦ u p.1, h⟩, ⟨fun p ↦ u p.1, h⟩⟩⟩
    rintro ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
    refine ⟨fun i ↦ c (i, false), congrArg (blockPairMap ℓ selB) ?_⟩
    ext ⟨i, b⟩
    cases b
    · rfl
    · have h0 := congrFun hd (finFourMulEquiv ℓ (i, 0))
      have h1 := congrFun hd (finFourMulEquiv ℓ (i, 1))
      rw [blockPairMap_finFourMulEquiv, blockPairMap_finFourMulEquiv] at h0 h1
      exact h0.symm.trans h1
  have hcard_inter : #(subspaceFinset (oNeillGenB ℓ) ∩ subspaceFinset (oNeillGenA ℓ)) = 2 ^ ℓ := by
    rw [hinter_eq, card_image_of_injective _ hdiag_inj, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hcard_B : #(subspaceFinset (oNeillGenB ℓ)) = 2 ^ (2 * ℓ) := by
    rw [(isGenerator_oNeillGenB ℓ).card_subspaceFinset, show 4 * ℓ / 2 = 2 * ℓ by omega]
  have hadd := card_sdiff_add_card_inter (subspaceFinset (oNeillGenB ℓ))
    (subspaceFinset (oNeillGenA ℓ))
  omega

/-- O'Neill's first extremal eventown set family on `Fin (4 * ℓ)`, corresponding to `oNeillGenA ℓ`.
-/
noncomputable def oNeillSetFamilyA (ℓ : ℕ) : Finset (Finset (Fin (4 * ℓ))) :=
  ofVecFamily (subspaceFinset (oNeillGenA ℓ))

/-- Explicit unfolding of `oNeillSetFamilyA`. -/
theorem oNeillSetFamilyA_def (ℓ : ℕ) :
    oNeillSetFamilyA ℓ = ofVecFamily (subspaceFinset (oNeillGenA ℓ)) := rfl

/-- O'Neill's second extremal eventown set family on `Fin (4 * ℓ)`, corresponding to `oNeillGenB ℓ`.
-/
noncomputable def oNeillSetFamilyB (ℓ : ℕ) : Finset (Finset (Fin (4 * ℓ))) :=
  ofVecFamily (subspaceFinset (oNeillGenB ℓ))

/-- Explicit unfolding of `oNeillSetFamilyB`. -/
theorem oNeillSetFamilyB_def (ℓ : ℕ) :
    oNeillSetFamilyB ℓ = ofVecFamily (subspaceFinset (oNeillGenB ℓ)) := rfl

/-- `oNeillSetFamilyA ℓ` is a set-family generator (extremal eventown family) on `Fin (4 * ℓ)`. -/
theorem isSetGenerator_oNeillSetFamilyA (ℓ : ℕ) :
    IsSetGenerator (4 * ℓ) (oNeillSetFamilyA ℓ) := ⟨oNeillGenA ℓ, isGenerator_oNeillGenA ℓ, rfl⟩

/-- `oNeillSetFamilyB ℓ` is a set-family generator (extremal eventown family) on `Fin (4 * ℓ)`. -/
theorem isSetGenerator_oNeillSetFamilyB (ℓ : ℕ) :
    IsSetGenerator (4 * ℓ) (oNeillSetFamilyB ℓ) := ⟨oNeillGenB ℓ, isGenerator_oNeillGenB ℓ, rfl⟩

/-- **O'Neill's Sharpness Construction on `Fin (4 * ℓ)`**: for every `ℓ : ℕ` and `s` with
`s ≤ 2 ^ (2 * ℓ) - 2 ^ ℓ`, adjoining `s` distinct members of
`oNeillSetFamilyB ℓ \ oNeillSetFamilyA ℓ` to `oNeillSetFamilyA ℓ` yields a family `ℱ` of
`2 ^ ((4 * ℓ) / 2) + s` even-sized subsets of `Fin (4 * ℓ)` with exact odd-intersection count
`Finset.oddInterPairs ℱ = s * 2 ^ ((4 * ℓ) / 2 - 1)`. -/
theorem exists_sharp_eventown_supersaturation_four_mul (ℓ : ℕ) {s : ℕ}
    (hs : s ≤ 2 ^ (2 * ℓ) - 2 ^ ℓ) :
    ∃ ℱ : Finset (Finset (Fin (4 * ℓ))), oNeillSetFamilyA ℓ ⊆ ℱ ∧
      ℱ ⊆ oNeillSetFamilyA ℓ ∪ oNeillSetFamilyB ℓ ∧ (∀ A ∈ ℱ, Even #A) ∧
      #ℱ = 2 ^ ((4 * ℓ) / 2) + s ∧ Finset.oddInterPairs ℱ = s * 2 ^ ((4 * ℓ) / 2 - 1) := by
  let WA := subspaceFinset (oNeillGenA ℓ)
  let WB := subspaceFinset (oNeillGenB ℓ)
  have hgenA := isGenerator_oNeillGenA ℓ
  have hgenB := isGenerator_oNeillGenB ℓ
  obtain ⟨𝒮, h𝒮_sub, h𝒮_card⟩ :=
    exists_subset_card_eq (hs.trans_eq (card_sdiff_oNeillGenB_oNeillGenA ℓ).symm : s ≤ #(WB \ WA))
  have hdisj : Disjoint WA 𝒮 := disjoint_sdiff_self_right.mono_right h𝒮_sub
  have h𝒰_even : ∀ x ∈ WA ∪ 𝒮, x ∈ evenVecSubspace (4 * ℓ) := fun x hx ↦ by
    rcases mem_union.mp hx with hxA | hxS
    · exact hgenA.le_evenVecSubspace ((mem_subspaceFinset _).mp hxA)
    · exact hgenB.le_evenVecSubspace ((mem_subspaceFinset _).mp (mem_sdiff.mp (h𝒮_sub hxS)).1)
  have hWA_edges := hgenA.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.oddVecEdges_eq_zero
  have h𝒮_edges := (hgenB.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.subset
    (h𝒮_sub.trans sdiff_subset)).oddVecEdges_eq_zero
  have hcross : oddVecCrossEdges WA 𝒮 = s * 2 ^ ((4 * ℓ) / 2 - 1) := by
    rw [oddVecCrossEdges_comm, oddVecCrossEdges_eq_sum_left hdisj.symm]
    have hreg : ∀ y ∈ 𝒮, #{w ∈ WA | y ⬝ᵥ w = 1} = 2 ^ ((4 * ℓ) / 2 - 1) := fun y hy ↦ by
      rcases mem_sdiff.mp (h𝒮_sub hy) with ⟨hyB, hynotA⟩
      exact hgenA.card_filter_dotProduct_eq_one
        (hgenB.le_evenVecSubspace ((mem_subspaceFinset _).mp hyB))
        (fun hm ↦ hynotA ((mem_subspaceFinset _).mpr hm))
    rw [sum_congr rfl hreg, sum_const, smul_eq_mul, h𝒮_card]
  refine ⟨ofVecFamily (WA ∪ 𝒮), ofVecFamily_subset_iff.mpr subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [mem_union, oNeillSetFamilyA_def, oNeillSetFamilyB_def, mem_ofVecFamily, mem_ofVecFamily]
    exact (mem_union.mp (mem_ofVecFamily.mp hA)).imp id fun hS ↦ (mem_sdiff.mp (h𝒮_sub hS)).1
  · rwa [← forall_mem_toVecFamily_evenVecSubspace_iff, toVecFamily_ofVecFamily]
  · rw [card_ofVecFamily, card_union_of_disjoint hdisj, hgenA.card_subspaceFinset, h𝒮_card]
  · rw [oddInterPairs_ofVecFamily, oddVecEdges_union_of_disjoint hdisj, hWA_edges, h𝒮_edges,
      zero_add, add_zero, hcross]

/-- **Sharpness Throughout the Main Theorem's Range on `Fin (4 * ℓ)`**: for every `ℓ ≥ 3` and
`s : ℕ` with `1 ≤ s` and `(s : ℝ) ≤ (2 : ℝ) ^ ((4 * ℓ) / 2) / 26`, there exists a family `ℱ` of
even-sized subsets of `Fin (4 * ℓ)` jointly satisfying all hypotheses of
`eventown_supersaturation_main` with `Finset.oddInterPairs ℱ = s * 2 ^ ((4 * ℓ) / 2 - 1)`. -/
theorem exists_sharp_main_theorem_four_mul {ℓ s : ℕ} (hℓ : 3 ≤ ℓ) (hs_lower : 1 ≤ s)
    (hs_upper : (s : ℝ) ≤ (2 : ℝ) ^ ((4 * ℓ) / 2) / 26) :
    ∃ ℱ : Finset (Finset (Fin (4 * ℓ))), (∀ A ∈ ℱ, Even #A) ∧ #ℱ = 2 ^ ((4 * ℓ) / 2) + s ∧
      1 ≤ s ∧ (s : ℝ) ≤ (2 : ℝ) ^ ((4 * ℓ) / 2) / 26 ∧
      Finset.oddInterPairs ℱ = s * 2 ^ ((4 * ℓ) / 2 - 1) := by
  have hdiv : 4 * ℓ / 2 = 2 * ℓ := by omega
  have h26 : 26 * s ≤ 2 ^ (2 * ℓ) := by
    exact_mod_cast (by rw [hdiv] at hs_upper; linarith : (26 : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ))
  have hpow_le : 2 * 2 ^ ℓ ≤ 2 ^ (2 * ℓ) := by
    calc 2 * 2 ^ ℓ = 2 ^ (ℓ + 1) := by ring
      _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨ℱ, -, -, hEven, hcard, hodds⟩ :=
    exists_sharp_eventown_supersaturation_four_mul ℓ (s := s) (by omega)
  exact ⟨ℱ, hEven, hcard, hs_lower, hs_upper, hodds⟩

/-- **Intended-Domain Joint Non-Vacuity and Sharpness Benchmark (`n = 12`, `s = 2`)**: concrete
unconditional inhabitation of all hypotheses of `eventown_supersaturation_main` at `n = 12`,
`s = 2` attaining exact equality `Finset.oddInterPairs ℱ = 64`. -/
theorem exists_sharp_main_theorem_twelve :
    ∃ ℱ : Finset (Finset (Fin 12)), (∀ A ∈ ℱ, Even #A) ∧ #ℱ = 2 ^ (12 / 2) + 2 ∧ (1 : ℕ) ≤ 2 ∧
      ((2 : ℝ) ≤ (2 : ℝ) ^ (12 / 2) / 26) ∧ Finset.oddInterPairs ℱ = 2 * 2 ^ (12 / 2 - 1) := by
  simpa using exists_sharp_main_theorem_four_mul (ℓ := 3) (s := 2) le_rfl (by norm_num)
    (by norm_num)

/-! ### Part 4: Averaging lower bound for arbitrary excess -/

private lemma card_powersetCard_filter_subset_pair {α : Type*} [DecidableEq α]
    {ℱ P : Finset α} {m : ℕ} (hPF : P ⊆ ℱ) (hP2 : #P = 2) (hm2 : 2 ≤ m) :
    #{ℬ ∈ ℱ.powersetCard m | P ⊆ ℬ} = (#ℱ - 2).choose (m - 2) := by
  have hF_sdiff : #(ℱ \ P) = #ℱ - 2 := by have := card_sdiff_add_card_eq_card hPF; omega
  rw [← hF_sdiff, ← card_powersetCard]
  refine card_bij (fun ℬ _ ↦ ℬ \ P) (fun ℬ hℬ ↦ ?_) (fun ℬ₁ hℬ₁ ℬ₂ hℬ₂ heq ↦ ?_)
    (fun 𝒞 h𝒞 ↦ ?_)
  · rcases mem_filter.mp hℬ with ⟨hℬm, hPℬ⟩
    rcases mem_powersetCard.mp hℬm with ⟨hℬF, hcardℬ⟩
    have := card_sdiff_add_card_eq_card hPℬ
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hℬF Subset.rfl, by omega⟩
  · rw [← sdiff_union_of_subset (mem_filter.mp hℬ₁).2, heq,
      sdiff_union_of_subset (mem_filter.mp hℬ₂).2]
  · rcases mem_powersetCard.mp h𝒞 with ⟨h𝒞_sub, h𝒞_card⟩
    have hdisj : Disjoint 𝒞 P := disjoint_sdiff_self_left.mono_left h𝒞_sub
    refine ⟨𝒞 ∪ P, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (h𝒞_sub.trans sdiff_subset) hPF, ?_⟩, subset_union_right⟩,
      union_sdiff_cancel_right hdisj⟩
    rw [card_union_of_disjoint hdisj, h𝒞_card, hP2]; omega

private lemma mul_mul_choose_sub_two {N m : ℕ} (hm : 2 ≤ m) (hNm : m ≤ N) :
    N * (N - 1) * (N - 2).choose (m - 2) = N.choose m * (m * (m - 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, N = a + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq a b
  have h2 := Nat.add_one_mul_choose_eq (a + 1) (b + 1)
  simp only [Nat.add_sub_cancel]
  calc (a + 2) * (a + 2 - 1) * a.choose b
    _ = (a + 2) * ((a + 1) * a.choose b) := by rw [show a + 2 - 1 = a + 1 by omega, mul_assoc]
    _ = ((a + 2) * (a + 1).choose (b + 1)) * (b + 1) := by rw [h1, mul_assoc]
    _ = (a + 2).choose (b + 2) * ((b + 2) * (b + 2 - 1)) := by
        rw [h2, show b + 2 - 1 = b + 1 by omega, mul_assoc]

/-- **Averaging Lower Bound (denominator-cleared natural-number form)**: for every `n, s : ℕ` and
every `ℱ` contained in `evenVecSubspace n` of cardinality `#ℱ = 2 ^ (n / 2) + s`, setting
`r = min s (2 ^ (n / 2) / 26)` gives
`r * 2 ^ (n / 2 - 1) * ((2 ^ (n / 2) + s) * (2 ^ (n / 2) + s - 1)) ≤
  oddVecEdges ℱ * ((2 ^ (n / 2) + r) * (2 ^ (n / 2) + r - 1))`. -/
theorem oddVecEdges_mul_ge_averaging_nat {n s : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2) + s) :
    let r := min s (2 ^ (n / 2) / 26)
    r * 2 ^ (n / 2 - 1) * ((2 ^ (n / 2) + s) * (2 ^ (n / 2) + s - 1)) ≤
      oddVecEdges ℱ * ((2 ^ (n / 2) + r) * (2 ^ (n / 2) + r - 1)) := by
  dsimp only
  set r := min s (2 ^ (n / 2) / 26)
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · simp [hr0]
  · have hrs : r ≤ s := min_le_left s _
    have hr_div : r ≤ 2 ^ (n / 2) / 26 := min_le_right s _
    have hr26_nat : 26 * r ≤ 2 ^ (n / 2) := by omega
    have hr_real : (r : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 26 := by
      have hcast : (26 : ℝ) * (r : ℝ) ≤ (2 : ℝ) ^ (n / 2) := by exact_mod_cast hr26_nat
      linarith
    let N := 2 ^ (n / 2) + s
    let m := 2 ^ (n / 2) + r
    have hm2 : 2 ≤ m := by omega
    have hNm : m ≤ N := Nat.add_le_add_left hrs _
    let EF := (ℱ.powersetCard 2).filter fun P ↦ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ⬝ᵥ y = 1
    have hEF_card : #EF = oddVecEdges ℱ := rfl
    have hdouble :
        ∑ ℬ ∈ ℱ.powersetCard m, oddVecEdges ℬ = oddVecEdges ℱ * (N - 2).choose (m - 2) := by
      have hsub_eq : ∀ ℬ ∈ ℱ.powersetCard m, oddVecEdges ℬ = #{P ∈ EF | P ⊆ ℬ} := fun ℬ hℬ ↦ by
        have hℬF : ℬ ⊆ ℱ := (mem_powersetCard.mp hℬ).1
        rw [oddVecEdges_def]; congr 1; ext P; simp only [EF, mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨hPℬ, hP2⟩, hp⟩ ↦ ⟨⟨⟨hPℬ.trans hℬF, hP2⟩, hp⟩, hPℬ⟩,
          fun ⟨⟨⟨_, hP2⟩, hp⟩, hPℬ⟩ ↦ ⟨⟨hPℬ, hP2⟩, hp⟩⟩
      calc ∑ ℬ ∈ ℱ.powersetCard m, oddVecEdges ℬ
        _ = ∑ ℬ ∈ ℱ.powersetCard m, ∑ P ∈ EF, if P ⊆ ℬ then 1 else 0 :=
            sum_congr rfl fun ℬ hℬ ↦ by rw [hsub_eq ℬ hℬ, card_filter]
        _ = ∑ P ∈ EF, #{ℬ ∈ ℱ.powersetCard m | P ⊆ ℬ} := by
            rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by rw [card_filter]
        _ = ∑ _P ∈ EF, (N - 2).choose (m - 2) := sum_congr rfl fun P hP ↦ by
            rcases mem_powersetCard.mp (mem_filter.mp hP).1 with ⟨hPF, hP2⟩
            rw [card_powersetCard_filter_subset_pair hPF hP2 hm2, hcard]
        _ = oddVecEdges ℱ * (N - 2).choose (m - 2) := by rw [sum_const, smul_eq_mul, hEF_card]
    have hbinom : N.choose m * (r * 2 ^ (n / 2 - 1)) ≤ oddVecEdges ℱ * (N - 2).choose (m - 2) := by
      dsimp only [N]
      rw [← hdouble, ← hcard, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun ℬ hℬ ↦ ?_
      rcases mem_powersetCard.mp hℬ with ⟨hℬF, hℬm⟩
      exact oddVecEdges_ge_of_le_div_twentySix (fun x hx ↦ hℱ x (hℬF hx)) hℬm hr_pos hr_real
    have hscaled :
        (r * 2 ^ (n / 2 - 1) * (N * (N - 1))) * (N - 2).choose (m - 2) ≤
          (oddVecEdges ℱ * (m * (m - 1))) * (N - 2).choose (m - 2) := by
      calc (r * 2 ^ (n / 2 - 1) * (N * (N - 1))) * (N - 2).choose (m - 2)
        _ = (N * (N - 1) * (N - 2).choose (m - 2)) * (r * 2 ^ (n / 2 - 1)) := by ring
        _ = (N.choose m * (r * 2 ^ (n / 2 - 1))) * (m * (m - 1)) := by
            rw [mul_mul_choose_sub_two hm2 hNm]; ring
        _ ≤ (oddVecEdges ℱ * (N - 2).choose (m - 2)) * (m * (m - 1)) :=
            Nat.mul_le_mul_right _ hbinom
        _ = (oddVecEdges ℱ * (m * (m - 1))) * (N - 2).choose (m - 2) := by ring
    exact Nat.le_of_mul_le_mul_right hscaled (Nat.choose_pos (by omega))

/-- **Averaging Lower Bound for Arbitrary Excess (vector-space real form)**: for `2 ≤ n` and any
`ℱ` in `evenVecSubspace n` with `#ℱ = 2 ^ (n / 2) + s`, setting `r = min s (2 ^ (n / 2) / 26)`
gives `r * 2 ^ (n / 2 - 1) * ((2 ^ (n / 2) + s) * (2 ^ (n / 2) + s - 1) /
((2 ^ (n / 2) + r) * (2 ^ (n / 2) + r - 1))) ≤ oddVecEdges ℱ` in `ℝ`. -/
theorem oddVecEdges_ge_averaging {n s : ℕ} {ℱ : Finset (Fin n → ZMod 2)} (hn : 2 ≤ n)
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2) + s) :
    let r := min s (2 ^ (n / 2) / 26)
    (r : ℝ) * (2 : ℝ) ^ (n / 2 - 1) * (((2 : ℝ) ^ (n / 2) + s) * ((2 : ℝ) ^ (n / 2) + s - 1) /
      (((2 : ℝ) ^ (n / 2) + r) * ((2 : ℝ) ^ (n / 2) + r - 1))) ≤ (oddVecEdges ℱ : ℝ) := by
  dsimp only
  set r := min s (2 ^ (n / 2) / 26)
  have hpow2 : 2 ≤ 2 ^ (n / 2) :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hN1 : 1 ≤ 2 ^ (n / 2) + s := by omega
  have hm1 : 1 ≤ 2 ^ (n / 2) + r := by omega
  have hpow_real : (2 : ℝ) ≤ (2 : ℝ) ^ (n / 2) := by exact_mod_cast hpow2
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hnat :
      (((r * 2 ^ (n / 2 - 1) * ((2 ^ (n / 2) + s) * (2 ^ (n / 2) + s - 1)) : ℕ) : ℝ)) ≤
        (((oddVecEdges ℱ * ((2 ^ (n / 2) + r) * (2 ^ (n / 2) + r - 1)) : ℕ) : ℝ)) := by
    exact_mod_cast oddVecEdges_mul_ge_averaging_nat hℱ hcard
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hN1, Nat.cast_sub hm1,
    Nat.cast_add, Nat.cast_one] using hnat

/-- **Combined Quadratic and Averaging Lower Bound (vector-space form)**: for `2 ≤ n` and any `ℱ`
in `evenVecSubspace n` with `#ℱ = 2 ^ (n / 2) + s`, `oddVecEdges ℱ` is at least the maximum of
`s * (2 ^ (n / 2) + s) / 4` and the averaging bound at `r = min s (2 ^ (n / 2) / 26)`. -/
theorem oddVecEdges_ge_max_averaging {n s : ℕ} {ℱ : Finset (Fin n → ZMod 2)} (hn : 2 ≤ n)
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2) + s) :
    let r := min s (2 ^ (n / 2) / 26)
    max ((s : ℝ) * ((2 : ℝ) ^ (n / 2) + s) / 4) ((r : ℝ) * (2 : ℝ) ^ (n / 2 - 1) *
      (((2 : ℝ) ^ (n / 2) + s) * ((2 : ℝ) ^ (n / 2) + s - 1) /
        (((2 : ℝ) ^ (n / 2) + r) * ((2 : ℝ) ^ (n / 2) + r - 1)))) ≤ (oddVecEdges ℱ : ℝ) := by
  dsimp only
  refine max_le ?_ (oddVecEdges_ge_averaging hn hℱ hcard)
  have hEven : ∀ A ∈ ofVecFamily ℱ, Even #A := by
    rwa [← forall_mem_toVecFamily_evenVecSubspace_iff, toVecFamily_ofVecFamily]
  have hcard_of : #(ofVecFamily ℱ) = 2 ^ (Fintype.card (Fin n) / 2) + s := by
    rw [card_ofVecFamily, Fintype.card_fin, hcard]
  simpa [Fintype.card_fin, oddInterPairs_ofVecFamily] using
    PaperLib.Finset.excess_mul_div_four_le_oddInterPairs hEven hcard_of

/-- **Averaging Lower Bound for Arbitrary Excess (set-family form)**: for `2 ≤ n` and any family
`ℱ` of `2 ^ (n / 2) + s` even-sized subsets of `Fin n`, setting `r = min s (2 ^ (n / 2) / 26)`
gives `r * 2 ^ (n / 2 - 1) * ((2 ^ (n / 2) + s) * (2 ^ (n / 2) + s - 1) /
((2 ^ (n / 2) + r) * (2 ^ (n / 2) + r - 1))) ≤ Finset.oddInterPairs ℱ` in `ℝ`. -/
theorem oddInterPairs_ge_averaging {n s : ℕ} {ℱ : Finset (Finset (Fin n))} (hn : 2 ≤ n)
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2) + s) :
    let r := min s (2 ^ (n / 2) / 26)
    (r : ℝ) * (2 : ℝ) ^ (n / 2 - 1) * (((2 : ℝ) ^ (n / 2) + s) * ((2 : ℝ) ^ (n / 2) + s - 1) /
      (((2 : ℝ) ^ (n / 2) + r) * ((2 : ℝ) ^ (n / 2) + r - 1))) ≤
      (Finset.oddInterPairs ℱ : ℝ) := by
  rw [← oddVecEdges_toVecFamily]
  exact oddVecEdges_ge_averaging hn ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven)
    (by rw [card_toVecFamily, hcard])

/-- **Combined Quadratic and Averaging Lower Bound (set-family form)**: for `2 ≤ n` and any family
`ℱ` of `2 ^ (n / 2) + s` even-sized subsets of `Fin n`, `Finset.oddInterPairs ℱ` is at least the
maximum of `s * (2 ^ (n / 2) + s) / 4` and the averaging bound at `r = min s (2 ^ (n / 2) / 26)`.
-/
theorem oddInterPairs_ge_max_averaging {n s : ℕ} {ℱ : Finset (Finset (Fin n))} (hn : 2 ≤ n)
    (hEven : ∀ A ∈ ℱ, Even #A) (hcard : #ℱ = 2 ^ (n / 2) + s) :
    let r := min s (2 ^ (n / 2) / 26)
    max ((s : ℝ) * ((2 : ℝ) ^ (n / 2) + s) / 4) ((r : ℝ) * (2 : ℝ) ^ (n / 2 - 1) *
      (((2 : ℝ) ^ (n / 2) + s) * ((2 : ℝ) ^ (n / 2) + s - 1) /
        (((2 : ℝ) ^ (n / 2) + r) * ((2 : ℝ) ^ (n / 2) + r - 1)))) ≤
      (Finset.oddInterPairs ℱ : ℝ) := by
  rw [← oddVecEdges_toVecFamily]
  exact oddVecEdges_ge_max_averaging hn
    ((forall_mem_toVecFamily_evenVecSubspace_iff ℱ).mpr hEven) (by rw [card_toVecFamily, hcard])

end Papers.arxiv_2608_16321
