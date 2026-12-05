module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_25742.ModGeFive
public import Papers.arxiv_2609_25742.Prelim
public import Papers.arxiv_2609_25742.ZeroRunEnumerator
public import Papers.arxiv_2609_25742.ZeroRuns

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Case `p ≥ 5`: Zero-Run Classification, Record Values, and Spectrum `Z_{p,m}(y)`

This module formalizes the second half of Section 5 (`p ≥ 5`) of Sen-Peng Eu, Zai-Ting Huang,
and Louis Kao, *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*, `arXiv:2609.25742`,
covering the maximal zero runs `[u_q, v_q - 2]` and `[w_q, q - 2]`, closed-form mod-`6` run
lengths, scale separation, exact left-to-right record value theorems (`\label{thm:Runp1}`), and the
explicit zero-run enumerator `Z_{p,m}(y)` (`\label{thm:specp}`).

## Main declarations

* `Papers.arxiv_2609_25742.isMaxZeroRun_B`, `Papers.arxiv_2609_25742.isMaxZeroRun_A`,
  `Papers.arxiv_2609_25742.infinite_isZeroRunStart`: maximal zero runs created at scale `p^m`.
* `Papers.arxiv_2609_25742.runLenA_le_runLenB`,
  `Papers.arxiv_2609_25742.runLenB_lt_runLenA_succ`,
  `Papers.arxiv_2609_25742.exists_eq_runLenA_or_runLenB_of_isMaxZeroRun_lt`: scale separation
  and recursive classification of all zero runs below `p ^ m`.
* `Papers.arxiv_2609_25742.record_values_eq`,
  `Papers.arxiv_2609_25742.record_values_mod_three_eq_one_iff`,
  `Papers.arxiv_2609_25742.record_values_mod_three_eq_two_iff`: exact characterization of
  left-to-right record values (`Combinatorics.IsLeftToRightMaxAt` on
  `Combinatorics.nthZeroRunLength`) for `p ≡ 1` and `p ≡ 2 (mod 3)`.
* `Papers.arxiv_2609_25742.scaleEPoly`,
  `Papers.arxiv_2609_25742.zeroRunEnumerator_prime_pow_succ`,
  `Papers.arxiv_2609_25742.zeroRunEnumerator_prime_pow`: scale polynomials `E_j(y)`, linear
  recurrence, and closed-form spectrum `Z_{p,m}(y)`.

## Source correspondence

* `\label{lem:boundary}` (maximal zero runs): `isMaxZeroRun_A`, `isMaxZeroRun_B`,
  `infinite_isZeroRunStart`.
* `\label{prop:scale}`: `runLenA_le_runLenB`, `runLenB_pred_lt_runLenA`,
  `exists_isMaxZeroRun_record_length_eq_runLenA`,
  `exists_isMaxZeroRun_record_length_eq_runLenB`, `record_values_eq`.
* `\label{thm:Runp1}`: `record_values_mod_three_eq_one_iff`,
  `record_values_mod_three_eq_one_mul_iff`, `record_values_mod_three_eq_two_iff`,
  `record_values_mod_three_eq_two_mul_iff`.
* `\label{thm:specp}`: `scaleEPoly`, `zeroRunEnumerator_prime_pow_succ`,
  `zeroRunEnumerator_prime_pow`, `zeroRunEnumerator_prime_pow_smul`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat PaperLib

private lemma odd_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Odd p :=
  hp.odd_of_ne_two (by omega)

private lemma prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h0
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-! ### Maximal Zero Runs at Scale `p ^ m` -/

/-- `[w_{p^m}, p ^ m - 2]` is a maximal zero run of `(tt n : ZMod p)` of length `runLenB (p ^ m)`.
-/
theorem isMaxZeroRun_B {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) (wBound (p ^ m)) (p ^ m - 2) := by
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hw3 := three_le_wBound hq5; rw [Combinatorics.isMaxZeroRun_iff]
  refine ⟨wBound_le_sub_two hq5, Or.inr (zmod_tt_ne_zero_of_mem_boundary hp hp5 m (by omega)
    (by simp)), fun k hk1 hk2 ↦ ?_, ?_⟩
  · rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 (by omega : k < p ^ m)]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ m), mem_forbiddenInterval_iff_bounds]
    exact Or.inr ⟨by omega, by omega⟩
  · rw [show p ^ m - 2 + 1 = p ^ m - 1 by omega]; exact zmod_tt_pow_sub_one_ne_zero hp hp5 m

/-- When `0 < runLenA (p ^ m)`, `[u_{p^m}, v_{p^m} - 2]` is a maximal zero run of `(tt n : ZMod p)`
of length `runLenA (p ^ m)`. -/
theorem isMaxZeroRun_A {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (hpos : 0 < runLenA (p ^ m)) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p))
      (uBound (p ^ m)) (vBound (p ^ m) - 2) := by
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hu2 := two_le_uBound hq5; have hv3 := three_le_vBound hq5
  have hwlt := wBound_lt (by omega : 3 ≤ p ^ m); have hvw := vBound_le_wBound (by omega : 3 ≤ p ^ m)
  rw [Combinatorics.isMaxZeroRun_iff]
  refine ⟨by rw [runLenA_def] at hpos; omega,
    Or.inr (zmod_tt_ne_zero_of_mem_boundary hp hp5 m (by omega) (by simp)), fun k hk1 hk2 ↦ ?_, ?_⟩
  · rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 (by omega : k < p ^ m)]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ m), mem_forbiddenInterval_iff_bounds]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [show vBound (p ^ m) - 2 + 1 = vBound (p ^ m) - 1 by omega]
    exact zmod_tt_ne_zero_of_mem_boundary hp hp5 m (by omega) (by simp)

/-- `(tt n : ZMod p)` has infinitely many zero runs for any prime `p ≥ 5`. -/
theorem infinite_isZeroRunStart {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Set.ofPred (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod p)))).Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro N
  have h5N : 2 * N + 2 ≤ 5 ^ (N + 1) := by
    induction N with | zero => decide | succ k ih => rw [_root_.pow_succ']; omega
  have hpN : 2 * N + 2 ≤ p ^ (N + 1) := le_trans h5N (Nat.pow_le_pow_left hp5 (N + 1))
  exact ⟨wBound (p ^ (N + 1)), (isMaxZeroRun_B hp hp5 (by omega : 1 ≤ N + 1)).isZeroRunStart,
    by rw [wBound_def]; omega⟩

/-! ### Closed-Form Mod-6 Formulas, Scale Inequalities, and Zero-Run Classification -/

private lemma pow_mod_six_eq_one_or_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    p ^ m % 6 = 1 ∨ p ^ m % 6 = 5 := by
  have h2 : p ^ m % 2 = 1 := Nat.odd_iff.mp (odd_prime_ge_five hp hp5).pow
  have h3 : p ^ m % 3 ≠ 0 := fun h0 ↦ prime_mod_three_ne_zero hp hp5
    (Nat.mod_eq_zero_of_dvd (Nat.Prime.dvd_of_dvd_pow (by decide) (Nat.dvd_of_mod_eq_zero h0)))
  omega

/-- Closed form `runLenA q = (q - 1) / 6` when `q ≡ 1 (mod 6)`. -/
theorem runLenA_eq_of_mod_six_eq_one {q : ℕ} (hq : q % 6 = 1) : runLenA q = (q - 1) / 6 := by
  rw [runLenA_def, vBound_def, uBound_def]; omega

/-- Closed form `runLenA q = (q - 5) / 6` when `q ≡ 5 (mod 6)`. -/
theorem runLenA_eq_of_mod_six_eq_five {q : ℕ} (hq : q % 6 = 5) : runLenA q = (q - 5) / 6 := by
  rw [runLenA_def, vBound_def, uBound_def]; omega

/-- Closed form `runLenB q = (q - 4) / 3` when `q ≡ 1 (mod 6)` and `7 ≤ q`. -/
theorem runLenB_eq_of_mod_six_eq_one {q : ℕ} (hq : q % 6 = 1) (hq7 : 7 ≤ q) :
    runLenB q = (q - 4) / 3 := by rw [runLenB_def, wBound_def]; omega

/-- Closed form `runLenB q = (q - 2) / 3` when `q ≡ 5 (mod 6)`. -/
theorem runLenB_eq_of_mod_six_eq_five {q : ℕ} (hq : q % 6 = 5) : runLenB q = (q - 2) / 3 := by
  rw [runLenB_def, wBound_def]; omega

/-- Division-free form `6 * runLenA q = q - 1` when `q ≡ 1 (mod 6)`. -/
theorem six_mul_runLenA_of_mod_six_eq_one {q : ℕ} (hq : q % 6 = 1) : 6 * runLenA q = q - 1 := by
  rw [runLenA_eq_of_mod_six_eq_one hq]; omega

/-- Division-free form `6 * runLenA q = q - 5` when `q ≡ 5 (mod 6)`. -/
theorem six_mul_runLenA_of_mod_six_eq_five {q : ℕ} (hq : q % 6 = 5) : 6 * runLenA q = q - 5 := by
  rw [runLenA_eq_of_mod_six_eq_five hq]; omega

/-- Division-free form `3 * runLenB q = q - 4` when `q ≡ 1 (mod 6)` and `7 ≤ q`. -/
theorem three_mul_runLenB_of_mod_six_eq_one {q : ℕ} (hq : q % 6 = 1) (hq7 : 7 ≤ q) :
    3 * runLenB q = q - 4 := by rw [runLenB_eq_of_mod_six_eq_one hq hq7]; omega

/-- Division-free form `3 * runLenB q = q - 2` when `q ≡ 5 (mod 6)`. -/
theorem three_mul_runLenB_of_mod_six_eq_five {q : ℕ} (hq : q % 6 = 5) : 3 * runLenB q = q - 2 := by
  rw [runLenB_eq_of_mod_six_eq_five hq]; omega

/-- Positivity criterion `0 < runLenA (p ^ m) ↔ ¬ (p = 5 ∧ m = 1)` for `p ≥ 5` prime and `m ≥ 1`. -/
theorem runLenA_pos_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    0 < runLenA (p ^ m) ↔ ¬ (p = 5 ∧ m = 1) := by
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  rcases pow_mod_six_eq_one_or_five hp hp5 m with h1 | h5
  · rw [runLenA_eq_of_mod_six_eq_one h1]
    exact ⟨fun _ ⟨hp5', hm1⟩ ↦ by subst hp5' hm1; norm_num at h1, fun _ ↦ by omega⟩
  · rw [runLenA_eq_of_mod_six_eq_five h5]
    refine ⟨fun hpos ⟨hp5', hm1⟩ ↦ by subst hp5' hm1; norm_num at hpos, fun hne ↦ ?_⟩
    have hgt : 5 < p ^ m := by
      by_contra hle; have heq : p ^ m = 5 := by omega
      rcases eq_or_ne m 1 with rfl | hm1
      · rw [pow_one] at heq; exact hne ⟨heq, rfl⟩
      · have h25 : 25 ≤ p ^ m := le_trans (by norm_num)
          (le_trans (Nat.pow_le_pow_left hp5 2) (Nat.pow_le_pow_right hp.pos (by omega)))
        omega
    omega

/-- Scale inequality `A(p^m) ≤ B(p^m)` for `p ≥ 5` prime and `m ≥ 1`. -/
theorem runLenA_le_runLenB {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    runLenA (p ^ m) ≤ runLenB (p ^ m) := by
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  rcases pow_mod_six_eq_one_or_five hp hp5 m with h1 | h5
  · rw [runLenA_eq_of_mod_six_eq_one h1, runLenB_eq_of_mod_six_eq_one h1 (by omega)]; omega
  · rw [runLenA_eq_of_mod_six_eq_five h5, runLenB_eq_of_mod_six_eq_five h5]; omega

/-- Equality `A(p^m) = B(p^m)` holds iff `(p, m) = (7, 1)`. -/
theorem runLenA_eq_runLenB_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    runLenA (p ^ m) = runLenB (p ^ m) ↔ p = 7 ∧ m = 1 := by
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; decide⟩
  rcases pow_mod_six_eq_one_or_five hp hp5 m with h1 | h5
  · rw [runLenA_eq_of_mod_six_eq_one h1, runLenB_eq_of_mod_six_eq_one h1 (by omega)] at heq
    have hp7 : p ^ m = 7 := by omega
    rcases (Nat.Prime.dvd_iff_eq (by decide) hp.ne_one).mp (hp7 ▸ dvd_pow_self p (by omega))
      with rfl
    exact ⟨rfl, Nat.pow_right_injective (by omega) (by simpa using hp7 : 7 ^ m = 7 ^ 1)⟩
  · rw [runLenA_eq_of_mod_six_eq_five h5, runLenB_eq_of_mod_six_eq_five h5] at heq; omega

/-- Strict scale separation `B(p^m) < A(p^{m+1})` for `p ≥ 5` prime and `m ≥ 1`. -/
theorem runLenB_lt_runLenA_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    runLenB (p ^ m) < runLenA (p ^ (m + 1)) := by
  have hs5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hq5 : 5 ≤ p ^ (m + 1) := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hB_le : 6 * runLenB (p ^ m) ≤ 2 * p ^ m - 4 := by
    rcases pow_mod_six_eq_one_or_five hp hp5 m with h1 | h5
    · have := three_mul_runLenB_of_mod_six_eq_one h1 (by omega); omega
    · have := three_mul_runLenB_of_mod_six_eq_five h5; omega
  have hA_ge : p ^ (m + 1) - 5 ≤ 6 * runLenA (p ^ (m + 1)) := by
    rcases pow_mod_six_eq_one_or_five hp hp5 (m + 1) with h1 | h5
    · have := six_mul_runLenA_of_mod_six_eq_one h1; omega
    · have := six_mul_runLenA_of_mod_six_eq_five h5; omega
  have hq_ge : 5 * p ^ m ≤ p ^ (m + 1) := by
    rw [_root_.pow_succ']; exact Nat.mul_le_mul_right (p ^ m) hp5
  omega

/-- Strict scale separation `B(p^{m-1}) < A(p^m)` for `p ≥ 5` prime and `m ≥ 2`. -/
theorem runLenB_pred_lt_runLenA {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    runLenB (p ^ (m - 1)) < runLenA (p ^ m) := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using
    runLenB_lt_runLenA_succ hp hp5 (by omega : 1 ≤ m - 1)

private lemma runLenB_mono_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {r₁ r₂ : ℕ}
    (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) : runLenB (p ^ r₁) ≤ runLenB (p ^ r₂) := by
  induction hr12 with
  | refl => exact le_rfl
  | @step k hk ih => exact le_trans ih (le_of_lt (lt_of_lt_of_le
      (runLenB_lt_runLenA_succ hp hp5 (le_trans hr1 hk))
      (runLenA_le_runLenB hp hp5 (by omega : 1 ≤ k + 1))))

private lemma zmod_tt_zero_ne_zero {p : ℕ} (hp : p.Prime) : (tt 0 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩; rw [tt_zero, Nat.cast_one]; exact one_ne_zero

private lemma isMaxZeroRun_lt_pow_cases {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m a b : ℕ} (hm : 1 ≤ m) (ha : a < p ^ m)
    (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b) :
    b < p ^ m - 1 ∧
      (a < uBound (p ^ m) ∨
        (a = uBound (p ^ m) ∧ b = vBound (p ^ m) - 2 ∧ 0 < runLenA (p ^ m)) ∨
        (vBound (p ^ m) ≤ a ∧ a < wBound (p ^ m)) ∨
        (a = wBound (p ^ m) ∧ b = p ^ m - 2)) := by
  have hle := hrun.1; have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hu2 := two_le_uBound hq5; have hv3 := three_le_vBound hq5; have hw3 := three_le_wBound hq5
  have hw_le := wBound_le_sub_two hq5; have huv := uBound_lt_vBound (by omega : 3 ≤ p ^ m)
  have hvw := vBound_le_wBound (by omega : 3 ≤ p ^ m)
  have hb_lt : b < p ^ m - 1 := by
    by_contra hge
    exact zmod_tt_pow_sub_one_ne_zero hp hp5 m
      (isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun (by omega) (by omega))
  refine ⟨hb_lt, ?_⟩
  have hfa : (tt a : ZMod p) = 0 :=
    isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun le_rfl hle
  have hnot_bd : ∀ x, 1 ≤ x →
      x ∈ ({uBound (p ^ m), vBound (p ^ m), wBound (p ^ m), p ^ m} : Set ℕ) → a ≠ x - 1 :=
    fun x hx1 hxmem heq ↦ zmod_tt_ne_zero_of_mem_boundary hp hp5 m hx1 hxmem (heq ▸ hfa)
  have hnot_u := hnot_bd (uBound (p ^ m)) (by omega) (by simp)
  have hnot_v := hnot_bd (vBound (p ^ m)) (by omega) (by simp)
  have hnot_w := hnot_bd (wBound (p ^ m)) (by omega) (by simp)
  rcases lt_or_ge a (uBound (p ^ m)) with hau | hau
  · exact Or.inl hau
  · rcases lt_or_ge a (vBound (p ^ m)) with hav | hva
    · have hpos : 0 < runLenA (p ^ m) := by rw [runLenA_def]; omega
      have hrunA := isMaxZeroRun_A hp hp5 hm hpos
      have ha_eq : a = uBound (p ^ m) := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (isMaxZeroRun_disjoint hrunA hrun (_root_.ne_of_lt (by omega)))
          (Finset.mem_Icc.mpr ⟨hau, by omega⟩) (Finset.left_mem_Icc.mpr hle)
      subst ha_eq; exact Or.inr (Or.inl ⟨rfl, hrun.unique_right hrunA, hpos⟩)
    · rcases lt_or_ge a (wBound (p ^ m)) with haw | haw
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, haw⟩))
      · have hrunB := isMaxZeroRun_B hp hp5 hm
        have ha_eq : a = wBound (p ^ m) := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (isMaxZeroRun_disjoint hrunB hrun (_root_.ne_of_lt (by omega)))
            (Finset.mem_Icc.mpr ⟨haw, by omega⟩) (Finset.left_mem_Icc.mpr hle)
        subst ha_eq; exact Or.inr (Or.inr (Or.inr ⟨rfl, hrun.unique_right hrunB⟩))

private lemma isMaxZeroRun_shift_sub_of_lt {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m a b : ℕ} (hm : 2 ≤ m) (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b)
    (hregion : a < uBound (p ^ m) ∨ (vBound (p ^ m) ≤ a ∧ a < wBound (p ^ m))) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) (a - (a / p ^ (m - 1)) * p ^ (m - 1))
        (b - (a / p ^ (m - 1)) * p ^ (m - 1)) ∧
      a - (a / p ^ (m - 1)) * p ^ (m - 1) < p ^ (m - 1) ∧
      (b - (a / p ^ (m - 1)) * p ^ (m - 1)) + 1 - (a - (a / p ^ (m - 1)) * p ^ (m - 1)) =
        b + 1 - a := by
  let f : ℕ → ZMod p := fun n ↦ (tt n : ZMod p)
  set s := p ^ (m - 1); set c := a / s
  have hq_eq : p ^ m = p ^ (m - 1 + 1) := by congr 1; omega
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hs5 : 5 ≤ s := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hu2 := two_le_uBound hq5; have hv3 := three_le_vBound hq5; have hw3 := three_le_wBound hq5
  have hwlt := wBound_lt (by omega : 3 ≤ p ^ m)
  have huv := uBound_lt_vBound (by omega : 3 ≤ p ^ m)
  have hvw := vBound_le_wBound (by omega : 3 ≤ p ^ m)
  have hper : ∀ n < p ^ m, f n = 0 ↔ f (n % s) = 0 ∨ n + 1 ∈ forbiddenInterval (p ^ m) :=
    fun n hn ↦ by
      have h' := zmod_tt_eq_zero_iff_of_lt_pow_succ hp hp5 (hq_eq ▸ hn)
      rwa [← hq_eq] at h'
  have ha_safe : a + 1 ∉ forbiddenInterval (p ^ m) := by
    rcases hregion with h | h
    · exact safe_low_notMem_forbiddenInterval (by omega)
    · exact safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega)
  have ha_mod_ne : a % s ≠ 0 := fun h0 ↦ zmod_tt_zero_ne_zero hp
    (h0 ▸ ((hper a (by omega)).mp
      (isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun le_rfl hrun.1)).resolve_right
      ha_safe)
  have ha_div_mod : c * s + a % s = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a s
  have ha_sub_lt : a - c * s < s := by have := Nat.mod_lt a (by omega : 0 < s); omega
  have ha_lo : c * s < a := by omega
  have hle_ab := hrun.1
  have hb_u : a < uBound (p ^ m) → b + 1 ≤ uBound (p ^ m) - 1 := fun _ ↦ by
    by_contra hgt
    exact zmod_tt_ne_zero_of_mem_boundary hp hp5 m (x := uBound (p ^ m)) (by omega) (by simp)
      (isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun (by omega)
        (by omega : uBound (p ^ m) - 1 ≤ b))
  have hb_w : vBound (p ^ m) ≤ a ∧ a < wBound (p ^ m) →
      vBound (p ^ m) - 1 ≤ a - 1 ∧ b + 1 ≤ wBound (p ^ m) - 1 := fun ⟨_, _⟩ ↦ ⟨by omega, by
    by_contra hgt
    exact zmod_tt_ne_zero_of_mem_boundary hp hp5 m (x := wBound (p ^ m)) (by omega) (by simp)
      (isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun (by omega)
        (by omega : wBound (p ^ m) - 1 ≤ b))⟩
  have hcs_add : (c + 1) * s = c * s + s := by ring
  have hb_block : b + 1 < (c + 1) * s := by
    have has_lt : a < (c + 1) * s := by omega
    by_cases hbound :
        (a < uBound (p ^ m) ∧ (c + 1) * s - 1 < uBound (p ^ m)) ∨
          (vBound (p ^ m) ≤ a ∧ a < wBound (p ^ m) ∧ (c + 1) * s - 1 < wBound (p ^ m))
    · have hnot_forb : ((c + 1) * s - 1) + 1 ∉ forbiddenInterval (p ^ m) := by
        rcases hbound with ⟨_, h1⟩ | ⟨_, _, h1⟩
        · exact safe_low_notMem_forbiddenInterval (by omega)
        · exact safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega)
      have hmod_end : ((c + 1) * s - 1) % s = s - 1 := by
        rw [show (c + 1) * s - 1 = (s - 1) + c * s by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      have hnz : f ((c + 1) * s - 1) ≠ 0 := fun h0 ↦ by
        have hlt_q : (c + 1) * s - 1 < p ^ m := by rcases hbound with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
        have h0' := ((hper _ hlt_q).mp h0).resolve_right hnot_forb
        rw [hmod_end] at h0'; exact zmod_tt_pow_sub_one_ne_zero hp hp5 (m - 1) h0'
      by_contra hge
      exact hnz (isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun
        (by omega) (by omega : (c + 1) * s - 1 ≤ b))
    · rcases hregion with ha | ha
      · have := hb_u ha; have : uBound (p ^ m) ≤ (c + 1) * s - 1 := by
          by_contra hlt; exact hbound (Or.inl ⟨ha, by omega⟩)
        omega
      · have := hb_w ha; have : wBound (p ^ m) ≤ (c + 1) * s - 1 := by
          by_contra hlt; exact hbound (Or.inr ⟨ha.1, ha.2, by omega⟩)
        omega
  have hequiv : ∀ n, a - 1 ≤ n → n ≤ b + 1 → (f n = 0 ↔ f (n - c * s) = 0) := by
    intro n hn1 hn2; have hcs_le : c * s ≤ n := by omega
    have hns : n - c * s < s := by omega
    have hmod : n % s = n - c * s := by
      conv_lhs => rw [← Nat.sub_add_cancel hcs_le]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hns]
    have hn_lt_q : n < p ^ m := by
      rcases hregion with ha | ha <;> [have := hb_u ha; have := (hb_w ha).2] <;> omega
    have hnot_forb : n + 1 ∉ forbiddenInterval (p ^ m) := by
      rcases hregion with ha | ha
      · have := hb_u ha; exact safe_low_notMem_forbiddenInterval (by omega)
      · have := hb_w ha; exact safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega)
    rw [hper n hn_lt_q, hmod]; simp [hnot_forb]
  refine ⟨?_, ha_sub_lt, by omega⟩; rw [Combinatorics.isMaxZeroRun_iff]
  refine ⟨by omega, Or.inr ?_, fun k hk1 hk2 ↦ ?_, ?_⟩
  · change f ((a - c * s) - 1) ≠ 0
    simp only [ne_eq, show (a - c * s) - 1 = (a - 1) - c * s by omega,
      ← hequiv (a - 1) le_rfl (by omega)]
    exact isZeroRunStart_pred_ne_zero hrun.isZeroRunStart (by omega)
  · change f k = 0
    rw [show k = (c * s + k) - c * s by omega, ← hequiv (c * s + k) (by omega) (by omega)]
    exact isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun (by omega) (by omega)
  · change f ((b - c * s) + 1) ≠ 0
    simp only [ne_eq, show (b - c * s) + 1 = (b + 1) - c * s by omega,
      ← hequiv (b + 1) (by omega) le_rfl]
    exact isMaxZeroRun_succ_ne_zero hrun

private lemma no_run_in_safe_of_one {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b)
    (hregion : a < uBound p ∨ (vBound p ≤ a ∧ a < wBound p)) : False := by
  have hfa := isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod p)) hrun le_rfl hrun.1
  have huv := uBound_lt_vBound (by omega : 3 ≤ p); have hvw := vBound_le_wBound (by omega : 3 ≤ p)
  have hwlt := wBound_lt (by omega : 3 ≤ p); have hlt : a < p ^ 1 := by rw [pow_one]; omega
  rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 hlt] at hfa
  obtain ⟨j, hj, hmem⟩ := hfa; rw [Finset.mem_Icc] at hj; obtain rfl : j = 1 := by omega
  rw [pow_one, Nat.mod_eq_of_lt (by omega : a + 1 < p)] at hmem
  rcases hregion with h | ⟨_, _⟩
  · exact safe_low_notMem_forbiddenInterval (by omega) hmem
  · exact safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega) hmem

/-- Exact scale classification of every maximal zero run starting below `p ^ m`. -/
theorem exists_eq_runLenA_or_runLenB_of_isMaxZeroRun_lt {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ {m a b : ℕ}, 1 ≤ m → a < p ^ m →
      Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b →
      b < p ^ m - 1 ∧
        ∃ r ∈ Finset.Icc 1 m,
          (0 < runLenA (p ^ r) ∧ b + 1 - a = runLenA (p ^ r)) ∨ b + 1 - a = runLenB (p ^ r) := by
  intro m; induction m with
  | zero => intro a b hm; omega
  | succ k ih =>
    intro a b _ ha hrun
    obtain ⟨hb_lt, hcases⟩ := isMaxZeroRun_lt_pow_cases hp hp5 (by omega : 1 ≤ k + 1) ha hrun
    refine ⟨hb_lt, ?_⟩
    rcases hcases with hau | ⟨rfl, rfl, hpos⟩ | hva | ⟨rfl, rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact False.elim (no_run_in_safe_of_one hp hp5 hrun (Or.inl (by simpa using hau)))
      · obtain ⟨hshift, ha', hlen⟩ :=
          isMaxZeroRun_shift_sub_of_lt hp hp5 (by omega) hrun (Or.inl hau)
        obtain ⟨_, r, hr, hval⟩ := ih (by omega) (by simpa using ha') hshift
        rw [Finset.mem_Icc] at hr; exact ⟨r, Finset.mem_Icc.mpr ⟨hr.1, Nat.le_succ_of_le hr.2⟩,
          by simpa [show b - a / p ^ k * p ^ k + 1 - (a - a / p ^ k * p ^ k) = b + 1 - a from hlen]
            using hval⟩
    · have hv3 := three_le_vBound (le_trans hp5 (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        Or.inl ⟨hpos, by rw [runLenA_def] at hpos ⊢; omega⟩⟩
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact False.elim (no_run_in_safe_of_one hp hp5 hrun (Or.inr (by simpa using hva)))
      · obtain ⟨hshift, ha', hlen⟩ :=
          isMaxZeroRun_shift_sub_of_lt hp hp5 (by omega) hrun (Or.inr hva)
        obtain ⟨_, r, hr, hval⟩ := ih (by omega) (by simpa using ha') hshift
        rw [Finset.mem_Icc] at hr; exact ⟨r, Finset.mem_Icc.mpr ⟨hr.1, Nat.le_succ_of_le hr.2⟩,
          by simpa [show b - a / p ^ k * p ^ k + 1 - (a - a / p ^ k * p ^ k) = b + 1 - a from hlen]
            using hval⟩
    · have hw := wBound_le_sub_two (le_trans hp5 (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inr (by rw [runLenB_def]; omega)⟩

/-- Classification of prefix maximal zero runs in `[0, p ^ m)` for `m ≥ 1`. -/
theorem exists_eq_runLenA_or_runLenB_of_isPrefixMaxZeroRun {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m a b : ℕ} (hm : 1 ≤ m)
    (hpref : IsPrefixMaxZeroRun (fun n ↦ (tt n : ZMod p)) (p ^ m) a b) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b ∧ b < p ^ m - 1 ∧
      ∃ r ∈ Finset.Icc 1 m,
        (0 < runLenA (p ^ r) ∧ b + 1 - a = runLenA (p ^ r)) ∨ b + 1 - a = runLenB (p ^ r) := by
  have hm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; have hlt_m : b < p ^ m := hpref.lt
  have hb_lt : b < p ^ m - 1 := by
    rcases (by omega : b ≤ p ^ m - 1).eq_or_lt with heq | hlt
    · exact False.elim
        (zmod_tt_pow_sub_one_ne_zero hp hp5 m (heq ▸ hpref.eq_zero hpref.le le_rfl))
    · exact hlt
  have hmax := hpref.isMaxZeroRun_of_lt (by omega)
  exact ⟨hmax, exists_eq_runLenA_or_runLenB_of_isMaxZeroRun_lt hp hp5 hm hpref.start_lt hmax⟩

private lemma bound_shift_len {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m a b : ℕ} (hm : 2 ≤ m)
    (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b)
    (hreg : a < uBound (p ^ m) ∨ (vBound (p ^ m) ≤ a ∧ a < wBound (p ^ m))) :
    b + 1 - a < runLenA (p ^ m) := by
  obtain ⟨hshift, ha', hlen⟩ := isMaxZeroRun_shift_sub_of_lt hp hp5 hm hrun hreg
  obtain ⟨_, r, hr, hval⟩ := exists_eq_runLenA_or_runLenB_of_isMaxZeroRun_lt hp hp5
    (by omega : 1 ≤ m - 1) (by simpa using ha') hshift
  rw [Finset.mem_Icc] at hr
  have hle_B : b + 1 - a ≤ runLenB (p ^ (m - 1)) := by
    rw [← hlen]; rcases hval with ⟨_, hA⟩ | hB
    · rw [hA]; exact le_trans (runLenA_le_runLenB hp hp5 hr.1) (runLenB_mono_pow hp hp5 hr.1 hr.2)
    · rw [hB]; exact runLenB_mono_pow hp hp5 hr.1 hr.2
  exact lt_of_le_of_lt hle_B (runLenB_pred_lt_runLenA hp hp5 hm)

private lemma isMaxZeroRun_lt_uBound_len {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m a b : ℕ}
    (hm : 1 ≤ m) (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b)
    (ha : a < uBound (p ^ m)) :
    b + 1 - a < runLenA (p ^ m) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · exact False.elim (no_run_in_safe_of_one hp hp5 hrun (Or.inl (by simpa using ha)))
  · exact bound_shift_len hp hp5 (by omega) hrun (Or.inl ha)

private lemma isMaxZeroRun_lt_wBound_len {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m a b : ℕ}
    (hm : 1 ≤ m) (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b)
    (ha : a < wBound (p ^ m)) :
    b + 1 - a ≤ runLenB (p ^ m) := by
  have hq5 : 5 ≤ p ^ m := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hlt : a < p ^ m := lt_trans ha (wBound_lt (by omega))
  obtain ⟨_, hcases⟩ := isMaxZeroRun_lt_pow_cases hp hp5 hm hlt hrun
  rcases hcases with hau | ⟨rfl, rfl, hpos⟩ | hva | ⟨rfl, _⟩
  · exact le_trans (le_of_lt (isMaxZeroRun_lt_uBound_len hp hp5 hm hrun hau))
      (runLenA_le_runLenB hp hp5 hm)
  · have hv3 := three_le_vBound hq5
    rw [show vBound (p ^ m) - 2 + 1 - uBound (p ^ m) = runLenA (p ^ m) by
      rw [runLenA_def] at hpos ⊢; omega]
    exact runLenA_le_runLenB hp hp5 hm
  · rcases eq_or_ne m 1 with rfl | hm1
    · exact False.elim (no_run_in_safe_of_one hp hp5 hrun (Or.inr (by simpa using hva)))
    · exact le_trans (le_of_lt (bound_shift_len hp hp5 (by omega) hrun (Or.inr hva)))
        (runLenA_le_runLenB hp hp5 hm)
  · omega

/-- Witness extraction for `runLenA (p ^ r)` as a left-to-right record zero run. -/
theorem exists_isMaxZeroRun_record_length_eq_runLenA {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : ℕ} (hr : 1 ≤ r) (hpos : 0 < runLenA (p ^ r)) :
    ∃ a b, Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b ∧
        b + 1 - a = runLenA (p ^ r) ∧
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          (numZeroRunsBefore (fun n ↦ (tt n : ZMod p)) a + 1) ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p))
          (numZeroRunsBefore (fun n ↦ (tt n : ZMod p)) a + 1) = runLenA (p ^ r) := by
  have hrun := isMaxZeroRun_A hp hp5 hr hpos
  have hv3 := three_le_vBound (le_trans hp5 (Nat.le_self_pow (by omega : r ≠ 0) p))
  have hlen : vBound (p ^ r) - 2 + 1 - uBound (p ^ r) = runLenA (p ^ r) := by
    rw [runLenA_def] at hpos ⊢; omega
  refine ⟨uBound (p ^ r), vBound (p ^ r) - 2, hrun, hlen, ?_, ?_⟩
  · rw [isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hrun, hlen]
    exact fun a' b' hrun' ha' ↦ le_of_lt (isMaxZeroRun_lt_uBound_len hp hp5 hr hrun' ha')
  · rw [nthZeroRunLength_of_isMaxZeroRun hrun, hlen]

/-- Witness extraction for `runLenB (p ^ r)` as a left-to-right record zero run. -/
theorem exists_isMaxZeroRun_record_length_eq_runLenB {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ a b, Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod p)) a b ∧
        b + 1 - a = runLenB (p ^ r) ∧
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          (numZeroRunsBefore (fun n ↦ (tt n : ZMod p)) a + 1) ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p))
          (numZeroRunsBefore (fun n ↦ (tt n : ZMod p)) a + 1) = runLenB (p ^ r) := by
  have hrun := isMaxZeroRun_B hp hp5 hr
  have hp5r : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega : r ≠ 0) p)
  have hw := wBound_le_sub_two hp5r
  have hlen : p ^ r - 2 + 1 - wBound (p ^ r) = runLenB (p ^ r) := by rw [runLenB_def]; omega
  refine ⟨wBound (p ^ r), p ^ r - 2, hrun, hlen, ?_, ?_⟩
  · rw [isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hrun, hlen]
    exact fun a' b' hrun' ha' ↦ isMaxZeroRun_lt_wBound_len hp hp5 hr hrun' ha'
  · rw [nthZeroRunLength_of_isMaxZeroRun hrun, hlen]

/-- Every positive `runLenA (p ^ r)` is attained as a left-to-right maximum zero-run length modulo
`p`. -/
theorem exists_isLeftToRightMaxAt_eq_runLenA {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : ℕ} (hr : 1 ≤ r) (hpos : 0 < runLenA (p ^ r)) :
    ∃ k, Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
        k ∧
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = runLenA (p ^ r) :=
  let ⟨_, _, _, _, hrec, hlen⟩ := exists_isMaxZeroRun_record_length_eq_runLenA hp hp5 hr hpos
  ⟨_, hrec, hlen⟩

/-- Every `runLenB (p ^ r)` (`r ≥ 1`) is attained as a left-to-right maximum zero-run length modulo
`p`. -/
theorem exists_isLeftToRightMaxAt_eq_runLenB {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ k, Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
        k ∧
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = runLenB (p ^ r) :=
  let ⟨_, _, _, _, hrec, hlen⟩ := exists_isMaxZeroRun_record_length_eq_runLenB hp hp5 hr
  ⟨_, hrec, hlen⟩

/-- Exact characterization of all left-to-right record values of zero-run lengths modulo `p ≥ 5`. -/
theorem record_values_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    {v : ℕ | ∃ k,
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          k ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = v} =
      {v : ℕ | ∃ r ≥ 1, (0 < runLenA (p ^ r) ∧ v = runLenA (p ^ r)) ∨ v = runLenB (p ^ r)} := by
  ext v; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨k, hrec, rfl⟩
    have hinf := infinite_isZeroRunStart hp hp5
    have hk_pos := isLeftToRightMaxAt_pos hrec
    have hrun := isMaxZeroRun_nthZeroRunStart_zeroRunEnd_of_infinite hinf hk_pos
    have hlen := nthZeroRunLength_eq_end_sub_start_add_one (hasZeroRun_of_infinite hinf hk_pos)
      (exists_ne_zero_gt_nthZeroRunStart_of_infinite hinf hk_pos)
    let a := Combinatorics.nthZeroRunStart (fun n ↦ (tt n : ZMod p)) k
    have hlt : a < p ^ (a + 1) := lt_trans (Nat.lt_succ_self a)
      (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 5)) (Nat.pow_le_pow_left hp5 (a + 1)))
    obtain ⟨_, r, hr, hval⟩ :=
      exists_eq_runLenA_or_runLenB_of_isMaxZeroRun_lt hp hp5 (by omega : 1 ≤ a + 1) hlt hrun
    rw [Finset.mem_Icc] at hr; exact ⟨r, hr.1, by simpa [hlen] using hval⟩
  · rintro ⟨r, hr, ⟨hpos, rfl⟩ | rfl⟩
    · exact exists_isLeftToRightMaxAt_eq_runLenA hp hp5 hr hpos
    · exact exists_isLeftToRightMaxAt_eq_runLenB hp hp5 hr

/-! ### Closed-Form Record Value Theorems (`p ≡ 1` and `p ≡ 2 (mod 3)`) -/

private lemma mod_six_eq_one_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 1) : p % 6 = 1 := by have := Nat.odd_iff.mp (odd_prime_ge_five hp hp5); omega

private lemma mod_six_eq_five_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) : p % 6 = 5 := by have := Nat.odd_iff.mp (odd_prime_ge_five hp hp5); omega

private lemma pow_mod_six_of_mod_six_eq_one {p : ℕ} (hp6 : p % 6 = 1) (r : ℕ) : p ^ r % 6 = 1 := by
  induction r with | zero => simp | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp6]

private lemma pow_mod_six_of_mod_six_eq_five_even {p : ℕ} (hp6 : p % 6 = 5) :
    ∀ {r : ℕ}, Even r → p ^ r % 6 = 1 := by
  intro r ⟨k, hk⟩; subst hk; rw [← two_mul, pow_mul, Nat.pow_mod, pow_two, Nat.mul_mod, hp6]
  norm_num

private lemma pow_mod_six_of_mod_six_eq_five_odd {p : ℕ} (hp6 : p % 6 = 5) {r : ℕ}
    (hr : Odd r) : p ^ r % 6 = 5 := by
  obtain ⟨k, rfl⟩ := hr
  rw [pow_add, pow_one, Nat.mul_mod, pow_mod_six_of_mod_six_eq_five_even hp6 (even_two_mul k), hp6]

/-- Record values for prime `p ≥ 5` with `p ≡ 1 (mod 3)`. -/
theorem record_values_mod_three_eq_one_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 1) (v : ℕ) :
    (∃ k,
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          k ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = v) ↔
      0 < v ∧ ∃ r ≥ 1, v = (p ^ r - 1) / 6 ∨ v = (p ^ r - 4) / 3 := by
  have hp6 := mod_six_eq_one_of_mod_three_eq_one hp hp5 hp3; have hp7 : 7 ≤ p := by omega
  have hset := Set.ext_iff.mp (record_values_eq hp hp5) v
  simp only [Set.mem_ofPred_eq] at hset; rw [hset]; constructor
  · rintro ⟨r, hr, ⟨_, rfl⟩ | rfl⟩ <;> have hq6 := pow_mod_six_of_mod_six_eq_one hp6 r <;>
      have hq7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
    · rw [runLenA_eq_of_mod_six_eq_one hq6]; exact ⟨by omega, r, hr, Or.inl rfl⟩
    · rw [runLenB_eq_of_mod_six_eq_one hq6 hq7]; exact ⟨by omega, r, hr, Or.inr rfl⟩
  · rintro ⟨_, r, hr, rfl | rfl⟩ <;> have hq6 := pow_mod_six_of_mod_six_eq_one hp6 r <;>
      have hq7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
    · exact ⟨r, hr, Or.inl ⟨by rw [runLenA_eq_of_mod_six_eq_one hq6]; omega,
        (runLenA_eq_of_mod_six_eq_one hq6).symm⟩⟩
    · exact ⟨r, hr, Or.inr (runLenB_eq_of_mod_six_eq_one hq6 hq7).symm⟩

/-- Division-free integer-equation form of record values for `p ≡ 1 (mod 3)`. -/
theorem record_values_mod_three_eq_one_mul_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 1) (v : ℕ) :
    (∃ k,
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          k ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = v) ↔
      ∃ r ≥ 1, 6 * v = p ^ r - 1 ∨ 3 * v = p ^ r - 4 := by
  have hp6 := mod_six_eq_one_of_mod_three_eq_one hp hp5 hp3; have hp7 : 7 ≤ p := by omega
  rw [record_values_mod_three_eq_one_iff hp hp5 hp3]; constructor
  · rintro ⟨_, r, hr, rfl | rfl⟩ <;> have hq6 := pow_mod_six_of_mod_six_eq_one hp6 r <;>
      have hq7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
    · exact ⟨r, hr, Or.inl (by omega)⟩
    · exact ⟨r, hr, Or.inr (by omega)⟩
  · rintro ⟨r, hr, hA | hB⟩ <;> have hq6 := pow_mod_six_of_mod_six_eq_one hp6 r <;>
      have hq7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
    · exact ⟨by omega, r, hr, Or.inl (by omega)⟩
    · exact ⟨by omega, r, hr, Or.inr (by omega)⟩

/-- Record values for prime `p ≥ 5` with `p ≡ 2 (mod 3)`. -/
theorem record_values_mod_three_eq_two_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (v : ℕ) :
    (∃ k,
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          k ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = v) ↔
      0 < v ∧ ∃ r ≥ 1,
        (Odd r ∧ (v = (p ^ r - 5) / 6 ∨ v = (p ^ r - 2) / 3)) ∨
          (Even r ∧ (v = (p ^ r - 1) / 6 ∨ v = (p ^ r - 4) / 3)) := by
  have hp6 := mod_six_eq_five_of_mod_three_eq_two hp hp5 hp3
  have hset := Set.ext_iff.mp (record_values_eq hp hp5) v
  simp only [Set.mem_ofPred_eq] at hset; rw [hset]; constructor
  · rintro ⟨r, hr, ⟨hpos, rfl⟩ | rfl⟩ <;>
      have hq5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p) <;>
      rcases Nat.even_or_odd r with hev | hod
    · rw [runLenA_eq_of_mod_six_eq_one (pow_mod_six_of_mod_six_eq_five_even hp6 hev)] at hpos ⊢
      exact ⟨hpos, r, hr, Or.inr ⟨hev, Or.inl rfl⟩⟩
    · rw [runLenA_eq_of_mod_six_eq_five (pow_mod_six_of_mod_six_eq_five_odd hp6 hod)] at hpos ⊢
      exact ⟨hpos, r, hr, Or.inl ⟨hod, Or.inl rfl⟩⟩
    · have hq6 := pow_mod_six_of_mod_six_eq_five_even hp6 hev; have hq7 : 7 ≤ p ^ r := by omega
      rw [runLenB_eq_of_mod_six_eq_one hq6 hq7]; exact ⟨by omega, r, hr, Or.inr ⟨hev, Or.inr rfl⟩⟩
    · rw [runLenB_eq_of_mod_six_eq_five (pow_mod_six_of_mod_six_eq_five_odd hp6 hod)]
      exact ⟨by omega, r, hr, Or.inl ⟨hod, Or.inr rfl⟩⟩
  · rintro ⟨hvpos, r, hr, ⟨hod, rfl | rfl⟩ | ⟨hev, rfl | rfl⟩⟩
    · have hq6 := pow_mod_six_of_mod_six_eq_five_odd hp6 hod
      exact ⟨r, hr, Or.inl ⟨by rw [runLenA_eq_of_mod_six_eq_five hq6]; exact hvpos,
        (runLenA_eq_of_mod_six_eq_five hq6).symm⟩⟩
    · exact ⟨r, hr, Or.inr (runLenB_eq_of_mod_six_eq_five
        (pow_mod_six_of_mod_six_eq_five_odd hp6 hod)).symm⟩
    · have hq6 := pow_mod_six_of_mod_six_eq_five_even hp6 hev
      exact ⟨r, hr, Or.inl ⟨by rw [runLenA_eq_of_mod_six_eq_one hq6]; exact hvpos,
        (runLenA_eq_of_mod_six_eq_one hq6).symm⟩⟩
    · have hq5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      have hq6 := pow_mod_six_of_mod_six_eq_five_even hp6 hev; have hq7 : 7 ≤ p ^ r := by omega
      exact ⟨r, hr, Or.inr (runLenB_eq_of_mod_six_eq_one hq6 hq7).symm⟩

/-- Division-free integer-equation form of record values for `p ≡ 2 (mod 3)`. -/
theorem record_values_mod_three_eq_two_mul_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (v : ℕ) :
    (∃ k,
        Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)))
          k ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) k = v) ↔
      0 < v ∧ ∃ r ≥ 1,
        (Odd r ∧ (6 * v = p ^ r - 5 ∨ 3 * v = p ^ r - 2)) ∨
          (Even r ∧ (6 * v = p ^ r - 1 ∨ 3 * v = p ^ r - 4)) := by
  have hp6 := mod_six_eq_five_of_mod_three_eq_two hp hp5 hp3
  rw [record_values_mod_three_eq_two_iff hp hp5 hp3]; constructor
  · rintro ⟨hvpos, r, hr, ⟨hod, rfl | rfl⟩ | ⟨hev, rfl | rfl⟩⟩
    · have := pow_mod_six_of_mod_six_eq_five_odd hp6 hod
      exact ⟨hvpos, r, hr, Or.inl ⟨hod, Or.inl (by omega)⟩⟩
    · have := pow_mod_six_of_mod_six_eq_five_odd hp6 hod
      exact ⟨hvpos, r, hr, Or.inl ⟨hod, Or.inr (by omega)⟩⟩
    · have := pow_mod_six_of_mod_six_eq_five_even hp6 hev
      exact ⟨hvpos, r, hr, Or.inr ⟨hev, Or.inl (by omega)⟩⟩
    · have hq6 := pow_mod_six_of_mod_six_eq_five_even hp6 hev
      have hq5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      have hq7 : 7 ≤ p ^ r := by omega
      exact ⟨hvpos, r, hr, Or.inr ⟨hev, Or.inr (by omega)⟩⟩
  · rintro ⟨hvpos, r, hr, ⟨hod, hA | hB⟩ | ⟨hev, hA | hB⟩⟩ <;>
      [exact ⟨hvpos, r, hr, Or.inl ⟨hod, Or.inl (by omega)⟩⟩;
       exact ⟨hvpos, r, hr, Or.inl ⟨hod, Or.inr (by omega)⟩⟩;
       exact ⟨hvpos, r, hr, Or.inr ⟨hev, Or.inl (by omega)⟩⟩;
       exact ⟨hvpos, r, hr, Or.inr ⟨hev, Or.inr (by omega)⟩⟩]

/-! ### Scale Generating Polynomials `E_j(y)`, Linear Recurrence, and `Z_{p, m}(y)` -/

/-- The scale-`j` generating polynomial `E_j(y) = 1_{A_j > 0} y^{A_j} + y^{B_j}`. -/
noncomputable def scaleEPoly (p j : ℕ) : Polynomial ℤ :=
  (if 0 < runLenA (p ^ j) then Polynomial.X ^ runLenA (p ^ j) else 0) +
    Polynomial.X ^ runLenB (p ^ j)

/-- Definitional unfolding of `scaleEPoly`. -/
theorem scaleEPoly_def (p j : ℕ) :
    scaleEPoly p j =
      (if 0 < runLenA (p ^ j) then Polynomial.X ^ runLenA (p ^ j) else 0) +
        Polynomial.X ^ runLenB (p ^ j) := rfl

/-- Explicit mod-`6` formula for `scaleEPoly p j` when `p ≥ 5` is prime and `j ≥ 1`. -/
theorem scaleEPoly_eq_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    let a := if p ^ j % 6 = 1 then (p ^ j - 1) / 6 else (p ^ j - 5) / 6
    let b := if p ^ j % 6 = 1 then (p ^ j - 4) / 3 else (p ^ j - 2) / 3
    scaleEPoly p j = (if 0 < a then Polynomial.X ^ a else 0) + Polynomial.X ^ b := by
  have hq5 : 5 ≤ p ^ j := le_trans hp5 (Nat.le_self_pow (by omega) p)
  rcases pow_mod_six_eq_one_or_five hp hp5 j with h1 | h5
  · rw [scaleEPoly_def, runLenA_eq_of_mod_six_eq_one h1,
      runLenB_eq_of_mod_six_eq_one h1 (by omega)]; simp [h1]
  · rw [scaleEPoly_def, runLenA_eq_of_mod_six_eq_five h5, runLenB_eq_of_mod_six_eq_five h5]
    simp [h5]

/-- Evaluation of `scaleEPoly p j` at `y = 1`. -/
theorem scaleEPoly_eval_one (p j : ℕ) :
    (scaleEPoly p j).eval 1 = (if 0 < runLenA (p ^ j) then (2 : ℤ) else 1) := by
  rw [scaleEPoly_def, Polynomial.eval_add]; split_ifs <;> simp

/-- Evaluation of `(scaleEPoly p j).derivative` at `y = 1`. -/
theorem scaleEPoly_derivative_eval_one (p j : ℕ) :
    (scaleEPoly p j).derivative.eval 1 =
      (if 0 < runLenA (p ^ j) then (runLenA (p ^ j) : ℤ) else 0) + (runLenB (p ^ j) : ℤ) := by
  rw [scaleEPoly_def, Polynomial.derivative_add, Polynomial.eval_add]
  split_ifs <;> simp [Polynomial.derivative_X_pow]

private noncomputable def safeP (p r : ℕ) : Polynomial ℤ :=
  zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (uBound (p ^ r))

private noncomputable def safeQ (p r : ℕ) : Polynomial ℤ :=
  zeroRunEnumerator (fun k ↦ (tt (vBound (p ^ r) + k) : ZMod p))
    (wBound (p ^ r) - vBound (p ^ r))

private lemma zeroRunEnumerator_vBound_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : ℕ} (hr : 1 ≤ r) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (vBound (p ^ r)) =
      safeP p r + if 0 < runLenA (p ^ r) then Polynomial.X ^ runLenA (p ^ r) else 0 := by
  have hq5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hu2 := two_le_uBound hq5; have hv3 := three_le_vBound hq5
  have huv := uBound_lt_vBound (by omega : 3 ≤ p ^ r)
  have hv_le := vBound_le_wBound (by omega : 3 ≤ p ^ r)
  have hwlt := wBound_lt (by omega : 3 ≤ p ^ r)
  have hstep := zeroRunEnumerator_step_of_ne_zero (f := fun n ↦ (tt n : ZMod p))
    (x := uBound (p ^ r) - 1) (y := vBound (p ^ r) - 1) (by omega)
    (zmod_tt_ne_zero_of_mem_boundary hp hp5 r (by omega) (by simp))
    (zmod_tt_ne_zero_of_mem_boundary hp hp5 r (by omega) (by simp))
    (fun k hk1 hk2 ↦ by
      rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 (by omega : k < p ^ r)]
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ r), mem_forbiddenInterval_iff_bounds]
      exact Or.inl ⟨by omega, by omega⟩)
  rw [show vBound (p ^ r) - 1 + 1 = vBound (p ^ r) by omega,
    show uBound (p ^ r) - 1 + 1 = uBound (p ^ r) by omega,
    show vBound (p ^ r) - 1 - (uBound (p ^ r) - 1) - 1 = runLenA (p ^ r) by
      rw [runLenA_def]; omega] at hstep
  rw [hstep, safeP, ← Polynomial.X_pow_eq_monomial]
  by_cases h0 : runLenA (p ^ r) = 0 <;> simp [h0, Nat.pos_of_ne_zero]

private lemma zeroRunEnumerator_wBound_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ}
    (hr : 1 ≤ r) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (wBound (p ^ r)) =
      safeP p r + safeQ p r +
        if 0 < runLenA (p ^ r) then Polynomial.X ^ runLenA (p ^ r) else 0 := by
  have hq5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hv3 := three_le_vBound hq5; have hvw := vBound_le_wBound (by omega : 3 ≤ p ^ r)
  conv_lhs =>
    rw [show wBound (p ^ r) = vBound (p ^ r) + (wBound (p ^ r) - vBound (p ^ r)) by omega]
  rw [zeroRunEnumerator_add_of_sep (Or.inr (Or.inl
    (zmod_tt_ne_zero_of_mem_boundary hp hp5 r (by omega) (by simp)))),
    zeroRunEnumerator_vBound_eq hp hp5 hr, safeQ]; ring

private lemma zeroRunEnumerator_pow_eq_safeP_add_safeQ_add_scaleEPoly {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) {r : ℕ} (hr : 1 ≤ r) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ r) =
      safeP p r + safeQ p r + scaleEPoly p r := by
  have hq5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hw3 := three_le_wBound hq5; have hw_le := wBound_le_sub_two hq5
  have hstep := zeroRunEnumerator_step_of_ne_zero (f := fun n ↦ (tt n : ZMod p))
    (x := wBound (p ^ r) - 1) (y := p ^ r - 1) (by omega)
    (zmod_tt_ne_zero_of_mem_boundary hp hp5 r (by omega) (by simp))
    (zmod_tt_pow_sub_one_ne_zero hp hp5 r)
    (fun k hk1 hk2 ↦ by
      rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 (by omega : k < p ^ r)]
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ r), mem_forbiddenInterval_iff_bounds]
      exact Or.inr ⟨by omega, by omega⟩)
  rw [show p ^ r - 1 + 1 = p ^ r by omega, show wBound (p ^ r) - 1 + 1 = wBound (p ^ r) by omega,
    show p ^ r - 1 - (wBound (p ^ r) - 1) - 1 = runLenB (p ^ r) by rw [runLenB_def]; omega,
    ite_eq_right (runLenB_pos hq5).ne', ← Polynomial.X_pow_eq_monomial] at hstep
  rw [hstep, zeroRunEnumerator_wBound_eq hp hp5 hr, scaleEPoly_def]; ring

/-- Base case `m = 1`: `zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) p = scaleEPoly p 1`. -/
theorem zeroRunEnumerator_prime_eq_scaleEPoly {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) p = scaleEPoly p 1 := by
  have h := zeroRunEnumerator_pow_eq_safeP_add_safeQ_add_scaleEPoly hp hp5 le_rfl; rw [pow_one] at h
  have huv := uBound_lt_vBound (by omega : 3 ≤ p); have hvw := vBound_le_wBound (by omega : 3 ≤ p)
  have hwlt := wBound_lt (by omega : 3 ≤ p)
  have hP0 : safeP p 1 = 0 := by
    rw [safeP, pow_one, ← zeroRunEnumerator_zero (fun n ↦ (tt n : ZMod p))]
    refine zeroRunEnumerator_eq_of_forall_ne_zero (Nat.zero_le _) fun k hk hk0 ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5
      (by rw [pow_one]; omega : k < p ^ 1)] at hk0
    obtain ⟨j, hj, hmem⟩ := hk0; rw [Finset.mem_Icc] at hj
    obtain rfl : j = 1 := by omega
    rw [pow_one, Nat.mod_eq_of_lt (by omega : k + 1 < p)] at hmem
    exact safe_low_notMem_forbiddenInterval (by omega) hmem
  have hQ0 : safeQ p 1 = 0 := by
    rw [safeQ, pow_one, ← zeroRunEnumerator_zero (fun k ↦ (tt (vBound p + k) : ZMod p))]
    refine zeroRunEnumerator_eq_of_forall_ne_zero (Nat.zero_le _) fun k hk hk0 ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5
      (by rw [pow_one]; omega : vBound p + k < p ^ 1)] at hk0
    obtain ⟨j, hj, hmem⟩ := hk0; rw [Finset.mem_Icc] at hj
    obtain rfl : j = 1 := by omega
    rw [pow_one, Nat.mod_eq_of_lt (by omega : vBound p + k + 1 < p)] at hmem
    exact safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega) hmem
  rw [h, hP0, hQ0, zero_add, zero_add]

private lemma zeroRunEnumerator_periodic_blocks {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} :
    ∀ c t (g : ℕ → ZMod p), t ≤ p ^ m →
      (∀ n < c * p ^ m + t, g n = 0 ↔ (tt (n % p ^ m) : ZMod p) = 0) →
      zeroRunEnumerator g (c * p ^ m + t) =
        (c : ℤ) • zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m) +
          zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) t := by
  intro c; set s := p ^ m
  have hs0 : 0 < s := pow_pos hp.pos m
  have hs_end : (tt (s - 1) : ZMod p) ≠ 0 := zmod_tt_pow_sub_one_ne_zero hp hp5 m
  induction c with
  | zero =>
    intro t g ht hg; rw [Nat.zero_mul, Nat.zero_add, Nat.cast_zero, zero_smul, zero_add]
    exact zeroRunEnumerator_congr_zero fun n hn ↦ by
      rw [hg n (by simpa using hn), Nat.mod_eq_of_lt (lt_of_lt_of_le hn ht)]
  | succ k ih =>
    intro t g ht hg
    have hs_le : s ≤ (k + 1) * s + t :=
      le_trans (Nat.le_mul_of_pos_left s (by omega)) (Nat.le_add_right _ _)
    have hg_end : g (s - 1) ≠ 0 := fun h0 ↦ by
      rw [hg (s - 1) (by omega), Nat.mod_eq_of_lt (by omega : s - 1 < s)] at h0; exact hs_end h0
    rw [show (k + 1) * s + t = s + (k * s + t) by ring,
      zeroRunEnumerator_add_of_sep (Or.inr (Or.inl hg_end))]
    have hfirst : zeroRunEnumerator g s = zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) s :=
      zeroRunEnumerator_congr_zero fun n hn ↦ by
        rw [hg n (lt_of_lt_of_le hn hs_le), Nat.mod_eq_of_lt hn]
    have hrest := ih t (fun n ↦ g (s + n)) ht fun n hn ↦ by
      rw [hg (s + n) (by linarith), Nat.add_comm s n, Nat.add_mod_right]
    rw [hfirst, hrest, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel

private lemma zeroRunEnumerator_tail_block {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ}
    (hm : 1 ≤ m) :
    zeroRunEnumerator (fun n ↦ (tt (vBound (p ^ m) + n) : ZMod p)) (p ^ m - vBound (p ^ m)) =
      safeQ p m + Polynomial.X ^ runLenB (p ^ m) := by
  set s := p ^ m; have hs5 : 5 ≤ s := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hvw := vBound_le_wBound (by omega : 3 ≤ s); have hwlt := wBound_lt (by omega : 3 ≤ s)
  have hw2 := wBound_le_sub_two hs5; have hw3 := three_le_wBound hs5
  rw [show s - vBound s = (wBound s - vBound s) + (s - wBound s) by omega,
    zeroRunEnumerator_add_of_sep (M := wBound s - vBound s)]
  · rw [safeQ]; congr 1
    rw [show s - wBound s = (s - wBound s - 1) + 1 by omega, zeroRunEnumerator_succ_of_ne_zero]
    · rw [zeroRunEnumerator_of_all_zeros, ite_eq_right (by omega),
        ← Polynomial.X_pow_eq_monomial, runLenB_def]
      intro k hk
      have hlt_s : vBound s + (wBound s - vBound s + k) < s := by omega
      have hlt_s1 : vBound s + (wBound s - vBound s + k) + 1 < s := by omega
      rw [zmod_tt_eq_zero_iff_exists_mem_Icc_of_lt_pow hp hp5 (hlt_s : _ < p ^ m)]
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
      rw [Nat.mod_eq_of_lt (hlt_s1 : _ < p ^ m), mem_forbiddenInterval_iff_bounds]
      have hws : wBound (p ^ m) = wBound s := rfl
      have hps : p ^ m - 1 = s - 1 := rfl
      exact Or.inr ⟨by rw [hws]; omega, by rw [hps]; omega⟩
    · have heq : vBound s + (wBound s - vBound s + (s - wBound s - 1)) = s - 1 := by omega
      simpa [heq] using zmod_tt_pow_sub_one_ne_zero hp hp5 m
  · by_cases hvw_eq : vBound s = wBound s
    · left; omega
    · right; left
      have heq : vBound s + (wBound s - vBound s - 1) = wBound s - 1 := by omega
      simpa [heq] using zmod_tt_ne_zero_of_mem_boundary hp hp5 m (by omega) (by simp [s])

private lemma safeP_periodic_split {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ}
    {c t : ℕ} (ht : t ≤ p ^ m) (hu : uBound (p ^ (m + 1)) = c * p ^ m + t) :
    safeP p (m + 1) = (c : ℤ) • zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m) +
        zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) t := by
  have hq5 : 5 ≤ p ^ (m + 1) := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hlt_q : uBound (p ^ (m + 1)) < p ^ (m + 1) := lt_trans (uBound_lt_vBound (by omega))
    (lt_of_le_of_lt (vBound_le_wBound (by omega)) (wBound_lt (by omega)))
  rw [safeP, hu]; refine zeroRunEnumerator_periodic_blocks hp hp5 c t _ ht fun n hn ↦ ?_
  rw [zmod_tt_eq_zero_iff_of_lt_pow_succ hp hp5 (lt_trans hn (hu ▸ hlt_q))]
  simp [safe_low_notMem_forbiddenInterval (by omega : n + 1 ≤ uBound (p ^ (m + 1)))]

private lemma safeQ_periodic_split {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    {d e t : ℕ} (hde : d < e) (ht : t ≤ p ^ m)
    (hv : vBound (p ^ (m + 1)) = d * p ^ m + vBound (p ^ m))
    (hw : wBound (p ^ (m + 1)) = e * p ^ m + t) :
    safeQ p (m + 1) = safeQ p m + Polynomial.X ^ runLenB (p ^ m) +
      ((e - d - 1 : ℕ) : ℤ) • zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m) +
      zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) t := by
  set s := p ^ m; let f : ℕ → ZMod p := fun n ↦ (tt n : ZMod p)
  have hs5 : 5 ≤ s := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hq5 : 5 ≤ p ^ (m + 1) := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hv_lt_s : vBound s < s :=
    lt_of_le_of_lt (vBound_le_wBound (by omega : 3 ≤ s)) (wBound_lt (by omega : 3 ≤ s))
  have hw_lt_q : wBound (p ^ (m + 1)) < p ^ (m + 1) := wBound_lt (by omega)
  have hper : ∀ n < p ^ (m + 1),
      f n = 0 ↔ f (n % s) = 0 ∨ n + 1 ∈ forbiddenInterval (p ^ (m + 1)) :=
    fun n hn ↦ zmod_tt_eq_zero_iff_of_lt_pow_succ hp hp5 hn
  have hds_add : (d + 1) * s = d * s + s := by ring
  have hed : (e - d - 1) * s + d * s + s = e * s := by
    calc (e - d - 1) * s + d * s + s = ((e - d - 1) + d + 1) * s := by ring
      _ = e * s := by rw [show (e - d - 1) + d + 1 = e by omega]
  have hds_le : d * s + s ≤ e * s := by nlinarith
  have hwv : wBound (p ^ (m + 1)) - vBound (p ^ (m + 1)) =
      (s - vBound s) + ((e - d - 1) * s + t) := by rw [hw, hv]; omega
  rw [safeQ, hwv, zeroRunEnumerator_add_of_sep (M := s - vBound s)]
  · have hhead : zeroRunEnumerator (fun n ↦ f (vBound (p ^ (m + 1)) + n)) (s - vBound s) =
        safeQ p m + Polynomial.X ^ runLenB s := by
      rw [← zeroRunEnumerator_tail_block hp hp5 hm]
      refine zeroRunEnumerator_congr_zero fun n hn ↦ ?_
      have hvn : vBound s + n < s := by omega
      have hvn_lt_w : vBound (p ^ (m + 1)) + n < wBound (p ^ (m + 1)) := by rw [hv, hw]; linarith
      rw [hper _ (lt_trans hvn_lt_w hw_lt_q)]
      have hsafe : vBound (p ^ (m + 1)) + n + 1 ∉ forbiddenInterval (p ^ (m + 1)) :=
        safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega)
      simp only [hsafe, or_false]; rw [hv, Nat.add_assoc, Nat.add_comm (d * s),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have htail : zeroRunEnumerator (fun n ↦ f (vBound (p ^ (m + 1)) + (s - vBound s + n)))
        ((e - d - 1) * s + t) =
        ((e - d - 1 : ℕ) : ℤ) • zeroRunEnumerator f s + zeroRunEnumerator f t := by
      refine zeroRunEnumerator_periodic_blocks hp hp5 (e - d - 1) t _ ht fun n hn ↦ ?_
      have hsum_e : (e - d - 1) * s + d * s + s + t = e * s + t := by linarith [hed]
      have hvn_lt_w : vBound (p ^ (m + 1)) + (s - vBound s + n) < wBound (p ^ (m + 1)) := by
        have hn' : n < (e - d - 1) * s + t := hn
        have hsub : vBound s + (s - vBound s) = s := by omega
        rw [hv, hw]; linarith
      rw [hper _ (lt_trans hvn_lt_w hw_lt_q)]
      have hsafe : vBound (p ^ (m + 1)) + (s - vBound s + n) + 1 ∉
          forbiddenInterval (p ^ (m + 1)) :=
        safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega)
      simp only [hsafe, or_false]; rw [show vBound (p ^ (m + 1)) + (s - vBound s + n) =
        n + (d + 1) * s by rw [hv, hds_add]; omega, Nat.add_mul_mod_self_right]
    rw [hhead, htail]; ring
  · right; left
    have hlt_w : vBound (p ^ (m + 1)) + (s - vBound s - 1) < wBound (p ^ (m + 1)) := by
      have hvs : vBound s + (s - vBound s - 1) < s := by omega
      rw [hv, hw]; linarith
    have hsafe :
        vBound (p ^ (m + 1)) + (s - vBound s - 1) + 1 ∉ forbiddenInterval (p ^ (m + 1)) :=
      safe_middle_notMem_forbiddenInterval (by omega) (by omega) (by omega)
    have hmod : (vBound (p ^ (m + 1)) + (s - vBound s - 1)) % s = s - 1 := by
      rw [hv, show d * s + vBound s + (s - vBound s - 1) = (s - 1) + d * s by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    intro h0; have h0' := ((hper _ (lt_trans hlt_w hw_lt_q)).mp h0).resolve_right hsafe
    rw [hmod] at h0'; exact zmod_tt_pow_sub_one_ne_zero hp hp5 m h0'

private lemma combine_pq_step {Z P Q E E' : Polynomial ℤ} {a k b : ℤ}
    (hPQ : P + Q = Z - E) (hk : a + k + 2 = b) :
    a • Z + P + Q + (k • Z + P + Q + E) + E' = b • Z + E' - E := by
  have h2pq : P + Q + (P + Q) = (2 : ℤ) • (P + Q) := (two_smul ℤ _).symm
  have h1 : a • Z + P + Q + (k • Z + P + Q + E) + E' =
      (a • Z + k • Z + (2 : ℤ) • (Z - E)) + E + E' := by rw [← hPQ, ← h2pq]; abel
  rw [h1, smul_sub, two_smul, ← hk, add_smul, add_smul, two_smul]; abel

/-- Linear recurrence for `zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ (m + 1))`. -/
theorem zeroRunEnumerator_prime_pow_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ (m + 1)) =
      (((p + 1) / 2 : ℕ) : ℤ) • zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m) +
        scaleEPoly p (m + 1) - scaleEPoly p m := by
  let f : ℕ → ZMod p := fun n ↦ (tt n : ZMod p)
  set s := p ^ m; have hq_eq : p ^ (m + 1) = p * s := _root_.pow_succ' p m
  have hs5 : 5 ≤ s := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hu_le_s : uBound s ≤ s := by rw [uBound_def]; omega
  have hw_le_s : wBound s ≤ s := (wBound_lt (by omega : 3 ≤ s)).le
  have hp_odd : Odd p := odd_prime_ge_five hp hp5
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have h3 : p % 3 ≠ 0 := prime_mod_three_ne_zero hp hp5
  have hZ_m := zeroRunEnumerator_pow_eq_safeP_add_safeQ_add_scaleEPoly hp hp5 hm
  have hZ_m1 :=
    zeroRunEnumerator_pow_eq_safeP_add_safeQ_add_scaleEPoly hp hp5 (by omega : 1 ≤ m + 1)
  have hPQ_sum : safeP p m + safeQ p m = zeroRunEnumerator f s - scaleEPoly p m := by
    rw [hZ_m]; ring
  have hsp : zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (uBound s) = safeP p m := rfl
  rw [hZ_m1]; rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with hp6 | hp6
  · set k := (p - 7) / 6
    have hu_q : uBound (p ^ (m + 1)) = (2 * k + 2) * s + uBound s := by
      rw [hq_eq, uBound_mul_mod_three_eq_one (by omega), show p / 3 = 2 * k + 2 by omega]
    have hv_q : vBound (p ^ (m + 1)) = (3 * k + 3) * s + vBound s := by
      rw [hq_eq, vBound_mul_odd hp_odd, show p / 2 = 3 * k + 3 by omega]
    have hw_q : wBound (p ^ (m + 1)) = (4 * k + 4) * s + wBound s := by
      rw [hq_eq, wBound_mul_mod_three_eq_one (by omega), show p / 3 = 2 * k + 2 by omega]; ring
    rw [safeP_periodic_split hp hp5 hu_le_s hu_q, safeQ_periodic_split hp hp5 hm (d := 3 * k + 3)
      (e := 4 * k + 4) (by omega) hw_le_s hv_q hw_q, zeroRunEnumerator_wBound_eq hp hp5 hm,
      show 4 * k + 4 - (3 * k + 3) - 1 = k by omega, show (p + 1) / 2 = 3 * k + 4 by omega]
    have hcomb := combine_pq_step (E' := scaleEPoly p (m + 1)) hPQ_sum
      (by omega : ((2 * k + 2 : ℕ) : ℤ) + (k : ℤ) + 2 = ((3 * k + 4 : ℕ) : ℤ))
    change _ = _ + scaleEPoly p (m + 1) - scaleEPoly p m
    rw [scaleEPoly_def p m] at hcomb ⊢; rw [← hcomb, hsp]; abel
  · set k := p / 6
    have hu_q : uBound (p ^ (m + 1)) = (2 * k + 1) * s + wBound s := by
      rw [hq_eq, uBound_mul_mod_three_eq_two (by omega), show p / 3 = 2 * k + 1 by omega]
    have hv_q : vBound (p ^ (m + 1)) = (3 * k + 2) * s + vBound s := by
      rw [hq_eq, vBound_mul_odd hp_odd, show p / 2 = 3 * k + 2 by omega]
    have hw_q : wBound (p ^ (m + 1)) = (4 * k + 3) * s + uBound s := by
      rw [hq_eq, wBound_mul_mod_three_eq_two (by omega), show p / 3 = 2 * k + 1 by omega]; ring
    rw [safeP_periodic_split hp hp5 hw_le_s hu_q, safeQ_periodic_split hp hp5 hm (d := 3 * k + 2)
      (e := 4 * k + 3) (by omega) hu_le_s hv_q hw_q, zeroRunEnumerator_wBound_eq hp hp5 hm,
      show 4 * k + 3 - (3 * k + 2) - 1 = k by omega, show (p + 1) / 2 = 3 * k + 3 by omega]
    have hcomb := combine_pq_step (E' := scaleEPoly p (m + 1)) hPQ_sum
      (by omega : ((2 * k + 1 : ℕ) : ℤ) + (k : ℤ) + 2 = ((3 * k + 3 : ℕ) : ℤ))
    change _ = _ + scaleEPoly p (m + 1) - scaleEPoly p m
    rw [scaleEPoly_def p m] at hcomb ⊢; rw [← hcomb, hsp]; abel

/-- Explicit zero-run enumerator formula `Z_{p, m}(y)` for prime `p ≥ 5` and `m ≥ 1`. -/
theorem zeroRunEnumerator_prime_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m) =
      scaleEPoly p m + (((p - 1) / 2 : ℕ) : ℤ) * ∑ j ∈ Finset.Ico 1 m,
          Polynomial.C ((((p + 1) / 2 : ℕ) : ℤ) ^ (m - j - 1)) * scaleEPoly p j := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (odd_prime_ge_five hp hp5)
  set r : ℤ := (((p + 1) / 2 : ℕ) : ℤ)
  have hr_sub : ((((p - 1) / 2 : ℕ) : ℤ)) = r - 1 := by dsimp [r]; omega
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [zeroRunEnumerator_prime_eq_scaleEPoly hp hp5]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [zeroRunEnumerator_prime_pow_succ hp hp5 hk1, ih hk1]
      have hcast_eq : ((((p - 1) / 2 : ℕ) : ℤ) : Polynomial ℤ) = Polynomial.C (r - 1) := by
        simp [hr_sub]
      have hsum_succ :
          ∑ j ∈ Finset.Ico 1 (k + 1), Polynomial.C (r ^ (k + 1 - j - 1)) * scaleEPoly p j =
            scaleEPoly p k + Polynomial.C r *
              ∑ j ∈ Finset.Ico 1 k, Polynomial.C (r ^ (k - j - 1)) * scaleEPoly p j := by
        rw [Finset.sum_Ico_succ_top hk1, add_comm]; congr 1
        · simp
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [show k + 1 - j - 1 = (k - j - 1) + 1 by omega, _root_.pow_succ', map_mul, mul_assoc]
      rw [Polynomial.smul_eq_C_mul r, hcast_eq, hsum_succ]
      have hCr : Polynomial.C r - 1 = Polynomial.C (r - 1) := by rw [map_sub, map_one]
      have hmul_c : Polynomial.C r * Polynomial.C (r - 1) = Polynomial.C (r - 1) * Polynomial.C r :=
        mul_comm _ _
      calc Polynomial.C r * (scaleEPoly p k + Polynomial.C (r - 1) *
              ∑ j ∈ Finset.Ico 1 k, Polynomial.C (r ^ (k - j - 1)) * scaleEPoly p j) +
            scaleEPoly p (k + 1) - scaleEPoly p k
        _ = scaleEPoly p (k + 1) + (Polynomial.C r - 1) * scaleEPoly p k +
            (Polynomial.C r * Polynomial.C (r - 1)) *
              ∑ j ∈ Finset.Ico 1 k, Polynomial.C (r ^ (k - j - 1)) * scaleEPoly p j := by ring
        _ = scaleEPoly p (k + 1) + Polynomial.C (r - 1) * (scaleEPoly p k + Polynomial.C r *
              ∑ j ∈ Finset.Ico 1 k, Polynomial.C (r ^ (k - j - 1)) * scaleEPoly p j) := by
            rw [hCr, hmul_c]; ring

/-- Scalar-multiplication variant of `zeroRunEnumerator_prime_pow`. -/
theorem zeroRunEnumerator_prime_pow_smul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m) =
      scaleEPoly p m + (((p - 1) / 2 : ℕ) : ℤ) • ∑ j ∈ Finset.Ico 1 m,
          (((p + 1) / 2 : ℕ) : ℤ) ^ (m - j - 1) • scaleEPoly p j := by
  rw [zeroRunEnumerator_prime_pow hp hp5 hm, ← Polynomial.C_eq_intCast, ← Polynomial.smul_eq_C_mul]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.smul_eq_C_mul]

/-! ### Benchmark Examples -/

example : zeroRunEnumerator (fun n ↦ (tt n : ZMod 7)) (7 ^ 3) = 24 * Polynomial.X +
    3 * Polynomial.X ^ 8 + 3 * Polynomial.X ^ 15 + Polynomial.X ^ 57 + Polynomial.X ^ 113 := by
  rw [zeroRunEnumerator_prime_pow (by decide) (by decide) (by decide),
    show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
    scaleEPoly_eq_mod_six (by decide) (by decide) (by decide),
    scaleEPoly_eq_mod_six (by decide) (by decide) (by decide),
    scaleEPoly_eq_mod_six (by decide) (by decide) (by decide)]
  norm_num; ring

example : zeroRunEnumerator (fun n ↦ (tt n : ZMod 5)) (5 ^ 3) = 6 * Polynomial.X +
    2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 7 + Polynomial.X ^ 20 + Polynomial.X ^ 41 := by
  rw [zeroRunEnumerator_prime_pow (by decide) (by decide) (by decide),
    show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
    scaleEPoly_eq_mod_six (by decide) (by decide) (by decide),
    scaleEPoly_eq_mod_six (by decide) (by decide) (by decide),
    scaleEPoly_eq_mod_six (by decide) (by decide) (by decide)]
  norm_num; ring

end Papers.arxiv_2609_25742
