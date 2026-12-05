module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.OddPartitionBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Forcing of Missing Template Edges Around Bad Edges

This module formalizes Claim 4.14 from Section 4.3 of Chen–Hou–Liu–
Zhang–Zhao (`arXiv:2606.22828`) under standard Lean axioms, showing that any bad edge forces
large missing-template codegree on an adjacent pair or triple:

1. **Same-part local forcing**: `local_forcing_same`.
2. **Crossing local forcing**: `local_forcing_cross`.

## Main declarations

- `Papers.arxiv_2606_22828.local_forcing_same`
- `Papers.arxiv_2606_22828.local_forcing_cross`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{clm:local-forcing}`: `local_forcing_same`.
- `\label{clm:local-forcing}`: `local_forcing_cross`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Local forcing patterns and Claim 4.14 -/

private def sigma1 (t : ℕ) : Bool :=
  if t < 4 then false else decide (t % 4 = 0)

private def sigma2 (t : ℕ) : Bool :=
  if t < 2 then decide (t = 1) else decide (t % 4 ≠ 2)

private def sigma3 (t : ℕ) : Bool :=
  if t < 2 then false else if t < 4 then true else decide (t % 4 = 0)

private lemma cyclicArcFinset_four_eq_set {m : ℕ} (hm : 6 ≤ m) (j : Fin m) :
    cyclicArcFinset m 4 j = {j, ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩,
      ⟨(j.1 + 2) % m, Nat.mod_lt _ (by omega)⟩,
      ⟨(j.1 + 3) % m, Nat.mod_lt _ (by omega)⟩} := by
  ext x; rw [mem_cyclicArcFinset_iff]; simp only [mem_insert, mem_singleton, Fin.ext_iff]
  constructor
  · rintro ⟨d, hd, hxd⟩
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa [add_zero, Nat.mod_eq_of_lt j.2] using hxd.symm)
    · exact Or.inr (Or.inl hxd.symm)
    · exact Or.inr (Or.inr (Or.inl hxd.symm))
    · exact Or.inr (Or.inr (Or.inr hxd.symm))
  · rintro (h | h | h | h) <;>
      [exact ⟨0, by omega, by rw [h, add_zero, Nat.mod_eq_of_lt j.2]⟩;
       exact ⟨1, by omega, h.symm⟩; exact ⟨2, by omega, h.symm⟩; exact ⟨3, by omega, h.symm⟩]

private lemma odd_filter_false_cyclicArc {m : ℕ} (hm : 6 ≤ m) (p : ℕ → Bool) (j : Fin m)
    (hodd : Odd ((if p j.1 = false then 1 else 0) +
      (if p ((j.1 + 1) % m) = false then 1 else 0) +
      (if p ((j.1 + 2) % m) = false then 1 else 0) +
      (if p ((j.1 + 3) % m) = false then 1 else 0))) :
    Odd #((cyclicArcFinset m 4 j).filter fun t : Fin m ↦ p t.1 = false) := by
  let t₀ : Fin m := j
  let t₁ : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let t₂ : Fin m := ⟨(j.1 + 2) % m, Nat.mod_lt _ (by omega)⟩
  let t₃ : Fin m := ⟨(j.1 + 3) % m, Nat.mod_lt _ (by omega)⟩
  have hne : ∀ a b : ℕ, a < b → b < 4 → (j.1 + a) % m ≠ (j.1 + b) % m := fun a b hab hb4 h ↦ by
    have hj := j.2
    rcases lt_or_ge (j.1 + a) m with ha | ha <;> rcases lt_or_ge (j.1 + b) m with hb | hb
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at h; omega
    · omega
    · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h; omega
  have h01 : t₀ ≠ t₁ := Fin.ext_iff.not.mpr (by
    have h := hne 0 1 (by omega) (by omega); rwa [add_zero, Nat.mod_eq_of_lt j.2] at h)
  have h02 : t₀ ≠ t₂ := Fin.ext_iff.not.mpr (by
    have h := hne 0 2 (by omega) (by omega); rwa [add_zero, Nat.mod_eq_of_lt j.2] at h)
  have h03 : t₀ ≠ t₃ := Fin.ext_iff.not.mpr (by
    have h := hne 0 3 (by omega) (by omega); rwa [add_zero, Nat.mod_eq_of_lt j.2] at h)
  have h12 : t₁ ≠ t₂ := Fin.ext_iff.not.mpr (hne 1 2 (by omega) (by omega))
  have h13 : t₁ ≠ t₃ := Fin.ext_iff.not.mpr (hne 1 3 (by omega) (by omega))
  have h23 : t₂ ≠ t₃ := Fin.ext_iff.not.mpr (hne 2 3 (by omega) (by omega))
  have hcard : #((cyclicArcFinset m 4 j).filter fun t : Fin m ↦ p t.1 = false) =
      (if p t₀.1 = false then 1 else 0) + (if p t₁.1 = false then 1 else 0) +
      (if p t₂.1 = false then 1 else 0) + (if p t₃.1 = false then 1 else 0) := by
    rw [cyclicArcFinset_four_eq_set hm j, Finset.card_filter]
    change ∑ x ∈ {t₀, t₁, t₂, t₃}, (if p x.1 = false then 1 else 0) = _
    rw [sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]),
      sum_insert (by simp [h23]), sum_singleton]
    ring
  rwa [hcard]

private lemma odd_count_mod4_eq {j : ℕ} (r : ℕ) (hr : r < 4) :
    (if decide (j % 4 = r) = false then 1 else 0) +
      (if decide ((j + 1) % 4 = r) = false then 1 else 0) +
      (if decide ((j + 2) % 4 = r) = false then 1 else 0) +
      (if decide ((j + 3) % 4 = r) = false then 1 else 0) = 3 := by
  have hj4 : j % 4 < 4 := Nat.mod_lt j (by decide)
  rw [Nat.add_mod j 1 4, Nat.add_mod j 2 4, Nat.add_mod j 3 4]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h <;>
    rw [h] <;> rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
    decide

private lemma count_mod4_ne_two {j : ℕ} :
    (if decide (j % 4 ≠ 2) = false then 1 else 0) +
      (if decide ((j + 1) % 4 ≠ 2) = false then 1 else 0) +
      (if decide ((j + 2) % 4 ≠ 2) = false then 1 else 0) +
      (if decide ((j + 3) % 4 ≠ 2) = false then 1 else 0) = 1 := by
  have hj4 : j % 4 < 4 := Nat.mod_lt j (by decide)
  rw [Nat.add_mod j 1 4, Nat.add_mod j 2 4, Nat.add_mod j 3 4]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h <;>
    rw [h] <;> decide

private lemma sigma1_ge_four {t : ℕ} (ht : 4 ≤ t) : sigma1 t = decide (t % 4 = 0) :=
  ite_eq_right_iff.mpr fun _ ↦ by omega

private lemma sigma2_ge_two {t : ℕ} (ht : 2 ≤ t) : sigma2 t = decide (t % 4 ≠ 2) :=
  ite_eq_right_iff.mpr fun _ ↦ by omega

private lemma sigma3_ge_four {t : ℕ} (ht : 4 ≤ t) : sigma3 t = decide (t % 4 = 0) := by
  dsimp only [sigma3]
  rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma odd_ite_four_eq_of {p : ℕ → Bool} {m : ℕ} (j : Fin m)
    {a b c d : Bool} (h0 : p j.1 = a) (h1 : p ((j.1 + 1) % m) = b)
    (h2 : p ((j.1 + 2) % m) = c) (h3 : p ((j.1 + 3) % m) = d)
    (hodd : Odd ((if a = false then 1 else 0) + (if b = false then 1 else 0) +
      (if c = false then 1 else 0) + (if d = false then 1 else 0))) :
    Odd ((if p j.1 = false then 1 else 0) + (if p ((j.1 + 1) % m) = false then 1 else 0) +
      (if p ((j.1 + 2) % m) = false then 1 else 0) +
      (if p ((j.1 + 3) % m) = false then 1 else 0)) := by
  rw [h0, h1, h2, h3]; exact hodd

private lemma mod_wrap_zero {m a : ℕ} (h : a = m) : a % m = 0 := by rw [h, Nat.mod_self]

private lemma mod_wrap_small {m r a : ℕ} (hr : r < m) (h : a = r + m) : a % m = r := by
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma sigma1_four_k_sub_one {k : ℕ} (hk : 1 ≤ k) : sigma1 (4 * k - 1) = false := by
  dsimp only [sigma1]; split_ifs <;> [rfl; (rw [decide_eq_false_iff_not]; omega)]

private lemma sigma1_four_k {k : ℕ} (hk : 1 ≤ k) : sigma1 (4 * k) = true := by
  rw [sigma1_ge_four (by omega), decide_eq_true_eq]; omega

private lemma sigma1_four_k_add_one {k : ℕ} (hk : 1 ≤ k) : sigma1 (4 * k + 1) = false := by
  rw [sigma1_ge_four (by omega), decide_eq_false_iff_not]; omega

private lemma sigma2_four_k_sub_one {k : ℕ} (hk : 1 ≤ k) : sigma2 (4 * k - 1) = true := by
  rw [sigma2_ge_two (by omega), decide_eq_true_eq]; omega

private lemma sigma2_four_k {k : ℕ} (hk : 1 ≤ k) : sigma2 (4 * k) = true := by
  rw [sigma2_ge_two (by omega), decide_eq_true_eq]; omega

private lemma sigma2_four_k_add_one {k : ℕ} (hk : 1 ≤ k) : sigma2 (4 * k + 1) = true := by
  rw [sigma2_ge_two (by omega), decide_eq_true_eq]; omega

private lemma sigma3_four_k_sub_one {k : ℕ} (hk : 2 ≤ k) : sigma3 (4 * k - 1) = false := by
  rw [sigma3_ge_four (by omega), decide_eq_false_iff_not]; omega

private lemma sigma3_four_k {k : ℕ} (hk : 1 ≤ k) : sigma3 (4 * k) = true := by
  rw [sigma3_ge_four (by omega), decide_eq_true_eq]; omega

private lemma sigma3_four_k_add_one {k : ℕ} (hk : 1 ≤ k) : sigma3 (4 * k + 1) = false := by
  rw [sigma3_ge_four (by omega), decide_eq_false_iff_not]; omega

private lemma sigma1_arc_odd {k : ℕ} (hk : 1 ≤ k) {j : Fin (4 * k + 2)}
    (hj0 : j.1 ≠ 0) (hjlast : j.1 ≠ 4 * k + 1) :
    Odd #((cyclicArcFinset (4 * k + 2) 4 j).filter fun t : Fin (4 * k + 2) ↦
      sigma1 t.1 = false) := by
  refine odd_filter_false_cyclicArc (m := 4 * k + 2) (by omega) sigma1 j ?_
  have hj_lt : j.1 < 4 * k + 2 := j.2
  by_cases hj4 : j.1 + 4 ≤ 4 * k + 2
  · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < 4 * k + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 2 < 4 * k + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 3 < 4 * k + 2)]
    rcases (by omega : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ 4 ≤ j.1) with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [sigma1_ge_four h, sigma1_ge_four (by omega : 4 ≤ j.1 + 1),
        sigma1_ge_four (by omega : 4 ≤ j.1 + 2), sigma1_ge_four (by omega : 4 ≤ j.1 + 3),
        odd_count_mod4_eq 0 (by decide)]; decide
  · rcases (by omega : j.1 = 4 * k - 1 ∨ j.1 = 4 * k) with h | h
    · refine odd_ite_four_eq_of j (a := false) (b := true) (c := false) (d := false) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma1_four_k_sub_one hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), show 4 * k - 1 + 1 = 4 * k by omega,
          sigma1_four_k hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), show 4 * k - 1 + 2 = 4 * k + 1 by omega,
          sigma1_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
    · refine odd_ite_four_eq_of j (a := true) (b := false) (c := false) (d := false) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma1_four_k hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), sigma1_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
      · rw [h, mod_wrap_small (r := 1) (by omega) (by omega)]; decide

private lemma sigma2_arc_odd {k : ℕ} (hk : 1 ≤ k) {j : Fin (4 * k + 2)}
    (hj0 : j.1 ≠ 0) (hjlast : j.1 ≠ 4 * k + 1) :
    Odd #((cyclicArcFinset (4 * k + 2) 4 j).filter fun t : Fin (4 * k + 2) ↦
      sigma2 t.1 = false) := by
  refine odd_filter_false_cyclicArc (m := 4 * k + 2) (by omega) sigma2 j ?_
  have hj_lt : j.1 < 4 * k + 2 := j.2
  by_cases hj4 : j.1 + 4 ≤ 4 * k + 2
  · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < 4 * k + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 2 < 4 * k + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 3 < 4 * k + 2)]
    rcases (by omega : j.1 = 1 ∨ 2 ≤ j.1) with h | h
    · rw [h]; decide
    · rw [sigma2_ge_two h, sigma2_ge_two (by omega : 2 ≤ j.1 + 1),
        sigma2_ge_two (by omega : 2 ≤ j.1 + 2), sigma2_ge_two (by omega : 2 ≤ j.1 + 3),
        count_mod4_ne_two]; decide
  · rcases (by omega : j.1 = 4 * k - 1 ∨ j.1 = 4 * k) with h | h
    · refine odd_ite_four_eq_of j (a := true) (b := true) (c := true) (d := false) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma2_four_k_sub_one hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), show 4 * k - 1 + 1 = 4 * k by omega,
          sigma2_four_k hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), show 4 * k - 1 + 2 = 4 * k + 1 by omega,
          sigma2_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
    · refine odd_ite_four_eq_of j (a := true) (b := true) (c := false) (d := true) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma2_four_k hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), sigma2_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
      · rw [h, mod_wrap_small (r := 1) (by omega) (by omega)]; decide

private lemma sigma3_arc_odd {k : ℕ} (hk : 1 ≤ k) {j : Fin (4 * k + 2)}
    (hj0 : j.1 ≠ 0) (hj3 : j.1 ≠ 3) :
    Odd #((cyclicArcFinset (4 * k + 2) 4 j).filter fun t : Fin (4 * k + 2) ↦
      sigma3 t.1 = false) := by
  refine odd_filter_false_cyclicArc (m := 4 * k + 2) (by omega) sigma3 j ?_
  have hj_lt : j.1 < 4 * k + 2 := j.2
  by_cases hj4 : j.1 + 4 ≤ 4 * k + 2
  · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < 4 * k + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 2 < 4 * k + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 3 < 4 * k + 2)]
    rcases (by omega : j.1 = 1 ∨ j.1 = 2 ∨ 4 ≤ j.1) with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [sigma3_ge_four h, sigma3_ge_four (by omega : 4 ≤ j.1 + 1),
        sigma3_ge_four (by omega : 4 ≤ j.1 + 2), sigma3_ge_four (by omega : 4 ≤ j.1 + 3),
        odd_count_mod4_eq 0 (by decide)]; decide
  · rcases (by omega : j.1 = 4 * k - 1 ∨ j.1 = 4 * k ∨ j.1 = 4 * k + 1) with h | h | h
    · have hk2 : 2 ≤ k := by by_contra hlt; exact hj3 (by omega)
      refine odd_ite_four_eq_of j (a := false) (b := true) (c := false) (d := false) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma3_four_k_sub_one hk2]
      · rw [h, Nat.mod_eq_of_lt (by omega), show 4 * k - 1 + 1 = 4 * k by omega,
          sigma3_four_k hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), show 4 * k - 1 + 2 = 4 * k + 1 by omega,
          sigma3_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
    · refine odd_ite_four_eq_of j (a := true) (b := false) (c := false) (d := false) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma3_four_k hk]
      · rw [h, Nat.mod_eq_of_lt (by omega), sigma3_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
      · rw [h, mod_wrap_small (r := 1) (by omega) (by omega)]; decide
    · refine odd_ite_four_eq_of j (a := false) (b := false) (c := false) (d := true) ?_ ?_ ?_ ?_
        (by decide)
      · rw [h, sigma3_four_k_add_one hk]
      · rw [h, mod_wrap_zero (by omega)]; decide
      · rw [h, mod_wrap_small (r := 1) (by omega) (by omega)]; decide
      · rw [h, mod_wrap_small (r := 2) (by omega) (by omega)]; decide

private def initAnchors (m : ℕ) (hm : 6 ≤ m) : Finset (Fin m) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}

private lemma card_initAnchors (m : ℕ) (hm : 6 ≤ m) : #(initAnchors m hm) = 4 := by
  dsimp only [initAnchors]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
    simp [Fin.ext_iff]

private def badArcSet {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S₀ : Finset (Fin m)) (f₀ : Fin m → V) (ℳ : Finset (Finset V)) (j : Fin m) :
    Finset (Fin m → V) :=
  univ.filter fun f : Fin m → V ↦
    Function.Injective f ∧ (∀ t ∈ S₀, f t = f₀ t) ∧ (cyclicArcFinset m 4 j).image f ∈ ℳ

private lemma card_badArcSet_le_of_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 6 ≤ m) {S₀ : Finset (Fin m)} (hS₀ : #S₀ = 4)
    {f₀ : Fin m → V} (hinj₀ : Set.InjOn f₀ S₀)
    {ℳ : Finset (Finset V)} (hℳ : ∀ E ∈ ℳ, #E = 4) (j : Fin m)
    {I₀ : Finset (Fin m)} (hI₀ : cyclicArcFinset m 4 j ∩ S₀ = I₀) :
    #(badArcSet S₀ f₀ ℳ j) ≤
      setCodegree ℳ (I₀.image f₀) * (4 - #I₀).factorial *
        (Fintype.card V) ^ (m - (8 - #I₀)) := by
  have hA := card_cyclicArcFinset (by omega : 4 ≤ m) j
  have h1 := card_sdiff_add_card_inter (cyclicArcFinset m 4 j) S₀
  have h2 := card_union_add_card_inter S₀ (cyclicArcFinset m 4 j)
  rw [inter_comm] at h2
  rw [hI₀, hA] at h1 h2
  rw [hS₀] at h2
  have hbound := card_inj_ext_arc_mem_le ℳ hℳ S₀ f₀ hinj₀ (cyclicArcFinset m 4 j) hA
  rwa [hI₀, show #(cyclicArcFinset m 4 j \ S₀) = 4 - #I₀ by omega,
    show #(S₀ ∪ cyclicArcFinset m 4 j) = 8 - #I₀ by omega] at hbound

private lemma mem_cyclicArcFinset_four_val {m : ℕ} (hm : 6 ≤ m) {j x : Fin m} :
    x ∈ cyclicArcFinset m 4 j ↔
      x.1 = j.1 ∨ x.1 = (j.1 + 1) % m ∨ x.1 = (j.1 + 2) % m ∨ x.1 = (j.1 + 3) % m := by
  rw [cyclicArcFinset_four_eq_set hm j]
  simp only [mem_insert, mem_singleton, Fin.ext_iff]

private lemma arc_inter_init_one {m : ℕ} (hm : 6 ≤ m) {j : Fin m} (hj : j.1 = 1) :
    cyclicArcFinset m 4 j ∩ initAnchors m hm =
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val hm]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj, Nat.mod_eq_of_lt (by omega : 2 < m), Nat.mod_eq_of_lt (by omega : 3 < m),
    Nat.mod_eq_of_lt (by omega : 4 < m)]
  omega

private lemma arc_inter_init_two {m : ℕ} (hm : 6 ≤ m) {j : Fin m} (hj : j.1 = 2) :
    cyclicArcFinset m 4 j ∩ initAnchors m hm = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val hm]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj, Nat.mod_eq_of_lt (by omega : 3 < m), Nat.mod_eq_of_lt (by omega : 4 < m),
    Nat.mod_eq_of_lt (by omega : 5 < m)]
  omega

private lemma arc_inter_init_three_six {j : Fin 6} (hj : j.1 = 3) :
    cyclicArcFinset 6 4 j ∩ initAnchors 6 (by decide) =
      {⟨0, by decide⟩, ⟨3, by decide⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val (by decide)]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj]; omega

private lemma arc_inter_init_three_ge {m : ℕ} (hm : 10 ≤ m) {j : Fin m} (hj : j.1 = 3) :
    cyclicArcFinset m 4 j ∩ initAnchors m (by omega) = {⟨3, by omega⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val (by omega)]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj, Nat.mod_eq_of_lt (by omega : 4 < m), Nat.mod_eq_of_lt (by omega : 5 < m),
    Nat.mod_eq_of_lt (by omega : 6 < m)]
  omega

private lemma arc_inter_init_sub_three {m : ℕ} (hm : 10 ≤ m) {j : Fin m} (hj : j.1 = m - 3) :
    cyclicArcFinset m 4 j ∩ initAnchors m (by omega) = {⟨0, by omega⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val (by omega)]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj, Nat.mod_eq_of_lt (by omega : m - 3 + 1 < m),
    Nat.mod_eq_of_lt (by omega : m - 3 + 2 < m),
    show (m - 3 + 3) % m = 0 by rw [show m - 3 + 3 = m by omega, Nat.mod_self]]
  omega

private lemma arc_inter_init_sub_two {m : ℕ} (hm : 6 ≤ m) {j : Fin m} (hj : j.1 = m - 2) :
    cyclicArcFinset m 4 j ∩ initAnchors m hm = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val hm]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj, Nat.mod_eq_of_lt (by omega : m - 2 + 1 < m),
    show (m - 2 + 2) % m = 0 by rw [show m - 2 + 2 = m by omega, Nat.mod_self],
    show (m - 2 + 3) % m = 1 by
      rw [show m - 2 + 3 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  omega

private lemma arc_inter_init_sub_one {m : ℕ} (hm : 6 ≤ m) {j : Fin m} (hj : j.1 = m - 1) :
    cyclicArcFinset m 4 j ∩ initAnchors m hm =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val hm]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff]
  rw [hj, show (m - 1 + 1) % m = 0 by rw [show m - 1 + 1 = m by omega, Nat.mod_self],
    show (m - 1 + 2) % m = 1 by
      rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
    show (m - 1 + 3) % m = 2 by
      rw [show m - 1 + 3 = 2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  omega

private lemma arc_inter_init_internal {m : ℕ} (hm : 10 ≤ m) {j : Fin m}
    (hj4 : 4 ≤ j.1) (hjend : j.1 + 4 ≤ m) :
    cyclicArcFinset m 4 j ∩ initAnchors m (by omega) = ∅ := by
  ext x; rw [mem_inter, mem_cyclicArcFinset_four_val (by omega)]
  simp only [initAnchors, mem_insert, mem_singleton, Fin.ext_iff, notMem_empty, iff_false]
  rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < m), Nat.mod_eq_of_lt (by omega : j.1 + 2 < m),
    Nat.mod_eq_of_lt (by omega : j.1 + 3 < m)]
  omega

private lemma four_mul_card_missing_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ℳ : Finset (Finset V)) (hℳ : ∀ E ∈ ℳ, #E = 4) :
    4 * #ℳ = ∑ v : V, setCodegree ℳ {v} := by
  have hswap : (∑ v : V, #(ℳ.filter (v ∈ ·))) = ∑ E ∈ ℳ, #(univ.filter (· ∈ E)) := by
    simp only [card_filter]
    rw [Finset.sum_comm]
  calc 4 * #ℳ = ∑ E ∈ ℳ, #E := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun E hE ↦ (hℳ E hE).symm
    _ = ∑ E ∈ ℳ, #(univ.filter (· ∈ E)) :=
        sum_congr rfl fun E _ ↦ by rw [filter_mem_eq_inter, univ_inter]
    _ = ∑ v : V, #(ℳ.filter (v ∈ ·)) := hswap.symm
    _ = ∑ v : V, setCodegree ℳ {v} := sum_congr rfl fun v _ ↦ (setCodegree_singleton ℳ v).symm

private lemma sum_badArcSet_internal_le {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk2 : 2 ≤ k) {ε₃ : ℝ} (hε₃ : 0 < ε₃)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {f₀ : Fin (4 * k + 2) → V}
    (hinj₀ : Set.InjOn f₀ (initAnchors (4 * k + 2) (by omega))) :
    let m : ℕ := 4 * k + 2
    let S₀ := initAnchors m (by omega)
    let J_int := (univ : Finset (Fin m)).filter fun j ↦ 4 ≤ j.1 ∧ j.1 + 4 ≤ m
    (∑ j ∈ J_int, (#(badArcSet S₀ f₀ (missingEdges H V₁ V₂) j) : ℝ)) ≤
      24 * (m : ℝ) * ε₃ * (Fintype.card V : ℝ) ^ (4 * k - 2) := by
  intro m S₀ J_int
  set n : ℕ := Fintype.card V
  let ℳ := missingEdges H V₁ V₂
  have hℳ : ∀ E ∈ ℳ, #E = 4 := fun _ ↦ card_eq_four_of_mem_missingEdges
  have hsum_v : 4 * (#ℳ : ℝ) ≤ (n : ℝ) * (ε₃ * (n : ℝ) ^ 3) := by
    have hnat : (4 : ℝ) * (#ℳ : ℝ) = ∑ v : V, (setCodegree ℳ {v} : ℝ) := by
      exact_mod_cast four_mul_card_missing_eq_sum ℳ hℳ
    rw [hnat]
    calc (∑ v : V, (setCodegree ℳ {v} : ℝ)) ≤ ∑ _v : V, ε₃ * (n : ℝ) ^ 3 :=
          sum_le_sum fun v _ ↦ hmiss v
      _ = (n : ℝ) * (ε₃ * (n : ℝ) ^ 3) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hℳ_le : (#ℳ : ℝ) ≤ ε₃ * (n : ℝ) ^ 4 := by linarith
  have hterm : ∀ j ∈ J_int, (#(badArcSet S₀ f₀ ℳ j) : ℝ) ≤
      24 * ε₃ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦ by
    rcases (mem_filter.mp hj).2 with ⟨hj4, hjend⟩
    have hbound := card_badArcSet_le_of_inter_eq (by omega) (card_initAnchors m (by omega))
      hinj₀ hℳ j (arc_inter_init_internal (by omega) hj4 hjend)
    rw [card_empty, image_empty, setCodegree_empty, Nat.sub_zero, Nat.sub_zero,
      show (4 : ℕ).factorial = 24 by decide, show m - 8 = 4 * k - 6 by dsimp [m]; omega] at hbound
    have hbound_R : (#(badArcSet S₀ f₀ ℳ j) : ℝ) ≤ (#ℳ : ℝ) * 24 * (n : ℝ) ^ (4 * k - 6) := by
      exact_mod_cast hbound
    have hpow : (n : ℝ) ^ 4 * (n : ℝ) ^ (4 * k - 6) = (n : ℝ) ^ (4 * k - 2) := by
      rw [← pow_add]; congr 1; omega
    calc (#(badArcSet S₀ f₀ ℳ j) : ℝ)
        ≤ (#ℳ : ℝ) * 24 * (n : ℝ) ^ (4 * k - 6) := hbound_R
      _ ≤ (ε₃ * (n : ℝ) ^ 4) * 24 * (n : ℝ) ^ (4 * k - 6) := by gcongr
      _ = 24 * ε₃ * ((n : ℝ) ^ 4 * (n : ℝ) ^ (4 * k - 6)) := by ring
      _ = 24 * ε₃ * (n : ℝ) ^ (4 * k - 2) := by rw [hpow]
  have hcard_J : (#J_int : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (card_le_univ J_int).trans_eq (card_fin m)
  calc (∑ j ∈ J_int, (#(badArcSet S₀ f₀ ℳ j) : ℝ))
      ≤ ∑ _j ∈ J_int, 24 * ε₃ * (n : ℝ) ^ (4 * k - 2) := sum_le_sum hterm
    _ = (#J_int : ℝ) * (24 * ε₃ * (n : ℝ) ^ (4 * k - 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (24 * ε₃ * (n : ℝ) ^ (4 * k - 2)) := by gcongr
    _ = 24 * (m : ℝ) * ε₃ * (n : ℝ) ^ (4 * k - 2) := by ring

private lemma local_forcing_core {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₃ : ℝ}
    (hconst : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (σ : ℕ → Bool) (omitted : Fin (4 * k + 2))
    (f₀ : Fin (4 * k + 2) → V)
    (hinj₀ : Set.InjOn f₀ (initAnchors (4 * k + 2) (by omega)))
    (hf₀_part : ∀ t ∈ initAnchors (4 * k + 2) (by omega), f₀ t ∈ if σ t.1 then V₂ else V₁)
    (hf₀_bad : (cyclicArcFinset (4 * k + 2) 4 ⟨0, by omega⟩).image f₀ ∈ badEdges H V₁ V₂)
    (hσ_odd : ∀ j : Fin (4 * k + 2), j.1 ≠ 0 → j ≠ omitted →
      Odd #((cyclicArcFinset (4 * k + 2) 4 j).filter fun t : Fin (4 * k + 2) ↦ σ t.1 = false))
    (h_no_embed : ¬ ∃ f : Fin (4 * k + 2) → V, Function.Injective f ∧
      ∀ j : Fin (4 * k + 2), j ≠ omitted → (cyclicArcFinset (4 * k + 2) 4 j).image f ∈ H.edges)
    (hsum : (∑ j ∈ (univ.filter fun j : Fin (4 * k + 2) ↦ j.1 ≠ 0 ∧ j ≠ omitted),
      (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ (missingEdges H V₁ V₂) j) : ℝ)) <
      (10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃) *
        (Fintype.card V : ℝ) ^ (4 * k - 2)) :
    False := by
  let m : ℕ := 4 * k + 2; set n : ℕ := Fintype.card V
  let S₀ := initAnchors m (by omega)
  let part : Fin m → Finset V := fun t ↦ if σ t.1 then V₂ else V₁
  let M : ℕ := (n + 3) / 4
  have hn3_V₁ : n ≤ 3 * #V₁ := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hn3_V₂ : n ≤ 3 * #V₂ := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hM_part : ∀ t : Fin m, t ∉ S₀ → M + m ≤ #(part t) := fun t _ ↦ by
    have h4M : 4 * M ≤ n + 3 := by dsimp [M]; omega
    have h3 : 3 * (M + m) ≤ n := by omega
    dsimp only [part]; split_ifs <;> omega
  let Adm := (univ : Finset (Fin m → V)).filter fun f ↦
    Function.Injective f ∧ (∀ t ∈ S₀, f t = f₀ t) ∧ ∀ t ∉ S₀, f t ∈ part t
  have hAdm_ge := card_inj_tuples_in_parts_ge S₀ f₀ hinj₀ part M hM_part
  rw [card_initAnchors m (by omega), show m - 4 = 4 * k - 2 by dsimp [m]; omega] at hAdm_ge
  let J_odd := (univ : Finset (Fin m)).filter fun j ↦ j.1 ≠ 0 ∧ j ≠ omitted
  let ℳ := missingEdges H V₁ V₂
  have hAdm_sub : Adm ⊆ J_odd.biUnion (badArcSet S₀ f₀ ℳ) := fun f hf ↦ by
    rcases (mem_filter.mp hf).2 with ⟨hfinj, hfS, hfpart⟩
    have hf_all : ∀ t : Fin m, f t ∈ part t := fun t ↦ by
      by_cases ht : t ∈ S₀
      · rw [hfS t ht]; exact hf₀_part t ht
      · exact hfpart t ht
    have hf_V₁ : ∀ t : Fin m, f t ∈ V₁ ↔ σ t.1 = false := fun t ↦ by
      have hp := hf_all t; dsimp only [part] at hp
      cases hb : σ t.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hp⟩
      · exact ⟨fun h1 ↦ absurd h1 (disjoint_right.mp hdisj hp), fun h ↦ by cases h⟩
    have hex : ∃ j ∈ J_odd, (cyclicArcFinset m 4 j).image f ∈ ℳ := by
      by_contra hnone; push Not at hnone
      refine h_no_embed ⟨f, hfinj, fun j hj_om ↦ ?_⟩
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have h0_sub : cyclicArcFinset m 4 ⟨0, by omega⟩ ⊆ S₀ := fun t ht ↦ by
          rw [mem_cyclicArcFinset_four_val (by omega)] at ht
          simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
            Nat.mod_eq_of_lt (by omega : 2 < m), Nat.mod_eq_of_lt (by omega : 3 < m)] at ht
          simp only [S₀, initAnchors, mem_insert, mem_singleton, Fin.ext_iff]; exact ht
        have him_eq : (cyclicArcFinset m 4 j).image f =
            (cyclicArcFinset m 4 ⟨0, by omega⟩).image f₀ := by
          rw [hj_eq]; exact image_congr fun t ht ↦ hfS t (h0_sub ht)
        rw [him_eq]; exact (mem_badEdges_iff.mp hf₀_bad).1
      · have hjJ : j ∈ J_odd := mem_filter.mpr ⟨mem_univ _, hj0, hj_om⟩
        have he_odd : (cyclicArcFinset m 4 j).image f ∈ (oddBipartite 2 V₁ V₂).edges := by
          rw [mem_oddBipartite_edges_iff, hunion]
          refine ⟨subset_univ _, ?_, ?_⟩
          · rw [card_image_of_injective _ hfinj, card_cyclicArcFinset (by omega)]
          · have hbij : #((cyclicArcFinset m 4 j).filter fun t : Fin m ↦ σ t.1 = false) =
                #((cyclicArcFinset m 4 j).image f ∩ V₁) := by
              refine card_bij (fun t _ ↦ f t) ?_ (fun _ _ _ _ h ↦ hfinj h) ?_
              · intro t ht; rcases mem_filter.mp ht with ⟨htA, hσ⟩
                exact mem_inter.mpr ⟨mem_image_of_mem f htA, (hf_V₁ t).mpr hσ⟩
              · intro x hx; rcases mem_inter.mp hx with ⟨hxim, hx1⟩
                rcases Finset.mem_image.mp hxim with ⟨t, htA, rfl⟩
                exact ⟨t, mem_filter.mpr ⟨htA, (hf_V₁ t).mp hx1⟩, rfl⟩
            rw [← hbij]; exact hσ_odd j hj0 hj_om
        by_contra hnotH
        exact hnone j hjJ (mem_missingEdges_iff.mpr ⟨he_odd, hnotH⟩)
    rcases hex with ⟨j, hjJ, hjℳ⟩
    exact mem_biUnion.mpr ⟨j, hjJ, mem_filter.mpr ⟨mem_univ _, hfinj, hfS, hjℳ⟩⟩
  have hAdm_le : #Adm ≤ ∑ j ∈ J_odd, #(badArcSet S₀ f₀ ℳ j) :=
    (card_le_card hAdm_sub).trans card_biUnion_le
  have hM_real : (n : ℝ) / 4 ≤ (M : ℝ) := by
    have hnat : n ≤ 4 * M := by dsimp [M]; omega
    have hR : (n : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hnat
    linarith
  have hAdm_real : (1 / 4 : ℝ) ^ (4 * k - 2) * (n : ℝ) ^ (4 * k - 2) ≤ (#Adm : ℝ) := by
    have h1 : ((n : ℝ) / 4) ^ (4 * k - 2) ≤ (M : ℝ) ^ (4 * k - 2) :=
      pow_le_pow_left₀ (by positivity) hM_real _
    have h2 : (M : ℝ) ^ (4 * k - 2) ≤ (#Adm : ℝ) := by exact_mod_cast hAdm_ge
    calc (1 / 4 : ℝ) ^ (4 * k - 2) * (n : ℝ) ^ (4 * k - 2)
        = ((n : ℝ) / 4) ^ (4 * k - 2) := by rw [← mul_pow]; congr 1; ring
      _ ≤ (#Adm : ℝ) := h1.trans h2
  have hAdm_sum : (#Adm : ℝ) ≤ ∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ) := by
    exact_mod_cast hAdm_le
  have h_lt : (1 / 4 : ℝ) ^ (4 * k - 2) * (n : ℝ) ^ (4 * k - 2) <
      (10 * c₀ + (12 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) :=
    (hAdm_real.trans hAdm_sum).trans_lt hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (4 * k - 2) := pow_pos hn_pos _
  exact absurd (lt_of_mul_lt_mul_right h_lt hpow_pos.le) (not_lt.mpr hconst.le)

private lemma not_embeds_of_erased_tightCycle {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 6 ≤ m) {H : UniformHypergraph 4 V} (omitted : Fin m)
    (hfree : ¬ (tightCycleMinus 4 m (by omega)).Embeds H)
    (f : Fin m → V) (hinj : Function.Injective f)
    (harc : ∀ j : Fin m, j ≠ omitted → (cyclicArcFinset m 4 j).image f ∈ H.edges) :
    False := by
  let e₀ := cyclicArcFinset m 4 omitted
  have he₀ : e₀ ∈ (tightCycle 4 m (by omega)).edges :=
    (mem_tightCycle_edges_iff (by omega)).mpr ⟨omitted, rfl⟩
  let G : UniformHypergraph 4 (Fin m) :=
    ⟨(tightCycle 4 m (by omega)).edges.erase e₀,
      fun e he ↦ (tightCycle 4 m (by omega)).edge_card e (mem_of_mem_erase he)⟩
  have hG_emb : G.IsEmbed H f := isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ by
    rcases mem_erase.mp he with ⟨hne, hec⟩
    rcases (mem_tightCycle_edges_iff (by omega)).mp hec with ⟨j, rfl⟩
    exact harc j fun hj ↦ hne (congrArg (cyclicArcFinset m 4) hj)⟩
  rcases isIso_iff.mp (tightCycleMinus_erase_isIso (by omega) he₀).symm with ⟨φ⟩
  exact hfree (embeds_iff.mpr ⟨f ∘ φ, hG_emb.comp φ.isInducedEmbed.isEmbed⟩)

private lemma pair_image_two {V : Type*} [DecidableEq V] {m : ℕ} (f : Fin m → V)
    (i₁ i₂ : Fin m) : ({i₁, i₂} : Finset (Fin m)).image f = {f i₁, f i₂} := by
  simp only [image_insert, image_singleton]

private lemma triple_image_three {V : Type*} [DecidableEq V] {m : ℕ} (f : Fin m → V)
    (i₁ i₂ i₃ : Fin m) :
    ({i₁, i₂, i₃} : Finset (Fin m)).image f = {f i₁, f i₂, f i₃} := by
  simp only [image_insert, image_singleton]

private lemma four_image_arc_zero {V : Type*} [DecidableEq V] {m : ℕ} (hm : 6 ≤ m)
    (f : Fin m → V) :
    (cyclicArcFinset m 4 ⟨0, by omega⟩).image f =
      {f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩} := by
  rw [cyclicArcFinset_four_eq_set hm ⟨0, by omega⟩]
  simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 2 < m), Nat.mod_eq_of_lt (by omega : 3 < m),
    image_insert, image_singleton]

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : #({x, y, z} : Finset α) = 3 := by
  rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]

private lemma ne12_of_card_insert4 {α : Type*} [DecidableEq α] {u₁ u₂ u₃ u₄ : α}
    (h4 : #{u₁, u₂, u₃, u₄} = 4) : u₁ ≠ u₂ := fun h ↦ by
  subst h; have := card_le_three (a := u₁) (b := u₃) (c := u₄)
  rw [show ({u₁, u₁, u₃, u₄} : Finset α) = {u₁, u₃, u₄} by
    ext; simp only [mem_insert, mem_singleton]; tauto] at h4; omega

private lemma ne_of_card_insert4 {α : Type*} [DecidableEq α] {w x y z : α}
    (h4 : #{w, x, y, z} = 4) : w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have swap23 : #{w, y, x, z} = 4 := by
    rwa [show ({w, y, x, z} : Finset α) = {w, x, y, z} by
      ext; simp only [mem_insert, mem_singleton]; tauto]
  have swap24 : #{w, z, x, y} = 4 := by
    rwa [show ({w, z, x, y} : Finset α) = {w, x, y, z} by
      ext; simp only [mem_insert, mem_singleton]; tauto]
  have swap123 : #{x, y, w, z} = 4 := by
    rwa [show ({x, y, w, z} : Finset α) = {w, x, y, z} by
      ext; simp only [mem_insert, mem_singleton]; tauto]
  have swap124 : #{x, z, w, y} = 4 := by
    rwa [show ({x, z, w, y} : Finset α) = {w, x, y, z} by
      ext; simp only [mem_insert, mem_singleton]; tauto]
  have swap34 : #{y, z, w, x} = 4 := by
    rwa [show ({y, z, w, x} : Finset α) = {w, x, y, z} by
      ext; simp only [mem_insert, mem_singleton]; tauto]
  exact ⟨ne12_of_card_insert4 h4, ne12_of_card_insert4 swap23, ne12_of_card_insert4 swap24,
    ne12_of_card_insert4 swap123, ne12_of_card_insert4 swap124, ne12_of_card_insert4 swap34⟩

private def tuple4 (m : ℕ) {V : Type*} (v₀ v₁ v₂ v₃ : V) : Fin m → V :=
  fun t ↦ if t.1 = 0 then v₀ else if t.1 = 1 then v₁ else if t.1 = 2 then v₂ else v₃

private lemma tuple4_eval {m : ℕ} (hm : 6 ≤ m) {V : Type*} (v₀ v₁ v₂ v₃ : V) :
    tuple4 m v₀ v₁ v₂ v₃ ⟨0, by omega⟩ = v₀ ∧
    tuple4 m v₀ v₁ v₂ v₃ ⟨1, by omega⟩ = v₁ ∧
    tuple4 m v₀ v₁ v₂ v₃ ⟨2, by omega⟩ = v₂ ∧
    tuple4 m v₀ v₁ v₂ v₃ ⟨3, by omega⟩ = v₃ := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp only [tuple4] <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte]

private lemma tuple4_injOn {m : ℕ} (hm : 6 ≤ m) {V : Type*} {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    Set.InjOn (tuple4 m v₀ v₁ v₂ v₃) (initAnchors m hm) := fun x hx y hy hxy ↦ by
  simp only [mem_coe, initAnchors, mem_insert, mem_singleton] at hx hy
  obtain ⟨e0, e1, e2, e3⟩ := tuple4_eval hm v₀ v₁ v₂ v₃
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3] at hxy <;>
    first | rfl | exact absurd hxy h01 | exact absurd hxy h02 | exact absurd hxy h03 |
      exact absurd hxy.symm h01 | exact absurd hxy h12 | exact absurd hxy h13 |
      exact absurd hxy.symm h02 | exact absurd hxy.symm h12 | exact absurd hxy h23 |
      exact absurd hxy.symm h03 | exact absurd hxy.symm h13 | exact absurd hxy.symm h23

private lemma tuple4_part_mem {V : Type*} {V₁ V₂ : Finset V} {m : ℕ} (hm : 6 ≤ m)
    (σ : ℕ → Bool) {v₀ v₁ v₂ v₃ : V}
    (h0 : v₀ ∈ if σ 0 then V₂ else V₁) (h1 : v₁ ∈ if σ 1 then V₂ else V₁)
    (h2 : v₂ ∈ if σ 2 then V₂ else V₁) (h3 : v₃ ∈ if σ 3 then V₂ else V₁) :
    ∀ t ∈ initAnchors m hm, tuple4 m v₀ v₁ v₂ v₃ t ∈ if σ t.1 then V₂ else V₁ := by
  intro t ht
  obtain ⟨e0, e1, e2, e3⟩ := tuple4_eval hm v₀ v₁ v₂ v₃
  simp only [initAnchors, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [e0]; exact h0
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3

private lemma badArcSet_triple_lt {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ : ℝ} {ℳ : Finset (Finset V)} (hℳ : ∀ E ∈ ℳ, #E = 4)
    {f₀ : Fin (4 * k + 2) → V} (hinj₀ : Set.InjOn f₀ (initAnchors (4 * k + 2) (by omega)))
    (j : Fin (4 * k + 2)) {I₀ : Finset (Fin (4 * k + 2))}
    (hI₀ : cyclicArcFinset (4 * k + 2) 4 j ∩ initAnchors (4 * k + 2) (by omega) = I₀)
    (hI₃ : #I₀ = 3) {T : Finset V} (hT : I₀.image f₀ = T)
    (hcd : (setCodegree ℳ T : ℝ) < c₀ * (Fintype.card V : ℝ)) (hn : 0 < Fintype.card V) :
    (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ) <
      c₀ * (Fintype.card V : ℝ) ^ (4 * k - 2) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb := card_badArcSet_le_of_inter_eq (by omega) (card_initAnchors _ (by omega))
    hinj₀ hℳ j hI₀
  rw [hI₃, hT, show 4 - 3 = 1 by decide, Nat.factorial_one, mul_one,
    show 4 * k + 2 - (8 - 3) = 4 * k - 3 by omega] at hb
  have hbR : (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ) ≤
      (setCodegree ℳ T : ℝ) * (n : ℝ) ^ (4 * k - 3) := by exact_mod_cast hb
  have hpow : (n : ℝ) * (n : ℝ) ^ (4 * k - 3) = (n : ℝ) ^ (4 * k - 2) := by
    rw [← pow_succ']; congr 1; omega
  calc (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ)
      ≤ (setCodegree ℳ T : ℝ) * (n : ℝ) ^ (4 * k - 3) := hbR
    _ < (c₀ * (n : ℝ)) * (n : ℝ) ^ (4 * k - 3) :=
        mul_lt_mul_of_pos_right hcd (pow_pos hn_pos _)
    _ = c₀ * (n : ℝ) ^ (4 * k - 2) := by rw [mul_assoc, hpow]

private lemma badArcSet_pair_lt {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ : ℝ} {ℳ : Finset (Finset V)} (hℳ : ∀ E ∈ ℳ, #E = 4)
    {f₀ : Fin (4 * k + 2) → V} (hinj₀ : Set.InjOn f₀ (initAnchors (4 * k + 2) (by omega)))
    (j : Fin (4 * k + 2)) {I₀ : Finset (Fin (4 * k + 2))}
    (hI₀ : cyclicArcFinset (4 * k + 2) 4 j ∩ initAnchors (4 * k + 2) (by omega) = I₀)
    (hI₂ : #I₀ = 2) {T : Finset V} (hT : I₀.image f₀ = T)
    (hcd : (setCodegree ℳ T : ℝ) < c₀ * (Fintype.card V : ℝ) ^ 2) (hn : 0 < Fintype.card V) :
    (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ) <
      2 * c₀ * (Fintype.card V : ℝ) ^ (4 * k - 2) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb := card_badArcSet_le_of_inter_eq (by omega) (card_initAnchors _ (by omega))
    hinj₀ hℳ j hI₀
  rw [hI₂, hT, show 4 - 2 = 2 by decide, show Nat.factorial 2 = 2 by decide,
    show 4 * k + 2 - (8 - 2) = 4 * k - 4 by omega] at hb
  have hbR : (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ) ≤
      (setCodegree ℳ T : ℝ) * 2 * (n : ℝ) ^ (4 * k - 4) := by exact_mod_cast hb
  have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * k - 4) = (n : ℝ) ^ (4 * k - 2) := by
    rw [← pow_add]; congr 1; omega
  calc (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ)
      ≤ (setCodegree ℳ T : ℝ) * 2 * (n : ℝ) ^ (4 * k - 4) := hbR
    _ < (c₀ * (n : ℝ) ^ 2) * 2 * (n : ℝ) ^ (4 * k - 4) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcd (by norm_num)) (pow_pos hn_pos _)
    _ = 2 * c₀ * (n : ℝ) ^ (4 * k - 2) := by rw [← hpow]; ring

private lemma badArcSet_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) {ε₃ : ℝ} {ℳ : Finset (Finset V)} (hℳ : ∀ E ∈ ℳ, #E = 4)
    {f₀ : Fin (4 * k + 2) → V} (hinj₀ : Set.InjOn f₀ (initAnchors (4 * k + 2) (by omega)))
    (j : Fin (4 * k + 2)) {I₀ : Finset (Fin (4 * k + 2))}
    (hI₀ : cyclicArcFinset (4 * k + 2) 4 j ∩ initAnchors (4 * k + 2) (by omega) = I₀)
    (hI₁ : #I₀ = 1) {v : V} (hT : I₀.image f₀ = {v})
    (hmiss : (setCodegree ℳ {v} : ℝ) ≤ ε₃ * (Fintype.card V : ℝ) ^ 3) :
    (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ) ≤
      6 * ε₃ * (Fintype.card V : ℝ) ^ (4 * k - 2) := by
  set n : ℕ := Fintype.card V
  have hb := card_badArcSet_le_of_inter_eq (by omega) (card_initAnchors _ (by omega))
    hinj₀ hℳ j hI₀
  rw [hI₁, hT, show 4 - 1 = 3 by decide, show Nat.factorial 3 = 6 by decide,
    show 4 * k + 2 - (8 - 1) = 4 * k - 5 by omega] at hb
  have hbR : (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ) ≤
      (setCodegree ℳ {v} : ℝ) * 6 * (n : ℝ) ^ (4 * k - 5) := by exact_mod_cast hb
  have hpow : (n : ℝ) ^ 3 * (n : ℝ) ^ (4 * k - 5) = (n : ℝ) ^ (4 * k - 2) := by
    rw [← pow_add]; congr 1; omega
  calc (#(badArcSet (initAnchors (4 * k + 2) (by omega)) f₀ ℳ j) : ℝ)
      ≤ (setCodegree ℳ {v} : ℝ) * 6 * (n : ℝ) ^ (4 * k - 5) := hbR
    _ ≤ (ε₃ * (n : ℝ) ^ 3) * 6 * (n : ℝ) ^ (4 * k - 5) := by gcongr
    _ = 6 * ε₃ * ((n : ℝ) ^ 3 * (n : ℝ) ^ (4 * k - 5)) := by ring
    _ = 6 * ε₃ * (n : ℝ) ^ (4 * k - 2) := by rw [hpow]

private lemma local_forcing_same_aux {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₃ : ℝ} (hc₀ : 0 < c₀) (hε₃ : 0 < ε₃)
    (hconst : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b c d : V} (ha : a ∈ V₁) (hb : b ∈ V₁)
    (hcd : (c ∈ V₁ ∧ d ∈ V₁) ∨ (c ∈ V₂ ∧ d ∈ V₂))
    (hbad : {a, c, b, d} ∈ badEdges H V₁ V₂)
    (hbcd : (setCodegree (missingEdges H V₁ V₂) {b, c, d} : ℝ) < c₀ * (Fintype.card V : ℝ))
    (hac : (setCodegree (missingEdges H V₁ V₂) {a, c} : ℝ) < c₀ * (Fintype.card V : ℝ) ^ 2)
    (had : (setCodegree (missingEdges H V₁ V₂) {a, d} : ℝ) < c₀ * (Fintype.card V : ℝ) ^ 2)
    (hbd : (setCodegree (missingEdges H V₁ V₂) {b, d} : ℝ) < c₀ * (Fintype.card V : ℝ) ^ 2) :
    False := by
  let m : ℕ := 4 * k + 2; set n : ℕ := Fintype.card V
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  obtain ⟨hac_ne, hab_ne, had_ne, hcb_ne, hcd_ne, hbd_ne⟩ :=
    ne_of_card_insert4 (card_eq_four_of_mem_badEdges hbad)
  let S₀ := initAnchors m (by omega)
  let f₀ := tuple4 m a c b d
  obtain ⟨hf0, hf1, hf2, hf3⟩ :
      f₀ ⟨0, by omega⟩ = a ∧ f₀ ⟨1, by omega⟩ = c ∧
      f₀ ⟨2, by omega⟩ = b ∧ f₀ ⟨3, by omega⟩ = d :=
    tuple4_eval (m := m) (by omega) a c b d
  have hinj₀ : Set.InjOn f₀ S₀ :=
    tuple4_injOn (by omega) hac_ne hab_ne had_ne hcb_ne hcd_ne hbd_ne
  have hf₀_bad : (cyclicArcFinset m 4 ⟨0, by omega⟩).image f₀ ∈ badEdges H V₁ V₂ := by
    rwa [four_image_arc_zero (by omega) f₀, hf0, hf1, hf2, hf3]
  let omitted : Fin m := ⟨m - 1, by omega⟩
  have h_no_emb : ¬ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ j : Fin m, j ≠ omitted → (cyclicArcFinset m 4 j).image f ∈ H.edges := by
    rintro ⟨f, hfinj, harc⟩
    exact not_embeds_of_erased_tightCycle (by omega) omitted hfree f hfinj harc
  let ℳ := missingEdges H V₁ V₂
  have hℳ : ∀ E ∈ ℳ, #E = 4 := fun _ ↦ card_eq_four_of_mem_missingEdges
  let J_odd := (univ : Finset (Fin m)).filter fun j ↦ j.1 ≠ 0 ∧ j ≠ omitted
  have hbad_j1 : ∀ j : Fin m, j.1 = 1 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_triple_lt hk hℳ hinj₀ j (arc_inter_init_one (by omega) hj)
      (card_triple_of_ne (by simp) (by simp) (by simp))
      (by rw [triple_image_three, hf1, hf2, hf3]; ext; simp only [mem_insert, mem_singleton]; tauto)
      hbcd hn_pos_nat
  have hbad_j2 : ∀ j : Fin m, j.1 = 2 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < 2 * c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_pair_lt hk hℳ hinj₀ j (arc_inter_init_two (by omega) hj)
      (card_pair (by simp)) (by rw [pair_image_two, hf2, hf3]) hbd hn_pos_nat
  have hbad_jm2 : ∀ j : Fin m, j.1 = m - 2 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < 2 * c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_pair_lt hk hℳ hinj₀ j (arc_inter_init_sub_two (by omega) hj)
      (card_pair (by simp)) (by rw [pair_image_two, hf0, hf1]) hac hn_pos_nat
  have hsum_bound : (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) <
      (10 * c₀ + (12 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) := by
    by_cases hk1 : k = 1
    · subst hk1
      have hbad_j3 : ∀ j : Fin m, j.1 = 3 →
          (#(badArcSet S₀ f₀ ℳ j) : ℝ) < 2 * c₀ * (n : ℝ) ^ (4 * 1 - 2) := fun j hj ↦
        badArcSet_pair_lt hk hℳ hinj₀ j (arc_inter_init_three_six hj)
          (card_pair (by decide)) (by rw [pair_image_two, hf0, hf3]) had hn_pos_nat
      have hJ6 : J_odd = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
        ext j; fin_cases j <;> simp [J_odd, omitted, m]
      have hsum7 : (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) <
          (7 * c₀) * (n : ℝ) ^ (4 * 1 - 2) := by
        rw [hJ6, sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_singleton, Fin.ext_iff]; omega), sum_singleton]
        have h1 := hbad_j1 ⟨1, by omega⟩ rfl
        have h2 := hbad_j2 ⟨2, by omega⟩ rfl
        have h3 := hbad_j3 ⟨3, by omega⟩ rfl
        have h4 := hbad_jm2 ⟨4, by omega⟩ (by dsimp [m])
        linarith
      refine hsum7.trans (mul_lt_mul_of_pos_right ?_ (pow_pos hn_pos _))
      have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmε : 0 ≤ (12 + 24 * (m : ℝ)) * ε₃ := by positivity
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hbad_j3 : ∀ j : Fin m, j.1 = 3 →
          (#(badArcSet S₀ f₀ ℳ j) : ℝ) ≤ 6 * ε₃ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
        badArcSet_singleton_le hk2 hℳ hinj₀ j (arc_inter_init_three_ge (by omega) hj)
          (card_singleton _) (by rw [image_singleton, hf3]) (hmiss d)
      have hbad_jm3 : ∀ j : Fin m, j.1 = m - 3 →
          (#(badArcSet S₀ f₀ ℳ j) : ℝ) ≤ 6 * ε₃ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
        badArcSet_singleton_le hk2 hℳ hinj₀ j (arc_inter_init_sub_three (by omega) hj)
          (card_singleton _) (by rw [image_singleton, hf0]) (hmiss a)
      let J_int := (univ : Finset (Fin m)).filter fun j ↦ 4 ≤ j.1 ∧ j.1 + 4 ≤ m
      let J_fix : Finset (Fin m) :=
        {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨m - 3, by omega⟩, ⟨m - 2, by omega⟩}
      have hJ_sub : J_odd ⊆ J_fix ∪ J_int := fun j hj ↦ by
        rcases (mem_filter.mp hj).2 with ⟨hj0, hjom⟩
        have hjom' : j.1 ≠ m - 1 := fun h ↦ hjom (Fin.ext h)
        have hlt := j.2
        rcases (by omega : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ (4 ≤ j.1 ∧ j.1 + 4 ≤ m) ∨
            j.1 = m - 3 ∨ j.1 = m - 2) with h | h | h | h | h | h
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]; left; exact h)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]; right; left; exact h)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]; right; right; left; exact h)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]
            right; right; right; left; exact h)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]
            right; right; right; right; exact h)
      have hJ_disj : Disjoint J_fix J_int := disjoint_left.mpr fun j hjF hjI ↦ by
        rcases (mem_filter.mp hjI).2 with ⟨h4, h4m⟩
        simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff] at hjF
        rcases hjF with h | h | h | h | h <;> omega
      have hsum_le : (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) ≤
          (∑ j ∈ J_fix, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) +
            (∑ j ∈ J_int, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) := by
        rw [← sum_union hJ_disj]
        exact sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hfix_lt : (∑ j ∈ J_fix, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) <
          (5 * c₀ + 12 * ε₃) * (n : ℝ) ^ (4 * k - 2) := by
        dsimp only [J_fix]
        rw [sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_singleton, Fin.ext_iff]; omega), sum_singleton]
        have h1 := hbad_j1 ⟨1, by omega⟩ rfl
        have h2 := hbad_j2 ⟨2, by omega⟩ rfl
        have h3 := hbad_j3 ⟨3, by omega⟩ rfl
        have hm3 := hbad_jm3 ⟨m - 3, by omega⟩ rfl
        have hm2 := hbad_jm2 ⟨m - 2, by omega⟩ rfl
        have hrhs : c₀ * (n : ℝ) ^ (4 * k - 2) + 2 * c₀ * (n : ℝ) ^ (4 * k - 2) +
              6 * ε₃ * (n : ℝ) ^ (4 * k - 2) + 6 * ε₃ * (n : ℝ) ^ (4 * k - 2) +
              2 * c₀ * (n : ℝ) ^ (4 * k - 2) =
            (5 * c₀ + 12 * ε₃) * (n : ℝ) ^ (4 * k - 2) := by ring
        linarith
      have hint_le := sum_badArcSet_internal_le hk2 hε₃ hmiss hinj₀
      calc (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ))
          ≤ (∑ j ∈ J_fix, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) +
              (∑ j ∈ J_int, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) := hsum_le
        _ < (5 * c₀ + 12 * ε₃) * (n : ℝ) ^ (4 * k - 2) +
              24 * (m : ℝ) * ε₃ * (n : ℝ) ^ (4 * k - 2) := add_lt_add_of_lt_of_le hfix_lt hint_le
        _ = (5 * c₀ + (12 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) := by ring
        _ < (10 * c₀ + (12 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) := by
            refine mul_lt_mul_of_pos_right ?_ (pow_pos hn_pos _)
            linarith
  rcases hcd with ⟨hc1, hd1⟩ | ⟨hc2, hd2⟩
  · exact local_forcing_core hk hconst hn hdisj hunion hV₁ hV₂ sigma1 omitted
      f₀ hinj₀ (tuple4_part_mem (by omega) sigma1 ha hc1 hb hd1) hf₀_bad
      (fun j hj0 hjom ↦ sigma1_arc_odd hk hj0 fun h ↦ hjom (Fin.ext h)) h_no_emb hsum_bound
  · exact local_forcing_core hk hconst hn hdisj hunion hV₁ hV₂ sigma2 omitted
      f₀ hinj₀ (tuple4_part_mem (by omega) sigma2 ha hc2 hb hd2) hf₀_bad
      (fun j hj0 hjom ↦ sigma2_arc_odd hk hj0 fun h ↦ hjom (Fin.ext h)) h_no_emb hsum_bound

/-- **Claim 4.14(i)**:
if `{a, c, b, d}` is a bad edge with `a, b` in the same part (`V₁` or `V₂`) and `c, d` both in
`V₁` or both in `V₂`, then either `d_ℳ({b, c, d}) ≥ c₀ * n` or one of
`d_ℳ({a, c}), d_ℳ({a, d}), d_ℳ({b, d})` is at least `c₀ * n^2`. -/
theorem local_forcing_same {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₃ : ℝ} (hc₀ : 0 < c₀) (hε₃ : 0 < ε₃)
    (hconst : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b c d : V}
    (hab : (a ∈ V₁ ∧ b ∈ V₁) ∨ (a ∈ V₂ ∧ b ∈ V₂))
    (hcd : (c ∈ V₁ ∧ d ∈ V₁) ∨ (c ∈ V₂ ∧ d ∈ V₂))
    (hbad : {a, c, b, d} ∈ badEdges H V₁ V₂) :
    (c₀ * (Fintype.card V : ℝ) ≤ (setCodegree (missingEdges H V₁ V₂) {b, c, d} : ℝ)) ∨
      (c₀ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (missingEdges H V₁ V₂) {a, c} : ℝ)) ∨
      (c₀ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (missingEdges H V₁ V₂) {a, d} : ℝ)) ∨
      (c₀ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (missingEdges H V₁ V₂) {b, d} : ℝ)) := by
  by_contra hneg; push Not at hneg
  rcases hneg with ⟨hbcd, hac, had, hbd⟩
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact local_forcing_same_aux hk hc₀ hε₃ hconst hn hfree hdisj hunion hV₁ hV₂ hmiss
      ha hb hcd hbad hbcd hac had hbd
  · rw [missingEdges_comm H hdisj] at hbcd hac had hbd hmiss
    rw [badEdges_comm H hdisj] at hbad
    exact local_forcing_same_aux hk hc₀ hε₃ hconst hn hfree hdisj.symm
      (union_comm V₁ V₂ ▸ hunion) hV₂ hV₁ hmiss ha hb hcd.symm hbad hbcd hac had hbd

private lemma local_forcing_cross_aux {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₃ : ℝ} (hc₀ : 0 < c₀) (hε₃ : 0 < ε₃)
    (hconst : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b c d : V} (ha : a ∈ V₁) (hc : c ∈ V₁) (hb : b ∈ V₂) (hd : d ∈ V₂)
    (hbad : {a, c, d, b} ∈ badEdges H V₁ V₂)
    (hcdb : (setCodegree (missingEdges H V₁ V₂) {c, d, b} : ℝ) < c₀ * (Fintype.card V : ℝ))
    (hacd : (setCodegree (missingEdges H V₁ V₂) {a, c, d} : ℝ) < c₀ * (Fintype.card V : ℝ))
    (hac : (setCodegree (missingEdges H V₁ V₂) {a, c} : ℝ) < c₀ * (Fintype.card V : ℝ) ^ 2)
    (hbd : (setCodegree (missingEdges H V₁ V₂) {b, d} : ℝ) < c₀ * (Fintype.card V : ℝ) ^ 2) :
    False := by
  let m : ℕ := 4 * k + 2; set n : ℕ := Fintype.card V
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  obtain ⟨hac_ne, had_ne, hab_ne, hcd_ne, hcb_ne, hdb_ne⟩ :=
    ne_of_card_insert4 (card_eq_four_of_mem_badEdges hbad)
  let S₀ := initAnchors m (by omega)
  let f₀ := tuple4 m a c d b
  obtain ⟨hf0, hf1, hf2, hf3⟩ :
      f₀ ⟨0, by omega⟩ = a ∧ f₀ ⟨1, by omega⟩ = c ∧
      f₀ ⟨2, by omega⟩ = d ∧ f₀ ⟨3, by omega⟩ = b :=
    tuple4_eval (m := m) (by omega) a c d b
  have hinj₀ : Set.InjOn f₀ S₀ :=
    tuple4_injOn (by omega) hac_ne had_ne hab_ne hcd_ne hcb_ne hdb_ne
  have hf₀_bad : (cyclicArcFinset m 4 ⟨0, by omega⟩).image f₀ ∈ badEdges H V₁ V₂ := by
    rwa [four_image_arc_zero (by omega) f₀, hf0, hf1, hf2, hf3]
  let omitted : Fin m := ⟨3, by omega⟩
  have h_no_emb : ¬ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ j : Fin m, j ≠ omitted → (cyclicArcFinset m 4 j).image f ∈ H.edges := by
    rintro ⟨f, hfinj, harc⟩
    exact not_embeds_of_erased_tightCycle (by omega) omitted hfree f hfinj harc
  let ℳ := missingEdges H V₁ V₂
  have hℳ : ∀ E ∈ ℳ, #E = 4 := fun _ ↦ card_eq_four_of_mem_missingEdges
  let J_odd := (univ : Finset (Fin m)).filter fun j ↦ j.1 ≠ 0 ∧ j ≠ omitted
  have hbad_j1 : ∀ j : Fin m, j.1 = 1 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_triple_lt hk hℳ hinj₀ j (arc_inter_init_one (by omega) hj)
      (card_triple_of_ne (by simp) (by simp) (by simp))
      (by rw [triple_image_three, hf1, hf2, hf3]) hcdb hn_pos_nat
  have hbad_j2 : ∀ j : Fin m, j.1 = 2 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < 2 * c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_pair_lt hk hℳ hinj₀ j (arc_inter_init_two (by omega) hj)
      (card_pair (by simp))
      (by rw [pair_image_two, hf2, hf3]; ext; simp only [mem_insert, mem_singleton]; tauto)
      hbd hn_pos_nat
  have hbad_jm2 : ∀ j : Fin m, j.1 = m - 2 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < 2 * c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_pair_lt hk hℳ hinj₀ j (arc_inter_init_sub_two (by omega) hj)
      (card_pair (by simp)) (by rw [pair_image_two, hf0, hf1]) hac hn_pos_nat
  have hbad_jm1 : ∀ j : Fin m, j.1 = m - 1 →
      (#(badArcSet S₀ f₀ ℳ j) : ℝ) < c₀ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
    badArcSet_triple_lt hk hℳ hinj₀ j (arc_inter_init_sub_one (by omega) hj)
      (card_triple_of_ne (by simp) (by simp) (by simp))
      (by rw [triple_image_three, hf0, hf1, hf2]) hacd hn_pos_nat
  have hsum_bound : (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) <
      (10 * c₀ + (12 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) := by
    by_cases hk1 : k = 1
    · subst hk1
      have hJ6 : J_odd = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} := by
        ext j; fin_cases j <;> simp [J_odd, omitted, m]
      have hsum6 : (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) <
          (6 * c₀) * (n : ℝ) ^ (4 * 1 - 2) := by
        rw [hJ6, sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_singleton, Fin.ext_iff]; omega), sum_singleton]
        have h1 := hbad_j1 ⟨1, by omega⟩ rfl
        have h2 := hbad_j2 ⟨2, by omega⟩ rfl
        have h4 := hbad_jm2 ⟨4, by omega⟩ (by dsimp [m])
        have h5 := hbad_jm1 ⟨5, by omega⟩ (by dsimp [m])
        linarith
      refine hsum6.trans (mul_lt_mul_of_pos_right ?_ (pow_pos hn_pos _))
      have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmε : 0 ≤ (12 + 24 * (m : ℝ)) * ε₃ := by positivity
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hbad_jm3 : ∀ j : Fin m, j.1 = m - 3 →
          (#(badArcSet S₀ f₀ ℳ j) : ℝ) ≤ 6 * ε₃ * (n : ℝ) ^ (4 * k - 2) := fun j hj ↦
        badArcSet_singleton_le hk2 hℳ hinj₀ j (arc_inter_init_sub_three (by omega) hj)
          (card_singleton _) (by rw [image_singleton, hf0]) (hmiss a)
      let J_int := (univ : Finset (Fin m)).filter fun j ↦ 4 ≤ j.1 ∧ j.1 + 4 ≤ m
      let J_fix : Finset (Fin m) :=
        {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨m - 3, by omega⟩, ⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩}
      have hJ_sub : J_odd ⊆ J_fix ∪ J_int := fun j hj ↦ by
        rcases (mem_filter.mp hj).2 with ⟨hj0, hjom⟩
        have hjom' : j.1 ≠ 3 := fun h ↦ hjom (Fin.ext h)
        have hlt := j.2
        rcases (by omega : j.1 = 1 ∨ j.1 = 2 ∨ (4 ≤ j.1 ∧ j.1 + 4 ≤ m) ∨
            j.1 = m - 3 ∨ j.1 = m - 2 ∨ j.1 = m - 1) with h | h | h | h | h | h
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]; left; exact h)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]; right; left; exact h)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]
            right; right; left; exact h)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]
            right; right; right; left; exact h)
        · exact mem_union_left _ (by
            simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff]
            right; right; right; right; exact h)
      have hJ_disj : Disjoint J_fix J_int := disjoint_left.mpr fun j hjF hjI ↦ by
        rcases (mem_filter.mp hjI).2 with ⟨h4, h4m⟩
        simp only [J_fix, mem_insert, mem_singleton, Fin.ext_iff] at hjF
        rcases hjF with h | h | h | h | h <;> omega
      have hsum_le : (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) ≤
          (∑ j ∈ J_fix, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) +
            (∑ j ∈ J_int, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) := by
        rw [← sum_union hJ_disj]
        exact sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hfix_lt : (∑ j ∈ J_fix, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) <
          (6 * c₀ + 6 * ε₃) * (n : ℝ) ^ (4 * k - 2) := by
        dsimp only [J_fix]
        rw [sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega),
          sum_insert (by simp only [mem_singleton, Fin.ext_iff]; omega), sum_singleton]
        have h1 := hbad_j1 ⟨1, by omega⟩ rfl
        have h2 := hbad_j2 ⟨2, by omega⟩ rfl
        have hm3 := hbad_jm3 ⟨m - 3, by omega⟩ rfl
        have hm2 := hbad_jm2 ⟨m - 2, by omega⟩ rfl
        have hm1 := hbad_jm1 ⟨m - 1, by omega⟩ rfl
        have hrhs : c₀ * (n : ℝ) ^ (4 * k - 2) + 2 * c₀ * (n : ℝ) ^ (4 * k - 2) +
              6 * ε₃ * (n : ℝ) ^ (4 * k - 2) + 2 * c₀ * (n : ℝ) ^ (4 * k - 2) +
              c₀ * (n : ℝ) ^ (4 * k - 2) =
            (6 * c₀ + 6 * ε₃) * (n : ℝ) ^ (4 * k - 2) := by ring
        linarith
      have hint_le := sum_badArcSet_internal_le hk2 hε₃ hmiss hinj₀
      calc (∑ j ∈ J_odd, (#(badArcSet S₀ f₀ ℳ j) : ℝ))
          ≤ (∑ j ∈ J_fix, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) +
              (∑ j ∈ J_int, (#(badArcSet S₀ f₀ ℳ j) : ℝ)) := hsum_le
        _ < (6 * c₀ + 6 * ε₃) * (n : ℝ) ^ (4 * k - 2) +
              24 * (m : ℝ) * ε₃ * (n : ℝ) ^ (4 * k - 2) := add_lt_add_of_lt_of_le hfix_lt hint_le
        _ = (6 * c₀ + (6 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) := by ring
        _ < (10 * c₀ + (12 + 24 * (m : ℝ)) * ε₃) * (n : ℝ) ^ (4 * k - 2) := by
            refine mul_lt_mul_of_pos_right ?_ (pow_pos hn_pos _)
            linarith
  exact local_forcing_core hk hconst hn hdisj hunion hV₁ hV₂ sigma3 omitted
    f₀ hinj₀ (tuple4_part_mem (by omega) sigma3 ha hc hd hb) hf₀_bad
    (fun j hj0 hjom ↦ sigma3_arc_odd hk hj0 fun h ↦ hjom (Fin.ext h)) h_no_emb hsum_bound

/-- **Claim 4.14(ii)**:
if `{a, c, d, b}` is a bad edge with `a, c ∈ V_i` and `b, d ∈ V_{3-i}`, then either
`max {d_ℳ({c, d, b}), d_ℳ({a, c, d})} ≥ c₀ * n` or `max {d_ℳ({a, c}), d_ℳ({b, d})} ≥ c₀ * n^2`.
-/
theorem local_forcing_cross {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₃ : ℝ} (hc₀ : 0 < c₀) (hε₃ : 0 < ε₃)
    (hconst : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b c d : V}
    (hparts : (a ∈ V₁ ∧ c ∈ V₁ ∧ b ∈ V₂ ∧ d ∈ V₂) ∨ (a ∈ V₂ ∧ c ∈ V₂ ∧ b ∈ V₁ ∧ d ∈ V₁))
    (hbad : {a, c, d, b} ∈ badEdges H V₁ V₂) :
    (c₀ * (Fintype.card V : ℝ) ≤ (setCodegree (missingEdges H V₁ V₂) {c, d, b} : ℝ)) ∨
      (c₀ * (Fintype.card V : ℝ) ≤ (setCodegree (missingEdges H V₁ V₂) {a, c, d} : ℝ)) ∨
      (c₀ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (missingEdges H V₁ V₂) {a, c} : ℝ)) ∨
      (c₀ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (missingEdges H V₁ V₂) {b, d} : ℝ)) := by
  by_contra hneg; push Not at hneg
  rcases hneg with ⟨hcdb, hacd, hac, hbd⟩
  rcases hparts with ⟨ha, hc, hb, hd⟩ | ⟨ha, hc, hb, hd⟩
  · exact local_forcing_cross_aux hk hc₀ hε₃ hconst hn hfree hdisj hunion hV₁ hV₂ hmiss
      ha hc hb hd hbad hcdb hacd hac hbd
  · rw [missingEdges_comm H hdisj] at hcdb hacd hac hbd hmiss
    rw [badEdges_comm H hdisj] at hbad
    exact local_forcing_cross_aux hk hc₀ hε₃ hconst hn hfree hdisj.symm
      (union_comm V₁ V₂ ▸ hunion) hV₂ hV₁ hmiss ha hc hb hd hbad hcdb hacd hac hbd

end Papers.arxiv_2606_22828
