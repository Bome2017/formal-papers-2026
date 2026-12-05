module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moment of Inertia of Finite Real Multisets

Defines the empirical mean `multisetMean A` and moment of inertia
`momentInertia A = ∑ a ∈ A, (a - multisetMean A)^2` (with convention `momentInertia 0 = 0`),
establishes the parallel-axis identity and translation invariance, and proves the three discrete
perturbation lemmas of Section 3 of *The Pile Process on a Cycle*:

* `two_sided_movement`: simultaneous inward/outward unit steps on two
  elements `a_p ≤ a_q` increase average moment of inertia by `(a_q - a_p) + 1 - 1 / m`.
* `abs_momentInertia_sub_le_of_move_one`: moving one point by `±1` in a
  multiset of diameter `D` changes `I(A)` by at most `2 D + 1`.
* `momentInertia_le_cons` and `momentInertia_sub_erase_le`: adding a
  point never decreases `I(A)`, and removing a point from a multiset of diameter `D` decreases
  `I(A)` by at most `D^2`.

## Main declarations

* `Papers.arxiv_2606_08581.multisetMean`: average `(A.sum) / (A.card)` (zero when `A = 0`).
* `Papers.arxiv_2606_08581.momentInertia`: moment of inertia `∑ a ∈ A, (a - multisetMean A)^2`.
* `Papers.arxiv_2606_08581.momentInertia_eq_sum_sq_sub`: parallel-axis identity
  `I(A) = (A.map (· ^ 2)).sum - m * μ(A)^2`.
* `Papers.arxiv_2606_08581.momentInertia_map_add`: translation invariance
  `I(A.map (· + c)) = I(A)`.
* `Papers.arxiv_2606_08581.two_sided_movement`: Lemma `\label{lem:two-sided}`.
* `Papers.arxiv_2606_08581.abs_momentInertia_sub_le_of_move_one`: Lemma `\label{lem:moving-one}`.
* `Papers.arxiv_2606_08581.momentInertia_le_cons`,
  `Papers.arxiv_2606_08581.momentInertia_sub_erase_le`: Lemma `\label{lem:add-remove}`.

## Source correspondence

* `\label{sec:moment}` in `Pile2.tex` (`arXiv:2606.08581`):
  definition of `μ(A)` and `I(A)`, translation invariance, and Lemmas `\label{lem:two-sided}`,
  and `\label{lem:add-remove}`.

## Formalization Notes

None.
-/

@[expose] public section

open Multiset

namespace Papers.arxiv_2606_08581

/-- Empirical mean `μ(A) = (1 / |A|) ∑_{a ∈ A} a` of a finite multiset `A : Multiset ℝ` (totalized
to `0` when `A = 0`). -/
noncomputable def multisetMean (A : Multiset ℝ) : ℝ :=
  A.sum / (A.card : ℝ)

/-- Definitional unfolding of `multisetMean`. -/
theorem multisetMean_def (A : Multiset ℝ) : multisetMean A = A.sum / (A.card : ℝ) :=
  rfl

/-- `multisetMean 0 = 0`. -/
@[simp]
theorem multisetMean_zero : multisetMean 0 = 0 := by
  simp [multisetMean]

/-- `multisetMean {a} = a`. -/
@[simp]
theorem multisetMean_singleton (a : ℝ) : multisetMean {a} = a := by
  simp [multisetMean]

/-- `|A| * multisetMean A = A.sum`. -/
theorem card_mul_multisetMean (A : Multiset ℝ) :
    (A.card : ℝ) * multisetMean A = A.sum := by
  by_cases hA : A = 0
  · subst hA; simp
  · have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hA).ne'
    dsimp only [multisetMean]
    exact mul_div_cancel₀ _ hpos

private lemma sum_map_const_real (A : Multiset ℝ) (c : ℝ) :
    (A.map fun _ ↦ c).sum = (A.card : ℝ) * c := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

/-- Shifting all elements of a nonempty multiset `A` by `c` shifts `multisetMean A` by `c`. -/
theorem multisetMean_map_add {A : Multiset ℝ} (hA : A ≠ 0) (c : ℝ) :
    multisetMean (A.map (· + c)) = multisetMean A + c := by
  have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hA).ne'
  dsimp only [multisetMean]
  rw [Multiset.card_map, Multiset.sum_map_add, Multiset.map_id', sum_map_const_real, add_div,
    mul_div_cancel_left₀ _ hpos]

/-- Moment of inertia `I(A) = ∑_{a ∈ A} (a - μ(A))^2` of a finite multiset `A : Multiset ℝ`
(with `I(0) = 0`). -/
noncomputable def momentInertia (A : Multiset ℝ) : ℝ :=
  (A.map fun a ↦ (a - multisetMean A) ^ 2).sum

/-- Definitional unfolding of `momentInertia`. -/
theorem momentInertia_def (A : Multiset ℝ) :
    momentInertia A = (A.map fun a ↦ (a - multisetMean A) ^ 2).sum :=
  rfl

/-- `momentInertia 0 = 0`. -/
@[simp]
theorem momentInertia_zero : momentInertia 0 = 0 := by
  simp [momentInertia]

/-- `momentInertia {a} = 0`. -/
@[simp]
theorem momentInertia_singleton (a : ℝ) : momentInertia {a} = 0 := by
  simp [momentInertia]

/-- `0 ≤ momentInertia A` for every multiset `A`. -/
theorem momentInertia_nonneg (A : Multiset ℝ) : 0 ≤ momentInertia A :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact sq_nonneg _

private lemma sum_map_sub_sq_eq (A : Multiset ℝ) (μ : ℝ) :
    (A.map fun a ↦ (a - μ) ^ 2).sum =
      (A.map fun a ↦ a ^ 2).sum - 2 * μ * A.sum + (A.card : ℝ) * μ ^ 2 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

/-- Parallel-axis identity: `I(A) = ∑_{a ∈ A} a^2 - |A| * μ(A)^2`. -/
theorem momentInertia_eq_sum_sq_sub (A : Multiset ℝ) :
    momentInertia A = (A.map fun a ↦ a ^ 2).sum - (A.card : ℝ) * multisetMean A ^ 2 := by
  dsimp only [momentInertia]
  rw [sum_map_sub_sq_eq, ← card_mul_multisetMean A]
  ring

/-- Translation invariance: `I(A.map (· + c)) = I(A)` for all `A : Multiset ℝ` and `c : ℝ`. -/
theorem momentInertia_map_add (A : Multiset ℝ) (c : ℝ) :
    momentInertia (A.map (· + c)) = momentInertia A := by
  by_cases hA : A = 0
  · subst hA; simp
  · dsimp only [momentInertia]
    rw [Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [multisetMean_map_add hA c]
    ring

/-- Exact identity for inserting a point `b` into a multiset `B`:
`I(b ::ₘ B) = I(B) + (|B| / (|B| + 1)) * (b - μ(B))^2`. -/
theorem momentInertia_cons (b : ℝ) (B : Multiset ℝ) :
    momentInertia (b ::ₘ B) =
      momentInertia B + ((B.card : ℝ) / ((B.card : ℝ) + 1)) * (b - multisetMean B) ^ 2 := by
  by_cases hB : B = 0
  · subst hB; simp
  · have hm : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hB).ne'
    have hm1 : (B.card : ℝ) + 1 ≠ 0 := by positivity
    rw [momentInertia_eq_sum_sq_sub, momentInertia_eq_sum_sq_sub]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have hmean : multisetMean (b ::ₘ B) =
        (b + (B.card : ℝ) * multisetMean B) / ((B.card : ℝ) + 1) := by
      dsimp only [multisetMean]
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      rw [← card_mul_multisetMean B, mul_div_cancel_left₀ _ hm]
    rw [hmean]
    field_simp [hm, hm1]
    ring

/-- Exact identity for shifting a single element `a` in `a ::ₘ B` to `a + ε`:
`I((a + ε) ::ₘ B) - I(a ::ₘ B) = 2 * ε * (a - μ(a ::ₘ B)) + ε^2 * (1 - 1 / (|B| + 1))`. -/
theorem momentInertia_cons_add_sub (a ε : ℝ) (B : Multiset ℝ) :
    momentInertia ((a + ε) ::ₘ B) - momentInertia (a ::ₘ B) =
      2 * ε * (a - multisetMean (a ::ₘ B)) +
        ε ^ 2 * (1 - 1 / ((B.card : ℝ) + 1)) := by
  have hm1 : (B.card : ℝ) + 1 ≠ 0 := by positivity
  rw [momentInertia_eq_sum_sq_sub, momentInertia_eq_sum_sq_sub]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
  have hmean1 : multisetMean ((a + ε) ::ₘ B) =
      multisetMean (a ::ₘ B) + ε / ((B.card : ℝ) + 1) := by
    dsimp only [multisetMean]
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring
  rw [hmean1]
  field_simp [hm1]
  ring

/-- **Lemma (`\label{lem:two-sided}`, two-sided movement)**: if `a_p` is replaced by `a_p - 1` in
`A⁻` and `a_q` is replaced by `a_q + 1` in `A⁺` inside `A = a_p ::ₘ a_q ::ₘ R` (`m = |A|`), then
`(1 / 2) * I(A⁻) + (1 / 2) * I(A⁺) = I(A) + (a_q - a_p) + 1 - 1 / m`. -/
theorem two_sided_movement (a_p a_q : ℝ) (R : Multiset ℝ) :
    let A := a_p ::ₘ a_q ::ₘ R
    let A_minus := (a_p - 1) ::ₘ a_q ::ₘ R
    let A_plus := a_p ::ₘ (a_q + 1) ::ₘ R
    (1 / 2 : ℝ) * momentInertia A_minus + (1 / 2 : ℝ) * momentInertia A_plus =
      momentInertia A + (a_q - a_p) + 1 - 1 / (A.card : ℝ) := by
  intro A A_minus A_plus
  have hminus : momentInertia A_minus - momentInertia A =
      2 * (-1) * (a_p - multisetMean A) +
        (-1 : ℝ) ^ 2 * (1 - 1 / (((a_q ::ₘ R).card : ℝ) + 1)) := by
    simpa [A_minus, A, sub_eq_add_neg] using momentInertia_cons_add_sub a_p (-1) (a_q ::ₘ R)
  have hA_plus_eq : A_plus = (a_q + 1) ::ₘ a_p ::ₘ R := Multiset.cons_swap _ _ _
  have hA_eq : A = a_q ::ₘ a_p ::ₘ R := Multiset.cons_swap _ _ _
  have hplus : momentInertia A_plus - momentInertia A =
      2 * (1 : ℝ) * (a_q - multisetMean A) +
        (1 : ℝ) ^ 2 * (1 - 1 / (((a_p ::ₘ R).card : ℝ) + 1)) := by
    rw [hA_plus_eq, hA_eq]
    exact momentInertia_cons_add_sub a_q 1 (a_p ::ₘ R)
  have hcard1 : (((a_q ::ₘ R).card : ℝ) + 1) = (A.card : ℝ) := by
    simp [A]
  have hcard2 : (((a_p ::ₘ R).card : ℝ) + 1) = (A.card : ℝ) := by
    simp [A]
  rw [hcard1] at hminus
  rw [hcard2] at hplus
  linarith

/-- If every element `x ∈ A` satisfies `lo ≤ x` and `x ≤ hi`, then
`lo ≤ multisetMean A` and `multisetMean A ≤ hi`. -/
theorem multisetMean_mem_Icc {A : Multiset ℝ} (hA : A ≠ 0) {lo hi : ℝ}
    (hlo : ∀ x ∈ A, lo ≤ x) (hhi : ∀ x ∈ A, x ≤ hi) :
    lo ≤ multisetMean A ∧ multisetMean A ≤ hi := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hA)
  dsimp only [multisetMean]
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  refine ⟨?_, ?_⟩
  · calc lo * (A.card : ℝ) = (A.map fun _ ↦ lo).sum := by rw [sum_map_const_real, mul_comm]
      _ ≤ A.sum := Multiset.sum_map_le_sum (f := fun _ ↦ lo) hlo
  · calc A.sum ≤ (A.map fun _ ↦ hi).sum := Multiset.sum_le_sum_map (f := fun _ ↦ hi) hhi
      _ = hi * (A.card : ℝ) := by rw [sum_map_const_real, mul_comm]

/-- **Lemma (`\label{lem:moving-one}`, moving one point)**: if `A = a ::ₘ B` lies in an interval
of width `D` (`∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ D`) and `ε = 1` or `ε = -1`, then
`|I((a + ε) ::ₘ B) - I(a ::ₘ B)| ≤ 2 * D + 1`. -/
theorem abs_momentInertia_sub_le_of_move_one {a ε D : ℝ} {B : Multiset ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hdiam : ∀ x ∈ a ::ₘ B, ∀ y ∈ a ::ₘ B, |x - y| ≤ D) :
    |momentInertia ((a + ε) ::ₘ B) - momentInertia (a ::ₘ B)| ≤ 2 * D + 1 := by
  have hdiff := momentInertia_cons_add_sub a ε B
  have hA : (a ::ₘ B) ≠ 0 := Multiset.cons_ne_zero
  have hlo : ∀ x ∈ a ::ₘ B, a - D ≤ x := fun x hx ↦ by
    have h := abs_sub_le_iff.mp (hdiam a (Multiset.mem_cons_self a B) x hx)
    linarith
  have hhi : ∀ x ∈ a ::ₘ B, x ≤ a + D := fun x hx ↦ by
    have h := abs_sub_le_iff.mp (hdiam x hx a (Multiset.mem_cons_self a B))
    linarith
  obtain ⟨hmean_lo, hmean_hi⟩ := multisetMean_mem_Icc hA hlo hhi
  have habs_mean : |a - multisetMean (a ::ₘ B)| ≤ D := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hm1 : (1 : ℝ) ≤ (B.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) B.card]
  have hinv_nn : 0 ≤ 1 / ((B.card : ℝ) + 1) := by positivity
  have hinv_le : 1 / ((B.card : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
  rw [hdiff]
  rcases hε with rfl | rfl
  · have h1 : |2 * (1 : ℝ) * (a - multisetMean (a ::ₘ B))| ≤ 2 * D := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 * 1)]
      linarith
    have h2 : |(1 : ℝ) ^ 2 * (1 - 1 / ((B.card : ℝ) + 1))| ≤ 1 := by
      rw [one_pow, one_mul, abs_of_nonneg (by linarith)]
      linarith
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h1 : |2 * (-1 : ℝ) * (a - multisetMean (a ::ₘ B))| ≤ 2 * D := by
      rw [abs_mul, show |2 * (-1 : ℝ)| = 2 by norm_num]
      linarith
    have h2 : |(-1 : ℝ) ^ 2 * (1 - 1 / ((B.card : ℝ) + 1))| ≤ 1 := by
      rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, abs_of_nonneg (by linarith)]
      linarith
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Lemma (`\label{lem:add-remove}` (i), adding a point)**: `I(A) ≤ I(b ::ₘ A)`. -/
theorem momentInertia_le_cons (b : ℝ) (A : Multiset ℝ) :
    momentInertia A ≤ momentInertia (b ::ₘ A) := by
  rw [momentInertia_cons]
  have hnn : 0 ≤ ((A.card : ℝ) / ((A.card : ℝ) + 1)) * (b - multisetMean A) ^ 2 := by
    positivity
  linarith

/-- **Lemma (`\label{lem:add-remove}` (ii), removing a point)**: if `b ∈ A` and `A` has diameter
at most `D`, then `I(A) - I(A.erase b) ≤ D ^ 2`. -/
theorem momentInertia_sub_erase_le {A : Multiset ℝ} {b D : ℝ} (hb : b ∈ A)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ D) :
    momentInertia A - momentInertia (A.erase b) ≤ D ^ 2 := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.erase_cons_head, momentInertia_cons]
  by_cases hB : B = 0
  · subst hB; simp [sq_nonneg D]
  · have hlo : ∀ x ∈ B, b - D ≤ x := fun x hx ↦ by
      have h := abs_sub_le_iff.mp
        (hdiam b (Multiset.mem_cons_self b B) x (Multiset.mem_cons_of_mem hx))
      linarith
    have hhi : ∀ x ∈ B, x ≤ b + D := fun x hx ↦ by
      have h := abs_sub_le_iff.mp
        (hdiam x (Multiset.mem_cons_of_mem hx) b (Multiset.mem_cons_self b B))
      linarith
    obtain ⟨hmean_lo, hmean_hi⟩ := multisetMean_mem_Icc hB hlo hhi
    have habs : |b - multisetMean B| ≤ D := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hsq : (b - multisetMean B) ^ 2 ≤ D ^ 2 := by
      nlinarith [abs_nonneg (b - multisetMean B), sq_abs (b - multisetMean B)]
    have hratio : ((B.card : ℝ) / ((B.card : ℝ) + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hratio_nn : 0 ≤ ((B.card : ℝ) / ((B.card : ℝ) + 1)) := by positivity
    nlinarith

end Papers.arxiv_2606_08581
