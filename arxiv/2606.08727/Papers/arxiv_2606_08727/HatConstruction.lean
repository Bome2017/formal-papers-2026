module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Approximation.MuntzSzasz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit Hat-Function Construction and $L^2([0, 1])$ Gram Structure

Formalizes the basic hat function, multi-hat functions, iterated compositional hat functions,
their Kronecker-product representation, and the exact $L^2([0, 1])$ norm and normalized inner
product formulas from Section 4 of Elbrächter and Petersen (arXiv:2606.08727).

## Main declarations

* Basic hat function: `hatFn`, `hatFn_eq_relu`, `continuous_hatFn`, `hatFn_nonneg`,
  `hatFn_le_one`, `hatFn_eq_zero_of_not_mem_Icc`, `hatFn_one_sub`, `integral_hatFn_sq`.
* Multi-hat functions: `multiHatFn`, `continuous_multiHatFn`, `multiHatFn_nonneg`,
  `multiHatFn_le_one`, `multiHatFn_eq_zero_of_not_mem_Icc`, `multiHatFn_one_sub`,
  `integral_multiHatFn_mul`.
* Compositional hat functions and Kronecker representation: `kroneckerBool`, `doubleRevMask`,
  `composedHatFn`, `composedHatMask`, `composedHatFn_eq_multiHatFn_kronecker`.
* $L^2([0, 1])$ embeddings and Gram identities: `composedHatLp`, `inner_composedHatLp`,
  `norm_composedHatLp`, `norm_composedHatLp_pos`, `normalizedInner_composedHatLp`,
  `composedHatLp_injective`.

## Source correspondence

`arxiv_version.tex`, Section 4:
* `def:ToySpoon`: `hatFn`, `multiHatFn`, `composedHatFn`, `composedHatLp`.
* `lem:F_nip`: `composedHatMask`, `composedHatFn_eq_multiHatFn_kronecker`, `inner_composedHatLp`,
  `norm_composedHatLp`, `normalizedInner_composedHatLp`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_08727

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Finset RealInnerProductSpace

/-! ### 1. Basic Hat Function -/

/-- The basic piecewise-linear hat function supported on `[0, 1]`, taking `2 * x` on `[0, 1 / 2)`
and `2 * (1 - x)` on `[1 / 2, 1]`. -/
def hatFn (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 / 2 then 2 * x
  else if 1 / 2 ≤ x ∧ x ≤ 1 then 2 * (1 - x)
  else 0

/-- Definitional equation for `hatFn`. -/
theorem hatFn_def (x : ℝ) :
    hatFn x = if 0 ≤ x ∧ x < 1 / 2 then 2 * x else if 1 / 2 ≤ x ∧ x ≤ 1 then 2 * (1 - x)
      else 0 := rfl

/-- Exact two-piece ReLU representation of `hatFn`. -/
theorem hatFn_eq_relu (x : ℝ) :
    hatFn x = 2 * Real.relu x - 4 * Real.relu (x - 1 / 2) + 2 * Real.relu (x - 1) := by
  rw [hatFn_def, Real.relu_def, Real.relu_def, Real.relu_def]
  rcases lt_or_ge x 0 with hx0 | hx0
  · simp only [max_eq_left hx0.le, max_eq_left (by linarith : x - 1 / 2 ≤ 0),
      max_eq_left (by linarith : x - 1 ≤ 0)]
    split_ifs <;> linarith
  · rcases lt_or_ge x (1 / 2) with hx12 | hx12
    · simp only [max_eq_right hx0, max_eq_left (by linarith : x - 1 / 2 ≤ 0),
        max_eq_left (by linarith : x - 1 ≤ 0), hx0, hx12, and_self, ↓reduceIte]
      ring
    · rcases le_or_gt x 1 with hx1 | hx1
      · simp only [max_eq_right hx0, max_eq_right (by linarith : 0 ≤ x - 1 / 2),
          max_eq_left (by linarith : x - 1 ≤ 0), not_lt.mpr hx12, and_false, ↓reduceIte,
          hx12, hx1, and_self]
        ring
      · simp only [max_eq_right hx0, max_eq_right (by linarith : 0 ≤ x - 1 / 2),
          max_eq_right (by linarith : 0 ≤ x - 1)]
        split_ifs with h1 h2
        · linarith [h1.2]
        · linarith [h2.2]
        · ring

/-- Continuity of `hatFn` on `ℝ`. -/
@[fun_prop] theorem continuous_hatFn : Continuous hatFn := by
  rw [show hatFn = fun x ↦
      2 * Real.relu x - 4 * Real.relu (x - 1 / 2) + 2 * Real.relu (x - 1) from
    funext hatFn_eq_relu]
  fun_prop

/-- `hatFn` is everywhere nonnegative. -/
theorem hatFn_nonneg (x : ℝ) : 0 ≤ hatFn x := by
  rw [hatFn_def]
  split_ifs <;> linarith

/-- `hatFn` is everywhere bounded above by `1`. -/
theorem hatFn_le_one (x : ℝ) : hatFn x ≤ 1 := by
  rw [hatFn_def]
  split_ifs <;> linarith

/-- `hatFn` vanishes outside `Set.Ioo 0 1`. -/
theorem hatFn_eq_zero_of_not_mem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) : hatFn x = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rw [hatFn_def]
  rcases hx with hx0 | hx1
  · split_ifs with h1 h2 <;> linarith
  · split_ifs with h1 h2 <;> linarith

/-- `hatFn` vanishes outside `Set.Icc 0 1`. -/
theorem hatFn_eq_zero_of_not_mem_Icc {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) : hatFn x = 0 :=
  hatFn_eq_zero_of_not_mem_Ioo fun h ↦ hx ⟨h.1.le, h.2.le⟩

@[simp, grind =] theorem hatFn_zero : hatFn 0 = 0 :=
  hatFn_eq_zero_of_not_mem_Ioo (by simp)

@[simp, grind =] theorem hatFn_one : hatFn 1 = 0 :=
  hatFn_eq_zero_of_not_mem_Ioo (by simp)

@[grind =] theorem hatFn_half : hatFn (1 / 2) = 1 := by
  rw [hatFn_def]
  norm_num

@[simp] theorem hatFn_inv_two : hatFn 2⁻¹ = 1 := by
  rw [← one_div]
  exact hatFn_half

private lemma hatFn_eq_two_mul_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    hatFn x = 2 * x := by
  rw [hatFn_def]
  split_ifs with hlt1 hlt2
  · rfl
  · have hx : x = 1 / 2 := le_antisymm h1 hlt2.1
    subst hx
    norm_num
  · exfalso
    have hge : 1 / 2 ≤ x := not_lt.mp fun h ↦ hlt1 ⟨h0, h⟩
    exact hlt2 ⟨hge, by linarith⟩

private lemma hatFn_eq_two_mul_one_sub_of_mem_Icc {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) :
    hatFn x = 2 * (1 - x) := by
  rw [hatFn_def]
  split_ifs with hlt1 hlt2
  · exfalso; linarith [hlt1.2]
  · rfl
  · exfalso; exact hlt2 ⟨h0, h1⟩

/-- Symmetry of `hatFn` about `x = 1 / 2`. -/
theorem hatFn_one_sub (x : ℝ) : hatFn (1 - x) = hatFn x := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.2],
      hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.1]]
  · rcases le_or_gt x (1 / 2) with hx12 | hx12
    · rw [hatFn_eq_two_mul_one_sub_of_mem_Icc (by linarith) (by linarith),
        hatFn_eq_two_mul_of_mem_Icc hx0 hx12]
      ring
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [hatFn_eq_two_mul_of_mem_Icc (by linarith) (by linarith),
          hatFn_eq_two_mul_one_sub_of_mem_Icc hx12.le hx1]
      · rw [hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.1],
          hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.2]]

private lemma hatFn_nat_sub_nat (a b : ℕ) : hatFn ((a : ℝ) - b) = 0 := by
  refine hatFn_eq_zero_of_not_mem_Ioo fun h ↦ ?_
  rcases le_or_gt a b with hab | hab
  · have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    linarith [h.1]
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
    linarith [h.2]

/-- Squared $L^2([0, 1])$ integral of `hatFn`. -/
theorem integral_hatFn_sq : ∫ x in (0 : ℝ)..1, hatFn x ^ 2 = 1 / 3 := by
  have hi₁ : IntervalIntegrable (fun x ↦ hatFn x ^ 2) volume 0 (1 / 2) :=
    (continuous_hatFn.pow 2).intervalIntegrable 0 (1 / 2)
  have hi₂ : IntervalIntegrable (fun x ↦ hatFn x ^ 2) volume (1 / 2) 1 :=
    (continuous_hatFn.pow 2).intervalIntegrable (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), hatFn x ^ 2 = ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [hatFn_eq_two_mul_of_mem_Icc hx.1 hx.2]
    ring
  have h2 : ∫ x in (1 / 2 : ℝ)..1, hatFn x ^ 2 =
      ∫ x in (1 / 2 : ℝ)..1, 4 * (1 - x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [hatFn_eq_two_mul_one_sub_of_mem_Icc hx.1 hx.2]
    ring
  have hsub : ∫ x in (1 / 2 : ℝ)..1, 4 * (1 - x) ^ 2 =
      ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ 4 * y ^ 2) 1]
    norm_num
  have hval : ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 = 1 / 6 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [h1, h2, hsub, hval]
  norm_num

/-! ### 2. Multi-Hat Functions -/

/-- Superposition of scaled and shifted `hatFn` copies parameterized by a Boolean mask
`a : Fin m → Bool`. -/
def multiHatFn {m : ℕ} (a : Fin m → Bool) (x : ℝ) : ℝ :=
  ∑ j : Fin m, if a j then hatFn ((m : ℝ) * x - j) else 0

/-- Definitional equation for `multiHatFn`. -/
theorem multiHatFn_def {m : ℕ} (a : Fin m → Bool) (x : ℝ) :
    multiHatFn a x = ∑ j : Fin m, if a j then hatFn ((m : ℝ) * x - j) else 0 := rfl

/-- Continuity of `multiHatFn a` on `ℝ`. -/
@[fun_prop] theorem continuous_multiHatFn {m : ℕ} (a : Fin m → Bool) :
    Continuous (multiHatFn a) := by
  rw [show multiHatFn a = fun x ↦ ∑ j : Fin m, if a j then hatFn ((m : ℝ) * x - j) else 0 from
    funext (multiHatFn_def a)]
  have hterm : ∀ j : Fin m, Continuous (fun x ↦ if a j then hatFn ((m : ℝ) * x - j) else 0) :=
    fun j ↦ by
      by_cases hj : a j = true
      · simp only [hj, ↓reduceIte]; fun_prop
      · simp only [hj, ↓reduceIte, Bool.false_eq_true]; exact continuous_const
  suffices h : ∀ s : Finset (Fin m),
      Continuous (fun x ↦ ∑ j ∈ s, if a j then hatFn ((m : ℝ) * x - j) else 0) from
    h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (hterm j).add ih

private lemma hatFn_shift_eq_zero_of_ne {m : ℕ} {j k : Fin m} (hjk : j ≠ k) {x : ℝ}
    (hx : (m : ℝ) * x - j ∈ Set.Ioo (0 : ℝ) 1) :
    hatFn ((m : ℝ) * x - k) = 0 := by
  refine hatFn_eq_zero_of_not_mem_Ioo fun h ↦ ?_
  rcases Nat.lt_trichotomy j.1 k.1 with hlt | heq | hgt
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    linarith [hx.2, h.1]
  · exact hjk (Fin.ext heq)
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
    linarith [hx.1, h.2]

private lemma hatFn_shift_mul_eq_zero_of_ne {m : ℕ} {j k : Fin m} (hjk : j ≠ k) (x : ℝ) :
    hatFn ((m : ℝ) * x - j) * hatFn ((m : ℝ) * x - k) = 0 := by
  by_cases hj : (m : ℝ) * x - j ∈ Set.Ioo (0 : ℝ) 1
  · rw [hatFn_shift_eq_zero_of_ne hjk hj, mul_zero]
  · rw [hatFn_eq_zero_of_not_mem_Ioo hj, zero_mul]

/-- `multiHatFn a` is everywhere nonnegative. -/
theorem multiHatFn_nonneg {m : ℕ} (a : Fin m → Bool) (x : ℝ) : 0 ≤ multiHatFn a x :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hatFn_nonneg _; exact le_rfl]

/-- `multiHatFn a` is everywhere bounded above by `1`. -/
theorem multiHatFn_le_one {m : ℕ} (a : Fin m → Bool) (x : ℝ) : multiHatFn a x ≤ 1 := by
  rw [multiHatFn_def]
  by_cases hex : ∃ j : Fin m, (m : ℝ) * x - j ∈ Set.Ioo (0 : ℝ) 1
  · obtain ⟨j, hj⟩ := hex
    rw [Finset.sum_eq_single j]
    · split_ifs <;> [exact hatFn_le_one _; norm_num]
    · intro k _ hkj
      rw [hatFn_shift_eq_zero_of_ne hkj.symm hj, ite_self]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro j _
      rw [hatFn_eq_zero_of_not_mem_Ioo (hex j), ite_self]

/-- `multiHatFn a` vanishes outside `Set.Ioo 0 1`. -/
theorem multiHatFn_eq_zero_of_not_mem_Ioo {m : ℕ} (a : Fin m → Bool) {x : ℝ}
    (hx : x ∉ Set.Ioo (0 : ℝ) 1) : multiHatFn a x = 0 := by
  rw [multiHatFn_def, Finset.sum_eq_zero]
  intro j _
  suffices h : hatFn ((m : ℝ) * x - j) = 0 by simp [h]
  refine hatFn_eq_zero_of_not_mem_Ioo fun h ↦ hx ⟨?_, ?_⟩
  · by_contra! hx0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith [mul_nonpos_of_nonneg_of_nonpos hm0 hx0, h.1]
  · by_contra! hx1
    have hj1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    have hm1 : (m : ℝ) ≤ (m : ℝ) * x := le_mul_of_one_le_right (Nat.cast_nonneg m) hx1
    linarith [h.2]

/-- `multiHatFn a` vanishes outside `Set.Icc 0 1`. -/
theorem multiHatFn_eq_zero_of_not_mem_Icc {m : ℕ} (a : Fin m → Bool) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : multiHatFn a x = 0 :=
  multiHatFn_eq_zero_of_not_mem_Ioo a fun h ↦ hx ⟨h.1.le, h.2.le⟩

@[simp, grind =] theorem multiHatFn_zero {m : ℕ} (a : Fin m → Bool) : multiHatFn a 0 = 0 :=
  multiHatFn_eq_zero_of_not_mem_Ioo a (by simp)

@[simp, grind =] theorem multiHatFn_one {m : ℕ} (a : Fin m → Bool) : multiHatFn a 1 = 0 :=
  multiHatFn_eq_zero_of_not_mem_Ioo a (by simp)

/-- Reflecting `multiHatFn a` about `1 / 2` reverses the mask `a` via `Fin.rev`. -/
theorem multiHatFn_one_sub {m : ℕ} (a : Fin m → Bool) (x : ℝ) :
    multiHatFn a (1 - x) = multiHatFn (fun j ↦ a j.rev) x := by
  rw [multiHatFn_def, multiHatFn_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  have hrev : ((j.rev : Fin m) : ℝ) = (m : ℝ) - 1 - (j : ℝ) := by
    have hj : j.1 + 1 ≤ m := j.isLt
    simp only [Fin.val_rev]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have harg : (m : ℝ) * (1 - x) - (j : ℝ) = 1 - ((m : ℝ) * x - (j.rev : Fin m)) := by
    rw [hrev]; ring
  simp only [Fin.revPerm_apply, Fin.rev_rev, harg, hatFn_one_sub]

/-- Evaluation of `multiHatFn a` at the midpoint of the `j`-th subinterval recovers `a j`. -/
theorem multiHatFn_eval_midpoint {m : ℕ} (a : Fin m → Bool) (j : Fin m) :
    multiHatFn a (((j : ℝ) + 1 / 2) / (m : ℝ)) = if a j then 1 else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  have harg : (m : ℝ) * (((j : ℝ) + 1 / 2) / (m : ℝ)) - j = 1 / 2 := by
    field_simp [hm0]; ring
  rw [multiHatFn_def, Finset.sum_eq_single j]
  · rw [harg, hatFn_half]
  · intro k _ hkj
    have hjmem : (m : ℝ) * (((j : ℝ) + 1 / 2) / (m : ℝ)) - j ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [harg]; constructor <;> norm_num
    rw [hatFn_shift_eq_zero_of_ne hkj.symm hjmem, ite_self]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Pointwise product of two multi-hat functions reduces to a single sum of squared hat terms. -/
theorem multiHatFn_mul_multiHatFn {m : ℕ} (a b : Fin m → Bool) (x : ℝ) :
    multiHatFn a x * multiHatFn b x =
      ∑ j : Fin m, if a j && b j then hatFn ((m : ℝ) * x - j) ^ 2 else 0 := by
  simp only [multiHatFn_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · cases a j <;> cases b j <;> simp [sq]
  · intro k _ hkj
    have hmul := hatFn_shift_mul_eq_zero_of_ne hkj x
    split_ifs
    · exact hmul
    all_goals simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma integral_hatFn_shift_sq {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∫ x in (0 : ℝ)..1, hatFn ((m : ℝ) * x - j) ^ 2 = 1 / (3 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsub : ∫ x in (0 : ℝ)..1, hatFn ((m : ℝ) * x - j) ^ 2 =
      (m : ℝ)⁻¹ * ∫ y in (-(j : ℝ))..((m : ℝ) - j), hatFn y ^ 2 := by
    simpa [smul_eq_mul, mul_zero, zero_sub, mul_one] using
      intervalIntegral.integral_comp_mul_sub (fun y : ℝ ↦ hatFn y ^ 2) hm_ne (j : ℝ)
        (a := 0) (b := 1)
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun y ↦ hatFn y ^ 2) volume u v :=
    fun u v ↦ (continuous_hatFn.pow 2).intervalIntegrable u v
  have h1 : ∫ y in (-(j : ℝ))..0, hatFn y ^ 2 = 0 := by
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [Set.uIoc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) j])] at hy
    rw [hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [hy.2, h.1]]
    norm_num
  have h2 : ∫ y in (1 : ℝ)..((m : ℝ) - j), hatFn y ^ 2 = 0 := by
    have hj1 : (1 : ℝ) ≤ (m : ℝ) - j := by
      have : (j : ℕ) + 1 ≤ m := j.isLt
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [Set.uIoc_of_le hj1] at hy
    rw [hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [hy.1, h.2]]
    norm_num
  have hsplit : ∫ y in (-(j : ℝ))..((m : ℝ) - j), hatFn y ^ 2 =
      (∫ y in (-(j : ℝ))..0, hatFn y ^ 2) +
        (∫ y in (0 : ℝ)..1, hatFn y ^ 2) +
        (∫ y in (1 : ℝ)..((m : ℝ) - j), hatFn y ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [hsub, hsplit, h1, h2, integral_hatFn_sq, zero_add, add_zero]
  field_simp [hm_ne]

/-- Exact $L^2([0, 1])$ inner product of two multi-hat functions `multiHatFn a` and
`multiHatFn b` (`1 ≤ m`). -/
theorem integral_multiHatFn_mul {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → Bool) :
    ∫ x in (0 : ℝ)..1, multiHatFn a x * multiHatFn b x =
      (#{j : Fin m | a j && b j} : ℝ) / (3 * (m : ℝ)) := by
  simp_rw [multiHatFn_mul_multiHatFn]
  rw [intervalIntegral.integral_finsetSum]
  · have hsum : (∑ j : Fin m, ∫ x in (0 : ℝ)..1,
        if a j && b j then hatFn ((m : ℝ) * x - j) ^ 2 else 0) =
        ∑ j : Fin m, if a j && b j then 1 / (3 * (m : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (a j && b j) = true
      · simp [hj, integral_hatFn_shift_sq hm j]
      · simp [hj]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  · intro j _
    by_cases hj : (a j && b j) = true
    · simp only [hj, ↓reduceIte]
      exact (continuous_hatFn.comp (by fun_prop)).pow 2 |>.intervalIntegrable 0 1
    · simp only [hj, ↓reduceIte, Bool.false_eq_true]
      exact intervalIntegrable_const

/-! ### 3. Compositional Hat Functions and Kronecker Product Representation -/

/-- Kronecker product of two Boolean masks `c : Fin N → Bool` and `d : Fin M → Bool`, ordered
blockwise via `finProdFinEquiv`. -/
def kroneckerBool {N M : ℕ} (c : Fin N → Bool) (d : Fin M → Bool) : Fin (N * M) → Bool :=
  fun idx ↦ c (finProdFinEquiv.symm idx).1 && d (finProdFinEquiv.symm idx).2

/-- Definitional equation for `kroneckerBool`. -/
theorem kroneckerBool_def {N M : ℕ} (c : Fin N → Bool) (d : Fin M → Bool) (idx : Fin (N * M)) :
    kroneckerBool c d idx =
      (c (finProdFinEquiv.symm idx).1 && d (finProdFinEquiv.symm idx).2) := rfl

@[simp, grind =] theorem kroneckerBool_apply {N M : ℕ} (c : Fin N → Bool) (d : Fin M → Bool)
    (j : Fin N) (t : Fin M) :
    kroneckerBool c d (finProdFinEquiv (j, t)) = (c j && d t) := by
  simp [kroneckerBool_def]

/-- Concatenation `(b, r(b))` of a mask `b : Fin m → Bool` with its reversed copy. -/
def doubleRevMask {m : ℕ} (b : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun t ↦ if h : (t : ℕ) < m then b ⟨t, h⟩ else b (Fin.rev ⟨(t : ℕ) - m, by omega⟩)

/-- Definitional equation for `doubleRevMask`. -/
theorem doubleRevMask_def {m : ℕ} (b : Fin m → Bool) (t : Fin (2 * m)) :
    doubleRevMask b t =
      if h : (t : ℕ) < m then b ⟨t, h⟩ else b (Fin.rev ⟨(t : ℕ) - m, by omega⟩) := rfl

private lemma doubleRevMask_castAdd {m : ℕ} (b : Fin m → Bool) (t : Fin m) :
    doubleRevMask b (Fin.cast (Nat.two_mul m).symm (Fin.castAdd m t)) = b t := by
  rw [doubleRevMask_def]
  simp

private lemma doubleRevMask_natAdd {m : ℕ} (b : Fin m → Bool) (t : Fin m) :
    doubleRevMask b (Fin.cast (Nat.two_mul m).symm (Fin.natAdd m t)) = b t.rev := by
  rw [doubleRevMask_def]
  simp

/-- Composing `multiHatFn b` with `hatFn` produces `multiHatFn (doubleRevMask b)`. -/
theorem multiHatFn_doubleRevMask {m : ℕ} (b : Fin m → Bool) (y : ℝ) :
    multiHatFn (doubleRevMask b) y = multiHatFn b (hatFn y) := by
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · rcases lt_trichotomy y (1 / 2) with hy12 | rfl | hy12
    · have hhat : hatFn y = 2 * y := hatFn_eq_two_mul_of_mem_Icc hy.1.le hy12.le
      rw [hhat, multiHatFn_def, multiHatFn_def]
      rw [← Equiv.sum_comp (Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm, Fin.sum_univ_add]
      have hfirst : (∑ t : Fin m, if doubleRevMask b
          ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.castAdd m t))
          then hatFn (((2 * m : ℕ) : ℝ) * y -
            ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.castAdd m t) : ℕ)) else 0) =
          ∑ t : Fin m, if b t then hatFn ((m : ℝ) * (2 * y) - t) else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hc : ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.castAdd m t)) =
            Fin.cast (Nat.two_mul m).symm (Fin.castAdd m t) := rfl
        rw [hc, doubleRevMask_castAdd]
        have hval : ((Fin.cast (Nat.two_mul m).symm (Fin.castAdd m t) : ℕ) : ℝ) = t := by simp
        rw [hval, show ((2 * m : ℕ) : ℝ) * y - t = (m : ℝ) * (2 * y) - t by push_cast; ring]
      have hsecond : (∑ t : Fin m, if doubleRevMask b
          ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.natAdd m t))
          then hatFn (((2 * m : ℕ) : ℝ) * y -
            ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.natAdd m t) : ℕ)) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hval : (((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.natAdd m t) : ℕ) : ℝ) =
            (m : ℝ) + t := by simp [add_comm]
        have harg : ((2 * m : ℕ) : ℝ) * y - ((m : ℝ) + t) ≤ 0 := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          push_cast
          nlinarith
        rw [hval, hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.1], ite_self]
      rw [hfirst, hsecond, add_zero]
    · have hzero : ∀ t : Fin (2 * m), hatFn (((2 * m : ℕ) : ℝ) * (1 / 2) - t) = 0 := fun t ↦ by
        rw [show ((2 * m : ℕ) : ℝ) * (1 / 2) - t = ((m : ℝ) - t) by push_cast; ring]
        exact hatFn_nat_sub_nat m t
      rw [hatFn_half, multiHatFn_one, multiHatFn_def, Finset.sum_eq_zero]
      intro t _
      rw [hzero t, ite_self]
    · have hhat : hatFn y = 2 * (1 - y) := hatFn_eq_two_mul_one_sub_of_mem_Icc hy12.le hy.2.le
      rw [hhat, show (2 : ℝ) * (1 - y) = 1 - (2 * y - 1) by ring, multiHatFn_one_sub]
      rw [multiHatFn_def, multiHatFn_def]
      rw [← Equiv.sum_comp (Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm, Fin.sum_univ_add]
      have hfirst : (∑ t : Fin m, if doubleRevMask b
          ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.castAdd m t))
          then hatFn (((2 * m : ℕ) : ℝ) * y -
            ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.castAdd m t) : ℕ)) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hval : (((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.castAdd m t) : ℕ) : ℝ) =
            t := by simp
        have harg : 1 ≤ ((2 * m : ℕ) : ℝ) * y - t := by
          have ht1 : (t : ℝ) + 1 ≤ m := by exact_mod_cast t.isLt
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          push_cast
          nlinarith
        rw [hval, hatFn_eq_zero_of_not_mem_Ioo fun h ↦ by linarith [h.2], ite_self]
      have hsecond : (∑ t : Fin m, if doubleRevMask b
          ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.natAdd m t))
          then hatFn (((2 * m : ℕ) : ℝ) * y -
            ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.natAdd m t) : ℕ)) else 0) =
          ∑ t : Fin m, if b t.rev then hatFn ((m : ℝ) * (2 * y - 1) - t) else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hc : ((Fin.castOrderIso (Nat.two_mul m)).toEquiv.symm (Fin.natAdd m t)) =
            Fin.cast (Nat.two_mul m).symm (Fin.natAdd m t) := rfl
        rw [hc, doubleRevMask_natAdd]
        have hval : ((Fin.cast (Nat.two_mul m).symm (Fin.natAdd m t) : ℕ) : ℝ) =
            (m : ℝ) + t := by simp [add_comm]
        rw [hval, show ((2 * m : ℕ) : ℝ) * y - ((m : ℝ) + t) = (m : ℝ) * (2 * y - 1) - t by
          push_cast; ring]
      rw [hfirst, hsecond, zero_add]
  · rw [multiHatFn_eq_zero_of_not_mem_Ioo _ hy, hatFn_eq_zero_of_not_mem_Ioo hy, multiHatFn_zero]

/-- Composition `multiHatFn b ∘ multiHatFn c` equals
`multiHatFn (kroneckerBool c (doubleRevMask b))` everywhere on `ℝ`. -/
theorem multiHatFn_comp_multiHatFn {N m : ℕ} (b : Fin m → Bool) (c : Fin N → Bool) (x : ℝ) :
    multiHatFn b (multiHatFn c x) = multiHatFn (kroneckerBool c (doubleRevMask b)) x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hc : multiHatFn c x = 0 := by simp [multiHatFn_def]
    rw [hc, multiHatFn_zero]
    simp [multiHatFn_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [multiHatFn_def]
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · have hNx0 : 0 ≤ (N : ℝ) * x := mul_nonneg (Nat.cast_nonneg N) hx.1.le
    have hNxN : (N : ℝ) * x < N := by
      simpa using mul_lt_mul_of_pos_left hx.2 (Nat.cast_pos.mpr hN)
    let j₀ : Fin N := ⟨Nat.floor ((N : ℝ) * x), (Nat.floor_lt hNx0).mpr hNxN⟩
    have hj₀_le : (j₀ : ℝ) ≤ (N : ℝ) * x := Nat.floor_le hNx0
    have hj₀_lt : (N : ℝ) * x < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) * x)
    rcases eq_or_lt_of_le hj₀_le with hfloor_eq | hfloor_lt
    · have hL : multiHatFn c x = 0 := by
        rw [multiHatFn_def, Finset.sum_eq_zero]
        intro j _
        rw [← hfloor_eq, hatFn_nat_sub_nat j₀.1 j.1, ite_self]
      have hR : multiHatFn (kroneckerBool c (doubleRevMask b)) x = 0 := by
        rw [multiHatFn_def, Finset.sum_eq_zero]
        intro idx _
        have hmul_eq : ((N * (2 * m) : ℕ) : ℝ) * x = ((2 * m * j₀.1 : ℕ) : ℝ) := by
          calc ((N * (2 * m) : ℕ) : ℝ) * x
              = (2 * (m : ℝ)) * ((N : ℝ) * x) := by push_cast; ring
            _ = (2 * (m : ℝ)) * (j₀ : ℝ) := by rw [hfloor_eq]
            _ = ((2 * m * j₀.1 : ℕ) : ℝ) := by push_cast; ring
        rw [hmul_eq, hatFn_nat_sub_nat (2 * m * j₀.1) idx.1, ite_self]
      rw [hL, multiHatFn_zero, hR]
    · have hy_mem : (N : ℝ) * x - j₀ ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor <;> linarith
      have hL : multiHatFn c x = if c j₀ then hatFn ((N : ℝ) * x - j₀) else 0 := by
        rw [multiHatFn_def, Finset.sum_eq_single j₀]
        · intro k _ hkj
          rw [hatFn_shift_eq_zero_of_ne hkj.symm hy_mem, ite_self]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      have hR : multiHatFn (kroneckerBool c (doubleRevMask b)) x =
          ∑ p : Fin N × Fin (2 * m),
            if c p.1 && doubleRevMask b p.2 then
              hatFn (((N * (2 * m) : ℕ) : ℝ) * x - (finProdFinEquiv p : ℕ))
            else 0 := by
        rw [multiHatFn_def, ← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [kroneckerBool_apply]
      have hR_col : (∑ p : Fin N × Fin (2 * m),
          if c p.1 && doubleRevMask b p.2 then
            hatFn (((N * (2 * m) : ℕ) : ℝ) * x - (finProdFinEquiv p : ℕ))
          else 0) =
          if c j₀ then multiHatFn (doubleRevMask b) ((N : ℝ) * x - j₀) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j₀]
        · by_cases hcj : c j₀ = true
          · simp only [hcj, ↓reduceIte, Bool.true_and, multiHatFn_def]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hfin : (finProdFinEquiv (j₀, t) : ℕ) = t.1 + (2 * m) * j₀.1 := rfl
            rw [hfin]
            rw [show ((N * (2 * m) : ℕ) : ℝ) * x - ((t.1 + (2 * m) * j₀.1 : ℕ) : ℝ) =
              ((2 * m : ℕ) : ℝ) * ((N : ℝ) * x - j₀) - t by push_cast; ring]
          · simp [hcj]
        · intro j _ hjj₀
          rw [Finset.sum_eq_zero]
          intro t _
          have hfin : (finProdFinEquiv (j, t) : ℕ) = t.1 + (2 * m) * j.1 := rfl
          have harg_eq : ((N * (2 * m) : ℕ) : ℝ) * x - (finProdFinEquiv (j, t) : ℕ) =
              (2 * m : ℝ) * ((N : ℝ) * x - j) - t := by
            rw [hfin]; push_cast; ring
          have hzero : hatFn (((N * (2 * m) : ℕ) : ℝ) * x - (finProdFinEquiv (j, t) : ℕ)) = 0 := by
            rw [harg_eq]
            refine hatFn_eq_zero_of_not_mem_Ioo fun h ↦ ?_
            rcases lt_or_gt_of_ne hjj₀ with hlt | hgt
            · have hj_le : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast Fin.lt_def.mp hlt
              have ht_le : (t : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast t.isLt
              have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
              have h1 : 1 < (N : ℝ) * x - j := by linarith
              have h2 : 2 * (m : ℝ) < (2 * (m : ℝ)) * ((N : ℝ) * x - j) := by
                simpa using mul_lt_mul_of_pos_left h1 h2m_pos
              linarith [h.2]
            · have hj_ge : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.mp hgt
              have h1 : (N : ℝ) * x - j < 0 := by linarith
              have h2m_nonneg : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
              have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
              linarith [mul_nonpos_of_nonneg_of_nonpos h2m_nonneg h1.le, h.1]
          rw [hzero, ite_self]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [hL, hR, hR_col]
      by_cases hcj : c j₀ = true
      · simp [hcj, multiHatFn_doubleRevMask]
      · simp [hcj]
  · rw [multiHatFn_eq_zero_of_not_mem_Ioo _ hx, multiHatFn_zero,
      multiHatFn_eq_zero_of_not_mem_Ioo _ hx]

/-- Iterated composition `f_{a^{k-1}} ∘ ⋯ ∘ f_{a^0}` of multi-hat functions (`id` when `k = 0`). -/
def composedHatFn {m : ℕ} : ∀ {k : ℕ}, (Fin k → Fin m → Bool) → ℝ → ℝ
  | 0, _, x => x
  | k + 1, a, x => multiHatFn (a (Fin.last k)) (composedHatFn (Fin.init a) x)

/-- Base case `k = 0` for `composedHatFn`. -/
@[simp, grind =] theorem composedHatFn_zero {m : ℕ} (a : Fin 0 → Fin m → Bool) (x : ℝ) :
    composedHatFn a x = x := rfl

/-- Inductive step `k + 1` for `composedHatFn`. -/
@[simp, grind =] theorem composedHatFn_succ {m k : ℕ} (a : Fin (k + 1) → Fin m → Bool) (x : ℝ) :
    composedHatFn a x = multiHatFn (a (Fin.last k)) (composedHatFn (Fin.init a) x) := rfl

/-- Continuity of `composedHatFn a` on `ℝ`. -/
@[fun_prop] theorem continuous_composedHatFn {m k : ℕ} (a : Fin k → Fin m → Bool) :
    Continuous (composedHatFn a) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    rw [show composedHatFn a =
        fun x ↦ multiHatFn (a (Fin.last k)) (composedHatFn (Fin.init a) x) from
      funext (composedHatFn_succ a)]
    exact (continuous_multiHatFn _).comp (ih (Fin.init a))

/-- `composedHatFn a` maps `Set.Icc 0 1` into `Set.Icc 0 1` for all `k : ℕ`. -/
theorem composedHatFn_mem_Icc_of_mem_Icc {m k : ℕ} (a : Fin k → Fin m → Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : composedHatFn a x ∈ Set.Icc (0 : ℝ) 1 := by
  cases k with
  | zero => exact hx
  | succ k => exact ⟨multiHatFn_nonneg _ _, multiHatFn_le_one _ _⟩

/-- For `1 ≤ k`, `composedHatFn a` is everywhere in `[0, 1]`. -/
theorem composedHatFn_nonneg {m k : ℕ} (hk : 1 ≤ k) (a : Fin k → Fin m → Bool) (x : ℝ) :
    0 ≤ composedHatFn a x := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k => exact multiHatFn_nonneg _ _

/-- For `1 ≤ k`, `composedHatFn a` is everywhere bounded above by `1`. -/
theorem composedHatFn_le_one {m k : ℕ} (hk : 1 ≤ k) (a : Fin k → Fin m → Bool) (x : ℝ) :
    composedHatFn a x ≤ 1 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k => exact multiHatFn_le_one _ _

/-- Kronecker-product mask `p(a) : Fin (2 ^ (k - 1) * m ^ k) → Bool` representing `composedHatFn a`
as a single multi-hat function for `1 ≤ k`. -/
def composedHatMask {m : ℕ} :
    ∀ {k : ℕ}, 1 ≤ k → (Fin k → Fin m → Bool) → Fin (2 ^ (k - 1) * m ^ k) → Bool
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, a => fun i ↦ a 0 (Fin.cast (by simp) i)
  | k + 2, _, a =>
      let h : (2 ^ k * m ^ (k + 1)) * (2 * m) = 2 ^ (k + 1) * m ^ (k + 2) := by
        simp only [pow_succ]; ring
      fun i ↦ kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init a))
        (doubleRevMask (a (Fin.last (k + 1)))) (Fin.cast h.symm i)

private lemma multiHatFn_comp_cast {N₁ N₂ : ℕ} (h : N₁ = N₂) (p : Fin N₁ → Bool) (x : ℝ) :
    multiHatFn (fun i ↦ p (Fin.cast h.symm i)) x = multiHatFn p x := by
  subst h; rfl

/-- Exact Kronecker representation `composedHatFn a = multiHatFn (composedHatMask hk a)` for
`1 ≤ k`. -/
theorem composedHatFn_eq_multiHatFn_kronecker {m k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → Fin m → Bool) (x : ℝ) :
    composedHatFn a x = multiHatFn (composedHatMask hk a) x := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero =>
      rw [composedHatFn_succ, composedHatFn_zero]
      change multiHatFn (a 0) x = multiHatFn (fun i ↦ a 0 (Fin.cast (by simp) i)) x
      exact (multiHatFn_comp_cast (by simp) (a 0) x).symm
    | succ k =>
      rw [composedHatFn_succ, ih (Nat.succ_pos k) (Fin.init a), multiHatFn_comp_multiHatFn]
      have hlen : (2 ^ k * m ^ (k + 1)) * (2 * m) = 2 ^ (k + 1) * m ^ (k + 2) := by
        simp only [pow_succ]; ring
      exact (multiHatFn_comp_cast hlen _ x).symm

/-! ### 4. $L^2([0, 1])$ Embedding and Exact Gram Formulas -/

/-- Every `composedHatFn a` belongs to `L^2([0, 1])` with respect to `unitIntervalMeasure`. -/
theorem memLp_composedHatFn {m k : ℕ} (a : Fin k → Fin m → Bool) :
    MemLp (composedHatFn a) 2 unitIntervalMeasure := by
  refine MemLp.of_bound (continuous_composedHatFn a).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx' := composedHatFn_mem_Icc_of_mem_Icc a hx
  rw [Real.norm_of_nonneg hx'.1]
  exact hx'.2

/-- The $L^2([0, 1])$ element represented by `composedHatFn a`. -/
def composedHatLp {m k : ℕ} (a : Fin k → Fin m → Bool) : Lp ℝ 2 unitIntervalMeasure :=
  (memLp_composedHatFn a).toLp (composedHatFn a)

/-- Definitional equation for `composedHatLp`. -/
theorem composedHatLp_def {m k : ℕ} (a : Fin k → Fin m → Bool) :
    composedHatLp a = (memLp_composedHatFn a).toLp (composedHatFn a) := rfl

/-- Almost-everywhere evaluation of `composedHatLp a` on `[0, 1]` as `composedHatFn a`. -/
theorem coeFn_composedHatLp {m k : ℕ} (a : Fin k → Fin m → Bool) :
    (composedHatLp a : ℝ → ℝ) =ᵐ[unitIntervalMeasure] composedHatFn a :=
  MemLp.coeFn_toLp (memLp_composedHatFn a)

private lemma card_filter_comp_cast {N₁ N₂ : ℕ} (h : N₁ = N₂) (p : Fin N₁ → Bool) :
    #{i : Fin N₂ | p (Fin.cast h.symm i)} = #{i : Fin N₁ | p i} := by
  subst h; rfl

private lemma card_kroneckerBool {N M : ℕ} (c : Fin N → Bool) (d : Fin M → Bool) :
    #{idx : Fin (N * M) | kroneckerBool c d idx} =
      #{j : Fin N | c j} * #{t : Fin M | d t} := by
  have heq : #{idx : Fin (N * M) | kroneckerBool c d idx} =
      #({p : Fin N × Fin M | c p.1 && d p.2}) := by
    refine Finset.card_bij (fun idx _ ↦ finProdFinEquiv.symm idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx
    · intro i₁ _ i₂ _ h
      exact finProdFinEquiv.symm.injective h
    · intro p hp
      refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [kroneckerBool_apply]
      exact hp
  have hprod : ({p : Fin N × Fin M | c p.1 && d p.2} : Finset (Fin N × Fin M)) =
      ({j : Fin N | c j} : Finset (Fin N)) ×ˢ ({t : Fin M | d t} : Finset (Fin M)) := by
    ext ⟨j, t⟩
    simp [Bool.and_eq_true]
  rw [heq, hprod, Finset.card_product]

private lemma card_doubleRevMask {m : ℕ} (b : Fin m → Bool) :
    #{t : Fin (2 * m) | doubleRevMask b t} = 2 * #{i : Fin m | b i} := by
  have hpart : #{t : Fin (2 * m) | doubleRevMask b t} =
      #{i : Fin m | b i} + #{i : Fin m | b i.rev} := by
    have hsplit : (#{t : Fin (2 * m) | doubleRevMask b t} : ℕ) =
        #{p : Fin m ⊕ Fin m | Sum.elim b (fun i ↦ b i.rev) p} := by
      refine Finset.card_bij
        (fun t _ ↦ finSumFinEquiv.symm (Fin.cast (Nat.two_mul m) t)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases lt_or_ge (t : ℕ) m with htm | htm
        · have ht_cast : finSumFinEquiv.symm (Fin.cast (Nat.two_mul m) t) =
              Sum.inl ⟨t.1, htm⟩ := by
            apply finSumFinEquiv.injective
            apply Fin.ext
            simp
          rw [ht_cast, Sum.elim_inl]
          simpa [doubleRevMask_def, htm] using ht
        · have ht_cast : finSumFinEquiv.symm (Fin.cast (Nat.two_mul m) t) =
              Sum.inr ⟨t.1 - m, by omega⟩ := by
            apply finSumFinEquiv.injective
            simp [Fin.ext_iff]; omega
          rw [ht_cast, Sum.elim_inr]
          simpa [doubleRevMask_def, not_lt.mpr htm] using ht
      · intro t₁ _ t₂ _ h
        exact Fin.cast_injective (Nat.two_mul m) (finSumFinEquiv.symm.injective h)
      · rintro (i | i) hi
        · refine ⟨Fin.cast (Nat.two_mul m).symm (Fin.castAdd m i), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rwa [doubleRevMask_castAdd]
          · apply finSumFinEquiv.injective
            simp
        · refine ⟨Fin.cast (Nat.two_mul m).symm (Fin.natAdd m i), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rwa [doubleRevMask_natAdd]
          · apply finSumFinEquiv.injective
            simp
    rw [hsplit]
    have hsum : ({p : Fin m ⊕ Fin m | Sum.elim b (fun i ↦ b i.rev) p} : Finset _) =
        Finset.disjSum {i : Fin m | b i} {i : Fin m | b i.rev} := by
      ext (i | i) <;> simp
    rw [hsum, Finset.card_disjSum]
  have hrev : #{i : Fin m | b i.rev} = #{i : Fin m | b i} := by
    refine Finset.card_bij (fun i _ ↦ i.rev) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
    · intro i hi; exact ⟨i.rev, by simpa using hi, Fin.rev_rev i⟩
  omega

private lemma doubleRevMask_and {m : ℕ} (b₁ b₂ : Fin m → Bool) (t : Fin (2 * m)) :
    (doubleRevMask b₁ t && doubleRevMask b₂ t) =
      doubleRevMask (fun i ↦ b₁ i && b₂ i) t := by
  rw [doubleRevMask_def, doubleRevMask_def, doubleRevMask_def]
  split_ifs <;> rfl

private lemma kroneckerBool_and {N M : ℕ} (c₁ c₂ : Fin N → Bool) (d₁ d₂ : Fin M → Bool)
    (idx : Fin (N * M)) :
    (kroneckerBool c₁ d₁ idx && kroneckerBool c₂ d₂ idx) =
      kroneckerBool (fun j ↦ c₁ j && c₂ j) (fun t ↦ d₁ t && d₂ t) idx := by
  rw [kroneckerBool_def, kroneckerBool_def, kroneckerBool_def]
  cases c₁ (finProdFinEquiv.symm idx).1 <;> cases d₁ (finProdFinEquiv.symm idx).2 <;>
  cases c₂ (finProdFinEquiv.symm idx).1 <;> cases d₂ (finProdFinEquiv.symm idx).2 <;> rfl

private lemma card_composedHatMask_and {m k : ℕ} (hk : 1 ≤ k) (a b : Fin k → Fin m → Bool) :
    #{idx : Fin (2 ^ (k - 1) * m ^ k) | composedHatMask hk a idx && composedHatMask hk b idx} =
      2 ^ (k - 1) * ∏ j : Fin k, #{i : Fin m | a j i && b j i} := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero =>
      have heq : #{idx : Fin (2 ^ (1 - 1) * m ^ 1) |
          composedHatMask hk a idx && composedHatMask hk b idx} =
          #{i : Fin m | a 0 i && b 0 i} :=
        card_filter_comp_cast (by simp) (fun i ↦ a 0 i && b 0 i)
      rw [heq]
      simp
    | succ k =>
      have hlen : (2 ^ (k + 1 - 1) * m ^ (k + 1)) * (2 * m) =
          2 ^ (k + 2 - 1) * m ^ (k + 2) := by
        rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
        simp only [pow_succ]; ring
      have heq1 : #{idx : Fin (2 ^ (k + 2 - 1) * m ^ (k + 2)) |
          composedHatMask hk a idx && composedHatMask hk b idx} =
          #{idx : Fin ((2 ^ (k + 1 - 1) * m ^ (k + 1)) * (2 * m)) |
            kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init a))
              (doubleRevMask (a (Fin.last (k + 1)))) idx &&
            kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init b))
              (doubleRevMask (b (Fin.last (k + 1)))) idx} := by
        have hcomp : ∀ (x : Fin (k + 2) → Fin m → Bool)
            (idx : Fin (2 ^ (k + 2 - 1) * m ^ (k + 2))),
            composedHatMask hk x idx =
              kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init x))
                (doubleRevMask (x (Fin.last (k + 1)))) (Fin.cast hlen.symm idx) := fun _ _ ↦ rfl
        simp_rw [hcomp]
        exact card_filter_comp_cast hlen
          (fun idx ↦
            kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init a))
              (doubleRevMask (a (Fin.last (k + 1)))) idx &&
            kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init b))
              (doubleRevMask (b (Fin.last (k + 1)))) idx)
      have heq2 : #{idx : Fin ((2 ^ (k + 1 - 1) * m ^ (k + 1)) * (2 * m)) |
          kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init a))
            (doubleRevMask (a (Fin.last (k + 1)))) idx &&
          kroneckerBool (composedHatMask (Nat.succ_pos k) (Fin.init b))
            (doubleRevMask (b (Fin.last (k + 1)))) idx} =
          #{idx : Fin ((2 ^ (k + 1 - 1) * m ^ (k + 1)) * (2 * m)) |
            kroneckerBool
              (fun j ↦ composedHatMask (Nat.succ_pos k) (Fin.init a) j &&
                composedHatMask (Nat.succ_pos k) (Fin.init b) j)
              (doubleRevMask (fun i ↦ a (Fin.last (k + 1)) i && b (Fin.last (k + 1)) i)) idx} := by
        congr 1; ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [kroneckerBool_and]
        simp_rw [doubleRevMask_and]
      rw [heq1, heq2, card_kroneckerBool, card_doubleRevMask,
        ih (Nat.succ_pos k) (Fin.init a) (Fin.init b)]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, pow_succ]
      have hpeq : (∏ j : Fin (k + 1), #{i : Fin m | Fin.init a j i && Fin.init b j i}) =
          ∏ j : Fin (k + 1), #{i : Fin m | a j.castSucc i && b j.castSucc i} :=
        Finset.prod_congr rfl fun j _ ↦ by rfl
      rw [hpeq]
      ring

/-- Exact $L^2([0, 1])$ inner product of two compositional hat functions `composedHatLp a` and
`composedHatLp b` (`1 ≤ k`, `1 ≤ m`). -/
theorem inner_composedHatLp {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (a b : Fin k → Fin m → Bool) :
    ⟪composedHatLp a, composedHatLp b⟫ =
      (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)) / (3 * (m : ℝ) ^ k) := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪composedHatLp a x, composedHatLp b x⟫) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ composedHatFn a x * composedHatFn b x := by
    filter_upwards [coeFn_composedHatLp a, coeFn_composedHatLp b] with x hxa hxb
    rw [hxa, hxb, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [integral_congr_ae hae]
  change (∫ x in Set.Icc (0 : ℝ) 1, composedHatFn a x * composedHatFn b x) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [composedHatFn_eq_multiHatFn_kronecker hk]
  have hM : 1 ≤ 2 ^ (k - 1) * m ^ k :=
    Nat.mul_pos (pow_pos (by decide) _) (pow_pos hm _)
  rw [integral_multiHatFn_mul hM, card_composedHatMask_and hk a b]
  have hpow_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp [hpow_ne]

/-- Exact squared $L^2([0, 1])$ norm of `composedHatLp a` (`1 ≤ k`, `1 ≤ m`). -/
theorem norm_composedHatLp_sq {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (a : Fin k → Fin m → Bool) :
    ‖composedHatLp a‖ ^ 2 =
      (∏ j : Fin k, (#{i : Fin m | a j i} : ℝ)) / (3 * (m : ℝ) ^ k) := by
  rw [← real_inner_self_eq_norm_sq, inner_composedHatLp hk hm a a]
  simp

/-- Exact $L^2([0, 1])$ norm formula for `composedHatLp a` (`1 ≤ k`, `1 ≤ m`). -/
theorem norm_composedHatLp {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (a : Fin k → Fin m → Bool) :
    ‖composedHatLp a‖ =
      Real.sqrt ((∏ j : Fin k, (#{i : Fin m | a j i} : ℝ)) / (3 * (m : ℝ) ^ k)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_composedHatLp_sq hk hm a]

/-- Non-vanishing of `‖composedHatLp a‖` when every layer `a j` has at least one `true` entry. -/
theorem norm_composedHatLp_pos {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {a : Fin k → Fin m → Bool} (ha : ∀ j : Fin k, ∃ i : Fin m, a j i = true) :
    0 < ‖composedHatLp a‖ := by
  rw [norm_composedHatLp hk hm a, Real.sqrt_pos]
  refine div_pos (Finset.prod_pos fun j _ ↦ ?_) (by positivity)
  obtain ⟨i, hi⟩ := ha j
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simpa using hi⟩)

/-- Exact normalized $L^2([0, 1])$ inner product of two compositional hat functions
`composedHatLp a` and `composedHatLp b` when every layer of `a` and `b` is nonzero. -/
theorem normalizedInner_composedHatLp {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {a b : Fin k → Fin m → Bool}
    (ha : ∀ j : Fin k, ∃ i : Fin m, a j i = true)
    (hb : ∀ j : Fin k, ∃ i : Fin m, b j i = true) :
    ⟪composedHatLp a, composedHatLp b⟫ / (‖composedHatLp a‖ * ‖composedHatLp b‖) =
      (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)) /
        Real.sqrt ((∏ j : Fin k, (#{i : Fin m | a j i} : ℝ)) *
          (∏ j : Fin k, (#{i : Fin m | b j i} : ℝ))) := by
  rw [inner_composedHatLp hk hm a b, norm_composedHatLp hk hm a, norm_composedHatLp hk hm b]
  set Pa : ℝ := ∏ j : Fin k, (#{i : Fin m | a j i} : ℝ)
  set Pb : ℝ := ∏ j : Fin k, (#{i : Fin m | b j i} : ℝ)
  set Pab : ℝ := ∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)
  set D : ℝ := 3 * (m : ℝ) ^ k
  have hPa_pos : 0 < Pa := Finset.prod_pos fun j _ ↦ by
    obtain ⟨i, hi⟩ := ha j
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simpa using hi⟩)
  have hPb_pos : 0 < Pb := Finset.prod_pos fun j _ ↦ by
    obtain ⟨i, hi⟩ := hb j
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simpa using hi⟩)
  have hD_pos : 0 < D := by positivity
  rw [← Real.sqrt_mul (div_nonneg hPa_pos.le hD_pos.le)]
  rw [show (Pa / D) * (Pb / D) = (Pa * Pb) / D ^ 2 by ring]
  rw [Real.sqrt_div (mul_nonneg hPa_pos.le hPb_pos.le), Real.sqrt_sq hD_pos.le]
  field_simp [hD_pos.ne']

/-- Injectivity of `a ↦ composedHatLp a` on masks whose every layer has at least one `true` entry
(`1 ≤ k`, `1 ≤ m`). -/
theorem composedHatLp_injective {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {a b : Fin k → Fin m → Bool}
    (ha : ∀ j : Fin k, ∃ i : Fin m, a j i = true)
    (hb : ∀ j : Fin k, ∃ i : Fin m, b j i = true)
    (heq : composedHatLp a = composedHatLp b) : a = b := by
  by_contra hne
  have hdiff : ∃ j₀ : Fin k, a j₀ ≠ b j₀ := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hle : ∀ j : Fin k, #{i : Fin m | a j i && b j i} ^ 2 ≤
      #{i : Fin m | a j i} * #{i : Fin m | b j i} := fun j ↦ by
    have h1 : #{i : Fin m | a j i && b j i} ≤ #{i : Fin m | a j i} :=
      Finset.card_le_card fun i hi ↦ by simp_all
    have h2 : #{i : Fin m | a j i && b j i} ≤ #{i : Fin m | b j i} :=
      Finset.card_le_card fun i hi ↦ by simp_all
    rw [sq]
    exact Nat.mul_le_mul h1 h2
  have hlt : #{i : Fin m | a j₀ i && b j₀ i} ^ 2 <
      #{i : Fin m | a j₀ i} * #{i : Fin m | b j₀ i} := by
    have h1 : #{i : Fin m | a j₀ i && b j₀ i} ≤ #{i : Fin m | a j₀ i} :=
      Finset.card_le_card fun i hi ↦ by simp_all
    have h2 : #{i : Fin m | a j₀ i && b j₀ i} ≤ #{i : Fin m | b j₀ i} :=
      Finset.card_le_card fun i hi ↦ by simp_all
    have hex : ∃ i : Fin m, a j₀ i ≠ b j₀ i := by
      by_contra h; push Not at h; exact hj₀ (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [sq]
    cases ha₀ : a j₀ i₀ <;> cases hb₀ : b j₀ i₀
    · exact absurd (ha₀.trans hb₀.symm) hi₀
    · have hlt2 : #{i : Fin m | a j₀ i && b j₀ i} < #{i : Fin m | b j₀ i} := by
        refine Finset.card_lt_card ⟨fun i hi ↦ by simp_all, ?_⟩
        intro hsub
        have hi₀_mem : i₀ ∈ ({i : Fin m | b j₀ i} : Finset (Fin m)) := by simp [hb₀]
        have hi₀_ab := hsub hi₀_mem
        simp [ha₀] at hi₀_ab
      have hpos1 : 0 < #{i : Fin m | a j₀ i} := by
        obtain ⟨i, hi⟩ := ha j₀
        exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩
      nlinarith
    · have hlt1 : #{i : Fin m | a j₀ i && b j₀ i} < #{i : Fin m | a j₀ i} := by
        refine Finset.card_lt_card ⟨fun i hi ↦ by simp_all, ?_⟩
        intro hsub
        have hi₀_mem : i₀ ∈ ({i : Fin m | a j₀ i} : Finset (Fin m)) := by simp [ha₀]
        have hi₀_ab := hsub hi₀_mem
        simp [hb₀] at hi₀_ab
      have hpos2 : 0 < #{i : Fin m | b j₀ i} := by
        obtain ⟨i, hi⟩ := hb j₀
        exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩
      nlinarith
    · exact absurd (ha₀.trans hb₀.symm) hi₀
  have hprod_lt : (∏ j : Fin k, #{i : Fin m | a j i && b j i} ^ 2) <
      ∏ j : Fin k, #{i : Fin m | a j i} * #{i : Fin m | b j i} := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀),
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, #{i : Fin m | a j i && b j i} ^ 2) ≤
        ∏ j ∈ Finset.univ.erase j₀, #{i : Fin m | a j i} * #{i : Fin m | b j i} :=
      Finset.prod_le_prod fun j _ ↦ hle j
    have hpos_rest : 0 < ∏ j ∈ Finset.univ.erase j₀,
        #{i : Fin m | a j i} * #{i : Fin m | b j i} :=
      Finset.prod_pos fun j _ ↦ by
        obtain ⟨i₁, hi₁⟩ := ha j
        obtain ⟨i₂, hi₂⟩ := hb j
        exact Nat.mul_pos (Finset.card_pos.mpr ⟨i₁, by simpa using hi₁⟩)
          (Finset.card_pos.mpr ⟨i₂, by simpa using hi₂⟩)
    nlinarith
  have hinner_lt : ⟪composedHatLp a, composedHatLp b⟫ /
      (‖composedHatLp a‖ * ‖composedHatLp b‖) < 1 := by
    rw [normalizedInner_composedHatLp hk hm ha hb]
    have hPa : 0 < ∏ j : Fin k, (#{i : Fin m | a j i} : ℝ) :=
      Finset.prod_pos fun j _ ↦ by
        obtain ⟨i, hi⟩ := ha j
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simpa using hi⟩)
    have hPb : 0 < ∏ j : Fin k, (#{i : Fin m | b j i} : ℝ) :=
      Finset.prod_pos fun j _ ↦ by
        obtain ⟨i, hi⟩ := hb j
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simpa using hi⟩)
    have hsqrt_pos : 0 < Real.sqrt ((∏ j : Fin k, (#{i : Fin m | a j i} : ℝ)) *
        (∏ j : Fin k, (#{i : Fin m | b j i} : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos hPa hPb)
    rw [div_lt_one hsqrt_pos]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hprod_lt_real : ((∏ j : Fin k, #{i : Fin m | a j i && b j i} ^ 2 : ℕ) : ℝ) <
        ((∏ j : Fin k, #{i : Fin m | a j i} * #{i : Fin m | b j i} : ℕ) : ℝ) := by
      exact_mod_cast hprod_lt
    push_cast at hprod_lt_real
    simpa [Finset.prod_pow, Finset.prod_mul_distrib] using hprod_lt_real
  have hpos := norm_composedHatLp_pos hk hm hb
  rw [heq, real_inner_self_eq_norm_sq, sq, div_self (mul_pos hpos hpos).ne'] at hinner_lt
  exact lt_irrefl 1 hinner_lt

end

end

end Papers.arxiv_2606_08727
