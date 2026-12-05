module

/- Source paper attribution (adapted work): Samuel Korsky, "Affine Copies of Three-Point Patterns
in Sets of Integers", arXiv:2609.02308 (v1, 2026), https://arxiv.org/abs/2609.02308.
Copyright © 2026 Samuel Korsky. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode); distributed without warranties
(Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization; modified from
the original LaTeX source. No endorsement by the original author is implied. -/

public import PaperLib.Combinatorics.Additive.ResidueMatching
public import Papers.arxiv_2609_02308.ResidueSpread

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Positive-Dilation Copies for General Three-Point Patterns

Formalization of Section 3 (`\label{sec:positive-d}`) and Theorem 1.2
(`\label{thm:positive-general}`, `\label{eq:general-new-window-plus}`) of Samuel Korsky,
*Affine Copies of Three-Point Patterns in Sets of Integers* (`arXiv:2609.02308v1`):

1. **Largest residue class splitting** (`\label{prop:largest-class-split}`):
   `posCopyCount_le_largestClass_split` bounds `M_P^+(A)` after separating a largest residue
   class modulo a prime power `q = p ^ k ∣ g` into `B` (its quotient) and `C` (the remaining
   elements), using the fixed-difference matching bound `ZMod.residueMatchingSum_le_min` and the
   residue pair bound `ZMod.residuePairSum_le`.
2. **Numerical estimate for `99 / 400`** (`\label{lem:numeric-99}`):
   `spreadH` and `spreadLoss_H_nonneg`, verifying `0 ≤ H_p(r, s)` for `2 ≤ p`, `0 ≤ r ≤ 1 / 9`,
   and `0 ≤ s ≤ 1` via concavity in `r` and case analysis for `p = 2`, `p = 3`, and `p ≥ 5`.
3. **Positive-dilation theorem for non-AP coprime patterns** (`\label{thm:positive-general}`):
   `posCopyCount_le_ninetyNine_fourHundredths`, `posCopyCount_le_ninetyNine_fourHundredths_of_ne`,
   `posCopyDensity_le_ninetyNine_fourHundredths`, `one_div_two_mul_le_posCopyDensity_le`, and
   the concrete witness `posCopyCount_one_three_Icc_ten_witness` on `{0, 1, 3}` and `[1, 10]`.

## Main declarations

* `posCopyCount_le_largestClass_split`
* `spreadH`, `spreadH_def`, `spreadLoss_H_nonneg`
* `posCopyCount_le_ninetyNine_fourHundredths`, `posCopyCount_le_ninetyNine_fourHundredths_of_ne`
* `posCopyDensity_le_ninetyNine_fourHundredths`, `one_div_two_mul_le_posCopyDensity_le`
* `posCopyCount_one_three_Icc_ten_witness`

## Source correspondence

Anchored to `_0,1,3__Shifts.tex` (lines 200–244 and 628–796):
* `\label{prop:largest-class-split}`, `\label{eq:largest-class-split}`:
  `posCopyCount_le_largestClass_split`.
* `\label{lem:numeric-99}`, `\label{eq:def-Hp}`: `spreadH`, `spreadH_def`,
  `spreadLoss_H_nonneg`.
* `\label{thm:positive-general}`, `\label{eq:positive-general-bound}`,
  `\label{eq:general-new-window-plus}`: `posCopyCount_le_ninetyNine_fourHundredths`,
  `posCopyCount_le_ninetyNine_fourHundredths_of_ne`,
  `posCopyDensity_le_ninetyNine_fourHundredths`, `one_div_two_mul_le_posCopyDensity_le`.
-/

@[expose] public section

namespace Papers.arxiv_2609_02308

open Finset

/-! ### 1. Splitting off the largest residue class (Proposition 3.1) -/

section LargestClassSplit

private lemma zmod_residueExcess_card_eq {q : ℕ} [NeZero q] (B : Finset ℤ) :
    ZMod.residueExcess (fun r : ZMod q ↦ ((residueClass B q r).card : ℝ)) =
      (residueExcess B q : ℝ) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨rB, hrB_max, hrB_ex⟩ := exists_max_residueClass B hq0
  have hsum : (∑ r : ZMod q, ((residueClass B q r).card : ℝ)) = (B.card : ℝ) := by
    exact_mod_cast sum_card_residueClass B
  have hw_max : ∀ r : ZMod q,
      ((residueClass B q r).card : ℝ) ≤ ((residueClass B q rB).card : ℝ) :=
    fun r ↦ Nat.cast_le.mpr (hrB_max r)
  have hadd := Finset.add_sum_erase Finset.univ
    (fun r : ZMod q ↦ ((residueClass B q r).card : ℝ)) (Finset.mem_univ rB)
  have hle : (residueClass B q rB).card ≤ B.card := card_residueClass_le B q rB
  rw [ZMod.residueExcess_eq_sum_erase hw_max, hrB_ex, Nat.cast_sub hle]
  linarith

private lemma shift_ne_zero_of_coprime {q a gq : ℕ} (hq2 : 2 ≤ q)
    (hcop_a : Nat.Coprime a q) (hcop_g : Nat.Coprime gq q) {c : ZMod q} (hc : c ≠ 0) :
    (gq : ZMod q) * ((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod q)ˣ) * c ≠ 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let ua : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop_a
  let ug : (ZMod q)ˣ := ZMod.unitOfCoprime gq hcop_g
  change ((ug * ua⁻¹ : (ZMod q)ˣ) : ZMod q) * c ≠ 0
  intro hzero
  exact hc ((ug * ua⁻¹).mul_right_eq_zero.mp hzero)

private lemma zmod_quot_diff_eq_shift {q a gq : ℕ} (hq : 0 < q) (hcop_a : Nat.Coprime a q)
    {x y y' z' d : ℤ} {r s : ZMod q} (hx : (x : ZMod q) = r) (hy : (y : ZMod q) = s)
    (hxy : y - x = (a : ℤ) * d) (hzy : z' - y' = (gq : ℤ) * d) :
    (z' : ZMod q) = (y' : ZMod q) +
      (gq : ZMod q) * (((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod q)ˣ) : ZMod q) * (s - r) := by
  have : NeZero q := ⟨hq.ne'⟩
  let ua : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop_a
  have had_mod : (ua : ZMod q) * (d : ZMod q) = s - r := by
    have h1 := congrArg (Int.cast : ℤ → ZMod q) hxy
    push_cast at h1
    rw [← ZMod.coe_unitOfCoprime a hcop_a, hx, hy] at h1
    exact h1.symm
  have hd_mod : (d : ZMod q) = (ua⁻¹ : (ZMod q)ˣ) * (s - r) := by
    calc (d : ZMod q) = ((ua⁻¹ * ua : (ZMod q)ˣ) : ZMod q) * (d : ZMod q) := by simp
      _ = (ua⁻¹ : (ZMod q)ˣ) * ((ua : ZMod q) * (d : ZMod q)) := by
          push_cast; ring
      _ = (ua⁻¹ : (ZMod q)ˣ) * (s - r) := by rw [had_mod]
  have hzy_mod := congrArg (Int.cast : ℤ → ZMod q) hzy
  push_cast at hzy_mod
  rw [hd_mod] at hzy_mod
  have heq : (z' : ZMod q) = (y' : ZMod q) + (gq : ZMod q) * ((ua⁻¹ : (ZMod q)ˣ) * (s - r)) :=
    eq_add_of_sub_eq' hzy_mod
  rw [heq]
  ring

private lemma posCopy_case1_card_le {a g q : ℕ} (hg : 0 < g) (hq : 0 < q)
    (hqg : q ∣ g) (hcop_a : Nat.Coprime a q) (A : Finset ℤ) (r₀ : ZMod q) :
    ((posCopyFinset a (a + g) A).filter fun p ↦
        p.1 ∈ residueClass A q r₀ ∧ p.1 + (a : ℤ) * p.2 ∈ residueClass A q r₀).card ≤
      posCopyCount a (a + g) (residueQuot A q (r₀.val : ℤ)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hb : 0 < a + g := by omega
  have hinv : posCopyCount a (a + g) (residueQuot A q (r₀.val : ℤ)) =
      posCopyCount a (a + g) (residueClass A q r₀) := by
    rw [posCopyCount_residueQuot_eq hb hq hcop_a A (r₀.val : ℤ)]
    congr 2
    simp
  rw [hinv, posCopyCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_posCopyFinset_iff hb] at hp
  rcases hp with ⟨⟨hd, _, _, hzb⟩, hxR, hyR⟩
  have hzb_mod : ((p.1 + ((a + g : ℕ) : ℤ) * p.2 : ℤ) : ZMod q) = r₀ := by
    obtain ⟨t, ht⟩ := hqg
    have hzy : p.1 + (a : ℤ) * p.2 - (p.1 + ((a + g : ℕ) : ℤ) * p.2) =
        (q : ℤ) * -((t : ℤ) * p.2) := by
      rw [ht]; push_cast; ring
    have heq : ((p.1 + ((a + g : ℕ) : ℤ) * p.2 : ℤ) : ZMod q) =
        ((p.1 + (a : ℤ) * p.2 : ℤ) : ZMod q) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-((t : ℤ) * p.2), hzy⟩
    rw [heq, (mem_residueClass_iff.mp hyR).2]
  exact (mem_posCopyFinset_iff hb).mpr ⟨hd, hxR, hyR, mem_residueClass_iff.mpr ⟨hzb, hzb_mod⟩⟩

private lemma posCopy_case2_card_le {a g q : ℕ} (hg : 0 < g) (hqg : q ∣ g)
    (A : Finset ℤ) (r₀ : ZMod q) :
    ((posCopyFinset a (a + g) A).filter fun p ↦
        p.1 ∉ residueClass A q r₀ ∧ p.1 + (a : ℤ) * p.2 ∉ residueClass A q r₀).card ≤
      posCopyCount a (a + g) (A \ residueClass A q r₀) := by
  have hb : 0 < a + g := by omega
  rw [posCopyCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_posCopyFinset_iff hb] at hp
  rcases hp with ⟨⟨hd, hxA, hxaA, hxbA⟩, hxNot, hyNot⟩
  have hzbNot : p.1 + ((a + g : ℕ) : ℤ) * p.2 ∉ residueClass A q r₀ := by
    intro hzbR
    apply hyNot
    obtain ⟨t, ht⟩ := hqg
    have hzy : p.1 + ((a + g : ℕ) : ℤ) * p.2 - (p.1 + (a : ℤ) * p.2) =
        (q : ℤ) * ((t : ℤ) * p.2) := by
      rw [ht]; push_cast; ring
    have heq : ((p.1 + (a : ℤ) * p.2 : ℤ) : ZMod q) =
        ((p.1 + ((a + g : ℕ) : ℤ) * p.2 : ℤ) : ZMod q) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨(t : ℤ) * p.2, hzy⟩
    exact mem_residueClass_iff.mpr ⟨hxaA, heq.trans (mem_residueClass_iff.mp hzbR).2⟩
  exact (mem_posCopyFinset_iff hb).mpr ⟨hd, Finset.mem_sdiff.mpr ⟨hxA, hxNot⟩,
    Finset.mem_sdiff.mpr ⟨hxaA, hyNot⟩, Finset.mem_sdiff.mpr ⟨hxbA, hzbNot⟩⟩

private lemma posCopy_case3_pointwise_le {a g q : ℕ} (ha : 0 < a)
    (hq : 0 < q) (hqg : q ∣ g) (hcop_a : Nat.Coprime a q)
    (A : Finset ℤ) (r₀ : ZMod q) {x : ℤ} :
    let B := residueQuot A q (r₀.val : ℤ)
    let F := ((posCopyFinset a (a + g) A).filter fun pt ↦
      pt.1 ∉ residueClass A q r₀ ∧ pt.1 + (a : ℤ) * pt.2 ∈ residueClass A q r₀).filter
      fun pt ↦ pt.1 = x
    let h : ZMod q :=
      ((g / q : ℕ) : ZMod q) * (((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod q)ˣ) : ZMod q) *
        (r₀ - (x : ZMod q))
    let f : ℤ × ℤ → ZMod q := fun pt ↦
      (((pt.1 + (a : ℤ) * pt.2 - (r₀.val : ℤ)) / (q : ℤ)) : ZMod q)
    ∀ r : ZMod q, (F.filter fun pt ↦ f pt = r).card ≤
      min (residueClass B q r).card (residueClass B q (r + h)).card := by
  have : NeZero q := ⟨hq.ne'⟩
  have hb : 0 < a + g := by omega
  have hqZ : (q : ℤ) ≠ 0 := by positivity
  have hr₀_cast : ((r₀.val : ℤ) : ZMod q) = r₀ := by simp
  have hqg_int : (g : ℤ) = (q : ℤ) * ((g / q : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hqg).symm
  intro B F h f r
  refine le_min ?_ ?_
  · refine Finset.card_le_card_of_injOn
      (fun pt ↦ (pt.1 + (a : ℤ) * pt.2 - (r₀.val : ℤ)) / (q : ℤ)) ?_ ?_
    · rintro ⟨x', d⟩ hpt
      simp only [Finset.mem_coe, Finset.mem_filter, F] at hpt
      rcases hpt with ⟨⟨⟨_, _, hyR⟩, rfl⟩, hfr⟩
      rw [Finset.mem_coe, mem_residueClass_iff]
      rw [mem_residueClass_iff] at hyR
      have hdvd : (q : ℤ) ∣ x' + (a : ℤ) * d - (r₀.val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hr₀_cast]
        exact hyR.2.symm
      have hmul := Int.mul_ediv_cancel' hdvd
      refine ⟨(mem_residueQuot_iff hq).mpr ?_, hfr⟩
      have heq : (r₀.val : ℤ) + (q : ℤ) * ((x' + (a : ℤ) * d - (r₀.val : ℤ)) / (q : ℤ)) =
          x' + (a : ℤ) * d := by linarith
      exact heq ▸ hyR.1
    · rintro ⟨x₁, d₁⟩ hpt₁ ⟨x₂, d₂⟩ hpt₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, F] at hpt₁ hpt₂
      rcases hpt₁ with ⟨⟨⟨_, _, hyR₁⟩, rfl⟩, _⟩
      rcases hpt₂ with ⟨⟨⟨_, _, hyR₂⟩, hx₂⟩, _⟩
      have hdvd₁ : (q : ℤ) ∣ x₁ + (a : ℤ) * d₁ - (r₀.val : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
          (by rw [hr₀_cast]; exact (mem_residueClass_iff.mp hyR₁).2.symm)
      have hdvd₂ : (q : ℤ) ∣ x₂ + (a : ℤ) * d₂ - (r₀.val : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
          (by rw [hr₀_cast]; exact (mem_residueClass_iff.mp hyR₂).2.symm)
      have hmul₁ := Int.mul_ediv_cancel' hdvd₁
      have hmul₂ := Int.mul_ediv_cancel' hdvd₂
      have hmul_eq : (q : ℤ) * ((x₁ + (a : ℤ) * d₁ - (r₀.val : ℤ)) / (q : ℤ)) =
          (q : ℤ) * ((x₂ + (a : ℤ) * d₂ - (r₀.val : ℤ)) / (q : ℤ)) :=
        congrArg ((q : ℤ) * ·) heq
      have hd_eq : d₁ = d₂ := mul_left_cancel₀ (by positivity : (a : ℤ) ≠ 0) (by linarith)
      exact Prod.ext hx₂.symm hd_eq
  · refine Finset.card_le_card_of_injOn
      (fun pt ↦ (pt.1 + ((a + g : ℕ) : ℤ) * pt.2 - (r₀.val : ℤ)) / (q : ℤ)) ?_ ?_
    · rintro ⟨x', d⟩ hpt
      simp only [Finset.mem_coe, Finset.mem_filter, F] at hpt
      rcases hpt with ⟨⟨⟨hcopy, _, hyR⟩, rfl⟩, hfr⟩
      have hmem := (mem_posCopyFinset_iff hb).mp hcopy
      rw [Finset.mem_coe, mem_residueClass_iff]
      rw [mem_residueClass_iff] at hyR
      have hy_dvd : (q : ℤ) ∣ x' + (a : ℤ) * d - (r₀.val : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hr₀_cast]; exact hyR.2.symm)
      have hzy_int : x' + ((a + g : ℕ) : ℤ) * d - (x' + (a : ℤ) * d) = (g : ℤ) * d := by
        push_cast; ring
      have hz_dvd : (q : ℤ) ∣ x' + ((a + g : ℕ) : ℤ) * d - (r₀.val : ℤ) := by
        have hsplit : x' + ((a + g : ℕ) : ℤ) * d - (r₀.val : ℤ) =
            (x' + (a : ℤ) * d - (r₀.val : ℤ)) + (g : ℤ) * d := by push_cast; ring
        rw [hsplit, hqg_int, mul_assoc]; exact dvd_add hy_dvd (dvd_mul_right _ _)
      set y' : ℤ := (x' + (a : ℤ) * d - (r₀.val : ℤ)) / (q : ℤ)
      set z' : ℤ := (x' + ((a + g : ℕ) : ℤ) * d - (r₀.val : ℤ)) / (q : ℤ)
      have hy'_eq : (r₀.val : ℤ) + (q : ℤ) * y' = x' + (a : ℤ) * d := by
        have := Int.mul_ediv_cancel' hy_dvd; linarith
      have hz'_eq : (r₀.val : ℤ) + (q : ℤ) * z' = x' + ((a + g : ℕ) : ℤ) * d := by
        have := Int.mul_ediv_cancel' hz_dvd; linarith
      have hzy' : z' - y' = ((g / q : ℕ) : ℤ) * d := by
        have hmul : (q : ℤ) * (z' - y') = (q : ℤ) * (((g / q : ℕ) : ℤ) * d) := by
          calc (q : ℤ) * (z' - y')
                = ((r₀.val : ℤ) + (q : ℤ) * z') - ((r₀.val : ℤ) + (q : ℤ) * y') := by ring
            _ = (g : ℤ) * d := by rw [hz'_eq, hy'_eq]; exact hzy_int
            _ = (q : ℤ) * (((g / q : ℕ) : ℤ) * d) := by rw [hqg_int]; ring
        exact mul_left_cancel₀ hqZ hmul
      have hmod_z' : (z' : ZMod q) = r + h := by
        have hrel := zmod_quot_diff_eq_shift hq hcop_a
          (x := x') (y := x' + (a : ℤ) * d) (y' := y') (z' := z') (d := d)
          (r := (x' : ZMod q)) (s := r₀) rfl hyR.2 (by ring) hzy'
        have hy'_mod : (y' : ZMod q) = r := hfr
        rw [hy'_mod] at hrel; exact hrel
      exact ⟨(mem_residueQuot_iff hq).mpr (hz'_eq.symm ▸ hmem.2.2.2), hmod_z'⟩
    · rintro ⟨x₁, d₁⟩ hpt₁ ⟨x₂, d₂⟩ hpt₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, F] at hpt₁ hpt₂
      rcases hpt₁ with ⟨⟨⟨_, _, hyR₁⟩, rfl⟩, _⟩
      rcases hpt₂ with ⟨⟨⟨_, _, hyR₂⟩, hx₂⟩, _⟩
      have hz_dvd : ∀ {y : ℤ} {d : ℤ}, (y : ZMod q) = r₀ →
          (q : ℤ) ∣ y + (g : ℤ) * d - (r₀.val : ℤ) := fun {y d} hy_mod ↦ by
        have hy_dvd : (q : ℤ) ∣ y - (r₀.val : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hr₀_cast]; exact hy_mod.symm)
        rw [show y + (g : ℤ) * d - (r₀.val : ℤ) = (y - (r₀.val : ℤ)) + (g : ℤ) * d by ring,
          hqg_int, mul_assoc]
        exact dvd_add hy_dvd (dvd_mul_right _ _)
      have hmul₁ := Int.mul_ediv_cancel' (hz_dvd (d := d₁) (mem_residueClass_iff.mp hyR₁).2)
      have hmul₂ := Int.mul_ediv_cancel' (hz_dvd (d := d₂) (mem_residueClass_iff.mp hyR₂).2)
      have hmul_eq : (q : ℤ) * ((x₁ + ((a + g : ℕ) : ℤ) * d₁ - (r₀.val : ℤ)) / (q : ℤ)) =
          (q : ℤ) * ((x₂ + ((a + g : ℕ) : ℤ) * d₂ - (r₀.val : ℤ)) / (q : ℤ)) :=
        congrArg ((q : ℤ) * ·) heq
      have h1 : x₁ + ((a + g : ℕ) : ℤ) * d₁ = (x₁ + (a : ℤ) * d₁) + (g : ℤ) * d₁ := by
        push_cast; ring
      have h2 : x₂ + ((a + g : ℕ) : ℤ) * d₂ = (x₂ + (a : ℤ) * d₂) + (g : ℤ) * d₂ := by
        push_cast; ring
      rw [h1, h2] at hmul_eq
      have hz_eq : (a : ℤ) * d₁ + (g : ℤ) * d₁ = (a : ℤ) * d₂ + (g : ℤ) * d₂ := by linarith
      have hcast_eq : ((a + g : ℕ) : ℤ) * d₁ = ((a + g : ℕ) : ℤ) * d₂ := by
        push_cast; linarith
      have hd_eq : d₁ = d₂ := mul_left_cancel₀ (by positivity : ((a + g : ℕ) : ℤ) ≠ 0) hcast_eq
      exact Prod.ext hx₂.symm hd_eq

private lemma posCopy_case3_fiber_card_le {a g p k q : ℕ} (ha : 0 < a)
    (hp : p.Prime) (hk : 1 ≤ k) (hq : q = p ^ k) (hqg : q ∣ g)
    (hcop_a : Nat.Coprime a q) (hcop_g : Nat.Coprime (g / q) q)
    (A : Finset ℤ) (r₀ : ZMod q)
    (hB_pos : 0 < (residueQuot A q (r₀.val : ℤ)).card)
    {x : ℤ} (hx : x ∈ A \ residueClass A q r₀) :
    let B := residueQuot A q (r₀.val : ℤ)
    ((((posCopyFinset a (a + g) A).filter fun pt ↦
        pt.1 ∉ residueClass A q r₀ ∧ pt.1 + (a : ℤ) * pt.2 ∈ residueClass A q r₀).filter
        fun pt ↦ pt.1 = x).card : ℝ) ≤
      (B.card : ℝ) *
        min ((p : ℝ) / ((p : ℝ) - 1) * ((residueExcess B q : ℝ) / (B.card : ℝ))) 1 := by
  classical
  subst hq
  have hq_pos : 0 < p ^ k := pow_pos hp.pos k
  have hq2 : 2 ≤ p ^ k := calc
    2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have : NeZero (p ^ k) := ⟨hq_pos.ne'⟩
  have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
  have hxNot : x ∉ residueClass A (p ^ k) r₀ := (Finset.mem_sdiff.mp hx).2
  have hx_ne : (x : ZMod (p ^ k)) ≠ r₀ := fun h ↦ hxNot (mem_residueClass_iff.mpr ⟨hxA, h⟩)
  set B := residueQuot A (p ^ k) (r₀.val : ℤ)
  set F := ((posCopyFinset a (a + g) A).filter fun pt ↦
    pt.1 ∉ residueClass A (p ^ k) r₀ ∧
      pt.1 + (a : ℤ) * pt.2 ∈ residueClass A (p ^ k) r₀).filter
    fun pt ↦ pt.1 = x
  let h : ZMod (p ^ k) :=
    ((g / p ^ k : ℕ) : ZMod (p ^ k)) *
      (((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
      (r₀ - (x : ZMod (p ^ k)))
  have hh : h ≠ 0 := shift_ne_zero_of_coprime hq2 hcop_a hcop_g (sub_ne_zero.mpr hx_ne.symm)
  let f : ℤ × ℤ → ZMod (p ^ k) := fun pt ↦
    (((pt.1 + (a : ℤ) * pt.2 - (r₀.val : ℤ)) / ((p ^ k : ℕ) : ℤ)) : ZMod (p ^ k))
  have hF_fib : F.card = ∑ r : ZMod (p ^ k), (F.filter fun pt ↦ f pt = r).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := F) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  have hpt_bound := posCopy_case3_pointwise_le ha hq_pos hqg hcop_a A r₀ (x := x)
  let w : ZMod (p ^ k) → ℝ := fun r ↦ ((residueClass B (p ^ k) r).card : ℝ)
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ Nat.cast_nonneg _
  have hF_le_match : (F.card : ℝ) ≤ ZMod.residueMatchingSum h w := by
    rw [ZMod.residueMatchingSum_def, hF_fib, Nat.cast_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hnat := Nat.cast_le (α := ℝ).mpr (hpt_bound r)
    simpa only [Nat.cast_min] using hnat
  have hmatch_le := ZMod.residueMatchingSum_le_min hp hk hh hw_nn
  have hsum_w : ∑ r : ZMod (p ^ k), w r = (B.card : ℝ) := by
    dsimp only [w]
    exact_mod_cast sum_card_residueClass B (q := p ^ k)
  have hex_w : ZMod.residueExcess w = (residueExcess B (p ^ k) : ℝ) :=
    zmod_residueExcess_card_eq B
  rw [hsum_w, hex_w] at hmatch_le
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
  have hmul_min :
      min (B.card : ℝ) ((p : ℝ) / ((p : ℝ) - 1) * (residueExcess B (p ^ k) : ℝ)) =
        (B.card : ℝ) *
          min ((p : ℝ) / ((p : ℝ) - 1) * ((residueExcess B (p ^ k) : ℝ) / (B.card : ℝ))) 1 := by
    rw [min_comm, mul_min_of_nonneg _ _ hB_posR.le, mul_one]
    congr 1
    field_simp [hB_posR.ne']
  exact (hF_le_match.trans hmatch_le).trans_eq hmul_min

private lemma posCopy_case4_card_le_Q {a g q : ℕ} (hg : 0 < g) (hq : 0 < q) (hqg : q ∣ g)
    (hcop_a : Nat.Coprime a q) (A : Finset ℤ) (r₀ : ZMod q) {s : ZMod q} (hs : s ≠ r₀) :
    let C := A \ residueClass A q r₀
    let V := residueQuot C q (s.val : ℤ)
    let h : ZMod q :=
      ((g / q : ℕ) : ZMod q) * (((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod q)ˣ) : ZMod q) * (s - r₀)
    let F := ((posCopyFinset a (a + g) A).filter fun pt ↦
      pt.1 ∈ residueClass A q r₀ ∧ pt.1 + (a : ℤ) * pt.2 ∉ residueClass A q r₀).filter
      fun pt ↦ ((pt.1 + (a : ℤ) * pt.2 : ℤ) : ZMod q) = s
    let Q := (V ×ˢ V).filter fun yz ↦ yz.1 < yz.2 ∧ (yz.2 : ZMod q) = (yz.1 : ZMod q) + h
    F.card ≤ Q.card := by
  have : NeZero q := ⟨hq.ne'⟩
  have hb : 0 < a + g := by omega
  have hqZ : (q : ℤ) ≠ 0 := by positivity
  have hs_cast : ((s.val : ℤ) : ZMod q) = s := by simp
  have hqg_int : (g : ℤ) = (q : ℤ) * ((g / q : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hqg).symm
  intro C V h F Q
  refine Finset.card_le_card_of_injOn
    (fun pt ↦ ((pt.1 + (a : ℤ) * pt.2 - (s.val : ℤ)) / (q : ℤ),
      (pt.1 + ((a + g : ℕ) : ℤ) * pt.2 - (s.val : ℤ)) / (q : ℤ))) ?_ ?_
  · rintro ⟨x, d⟩ hpt
    simp only [Finset.mem_coe, Finset.mem_filter, F] at hpt
    rcases hpt with ⟨⟨hcopy, hxR, hyNot⟩, hys⟩
    have hmem := (mem_posCopyFinset_iff hb).mp hcopy
    have hx_mod : (x : ZMod q) = r₀ := (mem_residueClass_iff.mp hxR).2
    have hzy_int : x + ((a + g : ℕ) : ℤ) * d - (x + (a : ℤ) * d) = (g : ℤ) * d := by
      push_cast; ring
    have hz_mod : ((x + ((a + g : ℕ) : ℤ) * d : ℤ) : ZMod q) = s := by
      have hdvd : (q : ℤ) ∣ x + ((a + g : ℕ) : ℤ) * d - (x + (a : ℤ) * d) := by
        rw [hzy_int, hqg_int, mul_assoc]; exact dvd_mul_right (q : ℤ) _
      exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd).symm.trans hys
    have hzNot : x + ((a + g : ℕ) : ℤ) * d ∉ residueClass A q r₀ := fun hmemR ↦
      hs (hz_mod.symm.trans (mem_residueClass_iff.mp hmemR).2)
    have hyC : x + (a : ℤ) * d ∈ C := Finset.mem_sdiff.mpr ⟨hmem.2.2.1, hyNot⟩
    have hzC : x + ((a + g : ℕ) : ℤ) * d ∈ C := Finset.mem_sdiff.mpr ⟨hmem.2.2.2, hzNot⟩
    have hy_dvd : (q : ℤ) ∣ x + (a : ℤ) * d - (s.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hs_cast]; exact hys.symm)
    have hz_dvd : (q : ℤ) ∣ x + ((a + g : ℕ) : ℤ) * d - (s.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hs_cast]; exact hz_mod.symm)
    set y' : ℤ := (x + (a : ℤ) * d - (s.val : ℤ)) / (q : ℤ)
    set z' : ℤ := (x + ((a + g : ℕ) : ℤ) * d - (s.val : ℤ)) / (q : ℤ)
    have hy'_eq : (s.val : ℤ) + (q : ℤ) * y' = x + (a : ℤ) * d := by
      have := Int.mul_ediv_cancel' hy_dvd; linarith
    have hz'_eq : (s.val : ℤ) + (q : ℤ) * z' = x + ((a + g : ℕ) : ℤ) * d := by
      have := Int.mul_ediv_cancel' hz_dvd; linarith
    have hlt : y' < z' := by
      have hgZ : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
      have hqZ_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
      nlinarith [hmem.1]
    have hzy' : z' - y' = ((g / q : ℕ) : ℤ) * d := by
      have hmul : (q : ℤ) * (z' - y') = (q : ℤ) * (((g / q : ℕ) : ℤ) * d) := by
        calc (q : ℤ) * (z' - y')
              = ((s.val : ℤ) + (q : ℤ) * z') - ((s.val : ℤ) + (q : ℤ) * y') := by ring
          _ = (g : ℤ) * d := by rw [hz'_eq, hy'_eq]; exact hzy_int
          _ = (q : ℤ) * (((g / q : ℕ) : ℤ) * d) := by rw [hqg_int]; ring
      exact mul_left_cancel₀ hqZ hmul
    have hmod_yz := zmod_quot_diff_eq_shift hq hcop_a
      (x := x) (y := x + (a : ℤ) * d) (y' := y') (z' := z') (d := d)
      (r := r₀) (s := s) hx_mod hys (by ring) hzy'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(mem_residueQuot_iff hq).mpr (hy'_eq.symm ▸ hyC),
        (mem_residueQuot_iff hq).mpr (hz'_eq.symm ▸ hzC)⟩, hlt, hmod_yz⟩)
  · rintro ⟨x₁, d₁⟩ hpt₁ ⟨x₂, d₂⟩ hpt₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, F] at hpt₁ hpt₂
    rcases hpt₁ with ⟨⟨_, _, _⟩, hys₁⟩; rcases hpt₂ with ⟨⟨_, _, _⟩, hys₂⟩
    rcases Prod.mk.inj heq with ⟨hy_eq, hz_eq⟩
    dsimp only at hy_eq hz_eq
    have hz_dvd : ∀ {y d : ℤ}, (y : ZMod q) = s → (q : ℤ) ∣ y + (g : ℤ) * d - (s.val : ℤ) :=
      fun {y d} hy_mod ↦ by
        have hy_dvd : (q : ℤ) ∣ y - (s.val : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hs_cast]; exact hy_mod.symm)
        rw [show y + (g : ℤ) * d - (s.val : ℤ) = (y - (s.val : ℤ)) + (g : ℤ) * d by ring,
          hqg_int, mul_assoc]
        exact dvd_add hy_dvd (dvd_mul_right _ _)
    have hy_dvd₁ : (q : ℤ) ∣ x₁ + (a : ℤ) * d₁ - (s.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hs_cast]; exact hys₁.symm)
    have hy_dvd₂ : (q : ℤ) ∣ x₂ + (a : ℤ) * d₂ - (s.val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by rw [hs_cast]; exact hys₂.symm)
    have hmy₁ := Int.mul_ediv_cancel' hy_dvd₁; have hmy₂ := Int.mul_ediv_cancel' hy_dvd₂
    have hmz₁ := Int.mul_ediv_cancel' (hz_dvd (d := d₁) hys₁)
    have hmz₂ := Int.mul_ediv_cancel' (hz_dvd (d := d₂) hys₂)
    have h1 : x₁ + ((a + g : ℕ) : ℤ) * d₁ = (x₁ + (a : ℤ) * d₁) + (g : ℤ) * d₁ := by
      push_cast; ring
    have h2 : x₂ + ((a + g : ℕ) : ℤ) * d₂ = (x₂ + (a : ℤ) * d₂) + (g : ℤ) * d₂ := by
      push_cast; ring
    have hy_int : x₁ + (a : ℤ) * d₁ = x₂ + (a : ℤ) * d₂ := by
      have := congrArg ((q : ℤ) * ·) hy_eq; linarith
    have hgd : (g : ℤ) * d₁ = (g : ℤ) * d₂ := by
      have hmul_hz := congrArg ((q : ℤ) * ·) hz_eq
      rw [h1, h2] at hmul_hz
      linarith
    have hd_eq : d₁ = d₂ := mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0) hgd
    exact Prod.ext (by rw [hd_eq] at hy_int; linarith) hd_eq

private lemma posCopy_case4_fiber_card_le {a g p k q : ℕ} (hg : 0 < g)
    (hp : p.Prime) (hk : 1 ≤ k) (hq : q = p ^ k) (hqg : q ∣ g)
    (hcop_a : Nat.Coprime a q) (hcop_g : Nat.Coprime (g / q) q)
    (A : Finset ℤ) (r₀ : ZMod q) {s : ZMod q} (hs : s ≠ r₀) :
    let C := A \ residueClass A q r₀
    ((((posCopyFinset a (a + g) A).filter fun pt ↦
        pt.1 ∈ residueClass A q r₀ ∧ pt.1 + (a : ℤ) * pt.2 ∉ residueClass A q r₀).filter
        fun pt ↦ ((pt.1 + (a : ℤ) * pt.2 : ℤ) : ZMod q) = s).card : ℝ) ≤
      ZMod.residueKappa p * ((residueClass C q s).card : ℝ) ^ 2 := by
  classical
  subst hq
  have hq_pos : 0 < p ^ k := pow_pos hp.pos k
  have hq2 : 2 ≤ p ^ k := calc
    2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have : NeZero (p ^ k) := ⟨hq_pos.ne'⟩
  have hs_cast : ((s.val : ℤ) : ZMod (p ^ k)) = s := by simp
  set C := A \ residueClass A (p ^ k) r₀
  set V := residueQuot C (p ^ k) (s.val : ℤ)
  have hV_card : V.card = (residueClass C (p ^ k) s).card := by
    rw [card_residueQuot hq_pos, hs_cast]
  let h : ZMod (p ^ k) :=
    ((g / p ^ k : ℕ) : ZMod (p ^ k)) *
      (((ZMod.unitOfCoprime a hcop_a)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (s - r₀)
  have hh : h ≠ 0 := shift_ne_zero_of_coprime hq2 hcop_a hcop_g (sub_ne_zero.mpr hs)
  set F := ((posCopyFinset a (a + g) A).filter fun pt ↦
    pt.1 ∈ residueClass A (p ^ k) r₀ ∧
      pt.1 + (a : ℤ) * pt.2 ∉ residueClass A (p ^ k) r₀).filter
    fun pt ↦ ((pt.1 + (a : ℤ) * pt.2 : ℤ) : ZMod (p ^ k)) = s
  set Q := (V ×ˢ V).filter fun yz ↦ yz.1 < yz.2 ∧ (yz.2 : ZMod (p ^ k)) = (yz.1 : ZMod (p ^ k)) + h
  have hF_le_Q : F.card ≤ Q.card :=
    posCopy_case4_card_le_Q hg hq_pos hqg hcop_a A r₀ hs
  let G := ZMod.residueDiffGraph h
  let edgeOf : ℤ × ℤ → Sym2 (ZMod (p ^ k)) :=
    fun yz ↦ s((yz.1 : ZMod (p ^ k)), (yz.2 : ZMod (p ^ k)))
  have hQ_fib : Q.card = ∑ e ∈ G.edgeFinset, (Q.filter fun yz ↦ edgeOf yz = e).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := edgeOf) (s := Q) (t := G.edgeFinset) ?_
    rintro ⟨y', z'⟩ hyz
    dsimp only [Q] at hyz
    rw [Finset.mem_coe, Finset.mem_filter] at hyz
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      ZMod.residueDiffGraph_adj]
    refine ⟨fun heq ↦ hh ?_, Or.inl hyz.2.2⟩
    have hadd : (y' : ZMod (p ^ k)) = (y' : ZMod (p ^ k)) + h := heq.trans hyz.2.2
    exact (add_eq_left.mp hadd.symm)
  let w : ZMod (p ^ k) → ℝ := fun r ↦ ((residueClass V (p ^ k) r).card : ℝ)
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ Nat.cast_nonneg _
  have hedge_bound : ∀ e ∈ G.edgeFinset,
      ((Q.filter fun yz ↦ edgeOf yz = e).card : ℝ) ≤
        Sym2.lift ⟨fun u v ↦ w u * w v, fun _ _ ↦ mul_comm _ _⟩ e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ZMod.residueDiffGraph_adj] at he
    have huv : u ≠ v := he.1
    simp only [Sym2.lift_mk]
    have hnat : (Q.filter fun yz ↦ edgeOf yz = s(u, v)).card ≤
        (residueClass V (p ^ k) u).card * (residueClass V (p ^ k) v).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun yz ↦ if (yz.1 : ZMod (p ^ k)) = u then yz else (yz.2, yz.1)) ?_ ?_
      · rintro ⟨y', z'⟩ hyz
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Q, edgeOf] at hyz
        rcases hyz with ⟨⟨⟨hyV, hzV⟩, _, _⟩, hsym⟩
        rw [Sym2.eq_iff] at hsym
        simp only [Finset.mem_coe, Finset.mem_product, mem_residueClass_iff]
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · split_ifs
          exact ⟨⟨hyV, h1⟩, ⟨hzV, h2⟩⟩
        · split_ifs with h
          · exact False.elim (huv (h.symm.trans h1))
          · exact ⟨⟨hzV, h2⟩, ⟨hyV, h1⟩⟩
      · rintro ⟨y₁, z₁⟩ hyz₁ ⟨y₂, z₂⟩ hyz₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Q] at hyz₁ hyz₂
        have hlt₁ : y₁ < z₁ := hyz₁.1.2.1
        have hlt₂ : y₂ < z₂ := hyz₂.1.2.1
        dsimp only at heq
        split_ifs at heq with h1 h2 h2
        · exact heq
        · rcases Prod.mk.inj heq with ⟨hy, hz⟩; omega
        · rcases Prod.mk.inj heq with ⟨hy, hz⟩; omega
        · rcases Prod.mk.inj heq with ⟨hz, hy⟩; exact Prod.ext hy hz
    dsimp only [w]
    exact_mod_cast hnat
  have hQ_le_pair : (Q.card : ℝ) ≤ ZMod.residuePairSum h w := by
    rw [ZMod.residuePairSum_def, SimpleGraph.edgeWeightSum_def, hQ_fib, Nat.cast_sum]
    exact Finset.sum_le_sum hedge_bound
  have hpair_le := ZMod.residuePairSum_le hp hk hh hw_nn
  have hsum_w : ∑ r : ZMod (p ^ k), w r = (V.card : ℝ) := by
    dsimp only [w]
    exact_mod_cast sum_card_residueClass V (q := p ^ k)
  rw [hsum_w, hV_card] at hpair_le
  exact ((Nat.cast_le.mpr hF_le_Q).trans hQ_le_pair).trans hpair_le

private lemma sum_sq_le_sq_sum_nat_loc {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 : f a ^ 2 + ∑ x ∈ s, f x ^ 2 ≤ f a ^ 2 + (∑ x ∈ s, f x) ^ 2 :=
      Nat.add_le_add_left ih _
    omega

private lemma posCopy_case4_card_le {a g p k q : ℕ} (hg : 0 < g)
    (hp : p.Prime) (hk : 1 ≤ k) (hq : q = p ^ k) (hqg : q ∣ g)
    (hcop_a : Nat.Coprime a q) (hcop_g : Nat.Coprime (g / q) q)
    (A : Finset ℤ) (r₀ : ZMod q) :
    let C := A \ residueClass A q r₀
    (((posCopyFinset a (a + g) A).filter fun pt ↦
        pt.1 ∈ residueClass A q r₀ ∧ pt.1 + (a : ℤ) * pt.2 ∉ residueClass A q r₀).card : ℝ) ≤
      ZMod.residueKappa p * (C.card : ℝ) ^ 2 := by
  have hq_pos : 0 < q := by rw [hq]; exact pow_pos hp.pos k
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hb : 0 < a + g := by omega
  set C := A \ residueClass A q r₀
  set P₄ := (posCopyFinset a (a + g) A).filter fun pt ↦
    pt.1 ∈ residueClass A q r₀ ∧ pt.1 + (a : ℤ) * pt.2 ∉ residueClass A q r₀
  have hP₄_fib : P₄.card = ∑ s ∈ Finset.univ.erase r₀,
      (P₄.filter fun pt ↦ ((pt.1 + (a : ℤ) * pt.2 : ℤ) : ZMod q) = s).card := by
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun pt : ℤ × ℤ ↦ ((pt.1 + (a : ℤ) * pt.2 : ℤ) : ZMod q))
      (s := P₄) (t := Finset.univ.erase r₀) ?_
    rintro ⟨x, d⟩ hpt
    dsimp only [P₄] at hpt
    rw [Finset.mem_coe, Finset.mem_filter] at hpt
    have hmem := (mem_posCopyFinset_iff hb).mp hpt.1
    rw [Finset.mem_coe]
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hpt.2.2 ?_, Finset.mem_univ _⟩
    exact mem_residueClass_iff.mpr ⟨hmem.2.2.1, heq⟩
  have hfib_sum : (P₄.card : ℝ) ≤
      ∑ s ∈ Finset.univ.erase r₀, ZMod.residueKappa p * ((residueClass C q s).card : ℝ) ^ 2 := by
    rw [hP₄_fib, Nat.cast_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    exact posCopy_case4_fiber_card_le hg hp hk hq hqg hcop_a hcop_g A r₀ (Finset.ne_of_mem_erase hs)
  have hsum_sq :
      ∑ s ∈ Finset.univ.erase r₀, ((residueClass C q s).card : ℝ) ^ 2 ≤ (C.card : ℝ) ^ 2 := by
    have hsub : ∑ s ∈ Finset.univ.erase r₀, (residueClass C q s).card ≤ C.card := by
      have hle : ∑ s ∈ Finset.univ.erase r₀, (residueClass C q s).card ≤
          ∑ s : ZMod q, (residueClass C q s).card :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      rw [sum_card_residueClass C] at hle
      exact hle
    have hnat : ∑ s ∈ Finset.univ.erase r₀, (residueClass C q s).card ^ 2 ≤ C.card ^ 2 :=
      (sum_sq_le_sq_sum_nat_loc _ _).trans (Nat.pow_le_pow_left hsub 2)
    exact_mod_cast hnat
  rw [← Finset.mul_sum] at hfib_sum
  exact hfib_sum.trans (mul_le_mul_of_nonneg_left hsum_sq (ZMod.residueKappa_nonneg p))

/-- **Largest residue class splitting**: separating a largest residue class modulo
`q = p ^ k ∣ g` splits `posCopyCount a (a + g) A` into copies inside the quotient `B`, copies
inside the complement `C`, copies starting in `C` and ending in the largest class, and copies
starting in the largest class and ending in `C`. -/
theorem posCopyCount_le_largestClass_split {a g p k q : ℕ} (ha : 0 < a) (hg : 0 < g)
    (hp : p.Prime) (hk : 1 ≤ k) (hq : q = p ^ k) (hqg : q ∣ g)
    (hcop_a : Nat.Coprime a q) (hcop_g : Nat.Coprime (g / q) q)
    {A : Finset ℤ} (hA : A.Nonempty) (r₀ : ZMod q)
    (hr₀ : ∀ r : ZMod q, (residueClass A q r).card ≤ (residueClass A q r₀).card) :
    let B := residueQuot A q (r₀.val : ℤ)
    let C := A \ residueClass A q r₀
    (posCopyCount a (a + g) A : ℝ) ≤
      (posCopyCount a (a + g) B : ℝ) + (posCopyCount a (a + g) C : ℝ) +
        (B.card : ℝ) * (C.card : ℝ) *
          min ((p : ℝ) / ((p : ℝ) - 1) * ((residueExcess B q : ℝ) / (B.card : ℝ))) 1 +
        ZMod.residueKappa p * (C.card : ℝ) ^ 2 := by
  have hq_pos : 0 < q := by rw [hq]; exact pow_pos hp.pos k
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hr₀_cast : ((r₀.val : ℤ) : ZMod q) = r₀ := by simp
  set R₀ := residueClass A q r₀
  set B := residueQuot A q (r₀.val : ℤ)
  set C := A \ R₀
  set P := posCopyFinset a (a + g) A
  set P_in := P.filter fun pt ↦ pt.1 ∈ R₀
  set P_out := P.filter fun pt ↦ pt.1 ∉ R₀
  set P₁ := P.filter fun pt ↦ pt.1 ∈ R₀ ∧ pt.1 + (a : ℤ) * pt.2 ∈ R₀
  set P₂ := P.filter fun pt ↦ pt.1 ∉ R₀ ∧ pt.1 + (a : ℤ) * pt.2 ∉ R₀
  set P₃ := P.filter fun pt ↦ pt.1 ∉ R₀ ∧ pt.1 + (a : ℤ) * pt.2 ∈ R₀
  set P₄ := P.filter fun pt ↦ pt.1 ∈ R₀ ∧ pt.1 + (a : ℤ) * pt.2 ∉ R₀
  have hP_split : P.card = P_in.card + P_out.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (p := fun pt ↦ pt.1 ∈ R₀)).symm
  have hPin_split : P_in.card = P₁.card + P₄.card := by
    have h1 : P_in.filter (fun pt ↦ pt.1 + (a : ℤ) * pt.2 ∈ R₀) = P₁ := by
      ext pt; simp only [P_in, P₁, Finset.mem_filter]; tauto
    have h2 : P_in.filter (fun pt ↦ ¬ (pt.1 + (a : ℤ) * pt.2 ∈ R₀)) = P₄ := by
      ext pt; simp only [P_in, P₄, Finset.mem_filter]; tauto
    rw [← h1, ← h2]
    exact (Finset.card_filter_add_card_filter_not (s := P_in)
      (p := fun pt ↦ pt.1 + (a : ℤ) * pt.2 ∈ R₀)).symm
  have hPout_split : P_out.card = P₃.card + P₂.card := by
    have h1 : P_out.filter (fun pt ↦ pt.1 + (a : ℤ) * pt.2 ∈ R₀) = P₃ := by
      ext pt; simp only [P_out, P₃, Finset.mem_filter]; tauto
    have h2 : P_out.filter (fun pt ↦ ¬ (pt.1 + (a : ℤ) * pt.2 ∈ R₀)) = P₂ := by
      ext pt; simp only [P_out, P₂, Finset.mem_filter]; tauto
    rw [← h1, ← h2]
    exact (Finset.card_filter_add_card_filter_not (s := P_out)
      (p := fun pt ↦ pt.1 + (a : ℤ) * pt.2 ∈ R₀)).symm
  have hP1 : (P₁.card : ℝ) ≤ (posCopyCount a (a + g) B : ℝ) :=
    Nat.cast_le.mpr (posCopy_case1_card_le hg hq_pos hqg hcop_a A r₀)
  have hP2 : (P₂.card : ℝ) ≤ (posCopyCount a (a + g) C : ℝ) :=
    Nat.cast_le.mpr (posCopy_case2_card_le hg hqg A r₀)
  have hB_pos : 0 < B.card := by
    rw [card_residueQuot hq_pos, hr₀_cast]
    by_contra h0
    have hR0 : (residueClass A q r₀).card = 0 := by omega
    have hle : ∑ r : ZMod q, (residueClass A q r).card ≤ ∑ _r : ZMod q, 0 :=
      Finset.sum_le_sum fun r _ ↦ hR0 ▸ hr₀ r
    rw [sum_card_residueClass A, Finset.sum_const_zero] at hle
    have hpos : 0 < A.card := hA.card_pos
    omega
  have hP3 : (P₃.card : ℝ) ≤
      (B.card : ℝ) * (C.card : ℝ) *
        min ((p : ℝ) / ((p : ℝ) - 1) * ((residueExcess B q : ℝ) / (B.card : ℝ))) 1 := by
    have hP3_fib : P₃.card = ∑ x ∈ C, (P₃.filter fun pt ↦ pt.1 = x).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P₃) (t := C) ?_
      rintro ⟨x, d⟩ hpt
      dsimp only [P₃] at hpt
      rw [Finset.mem_coe, Finset.mem_filter] at hpt
      have hmem := (mem_posCopyFinset_iff (by omega : 0 < a + g)).mp hpt.1
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmem.2.1, hpt.2.1⟩)
    rw [hP3_fib, Nat.cast_sum]
    have hsum_le :
        ∑ x ∈ C, ((P₃.filter fun pt ↦ pt.1 = x).card : ℝ) ≤
          ∑ _x ∈ C, (B.card : ℝ) *
            min ((p : ℝ) / ((p : ℝ) - 1) * ((residueExcess B q : ℝ) / (B.card : ℝ))) 1 :=
      Finset.sum_le_sum fun x hx ↦
        posCopy_case3_fiber_card_le ha hp hk hq hqg hcop_a hcop_g A r₀ hB_pos hx
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (C.card : ℝ) (B.card : ℝ)]
      at hsum_le
    exact hsum_le
  have hP4 : (P₄.card : ℝ) ≤ ZMod.residueKappa p * (C.card : ℝ) ^ 2 :=
    posCopy_case4_card_le hg hp hk hq hqg hcop_a hcop_g A r₀
  have hcard_total : (posCopyCount a (a + g) A : ℝ) =
      (P₁.card : ℝ) + (P₂.card : ℝ) + (P₃.card : ℝ) + (P₄.card : ℝ) := by
    rw [posCopyCount_def]
    have hnat : P.card = P₁.card + P₂.card + P₃.card + P₄.card := by
      rw [hP_split, hPin_split, hPout_split]
      ring
    exact_mod_cast hnat
  linarith

end LargestClassSplit

/-! ### 2. Numerical estimate for `99 / 400` -/

section NumericEstimate

/-- Auxiliary function `H_p(r, s)` measuring the net quadratic balance after splitting off a largest
residue class modulo a power of `p` in the `99 / 400` positive-dilation bound. -/
noncomputable def spreadH (p : ℕ) (r s : ℝ) : ℝ :=
  max (1 / 400 : ℝ) (spreadLoss s) - 1 / 400 +
    (1 / 2 - 2 / 400 - min ((p : ℝ) / ((p : ℝ) - 1) * s) 1) * r -
    ZMod.residueKappa p * r ^ 2

/-- Definitional unfolding of `spreadH`. -/
theorem spreadH_def (p : ℕ) (r s : ℝ) :
    spreadH p r s =
      max (1 / 400 : ℝ) (spreadLoss s) - 1 / 400 +
        (1 / 2 - 2 / 400 - min ((p : ℝ) / ((p : ℝ) - 1) * s) 1) * r -
        ZMod.residueKappa p * r ^ 2 := rfl

private lemma spreadH_two_one_ninth_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ spreadH 2 (1 / 9) s := by
  rw [spreadH_def, ZMod.residueKappa_of_ne_three (by decide)]
  norm_num only
  rcases le_or_gt s (1 / 10) with hs10 | hs10
  · have hspread : spreadLoss s ≤ 1 / 400 := by
      rw [← spreadLoss_one_tenth]
      exact monotoneOn_spreadLoss ⟨hs0, hs1⟩ ⟨by norm_num, by norm_num⟩ hs10
    rw [max_eq_left hspread, min_eq_left (by linarith)]
    linarith
  · have hspread_ge : 1 / 400 ≤ spreadLoss s := by
      rw [← spreadLoss_one_tenth]
      exact monotoneOn_spreadLoss ⟨by norm_num, by norm_num⟩ ⟨hs0, hs1⟩ hs10.le
    rw [max_eq_right hspread_ge]
    rcases le_or_gt s (1 / 2) with hs5 | hs5
    · rw [spreadLoss_of_le_half hs5, min_eq_left (by linarith)]
      nlinarith [sq_nonneg (s - 4 / 9)]
    · rw [spreadLoss_of_half_le hs5.le, min_eq_right (by linarith)]
      nlinarith [sq_nonneg (2 * s - 1)]

private lemma spreadH_three_one_ninth_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ spreadH 3 (1 / 9) s := by
  rw [spreadH_def, ZMod.residueKappa_three]
  norm_num only
  rcases le_or_gt s (1 / 10) with hs10 | hs10
  · have hspread : spreadLoss s ≤ 1 / 400 := by
      rw [← spreadLoss_one_tenth]
      exact monotoneOn_spreadLoss ⟨hs0, hs1⟩ ⟨by norm_num, by norm_num⟩ hs10
    rw [max_eq_left hspread, min_eq_left (by linarith)]
    linarith
  · have hspread_ge : 1 / 400 ≤ spreadLoss s := by
      rw [← spreadLoss_one_tenth]
      exact monotoneOn_spreadLoss ⟨by norm_num, by norm_num⟩ ⟨hs0, hs1⟩ hs10.le
    rw [max_eq_right hspread_ge]
    rcases le_or_gt s (1 / 2) with hs5 | hs5
    · rw [spreadLoss_of_le_half hs5, min_eq_left (by linarith)]
      nlinarith [sq_nonneg (s - 1 / 3)]
    · rw [spreadLoss_of_half_le hs5.le]
      rcases le_or_gt s (2 / 3) with hs23 | hs23
      · rw [min_eq_left (by linarith)]
        have hdiff : (1 / 6 : ℝ) ≤ 5 / 6 - s := by linarith
        nlinarith [sq_nonneg (5 / 6 - s - 1 / 6)]
      · rw [min_eq_right (by linarith)]
        have hdiff : (1 / 3 : ℝ) ≤ 2 * s - 1 := by linarith
        nlinarith [sq_nonneg (2 * s - 1 - 1 / 3)]

/-- Nonnegativity of `spreadH p r s`: for every integer `p ≥ 2`, `0 ≤ r ≤ 1 / 9`, and
`0 ≤ s ≤ 1`, `0 ≤ spreadH p r s`. -/
theorem spreadLoss_H_nonneg {p : ℕ} {r s : ℝ} (hp : 2 ≤ p) (hr0 : 0 ≤ r) (hr9 : r ≤ 1 / 9)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ spreadH p r s := by
  have hconc :
      spreadH p r s =
        (1 - 9 * r) * spreadH p 0 s + (9 * r) * spreadH p (1 / 9) s +
          ZMod.residueKappa p * r * (1 / 9 - r) := by
    simp only [spreadH_def]
    ring
  have h0 : 0 ≤ spreadH p 0 s := by
    rw [spreadH_def]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero, sub_nonneg, le_max_iff, le_refl, true_or]
  have h19 : 0 ≤ spreadH p (1 / 9) s := by
    by_cases hp3 : p = 3
    · subst hp3
      exact spreadH_three_one_ninth_nonneg hs0 hs1
    · have h2 := spreadH_two_one_ninth_nonneg hs0 hs1
      have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ (2 : ℝ) / ((2 : ℝ) - 1) := by
        rw [div_le_div_iff₀ hp1_pos (by norm_num)]
        nlinarith
      have hmin : min ((p : ℝ) / ((p : ℝ) - 1) * s) 1 ≤ min ((2 : ℝ) / ((2 : ℝ) - 1) * s) 1 :=
        min_le_min (mul_le_mul_of_nonneg_right hratio hs0) le_rfl
      have hle : spreadH 2 (1 / 9) s ≤ spreadH p (1 / 9) s := by
        rw [spreadH_def, spreadH_def, ZMod.residueKappa_of_ne_three hp3,
          ZMod.residueKappa_of_ne_three (by decide)]
        nlinarith
      exact h2.trans hle
  rw [hconc]
  have h1r : 0 ≤ 1 - 9 * r := by linarith
  have h9r : 0 ≤ 9 * r := by linarith
  have hr_rem : 0 ≤ 1 / 9 - r := by linarith
  have hκ : 0 ≤ ZMod.residueKappa p := ZMod.residueKappa_nonneg p
  exact add_nonneg (add_nonneg (mul_nonneg h1r h0) (mul_nonneg h9r h19))
    (mul_nonneg (mul_nonneg hκ hr0) hr_rem)

end NumericEstimate

/-! ### 3. Positive-dilation bound for all non-AP coprime patterns (Theorem 1.2) -/

section MainTheorem

private lemma span_residueQuot_lt_of_eq_class {A : Finset ℤ} {q : ℕ} (hq2 : 2 ≤ q)
    (hA2 : 2 ≤ A.card) {r : ZMod q} (hclass : ∀ x ∈ A, (x : ZMod q) = r) :
    (span (residueQuot A q (r.val : ℤ))).toNat < (span A).toNat := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hr_cast : ((r.val : ℤ) : ZMod q) = r := by simp
  have hR_eq : residueClass A q r = A := by
    ext x
    simp only [mem_residueClass_iff]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hclass x hx⟩⟩
  set B := residueQuot A q (r.val : ℤ)
  have hB_card : B.card = A.card := by
    rw [card_residueQuot hq_pos, hr_cast, hR_eq]
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let y₁ := B.min' hB_ne
  let y₂ := B.max' hB_ne
  have hy₁_mem : y₁ ∈ B := B.min'_mem hB_ne
  have hy₂_mem : y₂ ∈ B := B.max'_mem hB_ne
  have hy₁_lt_hy₂ : y₁ < y₂ := by
    have hle : y₁ ≤ y₂ := B.min'_le y₂ hy₂_mem
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hsub : B ⊆ {y₁} := fun y hy ↦ by
      rw [Finset.mem_singleton]
      have h1 : y₁ ≤ y := B.min'_le y hy
      have h2 : y ≤ y₂ := B.le_max' y hy
      omega
    have hcard_le : B.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton y₁)
    omega
  have hx₁_mem : (r.val : ℤ) + (q : ℤ) * y₁ ∈ A := (mem_residueQuot_iff hq_pos).mp hy₁_mem
  have hx₂_mem : (r.val : ℤ) + (q : ℤ) * y₂ ∈ A := (mem_residueQuot_iff hq_pos).mp hy₂_mem
  have hspanB_eq : span B = y₂ - y₁ := by
    rw [span_def]
    split_ifs
    rfl
  have hspanB_pos : 1 ≤ span B := by omega
  have hq_mul : (q : ℤ) * span B ≤ span A := by
    have hdiff := sub_le_span hx₁_mem hx₂_mem
    have hid : ((r.val : ℤ) + (q : ℤ) * y₂) - ((r.val : ℤ) + (q : ℤ) * y₁) =
        (q : ℤ) * span B := by
      rw [hspanB_eq]; ring
    linarith
  have hqZ2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
  have hspanB_lt : span B < span A := by nlinarith
  have hspanB_nn : 0 ≤ span B := span_nonneg B
  omega

private lemma posCopyCount_le_ninetyNine_split_step {a g p k q n : ℕ} (ha : 0 < a) (hg : 0 < g)
    (hp : p.Prime) (hk : 1 ≤ k) (hq : q = p ^ k) (hqg : q ∣ g) (hcop_a : Nat.Coprime a q)
    (hcop_g : Nat.Coprime (g / q) q) (ih_card : ∀ m < n, ∀ A : Finset ℤ, A.card = m → A.Nonempty →
      (posCopyCount a (a + g) A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1))
    {S : Finset ℤ} (hSn : S.card = n) (hSne : S.Nonempty)
    (hex_pos : 0 < residueExcess S q) (hex_lt : 10 * residueExcess S q < n) :
    (posCopyCount a (a + g) S : ℝ) ≤
      (99 / 400 : ℝ) * (S.card : ℝ) ^ 2 + ((S.card : ℝ) - 1) := by
  have hq_pos : 0 < q := by rw [hq]; exact pow_pos hp.pos k
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have : NeZero q := ⟨hq_pos.ne'⟩
  obtain ⟨r₀, hr₀, hr₀_ex⟩ := exists_max_residueClass S hq_pos
  set R₀ := residueClass S q r₀
  set B := residueQuot S q (r₀.val : ℤ)
  set C := S \ R₀
  have hr₀_cast : ((r₀.val : ℤ) : ZMod q) = r₀ := by simp
  have hB_card : B.card = R₀.card := by rw [card_residueQuot hq_pos, hr₀_cast]
  have hBC_sum : B.card + C.card = n := by
    have hunion : R₀ ∪ C = S := by
      ext x; simp only [C, R₀, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨by rintro (hx | hx); exacts [residueClass_subset S q r₀ hx, hx.1], fun hx ↦ by
        by_cases hxR : x ∈ residueClass S q r₀ <;> [exact Or.inl hxR; exact Or.inr ⟨hx, hxR⟩]⟩
    have hcard_u : R₀.card + C.card = S.card := by
      have hdisj : Disjoint R₀ C := disjoint_sdiff_self_right (x := R₀) (y := S)
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h
      exact h.symm
    omega
  have hC_card : C.card = residueExcess S q := by
    change residueExcess S q = S.card - R₀.card at hr₀_ex
    omega
  have hC_pos : 0 < C.card := by omega
  have hB_pos : 0 < B.card := by omega
  have h9C : 9 * C.card < B.card := by omega
  set u : ℝ := (B.card : ℝ); set v : ℝ := (C.card : ℝ); set r : ℝ := v / u
  set s : ℝ := (residueExcess B q : ℝ) / u
  have hu_pos : 0 < u := by dsimp only [u]; exact_mod_cast hB_pos
  have hv_pos : 0 < v := by dsimp only [v]; exact_mod_cast hC_pos
  have hr0 : 0 ≤ r := div_nonneg hv_pos.le hu_pos.le
  have hr9 : r ≤ 1 / 9 := by
    rw [div_le_div_iff₀ hu_pos (by norm_num)]
    have : 9 * v < u := by dsimp only [u, v]; exact_mod_cast h9C
    linarith
  have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hu_pos.le
  have hs1 : s ≤ 1 := by
    rw [div_le_one hu_pos]; dsimp only [u]; exact_mod_cast residueExcess_le_card B q
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  have hih_B := ih_card B.card (by omega) B rfl hB_ne
  have hsp_B := posCopyCount_le_sub_spreadLoss ha hg hq2 hqg hB_ne
  have hB_comb :
      (posCopyCount a (a + g) B : ℝ) ≤ (1 / 4 - max (1 / 400 : ℝ) (spreadLoss s)) * u ^ 2 + u := by
    rcases le_total (1 / 400 : ℝ) (spreadLoss s) with hmax | hmax
    · rw [max_eq_right hmax]; have hu1 : (1 : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast hB_pos
      linarith
    · rw [max_eq_left hmax]; linarith
  have hih_C := ih_card C.card (by omega) C rfl hC_ne
  have hsplit := posCopyCount_le_largestClass_split ha hg hp hk hq hqg hcop_a hcop_g hSne r₀ hr₀
  dsimp only at hsplit
  have hH := spreadLoss_H_nonneg hp.two_le hr0 hr9 hs0 hs1
  rw [spreadH_def] at hH
  have hmulH := mul_nonneg (sq_nonneg u) hH
  have hv_eq : v = r * u := by dsimp [r]; field_simp [hu_pos.ne']
  have hS_eq : (S.card : ℝ) = u + v := by
    have : S.card = B.card + C.card := by omega
    dsimp only [u, v]; exact_mod_cast this
  rw [hS_eq]
  have hu_sq_mul :
      u ^ 2 * (max (1 / 400 : ℝ) (spreadLoss s) - 1 / 400 +
        (1 / 2 - 2 / 400 - min ((p : ℝ) / ((p : ℝ) - 1) * s) 1) * r - ZMod.residueKappa p * r ^ 2) =
      u ^ 2 * (max (1 / 400 : ℝ) (spreadLoss s) - 1 / 400) +
        (1 / 2 - 2 / 400 - min ((p : ℝ) / ((p : ℝ) - 1) * s) 1) * (u * v) -
        ZMod.residueKappa p * v ^ 2 := by rw [hv_eq]; ring
  rw [hu_sq_mul] at hmulH
  change (posCopyCount a (a + g) S : ℝ) ≤ (posCopyCount a (a + g) B : ℝ) +
    (posCopyCount a (a + g) C : ℝ) + u * v * min ((p : ℝ) / ((p : ℝ) - 1) * s) 1 +
    ZMod.residueKappa p * v ^ 2 at hsplit
  linarith

private lemma posCopyCount_le_ninetyNine_fourHundredths_right_gap_aux
    {a g p k q : ℕ} (ha : 0 < a) (hg : 0 < g) (hp : p.Prime) (hk : 1 ≤ k)
    (hq : q = p ^ k) (hqg : q ∣ g) (hcop_a : Nat.Coprime a q) (hcop_g : Nat.Coprime (g / q) q) :
    ∀ A : Finset ℤ, A.Nonempty →
      (posCopyCount a (a + g) A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1) := by
  have hq_pos : 0 < q := by rw [hq]; exact pow_pos hp.pos k
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hb : 0 < a + g := by omega
  have outer : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n → A.Nonempty →
      (posCopyCount a (a + g) A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih_card =>
      intro A hAn hAne
      rcases le_or_gt n 1 with hn1 | hn2
      · have hA1 : A.card = 1 := by have hpos : 0 < A.card := hAne.card_pos; omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        simp only [posCopyCount_singleton hb, Nat.cast_zero, Finset.card_singleton, Nat.cast_one]
        norm_num
      · have inner : ∀ d : ℕ, ∀ S : Finset ℤ, S.card = n → (span S).toNat = d → S.Nonempty →
            (posCopyCount a (a + g) S : ℝ) ≤
              (99 / 400 : ℝ) * (S.card : ℝ) ^ 2 + ((S.card : ℝ) - 1) := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih_span =>
            intro S hSn hSd hSne
            by_cases hex0 : residueExcess S q = 0
            · obtain ⟨r, hr⟩ := (residueExcess_eq_zero_iff (by omega : 1 ≤ q) hSne).mp hex0
              have hr_cast : ((r.val : ℤ) : ZMod q) = r := by simp
              have hR_eq : residueClass S q r = S := by
                ext x; simp only [mem_residueClass_iff]
                exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hr x hx⟩⟩
              set S' := residueQuot S q (r.val : ℤ)
              have hS'_card : S'.card = n := by rw [card_residueQuot hq_pos, hr_cast, hR_eq, hSn]
              have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
              have hcopy_eq : posCopyCount a (a + g) S' = posCopyCount a (a + g) S := by
                rw [posCopyCount_residueQuot_eq hb hq_pos hcop_a S (r.val : ℤ), hr_cast, hR_eq]
              have hspan_lt : (span S').toNat < d := by
                rw [← hSd]; exact span_residueQuot_lt_of_eq_class hq2 (by omega) hr
              have hih := ih_span (span S').toNat hspan_lt S' hS'_card rfl hS'_ne
              rwa [hcopy_eq, hS'_card, ← hSn] at hih
            · have hex_pos : 0 < residueExcess S q := Nat.pos_of_ne_zero hex0
              by_cases hex10 : n ≤ 10 * residueExcess S q
              · have hS_posR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
                have hs10 : (1 / 10 : ℝ) ≤ (residueExcess S q : ℝ) / (S.card : ℝ) := by
                  rw [le_div_iff₀ hS_posR]
                  have hexR : (S.card : ℝ) ≤ 10 * (residueExcess S q : ℝ) := by
                    exact_mod_cast (hSn ▸ hex10)
                  linarith
                have hG : (1 / 400 : ℝ) ≤ spreadLoss ((residueExcess S q : ℝ) / (S.card : ℝ)) := by
                  rw [← spreadLoss_one_tenth]; exact spreadLoss_le_of_le (by norm_num) hs10
                have hsp := posCopyCount_le_sub_spreadLoss ha hg hq2 hqg hSne
                have hn2R : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ S.card)
                have hmul : (1 / 400 : ℝ) * (S.card : ℝ) ^ 2 ≤
                    spreadLoss ((residueExcess S q : ℝ) / (S.card : ℝ)) * (S.card : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hG (sq_nonneg _)
                linarith
              · exact posCopyCount_le_ninetyNine_split_step ha hg hp hk hq hqg hcop_a hcop_g
                  ih_card hSn hSne hex_pos (by omega)
        exact inner (span A).toNat A hAn rfl hAne
  exact fun A hA ↦ outer A.card A rfl hA

private lemma posCopyCount_le_ninetyNine_fourHundredths_right_gap {a g : ℕ} (ha : 0 < a)
    (hg : 1 < g) (hcop : Nat.Coprime a g) (A : Finset ℤ) (hA : A.Nonempty) :
    (posCopyCount a (a + g) A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1) := by
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : g ≠ 1)
  have hpg : p ∣ g := Nat.minFac_dvd g
  let k := g.factorization p
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd (by omega : g ≠ 0) hpg
  let q := p ^ k
  have hqg : q ∣ g := Nat.ordProj_dvd g p
  have hcop_a : Nat.Coprime a q := hcop.coprime_dvd_right hqg
  have hndvd : ¬ p ∣ g / q := Nat.not_dvd_ordCompl hp (by omega : g ≠ 0)
  have hcop_g : Nat.Coprime (g / q) q := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  exact posCopyCount_le_ninetyNine_fourHundredths_right_gap_aux ha (by omega : 0 < g) hp hk rfl hqg
    hcop_a hcop_g A hA

/-- **Positive-dilation bound for non-AP coprime patterns**: for every coprime pattern
`{0, a, b}` with `0 < a < b` and `{0, a, b} ≠ {0, 1, 2}`, every nonempty finite `A : Finset ℤ`
satisfies `posCopyCount a b A ≤ (99 / 400) * |A|^2 + (|A| - 1)`. -/
theorem posCopyCount_le_ninetyNine_fourHundredths {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2})
    {A : Finset ℤ} (hA : A.Nonempty) :
    (posCopyCount a b A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1) := by
  have hne_pair : ¬ (a = 1 ∧ b = 2) := (patternSet_eq_zero_one_two_iff ha hab).not.mp hne
  by_cases hg1 : 1 < b - a
  · have hcop_g : Nat.Coprime a (b - a) := by
      have hsum : a + (b - a) = b := Nat.add_sub_cancel' hab.le
      rw [← hsum] at hcop
      exact (Nat.coprime_self_add_right.mp hcop)
    have h := posCopyCount_le_ninetyNine_fourHundredths_right_gap ha hg1 hcop_g A hA
    rwa [Nat.add_sub_cancel' hab.le] at h
  · have hba1 : b - a = 1 := by omega
    have ha1 : 1 < a := by omega
    have hcop_ref : Nat.Coprime (b - a) a := by rw [hba1]; exact Nat.coprime_one_left a
    have hAneg : (A.image (- ·)).Nonempty := hA.image _
    have h := posCopyCount_le_ninetyNine_fourHundredths_right_gap (by omega : 0 < b - a) ha1
      hcop_ref (A.image (- ·)) hAneg
    have hsum : (b - a) + a = b := Nat.sub_add_cancel hab.le
    have hcard : (A.image (- ·)).card = A.card :=
      Finset.card_image_of_injective A neg_injective
    have hneg : posCopyCount (b - a) b (A.image (- ·)) = posCopyCount a b A := by
      rw [posCopyCount_neg (Nat.sub_pos_of_lt hab) (Nat.sub_lt (ha.trans hab) ha) A,
        Nat.sub_sub_self hab.le]
    rwa [hsum, hneg, hcard] at h

/-- Variant of `posCopyCount_le_ninetyNine_fourHundredths` taking `(a, b) ≠ (1, 2)`. -/
theorem posCopyCount_le_ninetyNine_fourHundredths_of_ne {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : (a, b) ≠ (1, 2)) {A : Finset ℤ} (hA : A.Nonempty) :
    (posCopyCount a b A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1) :=
  posCopyCount_le_ninetyNine_fourHundredths ha hab hcop
    ((patternSet_eq_zero_one_two_iff ha hab).not.mpr fun ⟨h1, h2⟩ ↦
      hne (Prod.ext h1 h2)) hA

/-- **Asymptotic positive-dilation density bound**: for every coprime pattern `{0, a, b}` with
`0 < a < b` and `{0, a, b} ≠ {0, 1, 2}`, `posCopyDensity a b ≤ 99 / 400`. -/
theorem posCopyDensity_le_ninetyNine_fourHundredths {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    posCopyDensity a b ≤ 99 / 400 := by
  refine posCopyDensity_le_of_quad_bound ha hab (c := 99 / 400) (L := 1) fun A hA ↦ ?_
  have h := posCopyCount_le_ninetyNine_fourHundredths ha hab hcop hne hA
  linarith

/-- **Positive-dilation density window**: for every coprime pattern `{0, a, b}` with `0 < a < b`
and `{0, a, b} ≠ {0, 1, 2}`, `1 / (2 * b) ≤ posCopyDensity a b ≤ 99 / 400`. -/
theorem one_div_two_mul_le_posCopyDensity_le {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hne : ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) ≠ {0, 1, 2}) :
    1 / (2 * (b : ℝ)) ≤ posCopyDensity a b ∧ posCopyDensity a b ≤ 99 / 400 :=
  ⟨one_div_two_mul_le_posCopyDensity ha hab,
    posCopyDensity_le_ninetyNine_fourHundredths ha hab hcop hne⟩

/-- Non-vacuity witness on the intended domain: the pattern `{0, 1, 3}` on `Finset.Icc 1 10`
satisfies all hypotheses of the `99 / 400` positive-dilation bound, achieves `12` copies, and
satisfies both the finite bound and the asymptotic density window
`1 / (2 * 3) ≤ posCopyDensity 1 3 ≤ 99 / 400`. -/
theorem posCopyCount_one_three_Icc_ten_witness :
    let A : Finset ℤ := Finset.Icc 1 10
    ({0, (1 : ℤ), (3 : ℤ)} : Finset ℤ) ≠ {0, 1, 2} ∧
      A.Nonempty ∧
      posCopyCount 1 3 A = 12 ∧
      (posCopyCount 1 3 A : ℝ) ≤ (99 / 400 : ℝ) * (A.card : ℝ) ^ 2 + ((A.card : ℝ) - 1) ∧
      1 / (2 * (3 : ℝ)) ≤ posCopyDensity 1 3 ∧
      posCopyDensity 1 3 ≤ 99 / 400 := by
  intro A
  have hne : ({0, (1 : ℤ), (3 : ℤ)} : Finset ℤ) ≠ {0, 1, 2} := by
    intro h
    have h3 : (3 : ℤ) ∈ ({0, 1, 2} : Finset ℤ) := h ▸ by decide
    revert h3
    decide
  have hAne : A.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩
  have hcount : posCopyCount 1 3 A = 12 := by
    rw [show A = Finset.Icc 1 ((10 : ℕ) : ℤ) from rfl,
      posCopyCount_Icc_one (a := 1) (b := 3) (n := 10) (by decide) (by decide) (by decide)]
  have hbound := posCopyCount_le_ninetyNine_fourHundredths (a := 1) (b := 3)
    (by decide) (by decide) (by decide) hne hAne
  have hwin := one_div_two_mul_le_posCopyDensity_le (a := 1) (b := 3)
    (by decide) (by decide) (by decide) hne
  exact ⟨hne, hAne, hcount, hbound, hwin.1, hwin.2⟩

end MainTheorem

end Papers.arxiv_2609_02308
