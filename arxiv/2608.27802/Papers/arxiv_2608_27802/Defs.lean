module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Nyadjo Fonga, "The Multiplicative
   Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets",
   arXiv:2608.27802, https://arxiv.org/abs/2608.27802. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_27802/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.MultiplicativePersistence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Prescribed-Digit Families, Repunit Correction, and $p$-Adic Valuation Control

This module formalizes the foundational definitions and Section 2 preliminary lemmas of
Patrick Nyadjo Fonga, *The Multiplicative Persistence Conjecture: Resolving the $2$-Adic
Obstruction for Nonzero Even Targets* (`arXiv:2608.27802`).

## Main declarations

- `Papers.arxiv_2608_27802.exceptionalCount`: total number $q(\nu) = \sum_{d=2}^{b-1} \nu_d$
  of exceptional digits in base $b$.
- `Papers.arxiv_2608_27802.exceptionalMultiset`: prescribed multiset $\mathcal{D}$ containing
  $\nu_d$ copies of each exceptional digit $d \in \{2, \dots, b - 1\}$.
- `Papers.arxiv_2608_27802.FixedDigitFamily`: the infinite family $\mathcal{A}_b(\nu)$ of
  positive integers whose base-$b$ expansions contain no $0$ and exactly $\nu_d$ copies of each
  digit $2 \le d \le b - 1$.
- `Papers.arxiv_2608_27802.repunit_correction`,
  `Papers.arxiv_2608_27802.repunit_correction_mul`,
  `Papers.arxiv_2608_27802.exists_ordered_exceptional_positions`,
  `Papers.arxiv_2608_27802.exists_mem_fixedDigitFamily_of_positions`:
  the repunit-correction formula and bijective correspondence between elements of
  $\mathcal{A}_b(\nu)$ and exceptional-digit placements.
- `Papers.arxiv_2608_27802.valuation_control_int`,
  `Papers.arxiv_2608_27802.valuation_control_nat`,
  `Papers.arxiv_2608_27802.valuation_control_step`:
  the one-step $p$-adic valuation stabilization and logarithmic growth bound.

## Source correspondence

- `main.tex` (`arXiv:2608.27802`), Section 2
  (`sec:digit-families`):
  - Family $\mathcal{A}_b(\nu)$ and $q(\nu)$ (lines 181--194): `FixedDigitFamily`,
    `exceptionalCount`, `exceptionalMultiset`.
  - Lemma `eq:repunit-correction` (lines 196--225): `repunit_correction`,
    `repunit_correction_mul`, `exists_ordered_exceptional_positions`.
  - Lemma `lem:valuation-control` (lines 268--327): `valuation_control_int` (part (i)),
    `valuation_control_nat` (natural-number form of (i)), and `valuation_control_step` (part (ii),
    equations `eq:one-step-bound-1` and `eq:one-step-bound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27802

open PaperLib

/-! ### 1. Exceptional-Digit Counts, Multisets, and the Family $\mathcal{A}_b(\nu)$ -/

/-- Total number `q(ν) = ∑_{d = 2}^{b - 1} ν d` of exceptional base-`b` digits. -/
def exceptionalCount (b : ℕ) (ν : ℕ → ℕ) : ℕ :=
  ∑ d ∈ Finset.Ico 2 b, ν d

/-- Definitional equality for `exceptionalCount`. -/
theorem exceptionalCount_def (b : ℕ) (ν : ℕ → ℕ) :
    exceptionalCount b ν = ∑ d ∈ Finset.Ico 2 b, ν d := by
  rfl

/-- `exceptionalCount b ν` depends only on the values of `ν` on `{2, ..., b - 1}`. -/
theorem exceptionalCount_eq_of_eqOn {b : ℕ} {ν₁ ν₂ : ℕ → ℕ}
    (h : ∀ d, 2 ≤ d → d < b → ν₁ d = ν₂ d) :
    exceptionalCount b ν₁ = exceptionalCount b ν₂ := by
  rw [exceptionalCount_def, exceptionalCount_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Ico] at hd
  exact h d hd.1 hd.2

/-- Prescribed multiset `𝒟` containing `ν d` copies of each exceptional digit
`d ∈ {2, ..., b - 1}`. -/
def exceptionalMultiset (b : ℕ) (ν : ℕ → ℕ) : Multiset ℕ :=
  (Finset.Ico 2 b).sum fun d ↦ Multiset.replicate (ν d) d

/-- Definitional equality for `exceptionalMultiset`. -/
theorem exceptionalMultiset_def (b : ℕ) (ν : ℕ → ℕ) :
    exceptionalMultiset b ν = (Finset.Ico 2 b).sum fun d ↦ Multiset.replicate (ν d) d := by
  rfl

/-- Multiplicity of `d` in `exceptionalMultiset b ν`. -/
@[simp]
theorem count_exceptionalMultiset (b : ℕ) (ν : ℕ → ℕ) (d : ℕ) :
    (exceptionalMultiset b ν).count d = if 2 ≤ d ∧ d < b then ν d else 0 := by
  rw [exceptionalMultiset_def, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hd : 2 ≤ d ∧ d < b
  · simp only [hd]
    rw [Finset.sum_eq_single d]
    · simp
    · intro x _ hxd
      simp [hxd]
    · intro hmem
      exact absurd (Finset.mem_Ico.mpr hd) hmem
  · simp only [hd]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x ≠ d := by
      intro hEq
      subst hEq
      exact hd (Finset.mem_Ico.mp hx)
    simp [hne]

/-- Membership criterion for `exceptionalMultiset b ν`. -/
@[simp]
theorem mem_exceptionalMultiset_iff (b : ℕ) (ν : ℕ → ℕ) (d : ℕ) :
    d ∈ exceptionalMultiset b ν ↔ 2 ≤ d ∧ d < b ∧ 0 < ν d := by
  rw [← Multiset.count_pos, count_exceptionalMultiset]
  split_ifs with h
  · exact ⟨fun hpos ↦ ⟨h.1, h.2, hpos⟩, fun ⟨_, _, hpos⟩ ↦ hpos⟩
  · exact ⟨fun h0 ↦ absurd h0 (by omega), fun ⟨h1, h2, _⟩ ↦ absurd ⟨h1, h2⟩ h⟩

/-- The cardinality of `exceptionalMultiset b ν` equals `exceptionalCount b ν`. -/
@[simp]
theorem card_exceptionalMultiset (b : ℕ) (ν : ℕ → ℕ) :
    (exceptionalMultiset b ν).card = exceptionalCount b ν := by
  rw [exceptionalMultiset_def, exceptionalCount_def]
  have hcard : ∀ s : Finset ℕ, (s.sum fun d ↦ Multiset.replicate (ν d) d).card = ∑ d ∈ s, ν d := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Multiset.card_add, Multiset.card_replicate, ih]
  exact hcard (Finset.Ico 2 b)

/-- `exceptionalMultiset b ν` depends only on the values of `ν` on `{2, ..., b - 1}`. -/
theorem exceptionalMultiset_eq_of_eqOn {b : ℕ} {ν₁ ν₂ : ℕ → ℕ}
    (h : ∀ d, 2 ≤ d → d < b → ν₁ d = ν₂ d) :
    exceptionalMultiset b ν₁ = exceptionalMultiset b ν₂ := by
  ext d
  simp only [count_exceptionalMultiset]
  split_ifs with hd
  · exact h d hd.1 hd.2
  · rfl

/-- The family `𝒜_b(ν)` of positive integers whose base-`b` expansion contains no `0` digit,
exactly `ν d` occurrences of each exceptional digit `2 ≤ d < b`, and arbitrarily many `1`s. -/
def FixedDigitFamily (b : ℕ) (ν : ℕ → ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ 0 ∉ Nat.digits b x ∧
    ∀ d, 2 ≤ d → d < b → (Nat.digits b x).count d = ν d}

/-- Definitional equality for `FixedDigitFamily`. -/
theorem FixedDigitFamily_def (b : ℕ) (ν : ℕ → ℕ) :
    FixedDigitFamily b ν =
      {x : ℕ | 0 < x ∧ 0 ∉ Nat.digits b x ∧
        ∀ d, 2 ≤ d → d < b → (Nat.digits b x).count d = ν d} := by
  rfl

/-- Membership characterization for `FixedDigitFamily`. -/
@[simp]
theorem mem_fixedDigitFamily_iff {b : ℕ} {ν : ℕ → ℕ} {x : ℕ} :
    x ∈ FixedDigitFamily b ν ↔
      0 < x ∧ 0 ∉ Nat.digits b x ∧
        ∀ d, 2 ≤ d → d < b → (Nat.digits b x).count d = ν d := by
  rfl

/-- `FixedDigitFamily b ν` depends only on the values of `ν` on `{2, ..., b - 1}`. -/
theorem fixedDigitFamily_eq_of_eqOn {b : ℕ} {ν₁ ν₂ : ℕ → ℕ}
    (h : ∀ d, 2 ≤ d → d < b → ν₁ d = ν₂ d) :
    FixedDigitFamily b ν₁ = FixedDigitFamily b ν₂ := by
  ext x
  simp only [mem_fixedDigitFamily_iff]
  constructor <;> rintro ⟨hx, h0, hcnt⟩
  · exact ⟨hx, h0, fun d h1 h2 ↦ (hcnt d h1 h2).trans (h d h1 h2)⟩
  · exact ⟨hx, h0, fun d h1 h2 ↦ (hcnt d h1 h2).trans (h d h1 h2).symm⟩

/-- Every base-`b` digit of `x ∈ FixedDigitFamily b ν` satisfies `1 ≤ d < b`. -/
theorem digit_bounds_of_mem_fixedDigitFamily {b : ℕ} {ν : ℕ → ℕ} {x d : ℕ}
    (hb : 2 ≤ b) (hx : x ∈ FixedDigitFamily b ν) (hd : d ∈ Nat.digits b x) :
    1 ≤ d ∧ d < b := by
  rw [mem_fixedDigitFamily_iff] at hx
  have hlt : d < b := Nat.digits_lt_base (by omega) hd
  have hne : d ≠ 0 := fun h0 ↦ hx.2.1 (h0 ▸ hd)
  exact ⟨by omega, hlt⟩

/-- For `2 ≤ b` and `x ∈ FixedDigitFamily b ν`, the multiset of digits of `x` different from `1`
equals `exceptionalMultiset b ν`. -/
theorem filter_ne_one_digits_eq_exceptionalMultiset {b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hb : 2 ≤ b) (hx : x ∈ FixedDigitFamily b ν) :
    (((Nat.digits b x).filter (· ≠ 1) : List ℕ) : Multiset ℕ) = exceptionalMultiset b ν := by
  ext d
  rw [Multiset.coe_count, count_exceptionalMultiset]
  by_cases hd : 2 ≤ d ∧ d < b
  · simp only [hd]
    rw [List.count_filter (by simp [show d ≠ 1 by omega])]
    exact (mem_fixedDigitFamily_iff.mp hx).2.2 d hd.1 hd.2
  · simp only [hd]
    by_cases h1 : d = 1
    · subst h1
      exact List.count_eq_zero.mpr (by simp)
    · rw [List.count_filter (by simp [h1])]
      refine List.count_eq_zero.mpr fun hmem ↦ ?_
      have hbnd := digit_bounds_of_mem_fixedDigitFamily hb hx hmem
      exact hd ⟨by omega, hbnd.2⟩

/-- For `2 ≤ b` and `x ∈ FixedDigitFamily b ν`, the base-`b` digit product of `x` equals
`∏_{d = 2}^{b - 1} d ^ ν d`. -/
theorem digitProduct_eq_prod_pow_of_mem_fixedDigitFamily {b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hb : 2 ≤ b) (hx : x ∈ FixedDigitFamily b ν) :
    Nat.digitProduct b x = ∏ d ∈ Finset.Ico 2 b, d ^ ν d := by
  rw [Nat.digitProduct_filter_ne_one hb ((mem_fixedDigitFamily_iff).mp hx).1]
  have hprod : ((Nat.digits b x).filter (· ≠ 1)).prod = (exceptionalMultiset b ν).prod := by
    rw [← Multiset.prod_coe, filter_ne_one_digits_eq_exceptionalMultiset hb hx]
  rw [hprod, exceptionalMultiset_def, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [Multiset.prod_replicate]

/-- Reconstructing an element of `FixedDigitFamily b ν` from a canonical base-`b` digit list. -/
theorem ofDigits_mem_fixedDigitFamily {b : ℕ} {ν : ℕ → ℕ} {L : List ℕ}
    (hb : 2 ≤ b) (hL : L ≠ []) (hdig : ∀ d ∈ L, 1 ≤ d ∧ d < b)
    (hcnt : ∀ d, 2 ≤ d → d < b → L.count d = ν d) :
    Nat.ofDigits b L ∈ FixedDigitFamily b ν := by
  have hlast : L.getLast hL ≠ 0 := by
    have hmem : L.getLast hL ∈ L := List.getLast_mem hL
    have := (hdig _ hmem).1
    omega
  have hdigits : Nat.digits b (Nat.ofDigits b L) = L :=
    Nat.digits_ofDigits b (by omega) L (fun d hd ↦ (hdig d hd).2) (fun _ ↦ hlast)
  have hpos : 0 < Nat.ofDigits b L := by
    rw [Nat.pos_iff_ne_zero, ← Nat.digits_ne_nil_iff_ne_zero (b := b), hdigits]
    exact hL
  rw [mem_fixedDigitFamily_iff]
  refine ⟨hpos, ?_, ?_⟩
  · rw [hdigits]
    intro h0
    have := (hdig 0 h0).1
    omega
  · intro d h1 h2
    rw [hdigits]
    exact hcnt d h1 h2

/-- Every family `FixedDigitFamily b ν` (with `2 ≤ b`) contains an element with units digit `1`. -/
theorem exists_mem_fixedDigitFamily_mod_eq_one {b : ℕ} (hb : 2 ≤ b) (ν : ℕ → ℕ) :
    ∃ x ∈ FixedDigitFamily b ν, x % b = 1 := by
  let L : List ℕ := 1 :: (exceptionalMultiset b ν).toList
  have hL : L ≠ [] := List.cons_ne_nil _ _
  have hdig : ∀ d ∈ L, 1 ≤ d ∧ d < b := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact ⟨le_rfl, by omega⟩
    · rw [Multiset.mem_toList, mem_exceptionalMultiset_iff] at hd'
      exact ⟨by omega, hd'.2.1⟩
  have hcnt : ∀ d, 2 ≤ d → d < b → L.count d = ν d := by
    intro d h1 h2
    have hne : (1 : ℕ) ≠ d := by omega
    rw [List.count_cons, beq_eq_false_iff_ne.mpr hne]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [← Multiset.coe_count, Multiset.coe_toList, count_exceptionalMultiset]
    simp only [h1, h2, and_self, ↓reduceIte]
  have hmem : Nat.ofDigits b L ∈ FixedDigitFamily b ν :=
    ofDigits_mem_fixedDigitFamily hb hL hdig hcnt
  refine ⟨Nat.ofDigits b L, hmem, ?_⟩
  change (1 + b * Nat.ofDigits b (exceptionalMultiset b ν).toList) % b = 1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Every family `FixedDigitFamily b ν` (for `2 ≤ b`) is nonempty. -/
theorem fixedDigitFamily_nonempty {b : ℕ} (hb : 2 ≤ b) (ν : ℕ → ℕ) :
    (FixedDigitFamily b ν).Nonempty := by
  obtain ⟨x, hx, _⟩ := exists_mem_fixedDigitFamily_mod_eq_one hb ν
  exact ⟨x, hx⟩

/-! ### 2. Repunit-Correction Identity (Lemma `eq:repunit-correction`) -/

private lemma sub_one_mul_geom_sum (b L : ℕ) (hb : 2 ≤ b) :
    (b - 1) * ∑ j ∈ Finset.range L, b ^ j = b ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ b ^ L := Nat.one_le_pow L b (by omega)
    have h2 : b ^ L ≤ b * b ^ L := Nat.le_mul_of_pos_left _ (by omega)
    have hmul : (b - 1) * b ^ L = b * b ^ L - b ^ L := by
      rw [Nat.sub_mul, one_mul]
    rw [hmul, pow_succ']
    omega

/-- Exact divisibility `(b - 1) ∣ (b ^ L - 1)` for `2 ≤ b`. -/
theorem sub_one_dvd_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (L : ℕ) :
    (b - 1) ∣ b ^ L - 1 :=
  ⟨∑ j ∈ Finset.range L, b ^ j, (sub_one_mul_geom_sum b L hb).symm⟩

private lemma geom_sum_eq_pow_sub_one_div {b : ℕ} (hb : 2 ≤ b) (L : ℕ) :
    ∑ j ∈ Finset.range L, b ^ j = (b ^ L - 1) / (b - 1) := by
  rw [← sub_one_mul_geom_sum b L hb, Nat.mul_div_cancel_left _ (by omega)]

private lemma ofDigits_eq_finset_sum (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b L = ∑ j ∈ Finset.range L.length, L[j]! * b ^ j := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one, ih,
      Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pow_succ', mul_left_comm]

/-- Lemma `eq:repunit-correction`: if `x ∈ FixedDigitFamily b ν` has `L` base-`b` digits and its
`q` exceptional digits `d_1, ..., d_q` occupy pairwise distinct positions `r_1, ..., r_q < L`, then
`x = (b ^ L - 1) / (b - 1) + ∑ i, (d i - 1) * b ^ r i`. -/
theorem repunit_correction {b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hb : 2 ≤ b) (hx : x ∈ FixedDigitFamily b ν)
    {r d : Fin (exceptionalCount b ν) → ℕ}
    (hr_inj : Function.Injective r)
    (hr_lt : ∀ i, r i < (Nat.digits b x).length)
    (hd_eq : ∀ i, (Nat.digits b x)[r i]? = some (d i))
    (hother : ∀ j < (Nat.digits b x).length, (∀ i, r i ≠ j) → (Nat.digits b x)[j]? = some 1) :
    x = (b ^ (Nat.digits b x).length - 1) / (b - 1) +
      ∑ i : Fin (exceptionalCount b ν), (d i - 1) * b ^ r i := by
  set L := (Nat.digits b x).length
  have hreconst : x = ∑ j ∈ Finset.range L, (Nat.digits b x)[j]! * b ^ j := by
    rw [← ofDigits_eq_finset_sum, Nat.ofDigits_digits]
  rw [hreconst, ← geom_sum_eq_pow_sub_one_div hb L]
  have hterm : ∀ j ∈ Finset.range L,
      (Nat.digits b x)[j]! * b ^ j =
        b ^ j + ((Nat.digits b x)[j]! - 1) * b ^ j := by
    intro j hj
    have hjlt : j < L := Finset.mem_range.mp hj
    have hmem : (Nat.digits b x)[j] ∈ Nat.digits b x := List.getElem_mem hjlt
    have hge1 : 1 ≤ (Nat.digits b x)[j]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
      exact (digit_bounds_of_mem_fixedDigitFamily hb hx hmem).1
    have hsplit : (Nat.digits b x)[j]! = 1 + ((Nat.digits b x)[j]! - 1) := by omega
    conv_lhs => rw [hsplit]
    rw [add_mul, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have hsub : Finset.univ.image r ⊆ Finset.range L := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (hr_lt i)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun i _ j _ h ↦ hr_inj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hget : (Nat.digits b x)[r i]! = d i := by
      rw [List.getElem!_eq_getElem?_getD, hd_eq i]
      rfl
    rw [hget]
  · intro j hj hnotmem
    have hne : ∀ i, r i ≠ j :=
      fun i hEq ↦ hnotmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq⟩)
    have hget : (Nat.digits b x)[j]! = 1 := by
      rw [List.getElem!_eq_getElem?_getD, hother j (Finset.mem_range.mp hj) hne]
      rfl
    simp [hget]

/-- Scaled multiplicative form of Lemma `eq:repunit-correction`:
`(b - 1) * x = (b ^ L - 1) + ∑ i, (b - 1) * (d i - 1) * b ^ r i`. -/
theorem repunit_correction_mul {b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hb : 2 ≤ b) (hx : x ∈ FixedDigitFamily b ν)
    {r d : Fin (exceptionalCount b ν) → ℕ}
    (hr_inj : Function.Injective r)
    (hr_lt : ∀ i, r i < (Nat.digits b x).length)
    (hd_eq : ∀ i, (Nat.digits b x)[r i]? = some (d i))
    (hother : ∀ j < (Nat.digits b x).length, (∀ i, r i ≠ j) → (Nat.digits b x)[j]? = some 1) :
    (b - 1) * x = (b ^ (Nat.digits b x).length - 1) +
      ∑ i : Fin (exceptionalCount b ν), (b - 1) * (d i - 1) * b ^ r i := by
  have hdiv := repunit_correction hb hx hr_inj hr_lt hd_eq hother
  calc
    (b - 1) * x
      = (b - 1) * ((b ^ (Nat.digits b x).length - 1) / (b - 1) +
          ∑ i : Fin (exceptionalCount b ν), (d i - 1) * b ^ r i) := by
            conv_lhs => rw [hdiv]
    _ = (b - 1) * ((b ^ (Nat.digits b x).length - 1) / (b - 1)) +
          (b - 1) * ∑ i : Fin (exceptionalCount b ν), (d i - 1) * b ^ r i := mul_add _ _ _
    _ = (b ^ (Nat.digits b x).length - 1) +
          ∑ i : Fin (exceptionalCount b ν), (b - 1) * (d i - 1) * b ^ r i := by
        rw [Nat.mul_div_cancel' (sub_one_dvd_pow_sub_one hb _), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Existence of strictly increasing exceptional-digit positions `r : Fin q → ℕ` and values
`d : Fin q → ℕ` realizing the multiset `exceptionalMultiset b ν` and repunit-correction formula
for any `x ∈ FixedDigitFamily b ν`. -/
theorem exists_ordered_exceptional_positions {b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hb : 2 ≤ b) (hx : x ∈ FixedDigitFamily b ν) :
    0 < (Nat.digits b x).length ∧
      ∃ (r d : Fin (exceptionalCount b ν) → ℕ),
        StrictMono r ∧
        (∀ i, r i < (Nat.digits b x).length) ∧
        (∀ i, 2 ≤ d i ∧ d i < b) ∧
        (∀ i, (Nat.digits b x)[r i]? = some (d i)) ∧
        (∀ j < (Nat.digits b x).length, (∀ i, r i ≠ j) → (Nat.digits b x)[j]? = some 1) ∧
        Finset.univ.val.map d = exceptionalMultiset b ν ∧
        x = (b ^ (Nat.digits b x).length - 1) / (b - 1) +
          ∑ i : Fin (exceptionalCount b ν), (d i - 1) * b ^ r i ∧
        (b - 1) * x = (b ^ (Nat.digits b x).length - 1) +
          ∑ i : Fin (exceptionalCount b ν), (b - 1) * (d i - 1) * b ^ r i := by
  set D := Nat.digits b x
  set L := D.length
  have hx_pos : 0 < x := (mem_fixedDigitFamily_iff.mp hx).1
  have hLpos : 0 < L := by
    rw [List.length_pos_iff_ne_nil]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hx_pos.ne'
  set S : Finset ℕ := (Finset.range L).filter fun j ↦ D[j]! ≠ 1
  have hfilter_eq : (D.filter (· ≠ 1) : Multiset ℕ) = S.val.map (fun j ↦ D[j]!) := by
    have hD : D = (List.range L).map (fun j ↦ D[j]!) := by
      refine List.ext_getElem (by simp [L]) fun j hj1 hj2 ↦ ?_
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
    have hfilt : D.filter (· ≠ 1) =
        ((List.range L).filter (fun j ↦ D[j]! ≠ 1)).map (fun j ↦ D[j]!) := by
      conv_lhs => rw [hD]
      rw [List.filter_map]
      rfl
    rw [hfilt, ← Multiset.map_coe]
    rfl
  have hScard : S.card = exceptionalCount b ν := by
    have hms := filter_ne_one_digits_eq_exceptionalMultiset hb hx
    rw [hfilter_eq] at hms
    have hcard := congrArg Multiset.card hms
    simpa [card_exceptionalMultiset] using hcard
  let e : Fin (exceptionalCount b ν) ≃o S :=
    (Fin.castOrderIso hScard.symm).trans (S.orderIsoOfFin rfl)
  let r : Fin (exceptionalCount b ν) → ℕ := fun i ↦ (e i).1
  let d : Fin (exceptionalCount b ν) → ℕ := fun i ↦ D[r i]!
  have hr_mono : StrictMono r := fun i j hij ↦ e.strictMono hij
  have hr_lt : ∀ i, r i < L := fun i ↦ Finset.mem_range.mp (Finset.mem_filter.mp (e i).2).1
  have hd_eq : ∀ i, D[r i]? = some (d i) := fun i ↦ by
    dsimp only [d]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (hr_lt i)]
    rfl
  have hd_bounds : ∀ i, 2 ≤ d i ∧ d i < b := fun i ↦ by
    have hri : r i < D.length := hr_lt i
    have hmem : D[r i]'hri ∈ D := List.getElem_mem hri
    have hne1 : D[r i]! ≠ 1 := (Finset.mem_filter.mp (e i).2).2
    have hget : D[r i]! = D[r i]'hri := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hri]
      rfl
    have hbnd := digit_bounds_of_mem_fixedDigitFamily hb hx hmem
    dsimp only [d]
    omega
  have hother : ∀ j < L, (∀ i, r i ≠ j) → D[j]? = some 1 := by
    intro j hj hne
    have hjS : j ∉ S := by
      intro hmem
      exact hne (e.symm ⟨j, hmem⟩) (by simp [r])
    have h1 : D[j]! = 1 := by
      by_contra hne1
      exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne1⟩)
    rw [List.getElem?_eq_getElem hj]
    have hget : D[j]! = D[j]'hj := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    rw [← hget, h1]
  have hmap : Finset.univ.val.map d = exceptionalMultiset b ν := by
    rw [← filter_ne_one_digits_eq_exceptionalMultiset hb hx, hfilter_eq]
    have hSval : Finset.univ.val.map r = S.val := by
      have himg : (Finset.univ : Finset (Fin (exceptionalCount b ν))).image r = S := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (e i).2
        · intro hj
          exact ⟨e.symm ⟨j, hj⟩, by simp [r]⟩
      rw [← himg, Finset.image_val_of_injOn (hr_mono.injective.injOn)]
    rw [← hSval, Multiset.map_map]
    rfl
  exact ⟨hLpos, r, d, hr_mono, hr_lt, hd_bounds, hd_eq, hother, hmap,
    repunit_correction hb hx hr_mono.injective hr_lt hd_eq hother,
    repunit_correction_mul hb hx hr_mono.injective hr_lt hd_eq hother⟩

/-- If `p ∣ b` and `p ∣ x` for `x ∈ FixedDigitFamily b ν`, then in any strictly increasing
enumeration `(r, d)` of the exceptional digits of `x`, there is at least one exceptional digit,
`r 0 = 0`, and `p ∣ d 0`. -/
theorem head_exceptional_of_prime_dvd {p b : ℕ} {ν : ℕ → ℕ} {x : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) (hx : x ∈ FixedDigitFamily b ν) (hpx : p ∣ x)
    {r d : Fin (exceptionalCount b ν) → ℕ}
    (hr_mono : StrictMono r)
    (hd_eq : ∀ i, (Nat.digits b x)[r i]? = some (d i))
    (hother : ∀ j < (Nat.digits b x).length, (∀ i, r i ≠ j) → (Nat.digits b x)[j]? = some 1) :
    ∃ hq : 0 < exceptionalCount b ν, r ⟨0, hq⟩ = 0 ∧ p ∣ d ⟨0, hq⟩ := by
  have hx_pos : 0 < x := (mem_fixedDigitFamily_iff.mp hx).1
  have hLpos : 0 < (Nat.digits b x).length := by
    rw [List.length_pos_iff_ne_nil]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hx_pos.ne'
  have h0_eq : (Nat.digits b x)[0]? = some (x % b) := by
    rw [Nat.digits_of_two_le_of_pos hb hx_pos]
    rfl
  have hp_mod : p ∣ x % b := by
    have hdiv : x = x % b + b * (x / b) := by rw [add_comm, Nat.div_add_mod]
    have hmul : p ∣ b * (x / b) := dvd_mul_of_dvd_left hpb _
    exact (Nat.dvd_add_left hmul).mp (hdiv ▸ hpx)
  have hmod_ne1 : x % b ≠ 1 := fun h1 ↦ hp.not_dvd_one (h1 ▸ hp_mod)
  have hex : ∃ i, r i = 0 := by
    by_contra hno
    push Not at hno
    have h1 := hother 0 hLpos hno
    rw [h0_eq] at h1
    exact hmod_ne1 (Option.some.inj h1)
  obtain ⟨i₀, hi₀⟩ := hex
  have hq : 0 < exceptionalCount b ν := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
  have hr0 : r ⟨0, hq⟩ = 0 := by
    have hle : r ⟨0, hq⟩ ≤ r i₀ := hr_mono.monotone (Nat.zero_le _)
    omega
  refine ⟨hq, hr0, ?_⟩
  have hd0 := hd_eq ⟨0, hq⟩
  rw [hr0, h0_eq] at hd0
  rw [← Option.some.inj hd0]
  exact hp_mod

/-- Constructing an element `x ∈ FixedDigitFamily b ν` from any valid placement of the exceptional
digits `d : Fin q → ℕ` at pairwise distinct positions `r : Fin q → ℕ` below `L > 0`. -/
theorem exists_mem_fixedDigitFamily_of_positions {b : ℕ} {ν : ℕ → ℕ}
    (hb : 2 ≤ b) {L : ℕ} (hL : 0 < L)
    {r d : Fin (exceptionalCount b ν) → ℕ}
    (hr_inj : Function.Injective r)
    (hr_lt : ∀ i, r i < L)
    (hmap : Finset.univ.val.map d = exceptionalMultiset b ν) :
    ∃ x ∈ FixedDigitFamily b ν,
      (Nat.digits b x).length = L ∧
      x = (b ^ L - 1) / (b - 1) + ∑ i : Fin (exceptionalCount b ν), (d i - 1) * b ^ r i ∧
      (b - 1) * x = (b ^ L - 1) +
        ∑ i : Fin (exceptionalCount b ν), (b - 1) * (d i - 1) * b ^ r i := by
  classical
  let digitAt : ℕ → ℕ := fun j ↦
    if h : ∃ i : Fin (exceptionalCount b ν), r i = j then d h.choose else 1
  let digs : List ℕ := (List.range L).map digitAt
  have hdigs_ne : digs ≠ [] := by
    simp [digs, Nat.ne_of_gt hL]
  have hd_bounds : ∀ i, 2 ≤ d i ∧ d i < b := fun i ↦ by
    have hmem : d i ∈ exceptionalMultiset b ν := by
      rw [← hmap]
      exact Multiset.mem_map_of_mem d (Finset.mem_univ i)
    have hm := (mem_exceptionalMultiset_iff b ν (d i)).mp hmem
    exact ⟨hm.1, hm.2.1⟩
  have hdigAt_r : ∀ i, digitAt (r i) = d i := fun i ↦ by
    dsimp only [digitAt]
    have hex : ∃ k, r k = r i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg d (hr_inj hex.choose_spec)
  have hdigAt_other : ∀ j, (∀ i, r i ≠ j) → digitAt j = 1 := fun j hj ↦ by
    dsimp only [digitAt]
    have hno : ¬ ∃ i, r i = j := by
      push Not
      exact hj
    simp only [hno, ↓reduceDIte]
  have hdig_bounds : ∀ a ∈ digs, 1 ≤ a ∧ a < b := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
    by_cases h : ∃ i, r i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hdigAt_r i]
      have := hd_bounds i
      omega
    · rw [hdigAt_other j (by push Not at h; exact h)]
      exact ⟨le_rfl, by omega⟩
  have hfilter : ((digs.filter (· ≠ 1) : List ℕ) : Multiset ℕ) = exceptionalMultiset b ν := by
    have hfilt_eq : digs.filter (· ≠ 1) =
        ((List.range L).filter (fun j ↦ digitAt j ≠ 1)).map digitAt := by
      simp [digs, List.filter_map, Function.comp_def]
    have hset_eq : (((List.range L).filter (fun j ↦ digitAt j ≠ 1) : List ℕ) : Multiset ℕ) =
        Finset.univ.val.map r := by
      have h1 : (((List.range L).filter (fun j ↦ digitAt j ≠ 1) : List ℕ) : Multiset ℕ) =
          ((Finset.range L).filter (fun j ↦ digitAt j ≠ 1)).val := by
        ext j
        rw [Multiset.coe_count, Finset.filter_val]
        by_cases hj : digitAt j = 1
        · rw [Multiset.count_filter_of_neg (p := fun j ↦ digitAt j ≠ 1) (not_not.mpr hj)]
          exact List.count_eq_zero.mpr (by simp [hj])
        · rw [Multiset.count_filter_of_pos (p := fun j ↦ digitAt j ≠ 1) hj,
            List.count_filter (by simp [hj]), Finset.range_val, ← Multiset.coe_range,
            Multiset.coe_count]
      rw [h1]
      have hfin : (Finset.range L).filter (fun j ↦ digitAt j ≠ 1) = Finset.univ.image r := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hne1⟩
          by_contra hno
          exact hne1 (hdigAt_other j (by push Not at hno; exact hno))
        · rintro ⟨i, rfl⟩
          refine ⟨hr_lt i, ?_⟩
          rw [hdigAt_r i]
          have := (hd_bounds i).1
          omega
      rw [hfin, Finset.image_val_of_injOn (hr_inj.injOn)]
    rw [hfilt_eq, ← Multiset.map_coe, hset_eq, Multiset.map_map, ← hmap]
    exact Multiset.map_congr rfl fun i _ ↦ hdigAt_r i
  have hcnt : ∀ a, 2 ≤ a → a < b → digs.count a = ν a := by
    intro a h1 h2
    have h1' : digs.count a = (digs.filter (· ≠ 1)).count a := by
      rw [List.count_filter (by simp [show a ≠ 1 by omega])]
    rw [h1', ← Multiset.coe_count, hfilter, count_exceptionalMultiset]
    simp only [h1, h2, and_self, ↓reduceIte]
  let x := Nat.ofDigits b digs
  have hx_mem : x ∈ FixedDigitFamily b ν :=
    ofDigits_mem_fixedDigitFamily hb hdigs_ne hdig_bounds hcnt
  have hlast : digs.getLast hdigs_ne ≠ 0 := by
    have := (hdig_bounds _ (List.getLast_mem hdigs_ne)).1
    omega
  have hdigits : Nat.digits b x = digs :=
    Nat.digits_ofDigits b (by omega) digs (fun a ha ↦ (hdig_bounds a ha).2) (fun _ ↦ hlast)
  have hlen : (Nat.digits b x).length = L := by simp [hdigits, digs]
  have hd_eq : ∀ i, (Nat.digits b x)[r i]? = some (d i) := fun i ↦ by
    rw [hdigits, List.getElem?_eq_getElem (by simp [digs, hr_lt i])]
    simp [digs, hdigAt_r i]
  have hother : ∀ j < (Nat.digits b x).length, (∀ i, r i ≠ j) →
      (Nat.digits b x)[j]? = some 1 := by
    intro j hj hne
    rw [hdigits, List.getElem?_eq_getElem (by rw [← hdigits]; exact hj)]
    simp [digs, hdigAt_other j hne]
  have hcorr := repunit_correction hb hx_mem hr_inj (by simpa [hlen] using hr_lt) hd_eq hother
  have hmul := repunit_correction_mul hb hx_mem hr_inj (by simpa [hlen] using hr_lt) hd_eq hother
  rw [hlen] at hcorr hmul
  exact ⟨x, hx_mem, hlen, hcorr, hmul⟩

/-! ### 3. $p$-Adic Valuation Control (Lemma `lem:valuation-control`) -/

/-- If `p` is prime and `p ∣ b` with `2 ≤ b`, then `0 < padicValNat p b`. -/
theorem padicValNat_base_pos {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b) :
    0 < padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact one_le_multiplicity_of_dvd (by omega) hpb

/-- If `p` is prime and `p ∣ b` with `2 ≤ b`, then `p ∤ (b - 1)`, so
`padicValNat p ((b - 1) * x) = padicValNat p x` for every `x ≠ 0`. -/
theorem padicValNat_mul_base_sub_one {p b x : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (hx : x ≠ 0) :
    padicValNat p ((b - 1) * x) = padicValNat p x := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ (b - 1) := by
    intro hdvd
    have h1 : p ∣ (b - 1) + 1 := by
      rwa [Nat.sub_add_cancel (by omega)]
    have h2 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp h1
    exact hp.not_dvd_one h2
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul (by omega) hx]
  have h0 : multiplicity p (b - 1) = 0 := by
    by_contra hne
    exact hndvd (Nat.multiplicity_dvd_of_ne_zero hne)
  rw [h0, zero_add]

/-- Lemma `lem:valuation-control`(i): if `p` is prime, `2 ≤ b`, `S ≠ 0`, `c ≠ 0`, and
`v_p(b) * a + v_p(c) > v_p(S)`, then `v_p(S + c * b ^ a) = v_p(S)`. -/
theorem valuation_control_int {p b a : ℕ} {S c : ℤ}
    (hp : p.Prime) (hb : 2 ≤ b)
    (hS : S ≠ 0) (hc : c ≠ 0)
    (hgt : padicValNat p b * a + padicValInt p c > padicValInt p S) :
    padicValInt p (S + c * (b : ℤ) ^ a) = padicValInt p S := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (b : ℤ) ≠ 0 := by positivity
  have hcb_ne : c * (b : ℤ) ^ a ≠ 0 := mul_ne_zero hc (pow_ne_zero a hb_ne)
  have hval_b : padicValInt p (b : ℤ) = padicValNat p b := by
    rw [padicValInt.of_nat, Nat.padicValNat_def]
  have hval_cb : padicValInt p (c * (b : ℤ) ^ a) = padicValInt p c + a * padicValNat p b := by
    rw [padicValInt.mul hc (pow_ne_zero a hb_ne)]
    congr 1
    have hrat : (padicValInt p ((b : ℤ) ^ a) : ℤ) = (a * padicValNat p b : ℕ) := by
      rw [← padicValRat.of_int, Int.cast_pow, padicValRat.pow, padicValRat.of_int, hval_b]
      push_cast
      ring
    exact Int.ofNat.inj hrat
  have hlt_rat : padicValRat p (S : ℚ) < padicValRat p ((c * (b : ℤ) ^ a : ℤ) : ℚ) := by
    rw [padicValRat.of_int, padicValRat.of_int, hval_cb]
    exact_mod_cast (show padicValInt p S < padicValInt p c + a * padicValNat p b by nlinarith)
  have hsum_ne : S + c * (b : ℤ) ^ a ≠ 0 := by
    intro h0
    have hEq : (S : ℚ) = -((c * (b : ℤ) ^ a : ℤ) : ℚ) := by
      exact_mod_cast eq_neg_of_add_eq_zero_left h0
    have hvEq : padicValRat p (S : ℚ) = padicValRat p ((c * (b : ℤ) ^ a : ℤ) : ℚ) := by
      rw [hEq, padicValRat.neg]
    exact (ne_of_lt hlt_rat) hvEq
  have hadd := padicValRat.add_eq_of_lt (p := p)
    (q := (S : ℚ)) (r := ((c * (b : ℤ) ^ a : ℤ) : ℚ))
    (by exact_mod_cast hsum_ne) (by exact_mod_cast hS) (by exact_mod_cast hcb_ne) hlt_rat
  have hcast : ((S : ℚ) + ((c * (b : ℤ) ^ a : ℤ) : ℚ)) = ((S + c * (b : ℤ) ^ a : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [hcast, padicValRat.of_int, padicValRat.of_int] at hadd
  exact Int.ofNat.inj hadd

/-- Natural-number form of Lemma `lem:valuation-control`(i): if `p` is prime, `2 ≤ b`,
`0 < T`, `0 < c`, and `v_p(b) * a + v_p(c) > v_p(T)`, then `v_p(T + c * b ^ a) = v_p(T)`. -/
theorem valuation_control_nat {p b a c T : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hT : 0 < T) (hc : 0 < c)
    (hgt : padicValNat p b * a + padicValNat p c > padicValNat p T) :
    padicValNat p (T + c * b ^ a) = padicValNat p T := by
  have hint := valuation_control_int (p := p) (b := b) (a := a) (S := (T : ℤ)) (c := (c : ℤ))
    hp hb (by positivity) (by positivity) (by
      simpa [padicValInt.of_nat, Nat.padicValNat_def] using hgt)
  have hcast : ((T : ℤ) + (c : ℤ) * (b : ℤ) ^ a) = ((T + c * b ^ a : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast, padicValInt.of_nat, padicValInt.of_nat] at hint
  simpa [Nat.padicValNat_def] using hint

/-- Lemma `lem:valuation-control`(ii): if `p` is prime, `2 ≤ b`, `p ∣ b`, `c, B, T > 0`, and
`T + c * b ^ a < B * b ^ a`, then either `v_p(T + c * b ^ a) = v_p(T)` or
`v_p(T + c * b ^ a) < log_p B + (log_p b / v_p(b)) * v_p(T)`. -/
theorem valuation_control_step {p b a c B T : ℕ}
    (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (hc : 0 < c) (hB : 0 < B) (hT : 0 < T)
    (hlt : T + c * b ^ a < B * b ^ a) :
    padicValNat p (T + c * b ^ a) = padicValNat p T ∨
      (padicValNat p (T + c * b ^ a) : ℝ) <
        Real.logb (p : ℝ) (B : ℝ) +
          (Real.logb (p : ℝ) (b : ℝ) / (padicValNat p b : ℝ)) * (padicValNat p T : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p b
  have he_pos : 0 < e := padicValNat_base_pos hp hb hpb
  by_cases hgt : padicValNat p T < e * a
  · left
    refine valuation_control_nat hp hb hT hc ?_
    have hgt' : padicValNat p T < padicValNat p b * a := hgt
    omega
  · right
    have hle : e * a ≤ padicValNat p T := Nat.le_of_not_lt hgt
    have ha_le : (a : ℝ) ≤ (padicValNat p T : ℝ) / (e : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast he_pos)]
      exact_mod_cast (show a * e ≤ padicValNat p T by linarith)
    set m := T + c * b ^ a
    have hm_pos : 0 < m := by positivity
    have hdvd : p ^ padicValNat p m ∣ m := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff (multiplicity p m) m).mpr (Or.inr le_rfl)
    have hpow_le : p ^ padicValNat p m ≤ m := Nat.le_of_dvd hm_pos hdvd
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hlt_real : ((p : ℝ) ^ padicValNat p m) <
        (B : ℝ) * (b : ℝ) ^ ((padicValNat p T : ℝ) / (e : ℝ)) := by
      calc
        (p : ℝ) ^ padicValNat p m ≤ (m : ℝ) := by exact_mod_cast hpow_le
        _ < ((B * b ^ a : ℕ) : ℝ) := by exact_mod_cast hlt
        _ = (B : ℝ) * (b : ℝ) ^ (a : ℝ) := by
            push_cast
            rw [Real.rpow_natCast]
        _ ≤ (B : ℝ) * (b : ℝ) ^ ((padicValNat p T : ℝ) / (e : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb_ge1 ha_le)
              hB_pos.le
    have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hlog_lt : Real.log ((p : ℝ) ^ padicValNat p m) <
        Real.log ((B : ℝ) * (b : ℝ) ^ ((padicValNat p T : ℝ) / (e : ℝ))) :=
      Real.log_lt_log (by positivity) hlt_real
    have hlogb_lt : Real.logb (p : ℝ) ((p : ℝ) ^ padicValNat p m) <
        Real.logb (p : ℝ) ((B : ℝ) * (b : ℝ) ^ ((padicValNat p T : ℝ) / (e : ℝ))) := by
      rw [← Real.log_div_log, ← Real.log_div_log]
      exact div_lt_div_of_pos_right hlog_lt hlog_p_pos
    rw [Real.logb_pow, Real.logb_self_eq_one hp_gt1, mul_one,
      Real.logb_mul hB_pos.ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hb_pos] at hlogb_lt
    have hring : (padicValNat p T : ℝ) / (e : ℝ) * Real.logb (p : ℝ) (b : ℝ) =
        Real.logb (p : ℝ) (b : ℝ) / (e : ℝ) * (padicValNat p T : ℝ) := by ring
    linarith

end Papers.arxiv_2608_27802
