module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Farey.Sequence
public import PaperLib.NumberTheory.Farey.Neighbors
public import PaperLib.NumberTheory.Farey.Subinterval

/-!
# Core Definitions and Elementary Interval Reduction for the Mayer–Erdős Farey Problem

This module formalizes the foundational definitions and Section 2 reduction of Ricky Cipollini's
preprint *Optimality of Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey Problem*
(`arXiv:2607.23302`):

- **Badly ordered and similarly ordered Farey fractions**: `IsBadlyOrdered` and
  `IsSimilarlyOrdered`, with equivalence on `[0, 1]` and concrete witnesses (`1/4, 2/3` badly
  ordered; `1/3, 1/2` similarly ordered).
- **Intervening Farey counts and the extremal function $f(n)$**: `interveningFareyCount`,
  `badlyOrderedCounts`, `minBadlyOrderedCount` ($f(n)$), and `maxSimilarlyOrderedRange` (the
  Erdős Problem 1005 indexing convention), together with `maxSimilarlyOrderedRange_eq_succ` for
  $n \ge 4$.
- **Elementary intervals and Section 2 reduction**: `elemInterval`, `elemIntervalCount`
  ($N_n(a, b)$), `IsAdmissibleElemParams`, `isAdmissibleElemParams_of_isBadlyOrdered`, and
  `le_minBadlyOrderedCount_of_forall_elemIntervalCount`.

## Main declarations

- `Papers.arxiv_2607_23302.IsBadlyOrdered`, `Papers.arxiv_2607_23302.IsSimilarlyOrdered`
- `Papers.arxiv_2607_23302.interveningFareyCount`,
  `Papers.arxiv_2607_23302.minBadlyOrderedCount`,
  `Papers.arxiv_2607_23302.maxSimilarlyOrderedRange`
- `Papers.arxiv_2607_23302.elemInterval`, `Papers.arxiv_2607_23302.elemIntervalCount`,
  `Papers.arxiv_2607_23302.IsAdmissibleElemParams`
- `Papers.arxiv_2607_23302.isAdmissibleElemParams_of_isBadlyOrdered`,
  `Papers.arxiv_2607_23302.le_minBadlyOrderedCount_of_forall_elemIntervalCount`

## Source correspondence

- `Erdos1005.tex`:
  - Section 1 (Introduction): `IsBadlyOrdered`, `IsSimilarlyOrdered`, `interveningFareyCount`,
    `minBadlyOrderedCount`, `maxSimilarlyOrderedRange`.
  - Section 2 (Reduction to elementary intervals): `elemInterval`,
    `elemIntervalCount`, `IsAdmissibleElemParams`, `isAdmissibleElemParams_of_isBadlyOrdered`,
    `exists_elemIntervalCount_le_minBadlyOrderedCount`,
    `le_minBadlyOrderedCount_of_forall_elemIntervalCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

/-! ### Badly Ordered and Similarly Ordered Farey Fractions -/

/-- Two reduced fractions $r_1 = a/b < r_2 = c/d$ are *badly ordered* if their numerators increase
while their denominators decrease, i.e. $r_1 < r_2$, $a < c$, and $b > d$. -/
def IsBadlyOrdered (r₁ r₂ : ℚ) : Prop :=
  r₁ < r₂ ∧ r₁.num < r₂.num ∧ r₂.den < r₁.den

/-- Definitional unfolding of `IsBadlyOrdered`. -/
lemma isBadlyOrdered_def (r₁ r₂ : ℚ) :
    IsBadlyOrdered r₁ r₂ ↔ r₁ < r₂ ∧ r₁.num < r₂.num ∧ r₂.den < r₁.den :=
  Iff.rfl

/-- Characterization of `IsBadlyOrdered`. -/
@[simp, grind =]
lemma isBadlyOrdered_iff {r₁ r₂ : ℚ} :
    IsBadlyOrdered r₁ r₂ ↔ r₁ < r₂ ∧ r₁.num < r₂.num ∧ r₂.den < r₁.den :=
  Iff.rfl

/-- Decidability instance for `IsBadlyOrdered`. -/
instance instDecidableIsBadlyOrdered (r₁ r₂ : ℚ) : Decidable (IsBadlyOrdered r₁ r₂) :=
  inferInstanceAs (Decidable (r₁ < r₂ ∧ r₁.num < r₂.num ∧ r₂.den < r₁.den))

/-- Concrete positive witness: `1/4` and `2/3` are badly ordered. -/
theorem isBadlyOrdered_quarter_two_thirds : IsBadlyOrdered (1 / 4) (2 / 3) := by
  rw [isBadlyOrdered_def]
  have h14 : (1 / 4 : ℚ) = mkRat 1 4 := by norm_num [Rat.mkRat_eq_div]
  have h23 : (2 / 3 : ℚ) = mkRat 2 3 := by norm_num [Rat.mkRat_eq_div]
  rw [h14, h23]
  decide

/-- Concrete negative witness: `1/3` and `1/2` are not badly ordered. -/
theorem not_isBadlyOrdered_third_half : ¬ IsBadlyOrdered (1 / 3) (1 / 2) := by
  rw [isBadlyOrdered_def]
  have h13 : (1 / 3 : ℚ) = mkRat 1 3 := by norm_num [Rat.mkRat_eq_div]
  have h12 : (1 / 2 : ℚ) = mkRat 1 2 := by norm_num [Rat.mkRat_eq_div]
  rw [h13, h12]
  decide

/-- Two reduced fractions $r_1 = a/b$ and $r_2 = c/d$ are *similarly ordered* if
$(a - c)(b - d) \ge 0$. -/
def IsSimilarlyOrdered (r₁ r₂ : ℚ) : Prop :=
  0 ≤ (r₁.num - r₂.num) * ((r₁.den : ℤ) - (r₂.den : ℤ))

/-- Definitional unfolding of `IsSimilarlyOrdered`. -/
lemma isSimilarlyOrdered_def (r₁ r₂ : ℚ) :
    IsSimilarlyOrdered r₁ r₂ ↔ 0 ≤ (r₁.num - r₂.num) * ((r₁.den : ℤ) - (r₂.den : ℤ)) :=
  Iff.rfl

/-- Characterization of `IsSimilarlyOrdered`. -/
@[simp, grind =]
lemma isSimilarlyOrdered_iff {r₁ r₂ : ℚ} :
    IsSimilarlyOrdered r₁ r₂ ↔ 0 ≤ (r₁.num - r₂.num) * ((r₁.den : ℤ) - (r₂.den : ℤ)) :=
  Iff.rfl

/-- Decidability instance for `IsSimilarlyOrdered`. -/
instance instDecidableIsSimilarlyOrdered (r₁ r₂ : ℚ) : Decidable (IsSimilarlyOrdered r₁ r₂) :=
  inferInstanceAs (Decidable (0 ≤ (r₁.num - r₂.num) * ((r₁.den : ℤ) - (r₂.den : ℤ))))

/-- For nonnegative rationals `0 ≤ r₁ < r₂`, `IsSimilarlyOrdered r₁ r₂` holds if and only if
`¬ IsBadlyOrdered r₁ r₂`. -/
theorem isSimilarlyOrdered_iff_not_isBadlyOrdered {r₁ r₂ : ℚ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    IsSimilarlyOrdered r₁ r₂ ↔ ¬ IsBadlyOrdered r₁ r₂ := by
  rw [isSimilarlyOrdered_def, isBadlyOrdered_def]
  have hn₁ : 0 ≤ r₁.num := Rat.num_nonneg.mpr hr₁
  have hn₂ : 0 ≤ r₂.num := Rat.num_nonneg.mpr (hr₁.trans hlt.le)
  have hd₁ : (0 : ℤ) < r₁.den := Int.natCast_pos.mpr r₁.den_pos
  have hd₂ : (0 : ℤ) < r₂.den := Int.natCast_pos.mpr r₂.den_pos
  have hcross : r₁.num * (r₂.den : ℤ) < r₂.num * (r₁.den : ℤ) := (Rat.lt_iff r₁ r₂).mp hlt
  constructor
  · intro hsim ⟨_, hnum, hden⟩
    have h1 : r₁.num - r₂.num < 0 := sub_neg.mpr hnum
    have h2 : (0 : ℤ) < (r₁.den : ℤ) - (r₂.den : ℤ) := sub_pos.mpr (Int.ofNat_lt.mpr hden)
    have hneg : (r₁.num - r₂.num) * ((r₁.den : ℤ) - (r₂.den : ℤ)) < 0 :=
      mul_neg_of_neg_of_pos h1 h2
    omega
  · intro hnot
    by_cases hnum : r₁.num < r₂.num
    · have hden : r₁.den ≤ r₂.den := by
        by_contra! hgt
        exact hnot ⟨hlt, hnum, hgt⟩
      have h1 : r₁.num - r₂.num ≤ 0 := sub_nonpos.mpr hnum.le
      have h2 : (r₁.den : ℤ) - (r₂.den : ℤ) ≤ 0 := sub_nonpos.mpr (Int.ofNat_le.mpr hden)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have hge : r₂.num ≤ r₁.num := le_of_not_gt hnum
      have hden : r₂.den ≤ r₁.den := by
        by_contra! hlt_den
        have h1 : r₂.num * (r₁.den : ℤ) ≤ r₁.num * (r₁.den : ℤ) :=
          mul_le_mul_of_nonneg_right hge hd₁.le
        have h2 : r₁.num * (r₁.den : ℤ) ≤ r₁.num * (r₂.den : ℤ) :=
          mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlt_den.le) hn₁
        omega
      exact mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (Int.ofNat_le.mpr hden))

/-! ### Intervening Farey Counts and Extremal Functions -/

/-- Number of Farey fractions in `Rat.fareyFinset n` lying strictly between `r₁` and `r₂`. -/
def interveningFareyCount (n : ℕ) (r₁ r₂ : ℚ) : ℕ :=
  ((Rat.fareyFinset n).filter fun r ↦ r₁ < r ∧ r < r₂).card

/-- Definitional unfolding of `interveningFareyCount`. -/
lemma interveningFareyCount_def (n : ℕ) (r₁ r₂ : ℚ) :
    interveningFareyCount n r₁ r₂ = ((Rat.fareyFinset n).filter fun r ↦ r₁ < r ∧ r < r₂).card :=
  rfl

/-- At order `n = 0`, `interveningFareyCount` vanishes. -/
@[simp, grind =]
lemma interveningFareyCount_zero_left (r₁ r₂ : ℚ) : interveningFareyCount 0 r₁ r₂ = 0 := by
  simp [interveningFareyCount_def]

/-- Set of intervening Farey counts realized by badly ordered pairs in `Rat.fareyFinset n`. -/
def badlyOrderedCounts (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ r₁ ∈ Rat.fareyFinset n, ∃ r₂ ∈ Rat.fareyFinset n,
    IsBadlyOrdered r₁ r₂ ∧ interveningFareyCount n r₁ r₂ = k}

/-- Definitional unfolding of `badlyOrderedCounts`. -/
lemma badlyOrderedCounts_def (n : ℕ) :
    badlyOrderedCounts n =
      {k : ℕ | ∃ r₁ ∈ Rat.fareyFinset n, ∃ r₂ ∈ Rat.fareyFinset n,
        IsBadlyOrdered r₁ r₂ ∧ interveningFareyCount n r₁ r₂ = k} :=
  rfl

/-- The minimum number $f(n)$ of Farey fractions of order $n$ strictly between two badly
ordered fractions in $\mathcal{F}_n$ (returning $0$ when no badly ordered pair exists). -/
noncomputable def minBadlyOrderedCount (n : ℕ) : ℕ :=
  sInf (badlyOrderedCounts n)

/-- Definitional unfolding of `minBadlyOrderedCount`. -/
lemma minBadlyOrderedCount_def (n : ℕ) :
    minBadlyOrderedCount n = sInf (badlyOrderedCounts n) :=
  rfl

/-- Upper bound on `minBadlyOrderedCount n` from any badly ordered pair in `Rat.fareyFinset n`. -/
theorem minBadlyOrderedCount_le_of_isBadlyOrdered {n : ℕ} {r₁ r₂ : ℚ}
    (hr₁ : r₁ ∈ Rat.fareyFinset n) (hr₂ : r₂ ∈ Rat.fareyFinset n) (hbad : IsBadlyOrdered r₁ r₂) :
    minBadlyOrderedCount n ≤ interveningFareyCount n r₁ r₂ :=
  Nat.sInf_le ⟨r₁, hr₁, r₂, hr₂, hbad, rfl⟩

/-- For every `n ≥ 4`, `(1/4, 2/3)` is a badly ordered pair in `Rat.fareyFinset n`, so
`badlyOrderedCounts n` is nonempty. -/
theorem badlyOrderedCounts_nonempty {n : ℕ} (hn : 4 ≤ n) : (badlyOrderedCounts n).Nonempty := by
  have h14_eq : (1 / 4 : ℚ) = mkRat 1 4 := by norm_num [Rat.mkRat_eq_div]
  have h23_eq : (2 / 3 : ℚ) = mkRat 2 3 := by norm_num [Rat.mkRat_eq_div]
  have h14 : (1 / 4 : ℚ) ∈ Rat.fareyFinset n := by
    rw [Rat.mem_fareyFinset]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hden : (1 / 4 : ℚ).den = 4 := by rw [h14_eq]; decide
    omega
  have h23 : (2 / 3 : ℚ) ∈ Rat.fareyFinset n := by
    rw [Rat.mem_fareyFinset]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hden : (2 / 3 : ℚ).den = 3 := by rw [h23_eq]; decide
    omega
  exact ⟨interveningFareyCount n (1 / 4) (2 / 3), 1 / 4, h14, 2 / 3, h23,
    isBadlyOrdered_quarter_two_thirds, rfl⟩

/-- For `n ≥ 4`, `minBadlyOrderedCount n` is attained by some badly ordered pair in
`Rat.fareyFinset n`. -/
theorem exists_isBadlyOrdered_eq_minBadlyOrderedCount {n : ℕ} (hn : 4 ≤ n) :
    ∃ r₁ ∈ Rat.fareyFinset n, ∃ r₂ ∈ Rat.fareyFinset n,
      IsBadlyOrdered r₁ r₂ ∧ interveningFareyCount n r₁ r₂ = minBadlyOrderedCount n :=
  Nat.sInf_mem (badlyOrderedCounts_nonempty hn)

/-- Exact identity between `interveningFareyCount n (fareyElem n i) (fareyElem n j)` and
`j - i - 1` for indices `i < j ≤ fareyCard n`. -/
theorem interveningFareyCount_fareyElem_eq {n i j : ℕ} (hn : 1 ≤ n) (hij : i < j)
    (hj : j ≤ Rat.fareyCard n) :
    interveningFareyCount n (Rat.fareyElem n i) (Rat.fareyElem n j) = j - i - 1 := by
  rw [interveningFareyCount_def]
  have hmono := Rat.strictMonoOn_fareyElem hn
  have hbij : ((Rat.fareyFinset n).filter fun r ↦ Rat.fareyElem n i < r ∧ r < Rat.fareyElem n j) =
      (Finset.Ioo i j).image (Rat.fareyElem n) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hr, hri, hrj⟩
      have hlen : (Rat.fareyList n).length = Rat.fareyCard n + 1 :=
        Rat.length_fareyList_eq_add_one hn
      have hk_len : (Rat.fareyList n).idxOf r < (Rat.fareyList n).length :=
        List.idxOf_lt_length_of_mem (Rat.mem_fareyList.mpr hr)
      set k := (Rat.fareyList n).idxOf r
      have hk_le : k ≤ Rat.fareyCard n := by omega
      have hr_eq : Rat.fareyElem n k = r := by
        have hg := Rat.getElem?_fareyList_eq_some_fareyElem hk_len
        rw [List.getElem?_eq_getElem hk_len, Option.some.injEq] at hg
        rw [← hg]
        exact List.getElem_idxOf hk_len
      have hi_le : i ≤ Rat.fareyCard n := hij.le.trans hj
      have hik : i < k := by
        by_contra! hki
        have hle := hmono.monotoneOn (by simp [hk_le]) (by simp [hi_le]) hki
        rw [hr_eq] at hle
        exact not_lt_of_ge hle hri
      have hkj : k < j := by
        by_contra! hjk
        have hle := hmono.monotoneOn (by simp [hj]) (by simp [hk_le]) hjk
        rw [hr_eq] at hle
        exact not_lt_of_ge hle hrj
      exact ⟨k, ⟨hik, hkj⟩, hr_eq⟩
    · rintro ⟨k, ⟨hik, hkj⟩, rfl⟩
      have hk_le : k ≤ Rat.fareyCard n := hkj.le.trans hj
      have hi_le : i ≤ Rat.fareyCard n := hij.le.trans hj
      exact ⟨Rat.fareyElem_mem_fareyFinset hn hk_le,
        hmono (by simp [hi_le]) (by simp [hk_le]) hik,
        hmono (by simp [hk_le]) (by simp [hj]) hkj⟩
  rw [hbij, Finset.card_image_of_injOn, Nat.card_Ioo]
  intro a ha b hb hab
  simp only [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
  exact hmono.injOn (by simp [ha.2.le.trans hj]) (by simp [hb.2.le.trans hj]) hab

/-- The Erdős Problem 1005 maximal guaranteed range of similarly ordered Farey fractions of order
`n`: the largest `K : ℕ` (i.e., block length) such that any two Farey elements `fareyElem n i`,
`fareyElem n j` with `i < j ≤ fareyCard n` and `j - i < K` are similarly ordered. -/
noncomputable def maxSimilarlyOrderedRange (n : ℕ) : ℕ :=
  sSup {K : ℕ | ∀ i j : ℕ, i < j → j ≤ Rat.fareyCard n → j - i < K →
    IsSimilarlyOrdered (Rat.fareyElem n i) (Rat.fareyElem n j)}

/-- Definitional unfolding of `maxSimilarlyOrderedRange`. -/
lemma maxSimilarlyOrderedRange_def (n : ℕ) :
    maxSimilarlyOrderedRange n =
      sSup {K : ℕ | ∀ i j : ℕ, i < j → j ≤ Rat.fareyCard n → j - i < K →
        IsSimilarlyOrdered (Rat.fareyElem n i) (Rat.fareyElem n j)} :=
  rfl

/-- Equivalence between `minBadlyOrderedCount` and the Erdős Problem 1005 indexing convention:
for all `n ≥ 4`, `maxSimilarlyOrderedRange n = minBadlyOrderedCount n + 1`. -/
theorem maxSimilarlyOrderedRange_eq_succ {n : ℕ} (hn : 4 ≤ n) :
    maxSimilarlyOrderedRange n = minBadlyOrderedCount n + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hmono := Rat.strictMonoOn_fareyElem hn1
  have hlen : (Rat.fareyList n).length = Rat.fareyCard n + 1 :=
    Rat.length_fareyList_eq_add_one hn1
  have hmem_elem : ∀ r ∈ Rat.fareyFinset n, ∃ k ≤ Rat.fareyCard n, Rat.fareyElem n k = r := by
    intro r hr
    have hk_len : (Rat.fareyList n).idxOf r < (Rat.fareyList n).length :=
      List.idxOf_lt_length_of_mem (Rat.mem_fareyList.mpr hr)
    refine ⟨(Rat.fareyList n).idxOf r, by omega, ?_⟩
    have hg := Rat.getElem?_fareyList_eq_some_fareyElem hk_len
    rw [List.getElem?_eq_getElem hk_len, Option.some.injEq] at hg
    rw [← hg]
    exact List.getElem_idxOf hk_len
  set S := {K : ℕ | ∀ i j : ℕ, i < j → j ≤ Rat.fareyCard n → j - i < K →
    IsSimilarlyOrdered (Rat.fareyElem n i) (Rat.fareyElem n j)}
  have hmin_mem : minBadlyOrderedCount n + 1 ∈ S := by
    intro i j hij hj hji
    have hi_le : i ≤ Rat.fareyCard n := hij.le.trans hj
    have hri := Rat.fareyElem_mem_fareyFinset hn1 hi_le
    have hrj := Rat.fareyElem_mem_fareyFinset hn1 hj
    have hr0 : 0 ≤ Rat.fareyElem n i := (Rat.mem_fareyFinset.mp hri).1.1
    have hrlt : Rat.fareyElem n i < Rat.fareyElem n j :=
      hmono (by simp [hi_le]) (by simp [hj]) hij
    rw [isSimilarlyOrdered_iff_not_isBadlyOrdered hr0 hrlt]
    intro hbad
    have hle := minBadlyOrderedCount_le_of_isBadlyOrdered hri hrj hbad
    rw [interveningFareyCount_fareyElem_eq hn1 hij hj] at hle
    omega
  rcases exists_isBadlyOrdered_eq_minBadlyOrderedCount hn with ⟨r₁, hr₁, r₂, hr₂, hbad, hcnt⟩
  rcases hmem_elem r₁ hr₁ with ⟨i, hi_le, rfl⟩
  rcases hmem_elem r₂ hr₂ with ⟨j, hj_le, rfl⟩
  have hij : i < j := by
    by_contra! hji
    have hle := hmono.monotoneOn (by simp [hj_le]) (by simp [hi_le]) hji
    exact not_lt_of_ge hle hbad.1
  have hcnt_eq : j - i - 1 = minBadlyOrderedCount n := by
    rw [← interveningFareyCount_fareyElem_eq hn1 hij hj_le, hcnt]
  have hnot_mem : ∀ K ∈ S, K ≤ minBadlyOrderedCount n + 1 := by
    intro K hK
    by_contra! hgt
    have hsim := hK i j hij hj_le (by omega)
    have hr0 : 0 ≤ Rat.fareyElem n i := (Rat.mem_fareyFinset.mp hr₁).1.1
    rw [isSimilarlyOrdered_iff_not_isBadlyOrdered hr0 hbad.1] at hsim
    exact hsim hbad
  exact le_antisymm (csSup_le ⟨minBadlyOrderedCount n + 1, hmin_mem⟩ hnot_mem)
    (le_csSup ⟨minBadlyOrderedCount n + 1, hnot_mem⟩ hmin_mem)

/-! ### Elementary Intervals and Section 2 Reduction -/

/-- The elementary open interval $I_{a, b} = (a / b, (a + 1) / (b - 1)) \subseteq \mathbb{R}$. -/
noncomputable def elemInterval (a b : ℕ) : Set ℝ :=
  Set.Ioo ((a : ℝ) / (b : ℝ)) (((a : ℝ) + 1) / ((b : ℝ) - 1))

/-- Definitional unfolding of `elemInterval`. -/
lemma elemInterval_def (a b : ℕ) :
    elemInterval a b = Set.Ioo ((a : ℝ) / (b : ℝ)) (((a : ℝ) + 1) / ((b : ℝ) - 1)) :=
  rfl

/-- Number $N_n(a, b) = \#(\mathcal{F}_n \cap I_{a, b})$ of order-$n$ Farey fractions strictly
inside the elementary interval $I_{a, b}$. -/
def elemIntervalCount (n a b : ℕ) : ℕ :=
  ((Rat.fareyFinset n).filter fun r : ℚ ↦
    (a : ℚ) / (b : ℚ) < r ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card

/-- Definitional unfolding of `elemIntervalCount`. -/
lemma elemIntervalCount_def (n a b : ℕ) :
    elemIntervalCount n a b =
      ((Rat.fareyFinset n).filter fun r : ℚ ↦
        (a : ℚ) / (b : ℚ) < r ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card :=
  rfl

/-- Characterization of `elemIntervalCount` via real membership in `elemInterval a b`. -/
theorem elemIntervalCount_eq_card_real (n a b : ℕ) :
    elemIntervalCount n a b = (Rat.fareySlice n (elemInterval a b)).card := by
  classical
  rw [elemIntervalCount_def]
  have heq : ((Rat.fareyFinset n).filter fun r : ℚ ↦
      (a : ℚ) / (b : ℚ) < r ∧ r < ((a : ℚ) + 1) / ((b : ℚ) - 1)) =
      Rat.fareySlice n (elemInterval a b) := by
    ext r
    simp only [Finset.mem_filter, Rat.mem_fareySlice, elemInterval_def, Set.mem_Ioo]
    have h1 : (a : ℚ) / (b : ℚ) < r ↔ ((a : ℝ) / (b : ℝ)) < (r : ℝ) := by
      have hlt := (Rat.cast_lt (K := ℝ) (p := (a : ℚ) / (b : ℚ)) (q := r)).symm
      simpa [Rat.cast_div, Rat.cast_natCast] using hlt
    have h2 : r < ((a : ℚ) + 1) / ((b : ℚ) - 1) ↔
        (r : ℝ) < ((a : ℝ) + 1) / ((b : ℝ) - 1) := by
      have hlt := (Rat.cast_lt (K := ℝ) (p := r) (q := ((a : ℚ) + 1) / ((b : ℚ) - 1))).symm
      simpa [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using hlt
    tauto
  rw [heq]

/-- Admissibility conditions on parameters $(n, a, b)$ in the elementary interval reduction:
$1 \le a \le b - 2$, $\gcd(a, b) = 1$, and $b \le n$. -/
def IsAdmissibleElemParams (n a b : ℕ) : Prop :=
  1 ≤ a ∧ a + 2 ≤ b ∧ Nat.Coprime a b ∧ b ≤ n

/-- Definitional unfolding of `IsAdmissibleElemParams`. -/
lemma isAdmissibleElemParams_def (n a b : ℕ) :
    IsAdmissibleElemParams n a b ↔ 1 ≤ a ∧ a + 2 ≤ b ∧ Nat.Coprime a b ∧ b ≤ n :=
  Iff.rfl

/-- Concrete non-vacuity witness for `IsAdmissibleElemParams`. -/
theorem isAdmissibleElemParams_four_one_four : IsAdmissibleElemParams 4 1 4 := by
  rw [isAdmissibleElemParams_def]
  decide

/-- Elementary interval reduction: every badly ordered pair `(r₁, r₂)` in `Rat.fareyFinset n`
produces admissible parameters `a = r₁.num.natAbs`, `b = r₁.den` such that `a / b = r₁`,
`(a + 1) / (b - 1) ≤ r₂`, and `elemIntervalCount n a b ≤ interveningFareyCount n r₁ r₂`. -/
theorem isAdmissibleElemParams_of_isBadlyOrdered {n : ℕ} {r₁ r₂ : ℚ}
    (hr₁ : r₁ ∈ Rat.fareyFinset n) (hr₂ : r₂ ∈ Rat.fareyFinset n) (hbad : IsBadlyOrdered r₁ r₂) :
    IsAdmissibleElemParams n r₁.num.natAbs r₁.den ∧
      (r₁.num.natAbs : ℚ) / (r₁.den : ℚ) = r₁ ∧
      ((r₁.num.natAbs : ℚ) + 1) / ((r₁.den : ℚ) - 1) ≤ r₂ ∧
      elemIntervalCount n r₁.num.natAbs r₁.den ≤ interveningFareyCount n r₁ r₂ := by
  rcases hbad with ⟨hlt, hnum_lt, hden_lt⟩
  have hr₁_mem := Rat.mem_fareyFinset.mp hr₁
  have hr₂_mem := Rat.mem_fareyFinset.mp hr₂
  have hn₁ : 0 ≤ r₁.num := Rat.num_nonneg.mpr hr₁_mem.1.1
  have hn₂ : 0 ≤ r₂.num := Rat.num_nonneg.mpr hr₂_mem.1.1
  set a := r₁.num.natAbs
  set b := r₁.den
  set c := r₂.num.natAbs
  set d := r₂.den
  have ha_cast : (a : ℤ) = r₁.num := Int.natAbs_of_nonneg hn₁
  have hc_cast : (c : ℤ) = r₂.num := Int.natAbs_of_nonneg hn₂
  have hac : a < c := by omega
  have hdb : d < b := hden_lt
  have hd_pos : 1 ≤ d := r₂.den_pos
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    have ha_zero : a = 0 := by omega
    have hr₁_zero : r₁ = 0 := by
      rw [← r₁.num_div_den, ← ha_cast, ha_zero]
      simp
    have hb1 : b = 1 := by simp [b, hr₁_zero]
    omega
  have hcd : c ≤ d := by
    have hr₂_le : r₂ ≤ 1 := hr₂_mem.1.2
    rw [← r₂.num_div_den, ← hc_cast] at hr₂_le
    have hd_posQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    have hleQ : (c : ℚ) ≤ (d : ℚ) := (div_le_one hd_posQ).mp (by simpa [d] using hr₂_le)
    exact_mod_cast hleQ
  have hab2 : a + 2 ≤ b := by omega
  have hcop : Nat.Coprime a b := r₁.reduced
  have hbn : b ≤ n := hr₁_mem.2
  have hadm : IsAdmissibleElemParams n a b := ⟨ha_pos, hab2, hcop, hbn⟩
  have hr₁_eq : (a : ℚ) / (b : ℚ) = r₁ := by
    rw [← r₁.num_div_den, ← ha_cast]
    simp [b]
  have hr₂_eq : (c : ℚ) / (d : ℚ) = r₂ := by
    rw [← r₂.num_div_den, ← hc_cast]
    simp [d]
  have hright : ((a : ℚ) + 1) / ((b : ℚ) - 1) ≤ r₂ := by
    have hb1 : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 1 < b)
    rw [← hr₂_eq, div_le_div_iff₀ (sub_pos.mpr hb1) (by positivity : (0 : ℚ) < (d : ℚ))]
    have hacQ : (a : ℚ) + 1 ≤ (c : ℚ) := by exact_mod_cast hac
    have hdbZ : (d : ℤ) ≤ (b : ℤ) - 1 := by omega
    have hdbQ : (d : ℚ) ≤ (b : ℚ) - 1 := by exact_mod_cast hdbZ
    have hmul1 : ((a : ℚ) + 1) * (d : ℚ) ≤ ((a : ℚ) + 1) * ((b : ℚ) - 1) :=
      mul_le_mul_of_nonneg_left hdbQ (by positivity)
    have hmul2 : ((a : ℚ) + 1) * ((b : ℚ) - 1) ≤ (c : ℚ) * ((b : ℚ) - 1) :=
      mul_le_mul_of_nonneg_right hacQ (by linarith)
    exact hmul1.trans hmul2
  have hcnt_le : elemIntervalCount n a b ≤ interveningFareyCount n r₁ r₂ := by
    rw [elemIntervalCount_def, interveningFareyCount_def]
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr₁_eq ▸ hr.2.1, lt_of_lt_of_le hr.2.2 hright⟩
  exact ⟨hadm, hr₁_eq, hright, hcnt_le⟩

/-- For every `n ≥ 4`, there exist admissible parameters `a, b` with
`elemIntervalCount n a b ≤ minBadlyOrderedCount n`. -/
theorem exists_elemIntervalCount_le_minBadlyOrderedCount {n : ℕ} (hn : 4 ≤ n) :
    ∃ a b : ℕ, IsAdmissibleElemParams n a b ∧ elemIntervalCount n a b ≤ minBadlyOrderedCount n := by
  rcases exists_isBadlyOrdered_eq_minBadlyOrderedCount hn with ⟨r₁, hr₁, r₂, hr₂, hbad, hcnt⟩
  rcases isAdmissibleElemParams_of_isBadlyOrdered hr₁ hr₂ hbad with ⟨hadm, _, _, hle⟩
  exact ⟨r₁.num.natAbs, r₁.den, hadm, hcnt ▸ hle⟩

/-- Lower-bound transfer from elementary intervals to `minBadlyOrderedCount`: if `M ≤ N_n(a, b)`
for all admissible `(a, b)`, then `M ≤ f(n)` for all `n ≥ 4`. -/
theorem le_minBadlyOrderedCount_of_forall_elemIntervalCount {n M : ℕ} (hn : 4 ≤ n)
    (h : ∀ a b : ℕ, IsAdmissibleElemParams n a b → M ≤ elemIntervalCount n a b) :
    M ≤ minBadlyOrderedCount n := by
  rcases exists_elemIntervalCount_le_minBadlyOrderedCount hn with ⟨a, b, hadm, hle⟩
  exact (h a b hadm).trans hle

end Papers.arxiv_2607_23302
