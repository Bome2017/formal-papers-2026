module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sumset size races for
   measurable sets", arXiv:2601.11490 (v1), https://arxiv.org/abs/2601.11490. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetRace

import Mathlib.MeasureTheory.Measure.Real

/-!
# Real Interval Sumset Lemmas

This module formalizes Section 3, Lemmas 1 and 2 of Melvyn B. Nathanson,
*Sumset size races for measurable sets* (`arXiv:2601.11490v1`), developing the real-line
interval sumset collapsing and translation-separation lemmas under standard Lean axioms:

1. **Middle-gap real interval set (`Papers.arxiv_2601_11490.middleGapSet`)**:
   The union `[0, 1 - ε] ∪ [2, 3 - ε]` collapses under `h`-fold Minkowski sumsets to
   `[0, h * (3 - ε)]` for all `h ≥ 3` whenever `ε ≤ 1 / 3` (in particular for `0 < ε ≤ 1 / 3`),
   and `middleGapSet ε ∪ Y` already collapses at `r ≥ 2` whenever `Y ⊆ [1 + ε, 2 - 2 * ε]` is
   nonempty (Lemma 1).
2. **Translation-and-separation reduction
   (`Papers.arxiv_2601_11490.measureReal_sumsetNsmul_sub_eq`)**:
   Under `0 < ε < 1 / 3`, `0 < δ < ε / (H - 1)`, and `(H - 1) * δ + 3 < c`, the difference
   `volume.real (Set.sumsetNsmul h (A j)) - volume.real (Set.sumsetNsmul h (A k))` for
   `A j = [0, δ] ∪ (c +ᵥ (middleGapSet ε ∪ Y j))` reduces to
   `volume.real ([0, (h - 1) * δ] + Y j) - volume.real ([0, (h - 1) * δ] + Y k)` for all
   `1 ≤ h ≤ H` (Lemma 2).

## Main declarations

* `Papers.arxiv_2601_11490.middleGapSet`, `Papers.arxiv_2601_11490.middleGapSet_def`,
  `Papers.arxiv_2601_11490.mem_middleGapSet`,
  `Papers.arxiv_2601_11490.middleGapSet_subset_Icc`: middle-gap interval union
  `[0, 1 - ε] ∪ [2, 3 - ε]`.
* `Papers.arxiv_2601_11490.sumsetNsmul_middleGapSet_eq_Icc`,
  `Papers.arxiv_2601_11490.two_sumsetNsmul_middleGapSet_union_eq_Icc`,
  `Papers.arxiv_2601_11490.sumsetNsmul_middleGapSet_union_eq_Icc`: iterated Minkowski sumset
  collapsing lemmas.
* `Papers.arxiv_2601_11490.volume_ne_top_of_subset_Icc`,
  `Papers.arxiv_2601_11490.Icc_add_compact_ne_top`,
  `Papers.arxiv_2601_11490.measureReal_sumsetNsmul_sub_eq`: finiteness guards and Lemma 2
  measure-difference reduction.

## Source correspondence

* `Sumset_size_races_for_measurable_sets_.tex` (`arXiv:2601.11490v1`,
  Section 3):
  - Lemma 1 (`\label{races:lemma:1}`, lines 458–519): `Papers.arxiv_2601_11490.middleGapSet`,
    `Papers.arxiv_2601_11490.sumsetNsmul_middleGapSet_eq_Icc`,
    `Papers.arxiv_2601_11490.two_sumsetNsmul_middleGapSet_union_eq_Icc`,
    `Papers.arxiv_2601_11490.sumsetNsmul_middleGapSet_union_eq_Icc`.
  - Lemma 2 (`\label{races:lemma:2}`, lines 523–619):
    `Papers.arxiv_2601_11490.measureReal_sumsetNsmul_sub_eq`.

## Formalization notes

* Minor typographical slips in the Section 3 proofs of Lemmas 1 and 2 (without effect on the
  statements): lines 479–480 index `\bigcup_{r=0}^h` with dummy variable `k`; line 517 writes
  `2(X + Y)` for `2(X ∪ Y)`; line 578 writes `\bigcup_{h=2}^h` for `\bigcup_{r=2}^h`.
-/

public section

namespace Papers.arxiv_2601_11490

open scoped Function Pointwise

/-! ### Lemma 1: Middle-gap real interval set and sumset collapsing -/

/-- The middle-gap union of closed intervals `[0, 1 - ε] ∪ [2, 3 - ε]` in `ℝ`. -/
def middleGapSet (ε : ℝ) : Set ℝ :=
  Set.Icc 0 (1 - ε) ∪ Set.Icc 2 (3 - ε)

/-- Definitional unfolding of `middleGapSet`. -/
theorem middleGapSet_def (ε : ℝ) :
    middleGapSet ε = Set.Icc 0 (1 - ε) ∪ Set.Icc 2 (3 - ε) := by
  rfl

/-- Membership characterization for `middleGapSet`. -/
@[simp]
theorem mem_middleGapSet {ε x : ℝ} :
    x ∈ middleGapSet ε ↔ (0 ≤ x ∧ x ≤ 1 - ε) ∨ (2 ≤ x ∧ x ≤ 3 - ε) := by
  rfl

/-- Every element of `middleGapSet ε` lies in `[0, 3 - ε]`. -/
theorem middleGapSet_subset_Icc (ε : ℝ) : middleGapSet ε ⊆ Set.Icc 0 (3 - ε) := by
  rintro x (⟨hx0, hx1⟩ | ⟨hx2, hx3⟩)
  · exact ⟨hx0, by linarith⟩
  · exact ⟨by linarith, hx3⟩

private lemma middleGapSet_union_subset_Icc {ε : ℝ} (hε0 : 0 ≤ ε) {Y : Set ℝ}
    (hY_sub : Y ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) :
    middleGapSet ε ∪ Y ⊆ Set.Icc 0 (3 - ε) := by
  rintro x (hx | hx)
  · exact middleGapSet_subset_Icc ε hx
  · obtain ⟨hx1, hx2⟩ := hY_sub hx
    exact ⟨by linarith, by linarith⟩

private lemma sumsetNsmul_Icc_of_le_real {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    Set.sumsetNsmul k (Set.Icc a b) = Set.Icc ((k : ℝ) * a) ((k : ℝ) * b) := by
  cases k with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ m =>
    rw [Set.sumsetNsmul_Icc hab (Nat.succ_pos m), nsmul_eq_mul, nsmul_eq_mul]

private lemma sumsetNsmul_Icc_zero_real {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Set.sumsetNsmul k (Set.Icc 0 a) = Set.Icc 0 ((k : ℝ) * a) := by
  simpa using sumsetNsmul_Icc_of_le_real ha k

private lemma mono_zero_le_real {f : ℕ → ℝ} {h : ℕ} (hmono : ∀ k < h, f k ≤ f (k + 1)) :
    f 0 ≤ f h := by
  induction h with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj)).trans (hmono k (Nat.lt_succ_self k))

private lemma biUnion_Icc_real_eq_Icc (h : ℕ) (lo hi : ℕ → ℝ)
    (hmono_lo : ∀ k < h, lo k ≤ lo (k + 1)) (hmono_hi : ∀ k < h, hi k ≤ hi (k + 1))
    (hover : ∀ k < h, lo (k + 1) ≤ hi k) :
    (⋃ k ∈ Finset.range (h + 1), Set.Icc (lo k) (hi k)) = Set.Icc (lo 0) (hi h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.range_add_one]
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    rw [Set.union_comm, ih (fun k hk ↦ hmono_lo k (by omega))
        (fun k hk ↦ hmono_hi k (by omega)) (fun k hk ↦ hover k (by omega))]
    ext x; simp only [Set.mem_union, Set.mem_Icc]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (hmono_hi h (Nat.lt_succ_self h))⟩
      · exact ⟨(mono_zero_le_real hmono_lo).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x (hi h) with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨(hover h (Nat.lt_succ_self h)).trans hx.le, h2⟩

/-- For `ε ≤ 1 / 3` and every integer `h ≥ 3`, the `h`-fold Minkowski sumset of
`middleGapSet ε` equals `[0, h * (3 - ε)]`. Note: Lemma 1 assumes `0 < ε ≤ 1 / 3`, and
`ε ≤ 1 / 3` alone suffices. -/
theorem sumsetNsmul_middleGapSet_eq_Icc {ε : ℝ} (hε1 : ε ≤ 1 / 3)
    {h : ℕ} (hh : 3 ≤ h) :
    Set.sumsetNsmul h (middleGapSet ε) = Set.Icc 0 ((h : ℝ) * (3 - ε)) := by
  have h01 : 0 ≤ 1 - ε := by linarith
  have h23 : 2 ≤ 3 - ε := by linarith
  rw [middleGapSet_def, Set.sumsetNsmul_union]
  let lo : ℕ → ℝ := fun k ↦ 2 * (k : ℝ)
  let hi : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + (h : ℝ) * (1 - ε)
  have hcongr : (⋃ k ∈ Finset.range (h + 1),
        Set.sumsetNsmul (h - k) (Set.Icc 0 (1 - ε)) + Set.sumsetNsmul k (Set.Icc 2 (3 - ε))) =
      ⋃ k ∈ Finset.range (h + 1), Set.Icc (lo k) (hi k) := by
    refine Set.iUnion₂_congr fun k hk ↦ ?_
    have hk_le : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [sumsetNsmul_Icc_zero_real h01 (h - k), sumsetNsmul_Icc_of_le_real h23 k,
      Set.Icc_add_Icc (mul_nonneg (Nat.cast_nonneg _) h01)
        (mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg _))]
    simp only [lo, hi]
    congr 1 <;> [ring; (rw [Nat.cast_sub hk_le]; ring)]
  rw [hcongr, biUnion_Icc_real_eq_Icc h lo hi]
  · simp only [lo, hi, Nat.cast_zero, mul_zero]; congr 1; ring
  · intro k _; simp only [lo]; push_cast; linarith
  · intro k _; simp only [hi]; push_cast; linarith
  · intro k _
    have h3 : (3 : ℝ) ≤ h := by exact_mod_cast hh
    have h23' : (2 : ℝ) / 3 ≤ 1 - ε := by linarith
    have hprod : (2 : ℝ) ≤ (h : ℝ) * (1 - ε) := by nlinarith
    simp only [lo, hi]; push_cast; linarith

/-- For `0 < ε ≤ 1 / 3` and any nonempty subset `Y ⊆ [1 + ε, 2 - 2 * ε]`, the `2`-fold
Minkowski sumset of `middleGapSet ε ∪ Y` fills the whole interval `[0, 2 * (3 - ε)]`. -/
theorem two_sumsetNsmul_middleGapSet_union_eq_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    {Y : Set ℝ} (hY_ne : Y.Nonempty) (hY_sub : Y ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) :
    Set.sumsetNsmul 2 (middleGapSet ε ∪ Y) = Set.Icc 0 (2 * (3 - ε)) := by
  apply Set.Subset.antisymm
  · have hmono := Set.sumsetNsmul_mono 2 (middleGapSet_union_subset_Icc hε0.le hY_sub)
    rwa [sumsetNsmul_Icc_zero_real (by linarith) 2, Nat.cast_ofNat] at hmono
  · rintro z ⟨hz0, hz6⟩
    obtain ⟨y, hyY⟩ := hY_ne
    obtain ⟨hy1, hy2⟩ := hY_sub hyY
    rw [show (2 : ℕ) = 1 + 1 from rfl, Set.sumsetNsmul_succ, Set.sumsetNsmul_one, Set.mem_add]
    by_cases h1 : z ≤ 2 - 2 * ε
    · exact ⟨z / 2, Or.inl (Or.inl ⟨by linarith, by linarith⟩),
        z / 2, Or.inl (Or.inl ⟨by linarith, by linarith⟩), by ring⟩
    · by_cases h2 : z ≤ 2
      · exact ⟨z - y, Or.inl (Or.inl ⟨by linarith, by linarith⟩), y, Or.inr hyY, by ring⟩
      · by_cases h3 : z ≤ 4 - 2 * ε
        · have hz_mem : z ∈ Set.Icc 0 (1 - ε) + Set.Icc 2 (3 - ε) := by
            rw [Set.Icc_add_Icc (by linarith) (by linarith)]
            exact ⟨by linarith, by linarith⟩
          obtain ⟨u, hu, v, hv, rfl⟩ := hz_mem
          exact ⟨u, Or.inl (Or.inl hu), v, Or.inl (Or.inr hv), rfl⟩
        · by_cases h4 : z ≤ 4
          · exact ⟨z - y, Or.inl (Or.inr ⟨by linarith, by linarith⟩), y, Or.inr hyY, by ring⟩
          · exact ⟨z / 2, Or.inl (Or.inr ⟨by linarith, by linarith⟩),
              z / 2, Or.inl (Or.inr ⟨by linarith, by linarith⟩), by ring⟩

/-- Combined collapsing identity for `r ≥ 2`: for `0 < ε ≤ 1 / 3` and any nonempty
`Y ⊆ [1 + ε, 2 - 2 * ε]`, `Set.sumsetNsmul r (middleGapSet ε ∪ Y) = [0, r * (3 - ε)]`. -/
theorem sumsetNsmul_middleGapSet_union_eq_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    {Y : Set ℝ} (hY_ne : Y.Nonempty) (hY_sub : Y ⊆ Set.Icc (1 + ε) (2 - 2 * ε))
    {r : ℕ} (hr : 2 ≤ r) :
    Set.sumsetNsmul r (middleGapSet ε ∪ Y) = Set.Icc 0 ((r : ℝ) * (3 - ε)) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · simpa using two_sumsetNsmul_middleGapSet_union_eq_Icc hε0 hε1 hY_ne hY_sub
  · apply Set.Subset.antisymm
    · have hmono := Set.sumsetNsmul_mono r (middleGapSet_union_subset_Icc hε0.le hY_sub)
      rwa [sumsetNsmul_Icc_zero_real (by linarith) r] at hmono
    · rw [← sumsetNsmul_middleGapSet_eq_Icc hε1 hr3]
      exact Set.sumsetNsmul_mono r Set.subset_union_left

/-! ### Lemma 2: Measure comparison under translation and separation -/

/-- Any subset of a bounded closed real interval has finite Lebesgue measure. -/
theorem volume_ne_top_of_subset_Icc {a b : ℝ} {S : Set ℝ} (hS : S ⊆ Set.Icc a b) :
    MeasureTheory.volume S ≠ ⊤ :=
  MeasureTheory.measure_ne_top_of_subset hS (by simp [Real.volume_Icc])

/-- The Minkowski sum of a closed real interval and a compact set has finite Lebesgue measure. -/
theorem Icc_add_compact_ne_top {a b : ℝ} {K : Set ℝ} (hK : IsCompact K) :
    MeasureTheory.volume (Set.Icc a b + K) ≠ ⊤ :=
  (isCompact_Icc.add hK).measure_lt_top.ne

private lemma measureReal_vadd_real (c : ℝ) (S : Set ℝ) :
    MeasureTheory.volume.real (c +ᵥ S) = MeasureTheory.volume.real S := by
  simp [MeasureTheory.measureReal_def, MeasureTheory.measure_vadd]

private lemma add_vadd_set_comm (c : ℝ) (S T : Set ℝ) : S + (c +ᵥ T) = c +ᵥ (S + T) := by
  ext z
  simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, b, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨a + u, ⟨a, ha, u, hu, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨a, ha, u, hu, rfl⟩, rfl⟩
    exact ⟨a, ha, c + u, ⟨u, hu, rfl⟩, by ring⟩

private lemma measureReal_union_three {S₁ S₂ S₃ : Set ℝ}
    (hm₂ : MeasureTheory.NullMeasurableSet S₂ MeasureTheory.volume)
    (hm₃ : MeasureTheory.NullMeasurableSet S₃ MeasureTheory.volume)
    (hf₁ : MeasureTheory.volume S₁ ≠ ⊤)
    (hf₂ : MeasureTheory.volume S₂ ≠ ⊤)
    (hf₃ : MeasureTheory.volume S₃ ≠ ⊤)
    (hd₁₂ : Disjoint S₁ S₂) (hd₁₃ : Disjoint S₁ S₃) (hd₂₃ : Disjoint S₂ S₃) :
    MeasureTheory.volume.real (S₁ ∪ S₂ ∪ S₃) =
      MeasureTheory.volume.real S₁ + MeasureTheory.volume.real S₂ +
        MeasureTheory.volume.real S₃ := by
  have hd₁₂_₃ : Disjoint (S₁ ∪ S₂) S₃ := Disjoint.union_left hd₁₃ hd₂₃
  have hf₁₂ : MeasureTheory.volume (S₁ ∪ S₂) ≠ ⊤ :=
    MeasureTheory.measure_union_ne_top hf₁ hf₂
  rw [MeasureTheory.measureReal_union₀ hm₃ hd₁₂_₃.aedisjoint hf₁₂ hf₃,
    MeasureTheory.measureReal_union₀ hm₂ hd₁₂.aedisjoint hf₁ hf₂]

private lemma disjoint_of_lt_bound {S T : Set ℝ} {M : ℝ}
    (hS : ∀ x ∈ S, x < M) (hT : ∀ x ∈ T, M ≤ x) : Disjoint S T :=
  Set.disjoint_left.mpr fun x hxS hxT ↦ not_lt_of_ge (hT x hxT) (hS x hxS)

/-- Under `2 ≤ H`, `0 < ε < 1 / 3`, `0 < δ < ε / (H - 1)`, and `(H - 1) * δ + 3 < c`, the
sets `A j = [0, δ] ∪ (c +ᵥ (middleGapSet ε ∪ Y j))` and their `h`-fold Minkowski sumsets
(`1 ≤ h ≤ H`) are Lebesgue null-measurable with finite Lebesgue measure, and their pairwise
real-measure differences reduce to `volume.real ([0, (h - 1) * δ] + Y j) -
volume.real ([0, (h - 1) * δ] + Y k)`. -/
theorem measureReal_sumsetNsmul_sub_eq {n H : ℕ} {ε δ c : ℝ}
    (hH : 2 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ)
    (hδ1 : δ < ε / ((H : ℝ) - 1)) (hc : ((H : ℝ) - 1) * δ + 3 < c)
    (Y : Fin n → Set ℝ)
    (hY : ∀ j, (Y j).Nonempty ∧ MeasureTheory.NullMeasurableSet (Y j) MeasureTheory.volume ∧
      Y j ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) :
    let A : Fin n → Set ℝ := fun j ↦ Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε ∪ Y j))
    (∀ j, MeasureTheory.NullMeasurableSet (A j) MeasureTheory.volume ∧ (A j).Nonempty) ∧
    (∀ h, 1 ≤ h → h ≤ H → ∀ j,
      MeasureTheory.NullMeasurableSet (Set.sumsetNsmul h (A j)) MeasureTheory.volume ∧
      MeasureTheory.volume (Set.sumsetNsmul h (A j)) ≠ ⊤) ∧
    (∀ h, 1 ≤ h → h ≤ H → ∀ j k : Fin n,
      MeasureTheory.volume.real (Set.sumsetNsmul h (A j)) -
        MeasureTheory.volume.real (Set.sumsetNsmul h (A k)) =
      MeasureTheory.volume.real (Set.Icc 0 (((h : ℝ) - 1) * δ) + Y j) -
        MeasureTheory.volume.real (Set.Icc 0 (((h : ℝ) - 1) * δ) + Y k)) := by
  intro A
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hH_delta : ((H : ℝ) - 1) * δ < ε := by
    linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < (H : ℝ) - 1)).mp hδ1,
      mul_comm δ ((H : ℝ) - 1)]
  have hdelta_lt3 : δ < 3 := by
    have hdiv : ε / ((H : ℝ) - 1) ≤ ε := div_le_self hε0.le hH_ge1
    linarith
  have hc_pos : 0 < c := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (H : ℝ) - 1) hδ0.le]
  have hX_meas : MeasureTheory.NullMeasurableSet (middleGapSet ε) MeasureTheory.volume :=
    (measurableSet_Icc.union measurableSet_Icc).nullMeasurableSet
  have hXY_sub : ∀ j, middleGapSet ε ∪ Y j ⊆ Set.Icc 0 (3 - ε) := fun j ↦
    middleGapSet_union_subset_Icc hε0.le (hY j).2.2
  have hA_meas_ne : ∀ j,
      MeasureTheory.NullMeasurableSet (A j) MeasureTheory.volume ∧ (A j).Nonempty := fun j ↦
    ⟨measurableSet_Icc.nullMeasurableSet.union ((hX_meas.union (hY j).2.1).vadd c),
      ⟨0, Or.inl ⟨le_rfl, hδ0.le⟩⟩⟩
  let B₁ : ℕ → Set ℝ := fun h ↦ Set.Icc 0 ((h : ℝ) * δ)
  let B₂ : ℕ → Fin n → Set ℝ := fun h j ↦
    c +ᵥ (Set.Icc 0 (((h : ℝ) - 1) * δ) + (middleGapSet ε ∪ Y j))
  let B₃ : ℕ → Set ℝ := fun h ↦ ⋃ r ∈ Finset.Icc 2 h,
    Set.Icc ((r : ℝ) * c) ((r : ℝ) * c + (r : ℝ) * (3 - ε) + ((h - r : ℕ) : ℝ) * δ)
  have hsum_eq : ∀ h, 1 ≤ h → h ≤ H → ∀ j,
      Set.sumsetNsmul h (A j) = B₁ h ∪ B₂ h j ∪ B₃ h := by
    intro h hh1 hhH j
    change Set.sumsetNsmul h (Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε ∪ Y j))) = _
    rw [Set.sumsetNsmul_union]
    have hsplit : Finset.range (h + 1) = insert 0 (insert 1 (Finset.Icc 2 h)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit]
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    have h0 : Set.sumsetNsmul (h - 0) (Set.Icc 0 δ) +
        Set.sumsetNsmul 0 (c +ᵥ (middleGapSet ε ∪ Y j)) = B₁ h := by
      rw [Nat.sub_zero, Set.sumsetNsmul_zero, sumsetNsmul_Icc_zero_real hδ0.le h]
      simp [B₁]
    have h1 : Set.sumsetNsmul (h - 1) (Set.Icc 0 δ) +
        Set.sumsetNsmul 1 (c +ᵥ (middleGapSet ε ∪ Y j)) = B₂ h j := by
      rw [Set.sumsetNsmul_one, sumsetNsmul_Icc_zero_real hδ0.le (h - 1),
        Nat.cast_sub hh1, Nat.cast_one, add_vadd_set_comm]
    have h2 : (⋃ r ∈ Finset.Icc 2 h,
          Set.sumsetNsmul (h - r) (Set.Icc 0 δ) +
            Set.sumsetNsmul r (c +ᵥ (middleGapSet ε ∪ Y j))) = B₃ h := by
      refine Set.iUnion₂_congr fun r hr ↦ ?_
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [sumsetNsmul_Icc_zero_real hδ0.le (h - r), Set.sumsetNsmul_vadd,
        sumsetNsmul_middleGapSet_union_eq_Icc hε0 hε1.le (hY j).1 (hY j).2.2 hr2,
        nsmul_eq_mul, Set.vadd_Icc, add_zero, add_comm,
        Set.Icc_add_Icc (by linarith [mul_nonneg (Nat.cast_nonneg r) (by linarith : 0 ≤ 3 - ε)])
          (mul_nonneg (Nat.cast_nonneg _) hδ0.le),
        add_zero]
    rw [h0, h1, h2, ← Set.union_assoc]
  have hB_props : ∀ h, 1 ≤ h → h ≤ H → ∀ j,
      MeasureTheory.NullMeasurableSet (B₁ h) MeasureTheory.volume ∧
      MeasureTheory.NullMeasurableSet (B₂ h j) MeasureTheory.volume ∧
      MeasureTheory.NullMeasurableSet (B₃ h) MeasureTheory.volume ∧
      MeasureTheory.volume (B₁ h) ≠ ⊤ ∧ MeasureTheory.volume (B₂ h j) ≠ ⊤ ∧
      MeasureTheory.volume (B₃ h) ≠ ⊤ ∧ Disjoint (B₁ h) (B₂ h j) ∧
      Disjoint (B₁ h) (B₃ h) ∧ Disjoint (B₂ h j) (B₃ h) := by
    intro h hh1 hhH j
    have hh_sub_nn : 0 ≤ ((h : ℝ) - 1) * δ :=
      mul_nonneg (by linarith [(by exact_mod_cast hh1 : (1 : ℝ) ≤ h)]) hδ0.le
    have hh_le_H : (h : ℝ) ≤ H := by exact_mod_cast hhH
    have hh_delta_lt_c : (h : ℝ) * δ < c := by
      have hmul := mul_le_mul_of_nonneg_right hh_le_H hδ0.le
      linarith [show (H : ℝ) * δ = ((H : ℝ) - 1) * δ + δ by ring]
    have hB2_upper : c + ((h : ℝ) - 1) * δ + (3 - ε) < 2 * c := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (h : ℝ) - 1 ≤ H - 1) hδ0.le]
    have hB1_lt : ∀ x ∈ B₁ h, x < c := fun _ hx ↦ by linarith [hx.2]
    have hB2_ge : ∀ x ∈ B₂ h j, c ≤ x := by
      rintro _ ⟨_, ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩, rfl⟩
      dsimp only [vadd_eq_add]; linarith [(hXY_sub j hy).1]
    have hB2_lt : ∀ x ∈ B₂ h j, x < 2 * c := by
      rintro _ ⟨_, ⟨t, ⟨_, ht1⟩, y, hy, rfl⟩, rfl⟩
      dsimp only [vadd_eq_add]; linarith [(hXY_sub j hy).2]
    have hB3_ge : ∀ x ∈ B₃ h, 2 * c ≤ x := by
      intro x hx; simp only [B₃, Set.mem_iUnion, Set.mem_Icc] at hx
      obtain ⟨r, hr, hrx, _⟩ := hx
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      linarith [mul_le_mul_of_nonneg_right hr2 hc_pos.le]
    have hB3_sub : B₃ h ⊆ Set.Icc 0 ((h : ℝ) * c + (h : ℝ) * (3 - ε) + (h : ℝ) * δ) := by
      intro x hx; simp only [B₃, Set.mem_iUnion, Set.mem_Icc] at hx
      obtain ⟨r, hr, hrx0, hrx1⟩ := hx
      have hr_le : (r : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Icc.mp hr).2
      have hhr_le : ((h - r : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h r
      have hrc := mul_le_mul_of_nonneg_right hr_le hc_pos.le
      have hr3 := mul_le_mul_of_nonneg_right hr_le (by linarith : 0 ≤ 3 - ε)
      have hhd := mul_le_mul_of_nonneg_right hhr_le hδ0.le
      have h2c : 0 ≤ (r : ℝ) * c := mul_nonneg (Nat.cast_nonneg r) hc_pos.le
      exact ⟨by linarith, by linarith⟩
    refine ⟨measurableSet_Icc.nullMeasurableSet,
      (Set.Icc_add_nullMeasurableSet_real hh_sub_nn (hX_meas.union (hY j).2.1)).vadd c,
      (Finset.measurableSet_biUnion (Finset.Icc 2 h) fun _ _ ↦
        measurableSet_Icc).nullMeasurableSet,
      volume_ne_top_of_subset_Icc Set.Subset.rfl,
      volume_ne_top_of_subset_Icc (fun x hx ↦ ⟨hB2_ge x hx, (hB2_lt x hx).le⟩),
      volume_ne_top_of_subset_Icc hB3_sub, disjoint_of_lt_bound hB1_lt hB2_ge,
      disjoint_of_lt_bound (fun x hx ↦ (hB1_lt x hx).trans (by linarith)) hB3_ge,
      disjoint_of_lt_bound hB2_lt hB3_ge⟩
  refine ⟨hA_meas_ne, ?_, ?_⟩
  · intro h hh1 hhH j
    obtain ⟨hm1, hm2, hm3, hf1, hf2, hf3, _⟩ := hB_props h hh1 hhH j
    rw [hsum_eq h hh1 hhH j]
    exact ⟨(hm1.union hm2).union hm3,
      MeasureTheory.measure_union_ne_top (MeasureTheory.measure_union_ne_top hf1 hf2) hf3⟩
  · intro h hh1 hhH j k
    obtain ⟨_, hm2j, hm3j, hf1j, hf2j, hf3j, hd12j, hd13j, hd23j⟩ := hB_props h hh1 hhH j
    obtain ⟨_, hm2k, hm3k, hf1k, hf2k, hf3k, hd12k, hd13k, hd23k⟩ := hB_props h hh1 hhH k
    rw [hsum_eq h hh1 hhH j, hsum_eq h hh1 hhH k,
      measureReal_union_three hm2j hm3j hf1j hf2j hf3j hd12j hd13j hd23j,
      measureReal_union_three hm2k hm3k hf1k hf2k hf3k hd12k hd13k hd23k,
      show (MeasureTheory.volume.real (B₁ h) + MeasureTheory.volume.real (B₂ h j) +
            MeasureTheory.volume.real (B₃ h)) -
          (MeasureTheory.volume.real (B₁ h) + MeasureTheory.volume.real (B₂ h k) +
            MeasureTheory.volume.real (B₃ h)) =
          MeasureTheory.volume.real (Set.Icc 0 (((h : ℝ) - 1) * δ) + (middleGapSet ε ∪ Y j)) -
            MeasureTheory.volume.real (Set.Icc 0 (((h : ℝ) - 1) * δ) + (middleGapSet ε ∪ Y k)) by
        simp only [B₂, measureReal_vadd_real]; ring]
    let s : ℝ := ((h : ℝ) - 1) * δ
    have hs_nn : 0 ≤ s :=
      mul_nonneg (by linarith [(by exact_mod_cast hh1 : (1 : ℝ) ≤ h)]) hδ0.le
    have hs_lt : s < ε :=
      (mul_le_mul_of_nonneg_right (by linarith [(by exact_mod_cast hhH : (h : ℝ) ≤ H)])
        hδ0.le).trans_lt hH_delta
    let C₁ : Set ℝ := Set.Icc 0 (s + (1 - ε))
    let C₂ : Fin n → Set ℝ := fun i ↦ Set.Icc 0 s + Y i
    let C₃ : Set ℝ := Set.Icc 2 (s + (3 - ε))
    have hC_meas_vol : ∀ i,
        MeasureTheory.volume.real (Set.Icc 0 s + (middleGapSet ε ∪ Y i)) =
          MeasureTheory.volume.real C₁ + MeasureTheory.volume.real (C₂ i) +
            MeasureTheory.volume.real C₃ := fun i ↦ by
      have hC2_ge : ∀ x ∈ C₂ i, 1 + ε ≤ x := by
        rintro x ⟨t, ⟨ht0, _⟩, y, hy, rfl⟩; dsimp only; linarith [((hY i).2.2 hy).1]
      have hC2_lt : ∀ x ∈ C₂ i, x < 2 := by
        rintro x ⟨t, ⟨_, ht1⟩, y, hy, rfl⟩; dsimp only; linarith [((hY i).2.2 hy).2]
      rw [middleGapSet_def, Set.union_assoc, Set.union_comm (Set.Icc 2 (3 - ε)) (Y i),
        ← Set.union_assoc, Set.add_union, Set.add_union,
        Set.Icc_add_Icc hs_nn (by linarith : 0 ≤ 1 - ε),
        Set.Icc_add_Icc hs_nn (by linarith : 2 ≤ 3 - ε), zero_add, zero_add]
      exact measureReal_union_three (Set.Icc_add_nullMeasurableSet_real hs_nn (hY i).2.1)
        measurableSet_Icc.nullMeasurableSet (volume_ne_top_of_subset_Icc Set.Subset.rfl)
        (volume_ne_top_of_subset_Icc (fun x hx ↦ ⟨hC2_ge x hx, (hC2_lt x hx).le⟩))
        (volume_ne_top_of_subset_Icc Set.Subset.rfl)
        (disjoint_of_lt_bound (fun _ hx ↦ by linarith [hx.2]) hC2_ge)
        (disjoint_of_lt_bound (fun _ hx ↦ by linarith [hx.2]) fun _ hx ↦ hx.1)
        (disjoint_of_lt_bound hC2_lt fun _ hx ↦ hx.1)
    change MeasureTheory.volume.real (Set.Icc 0 s + (middleGapSet ε ∪ Y j)) -
        MeasureTheory.volume.real (Set.Icc 0 s + (middleGapSet ε ∪ Y k)) =
      MeasureTheory.volume.real (C₂ j) - MeasureTheory.volume.real (C₂ k)
    rw [hC_meas_vol j, hC_meas_vol k]; ring

end Papers.arxiv_2601_11490
