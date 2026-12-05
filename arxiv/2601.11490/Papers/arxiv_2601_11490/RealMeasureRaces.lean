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

public import Papers.arxiv_2601_11490.RealIntervalLemmas
public import Papers.arxiv_2601_11490.OpenIntervalCarving

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Real-Line Measurable Sumset-Size Races (arXiv:2601.11490v1)

This module completes the formalization of Section 3 and the real-differences problem in Section 1
of Melvyn B. Nathanson, *Sumset size races for measurable sets* (`arXiv:2601.11490v1`), realizing
arbitrary prescribed adjacent Lebesgue-measure differences `volume.real (h • A i) -
volume.real (h • A (i + 1)) = θ * m i h` under standard Lean axioms:

1. **Repaired Lemma 4 (`Papers.arxiv_2601_11490.exists_measurable_sumset_diff_formula`)**:
   Combines the translation-and-separation reduction and open-interval carving lemmas (via
   compactness of the carved sets) to build nonempty Borel-measurable subsets `A i ⊆ ℝ` with
   compact (hence Borel-measurable and finite-measure) `h`-fold sumsets realizing the exact
   upper-triangular measure-difference formula for `1 ≤ h ≤ H`.
2. **Continuous Fox–Kravitz–Zhang realization
   (`Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq`,
   `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq_general`,
   `Papers.arxiv_2601_11490.measureReal_sumsetNsmul_diff_telescope`,
   `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_pairwise_diff_eq`)**:
   Solves the upper-triangular integer difference system with strictly positive entries `ℓ i r ≥ 1`
   (ensuring `L_{i, H} > 0` even when `m = 0`), sets `ε = 1 / 6`,
   `δ = min (1 / (12 * H)) (1 / (8 * H * L_max))`, and `c = (H - 1) * δ + 4`, and rescales by
   `θ / δ` to obtain `volume.real (Set.sumsetNsmul h (A i)) -
   volume.real (Set.sumsetNsmul h (A (i + 1))) = θ * m i h`, together with the Section 1
   telescoping identity determining all pairwise differences `volume.real (h • A j) -
   volume.real (h • A k)`.
3. **Problem 2 (unlabeled in LaTeX), commensurable corollaries, and non-vacuity witness**:
   Formalizes Section 1 Problem 2 (unlabeled in LaTeX)
   (`Papers.arxiv_2601_11490.RealizesSumsetMeasureDiffs`,
   `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_def`), proves that commensurable real
   targets (`θ i h = θ₀ * m i h` on `i + 1 < n`, `1 ≤ h ≤ H`) are realizable for both positive and
   arbitrary real `θ₀`
   (`Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_of_pos_mul_int`,
   `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_of_mul_int`), and supplies a concrete
   `n = 3`, `H = 3`, `θ = Real.pi` non-vacuity witness
   (`Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq_witness`).

## Main declarations

* `Papers.arxiv_2601_11490.exists_measurable_sumset_diff_formula`: repaired Section 3 difference
  formula on compact Borel-measurable real sets.
* `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq`: main continuous
  difference-realization theorem (`2 ≤ n`, `2 ≤ H`).
* `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq_general`: unrestricted
  `n, H : ℕ` version.
* `Papers.arxiv_2601_11490.measureReal_sumsetNsmul_diff_telescope`: Section 1 telescoping
  identity expressing pairwise measure differences as sums of adjacent differences.
* `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_pairwise_diff_eq`: pairwise
  difference realization across all `j ≤ k < n` and `1 ≤ h ≤ H`.
* `Papers.arxiv_2601_11490.RealizesSumsetMeasureDiffs`,
  `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_def`: Section 1 Problem 2 (unlabeled in
  LaTeX) real-differences predicate and definitional unfolding.
* `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_of_pos_mul_int`,
  `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_of_mul_int`: commensurable real-differences
  corollaries.
* `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq_witness`: non-vacuity
  witness for `n = 3`, `H = 3`, `θ = Real.pi`, and alternating nonzero integer differences.

## Source correspondence

* `Sumset_size_races_for_measurable_sets_.tex`
  (`arXiv:2601.11490v1`):
  - Section 1 & Section 3 Theorem 5 (`\label{races:theorem:nathanson-3}`, lines 342–351 and
    893–904): `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq`,
    `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq_general`,
    `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq_witness`.
  - Section 1 pairwise-difference telescoping remark (lines 354–360):
    `Papers.arxiv_2601_11490.measureReal_sumsetNsmul_diff_telescope`,
    `Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_pairwise_diff_eq`.
  - Section 1 Problem 2 (unlabeled in LaTeX) and commensurable corollary (lines 363–380):
    `Papers.arxiv_2601_11490.RealizesSumsetMeasureDiffs`,
    `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_def`,
    `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_of_pos_mul_int`,
    `Papers.arxiv_2601_11490.realizesSumsetMeasureDiffs_of_mul_int`.
  - Section 3 Lemma 4 (`\label{races:lemma:4}`, lines 776–818):
    `Papers.arxiv_2601_11490.exists_measurable_sumset_diff_formula`.

## Formalization notes

* In `Sumset_size_races_for_measurable_sets_.tex`
  (`arXiv:2601.11490v1`, Section 3, line 798), Lemma 4 defines `A_i = [0, δ] ∪ (c + (X + Y_i))`
  using Minkowski sum `+` instead of union `∪` (and writes `A_1, ..., A_N` in line 796 for
  `A_1, ..., A_n`, while line 778 indexes `ℓ_{i, j}` only for `i = 1, ..., n - 1`). Replacing
  `X + Y_i` with `X ∪ Y_i` and indexing `ℓ` over `Fin n` repairs Lemma 4
  (`Papers.arxiv_2601_11490.exists_measurable_sumset_diff_formula`).
* In Section 3, proof of Theorem 5 (lines 895–896), applying Lemma 5 directly produces only
  nonnegative `ℓ_{i, r} ∈ ℕ_0` (which can leave `L_{i, H} = 0` when `m = 0`); shifting each
  column by `+ 1` (`Papers.arxiv_2601_11490.exists_pos_upperTriangular_diff_solution`) guarantees
  `L_{i, H} > 0`.
-/

public section

namespace Papers.arxiv_2601_11490

open scoped Pointwise

/-! ### Repaired difference-formula construction -/

private lemma isCompact_sumsetNsmul {K : Set ℝ} (hK : IsCompact K) (h : ℕ) :
    IsCompact (Set.sumsetNsmul h K) := by
  induction h with
  | zero => rw [Set.sumsetNsmul_zero]; exact isCompact_singleton
  | succ k ih => rw [Set.sumsetNsmul_succ]; exact ih.add hK

private lemma exists_measurable_sumset_diff_formula_aux
    {H n : ℕ} (hH : 2 ≤ H) (ℓ : Fin n → ℕ → ℕ)
    (hℓ : ∀ i : Fin n, 0 < ∑ j ∈ Finset.Icc 1 H, ℓ i j)
    {ε δ c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ)
    (hδH : δ < ε / ((H : ℝ) - 1))
    (hδL : ∀ i : Fin n,
      δ < (1 - 3 * ε) / (2 * (H : ℝ) * ((∑ j ∈ Finset.Icc 1 H, ℓ i j : ℕ) : ℝ)))
    (hc : ((H : ℝ) - 1) * δ + 3 < c) :
    ∃ Y : Fin n → Set ℝ,
      (∀ i, (Y i).Nonempty ∧ MeasurableSet (Y i) ∧ Y i ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) ∧
      let A : Fin n → Set ℝ := fun i ↦ Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε ∪ Y i))
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i,
        MeasurableSet (Set.sumsetNsmul h (A i)) ∧
          MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      ∀ h, 1 ≤ h → h ≤ H → ∀ i j : Fin n,
        MeasureTheory.volume.real (Set.sumsetNsmul h (A i)) -
          MeasureTheory.volume.real (Set.sumsetNsmul h (A j)) =
        δ * ∑ r ∈ Finset.Icc h H,
          ((r - h + 1 : ℕ) : ℝ) * ((ℓ j r : ℝ) - (ℓ i r : ℝ)) := by
  choose a b _ _ hYprop using fun i ↦
    exists_union_open_intervals_measureReal_sumsetNsmul hH (ℓ i) (hℓ i) hε1 hδ0 (hδL i).le
  let Y : Fin n → Set ℝ := fun i ↦ Set.Icc (1 + ε) (2 - 2 * ε) \ ⋃ j, Set.Ioo (a i j) (b i j)
  have hY_compact : ∀ i, IsCompact (Y i) := fun i ↦
    isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have hY_null : ∀ i, (Y i).Nonempty ∧ MeasureTheory.NullMeasurableSet (Y i) MeasureTheory.volume ∧
      Y i ⊆ Set.Icc (1 + ε) (2 - 2 * ε) := fun i ↦
    ⟨(hYprop i).1, (hYprop i).2.1.nullMeasurableSet, Set.sdiff_subset⟩
  obtain ⟨hA_ne, hA_sum_fin, hA_sub⟩ :=
    measureReal_sumsetNsmul_sub_eq hH hε0 hε1 hδ0 hδH hc Y hY_null
  let A : Fin n → Set ℝ := fun i ↦ Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε ∪ Y i))
  have hX_compact : IsCompact (middleGapSet ε) := by
    rw [middleGapSet_def]
    exact isCompact_Icc.union isCompact_Icc
  have hA_compact : ∀ i, IsCompact (A i) := fun i ↦
    isCompact_Icc.union ((hX_compact.union (hY_compact i)).vadd c)
  refine ⟨Y, fun i ↦ ⟨(hYprop i).1, (hYprop i).2.1, Set.sdiff_subset⟩,
    fun i ↦ ⟨(hA_compact i).measurableSet, (hA_ne i).2⟩,
    fun h hh1 hhH i ↦
      ⟨(isCompact_sumsetNsmul (hA_compact i) h).measurableSet, (hA_sum_fin h hh1 hhH i).2⟩,
    fun h hh1 hhH i j ↦ ?_⟩
  rw [hA_sub h hh1 hhH i j, (hYprop i).2.2 h hh1 hhH, (hYprop j).2.2 h hh1 hhH]
  have hsum_sub :
      (∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * (ℓ j r : ℝ)) -
        (∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * (ℓ i r : ℝ)) =
      ∑ r ∈ Finset.Icc h H, ((r - h + 1 : ℕ) : ℝ) * ((ℓ j r : ℝ) - (ℓ i r : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [← hsum_sub]
  ring

/-- For `H ≥ 2`, `n : ℕ`, positive interval counts `ℓ : Fin n → ℕ → ℕ`
(`0 < ∑ j ∈ Finset.Icc 1 H, ℓ i j`), and real parameters `0 < ε < 1 / 3`,
`0 < δ < min (ε / (H - 1)) ((1 - 3 * ε) / (2 * H * L_{i, H}))`, and `(H - 1) * δ + 3 < c`,
there exist nonempty compact measurable sets `Y i ⊆ [1 + ε, 2 - 2 * ε]` such that
`A i = [0, δ] ∪ (c +ᵥ (middleGapSet ε ∪ Y i))` and its `h`-fold Minkowski sumsets
(`1 ≤ h ≤ H`) are Borel measurable with finite Lebesgue measure and satisfy the exact adjacent
difference formula. -/
theorem exists_measurable_sumset_diff_formula
    {H n : ℕ} (hH : 2 ≤ H) (ℓ : Fin n → ℕ → ℕ)
    (hℓ : ∀ i : Fin n, 0 < ∑ j ∈ Finset.Icc 1 H, ℓ i j)
    {ε δ c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ)
    (hδH : δ < ε / ((H : ℝ) - 1))
    (hδL : ∀ i : Fin n,
      δ < (1 - 3 * ε) / (2 * (H : ℝ) * ((∑ j ∈ Finset.Icc 1 H, ℓ i j : ℕ) : ℝ)))
    (hc : ((H : ℝ) - 1) * δ + 3 < c) :
    ∃ Y : Fin n → Set ℝ,
      (∀ i, (Y i).Nonempty ∧ MeasurableSet (Y i) ∧ Y i ⊆ Set.Icc (1 + ε) (2 - 2 * ε)) ∧
      let A : Fin n → Set ℝ := fun i ↦ Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε ∪ Y i))
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i,
        MeasurableSet (Set.sumsetNsmul h (A i)) ∧
          MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
        MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, Nat.lt_of_succ_lt hi⟩)) -
          MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i + 1, hi⟩)) =
        δ * ∑ r ∈ Finset.Icc h H,
          ((r - h + 1 : ℕ) : ℝ) *
            ((ℓ ⟨i + 1, hi⟩ r : ℝ) - (ℓ ⟨i, Nat.lt_of_succ_lt hi⟩ r : ℝ)) := by
  obtain ⟨Y, hY, hA, hAs, hAd⟩ :=
    exists_measurable_sumset_diff_formula_aux hH ℓ hℓ hε0 hε1 hδ0 hδH hδL hc
  exact ⟨Y, hY, hA, hAs, fun i hi h hh1 hhH ↦ hAd h hh1 hhH ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩⟩

/-! ### Continuous realization of prescribed measure differences -/

private lemma measureReal_smul_of_pos {s : ℝ} (hs : 0 < s) (S : Set ℝ) :
    MeasureTheory.volume.real (s • S) = s * MeasureTheory.volume.real S := by
  have hvol := (MeasureTheory.volume : MeasureTheory.Measure ℝ).addHaar_smul_of_nonneg hs.le S
  rw [Module.finrank_self, pow_one] at hvol
  simp only [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]

/-- For integers `n ≥ 2` and `H ≥ 2`, any integer array `m : ℕ → ℕ → ℤ`, and any real `θ > 0`,
there exist nonempty Borel-measurable sets `A : Fin n → Set ℝ` such that each `h`-fold sumset
(`1 ≤ h ≤ H`) is Borel measurable with finite Lebesgue measure and
`volume.real (Set.sumsetNsmul h (A i)) - volume.real (Set.sumsetNsmul h (A (i + 1))) = θ * m i h`
for all `i + 1 < n` and `1 ≤ h ≤ H`. -/
theorem exists_measurable_sumset_measureReal_diff_eq
    (n H : ℕ) (hn : 2 ≤ n) (hH : 2 ≤ H) (m : ℕ → ℕ → ℤ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : Fin n → Set ℝ,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i,
        MeasurableSet (Set.sumsetNsmul h (A i)) ∧
          MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
        MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, Nat.lt_of_succ_lt hi⟩)) -
          MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i + 1, hi⟩)) = θ * (m i h : ℝ) := by
  obtain ⟨ℓ, hℓ_pos, hℓ_sol⟩ := exists_pos_upperTriangular_diff_solution n H m
  let ℓFin : Fin n → ℕ → ℕ := fun i r ↦ ℓ i.val r
  let L : Fin n → ℕ := fun i ↦ ∑ j ∈ Finset.Icc 1 H, ℓFin i j
  have hℓ_sum_pos : ∀ i : Fin n, 0 < L i := fun i ↦ by
    have h1_mem : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact lt_of_lt_of_le (hℓ_pos i.val 1) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1_mem)
  let Lmax : ℕ := Finset.univ.sup L
  have hL_le : ∀ i : Fin n, L i ≤ Lmax := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le (hℓ_sum_pos ⟨0, by omega⟩) (hL_le ⟨0, by omega⟩)
  let ε : ℝ := 1 / 6
  let δ : ℝ := min (1 / (12 * (H : ℝ))) (1 / (8 * (H : ℝ) * (Lmax : ℝ)))
  let c : ℝ := ((H : ℝ) - 1) * δ + 4
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hHm1_pos : (0 : ℝ) < (H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hLmax_r : (0 : ℝ) < (Lmax : ℝ) := by exact_mod_cast hLmax_pos
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 / 3 := by norm_num [ε]
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδH : δ < ε / ((H : ℝ) - 1) := by
    have h1 : δ ≤ 1 / (12 * (H : ℝ)) := min_le_left _ _
    have h2 : 1 / (12 * (H : ℝ)) < ε / ((H : ℝ) - 1) := by
      rw [div_lt_div_iff₀ (by positivity) hHm1_pos]
      dsimp only [ε]
      nlinarith
    exact h1.trans_lt h2
  have hδL : ∀ i : Fin n, δ < (1 - 3 * ε) / (2 * (H : ℝ) * ((L i : ℕ) : ℝ)) := fun i ↦ by
    have hLi_pos : (0 : ℝ) < (L i : ℝ) := by exact_mod_cast hℓ_sum_pos i
    have hLi_le : (L i : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hL_le i
    have h1 : δ ≤ 1 / (8 * (H : ℝ) * (Lmax : ℝ)) := min_le_right _ _
    have h2 : 1 / (8 * (H : ℝ) * (Lmax : ℝ)) <
        (1 - 3 * ε) / (2 * (H : ℝ) * ((L i : ℕ) : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      dsimp only [ε]
      nlinarith
    exact h1.trans_lt h2
  have hc : ((H : ℝ) - 1) * δ + 3 < c := by dsimp only [c]; linarith
  obtain ⟨Y, _, hA₀_meas_ne, hA₀_sum, hA₀_diff⟩ :=
    exists_measurable_sumset_diff_formula hH ℓFin hℓ_sum_pos hε0 hε1 hδ0 hδH hδL hc
  let A₀ : Fin n → Set ℝ := fun i ↦ Set.Icc 0 δ ∪ (c +ᵥ (middleGapSet ε ∪ Y i))
  let s : ℝ := θ / δ
  have hs_pos : 0 < s := div_pos hθ hδ0
  refine ⟨fun i ↦ s • A₀ i, fun i ↦ ?_, fun h hh1 hhH i ↦ ?_, fun i hi h hh1 hhH ↦ ?_⟩
  · exact ⟨(hA₀_meas_ne i).1.const_smul_of_ne_zero hs_pos.ne', (hA₀_meas_ne i).2.smul_set⟩
  · rw [← Set.smul_sumsetNsmul]
    refine ⟨(hA₀_sum h hh1 hhH i).1.const_smul_of_ne_zero hs_pos.ne', ?_⟩
    rw [(MeasureTheory.volume : MeasureTheory.Measure ℝ).addHaar_smul_of_nonneg hs_pos.le,
      Module.finrank_self, pow_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA₀_sum h hh1 hhH i).2
  · rw [← Set.smul_sumsetNsmul, ← Set.smul_sumsetNsmul,
      measureReal_smul_of_pos hs_pos, measureReal_smul_of_pos hs_pos, ← mul_sub,
      hA₀_diff i hi h hh1 hhH]
    have hcast_sol :
        ∑ r ∈ Finset.Icc h H,
          ((r - h + 1 : ℕ) : ℝ) *
            ((ℓFin ⟨i + 1, hi⟩ r : ℝ) - (ℓFin ⟨i, Nat.lt_of_succ_lt hi⟩ r : ℝ)) =
        (m i h : ℝ) := by
      have hsol_int := hℓ_sol i hi h hh1 hhH
      have hsol_real :
          ((∑ r ∈ Finset.Icc h H,
            ((r - h + 1 : ℕ) : ℤ) * ((ℓ (i + 1) r : ℤ) - (ℓ i r : ℤ)) : ℤ) : ℝ) =
          ((m i h : ℤ) : ℝ) := by
        exact_mod_cast hsol_int
      push_cast at hsol_real
      simpa [ℓFin] using hsol_real
    rw [hcast_sol]
    dsimp only [s]
    field_simp [hδ0.ne']

/-- Unrestricted `n, H : ℕ` form of
`Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq`, valid for all natural
numbers `n` and `H`. -/
theorem exists_measurable_sumset_measureReal_diff_eq_general
    (n H : ℕ) (m : ℕ → ℕ → ℤ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : Fin n → Set ℝ,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i,
        MeasurableSet (Set.sumsetNsmul h (A i)) ∧
          MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
        MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, Nat.lt_of_succ_lt hi⟩)) -
          MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i + 1, hi⟩)) = θ * (m i h : ℝ) := by
  rcases lt_or_ge n 2 with hn_lt | hn_ge
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ _ i ↦ i.elim0, fun i hi ↦ by omega⟩
    · refine ⟨fun _ ↦ {(0 : ℝ)},
        fun _ ↦ ⟨measurableSet_singleton 0, Set.singleton_nonempty 0⟩,
        fun h _ _ _ ↦ ?_, fun i hi ↦ by omega⟩
      have h0 : ∀ k : ℕ, Set.sumsetNsmul k ({0} : Set ℝ) = {0} := fun k ↦ by
        induction k with
        | zero => simp [Set.sumsetNsmul_zero]
        | succ k ih => simp [Set.sumsetNsmul_succ, ih]
      rw [h0 h]
      exact ⟨measurableSet_singleton 0, by simp⟩
  · rcases lt_or_ge H 2 with hH_lt | hH_ge
    · rcases Nat.eq_zero_or_pos H with rfl | hH_pos
      · exact ⟨fun _ ↦ {(0 : ℝ)},
          fun _ ↦ ⟨measurableSet_singleton 0, Set.singleton_nonempty 0⟩,
          fun _ hh1 hh0 ↦ by omega, fun _ _ _ hh1 hh0 ↦ by omega⟩
      · obtain ⟨A, hA_meas, hA_fin, hA_diff⟩ :=
          exists_measurable_sumset_measureReal_diff_eq n 2 hn_ge (le_refl 2) m hθ
        exact ⟨A, hA_meas, fun h hh1 hhH ↦ hA_fin h hh1 (by omega),
          fun i hi h hh1 hhH ↦ hA_diff i hi h hh1 (by omega)⟩
    · exact exists_measurable_sumset_measureReal_diff_eq n H hn_ge hH_ge m hθ

private lemma sum_Ico_sub_succ_real (g : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Finset.Ico j k, (g i - g (i + 1)) = g j - g k := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

/-- Telescoping identity for iterated sumset Lebesgue measures: for any family
`A : Fin n → Set ℝ`, multiplicity `h : ℕ`, and indices `j ≤ k < n`, the difference
`volume.real (Set.sumsetNsmul h (A j)) - volume.real (Set.sumsetNsmul h (A k))` equals the
sum of the adjacent differences over `i ∈ Finset.Ico j k`. -/
theorem measureReal_sumsetNsmul_diff_telescope
    {n : ℕ} (A : Fin n → Set ℝ) (h : ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k < n) :
    MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨j, lt_of_le_of_lt hjk hk⟩)) -
      MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨k, hk⟩)) =
    ∑ i ∈ (Finset.Ico j k).attach,
      (MeasureTheory.volume.real
          (Set.sumsetNsmul h (A ⟨i.val, lt_trans (Finset.mem_Ico.mp i.2).2 hk⟩)) -
        MeasureTheory.volume.real
          (Set.sumsetNsmul h (A ⟨i.val + 1, lt_of_le_of_lt (Finset.mem_Ico.mp i.2).2 hk⟩))) := by
  let g : ℕ → ℝ := fun i ↦
    if hi : i < n then MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, hi⟩)) else 0
  have hsum :
      (∑ i ∈ (Finset.Ico j k).attach,
        (MeasureTheory.volume.real
            (Set.sumsetNsmul h (A ⟨i.val, lt_trans (Finset.mem_Ico.mp i.2).2 hk⟩)) -
          MeasureTheory.volume.real
            (Set.sumsetNsmul h (A ⟨i.val + 1, lt_of_le_of_lt (Finset.mem_Ico.mp i.2).2 hk⟩)))) =
      ∑ i ∈ Finset.Ico j k, (g i - g (i + 1)) := by
    rw [← Finset.sum_attach (Finset.Ico j k) (fun i ↦ g i - g (i + 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.val < n := lt_trans (Finset.mem_Ico.mp i.2).2 hk
    have hi2 : i.val + 1 < n := lt_of_le_of_lt (Finset.mem_Ico.mp i.2).2 hk
    simp only [g, hi1, hi2, ↓reduceDIte]
  rw [hsum, sum_Ico_sub_succ_real g hjk]
  simp only [g, lt_of_le_of_lt hjk hk, hk, ↓reduceDIte]

/-- Pairwise Lebesgue-measure difference realization for all `j ≤ k < n` and `1 ≤ h ≤ H`:
combining `exists_measurable_sumset_measureReal_diff_eq_general` with
`measureReal_sumsetNsmul_diff_telescope`, all `n * (n - 1) / 2` differences
`volume.real (Set.sumsetNsmul h (A j)) - volume.real (Set.sumsetNsmul h (A k))` equal
`θ * ∑ i ∈ Finset.Ico j k, (m i h : ℝ)`. -/
theorem exists_measurable_sumset_measureReal_pairwise_diff_eq
    (n H : ℕ) (m : ℕ → ℕ → ℤ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : Fin n → Set ℝ,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i,
        MeasurableSet (Set.sumsetNsmul h (A i)) ∧
          MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      ∀ {j k : ℕ} (hjk : j ≤ k) (hk : k < n) h, 1 ≤ h → h ≤ H →
        MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨j, lt_of_le_of_lt hjk hk⟩)) -
          MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨k, hk⟩)) =
        θ * ∑ i ∈ Finset.Ico j k, (m i h : ℝ) := by
  obtain ⟨A, hA_meas, hA_fin, hA_diff⟩ :=
    exists_measurable_sumset_measureReal_diff_eq_general n H m hθ
  refine ⟨A, hA_meas, hA_fin, fun {j k} hjk hk h hh1 hhH ↦ ?_⟩
  rw [measureReal_sumsetNsmul_diff_telescope A h hjk hk]
  have hterm :
      (∑ i ∈ (Finset.Ico j k).attach,
        (MeasureTheory.volume.real
            (Set.sumsetNsmul h (A ⟨i.val, lt_trans (Finset.mem_Ico.mp i.2).2 hk⟩)) -
          MeasureTheory.volume.real
            (Set.sumsetNsmul h (A ⟨i.val + 1, lt_of_le_of_lt (Finset.mem_Ico.mp i.2).2 hk⟩)))) =
      ∑ i ∈ (Finset.Ico j k).attach, θ * (m i.val h : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val + 1 < n := lt_of_le_of_lt (Finset.mem_Ico.mp i.2).2 hk
    exact hA_diff i.val hi h hh1 hhH
  rw [hterm, Finset.sum_attach (Finset.Ico j k) (fun i ↦ θ * (m i h : ℝ)), ← Finset.mul_sum]

/-! ### Problem 2 (unlabeled in LaTeX), commensurable corollaries, and witness -/

/-- Realizability predicate for the real-differences sumset-measure problem: there exist nonempty
Borel-measurable subsets `A : Fin n → Set ℝ` whose `h`-fold sumsets (`1 ≤ h ≤ H`) are Borel
measurable with finite Lebesgue measure and adjacent differences
`volume.real (h • A i) - volume.real (h • A (i + 1)) = θ i h`. -/
def RealizesSumsetMeasureDiffs (n H : ℕ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∃ A : Fin n → Set ℝ,
    (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
    (∀ h, 1 ≤ h → h ≤ H → ∀ i,
      MeasurableSet (Set.sumsetNsmul h (A i)) ∧
        MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
    ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
      MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, Nat.lt_of_succ_lt hi⟩)) -
        MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i + 1, hi⟩)) = θ i h

/-- Definitional unfolding of `Papers.arxiv_2601_11490.RealizesSumsetMeasureDiffs`. -/
theorem realizesSumsetMeasureDiffs_def (n H : ℕ) (θ : ℕ → ℕ → ℝ) :
    RealizesSumsetMeasureDiffs n H θ ↔
      ∃ A : Fin n → Set ℝ,
        (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
        (∀ h, 1 ≤ h → h ≤ H → ∀ i,
          MeasurableSet (Set.sumsetNsmul h (A i)) ∧
            MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
        ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
          MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i, Nat.lt_of_succ_lt hi⟩)) -
            MeasureTheory.volume.real (Set.sumsetNsmul h (A ⟨i + 1, hi⟩)) = θ i h := by
  rfl

/-- Commensurable real differences with a positive scale factor `θ₀ > 0` are realizable for all
`n, H : ℕ`. -/
theorem realizesSumsetMeasureDiffs_of_pos_mul_int {n H : ℕ} {θ : ℕ → ℕ → ℝ}
    (hθ : ∃ θ₀ > 0, ∃ m : ℕ → ℕ → ℤ,
      ∀ i, i + 1 < n → ∀ h, 1 ≤ h → h ≤ H → θ i h = θ₀ * (m i h : ℝ)) :
    RealizesSumsetMeasureDiffs n H θ := by
  obtain ⟨θ₀, hθ₀, m, hm⟩ := hθ
  obtain ⟨A, hA_meas, hA_fin, hA_diff⟩ :=
    exists_measurable_sumset_measureReal_diff_eq_general n H m hθ₀
  refine ⟨A, hA_meas, hA_fin, fun i hi h hh1 hhH ↦ ?_⟩
  rw [hA_diff i hi h hh1 hhH, hm i hi h hh1 hhH]

/-- Commensurable real differences with an arbitrary real scale factor `θ₀ : ℝ` (positive, zero,
or negative) are realizable for all `n, H : ℕ`. -/
theorem realizesSumsetMeasureDiffs_of_mul_int {n H : ℕ} {θ : ℕ → ℕ → ℝ}
    (hθ : ∃ θ₀ : ℝ, ∃ m : ℕ → ℕ → ℤ,
      ∀ i, i + 1 < n → ∀ h, 1 ≤ h → h ≤ H → θ i h = θ₀ * (m i h : ℝ)) :
    RealizesSumsetMeasureDiffs n H θ := by
  obtain ⟨θ₀, m, hm⟩ := hθ
  rcases lt_trichotomy θ₀ 0 with hneg | rfl | hpos
  · refine realizesSumsetMeasureDiffs_of_pos_mul_int ⟨-θ₀, neg_pos.mpr hneg, fun i h ↦ -m i h, ?_⟩
    intro i hi h hh1 hhH
    rw [hm i hi h hh1 hhH]
    push_cast
    ring
  · refine realizesSumsetMeasureDiffs_of_pos_mul_int ⟨1, zero_lt_one, fun _ _ ↦ 0, ?_⟩
    intro i hi h hh1 hhH
    simp [hm i hi h hh1 hhH]
  · exact realizesSumsetMeasureDiffs_of_pos_mul_int ⟨θ₀, hpos, m, hm⟩

/-- Concrete non-vacuity witness instantiating
`Papers.arxiv_2601_11490.exists_measurable_sumset_measureReal_diff_eq` for `n = 3`, `H = 3`,
`θ = Real.pi`, and alternating nonzero integer differences. -/
theorem exists_measurable_sumset_measureReal_diff_eq_witness :
    ∃ A : Fin 3 → Set ℝ,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ 3 → ∀ i,
        MeasurableSet (Set.sumsetNsmul h (A i)) ∧
          MeasureTheory.volume (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      MeasureTheory.volume.real (Set.sumsetNsmul 1 (A 0)) -
        MeasureTheory.volume.real (Set.sumsetNsmul 1 (A 1)) = Real.pi * 1 ∧
      MeasureTheory.volume.real (Set.sumsetNsmul 2 (A 0)) -
        MeasureTheory.volume.real (Set.sumsetNsmul 2 (A 1)) = Real.pi * (-2) ∧
      MeasureTheory.volume.real (Set.sumsetNsmul 3 (A 0)) -
        MeasureTheory.volume.real (Set.sumsetNsmul 3 (A 1)) = Real.pi * 3 ∧
      MeasureTheory.volume.real (Set.sumsetNsmul 1 (A 1)) -
        MeasureTheory.volume.real (Set.sumsetNsmul 1 (A 2)) = Real.pi * (-1) ∧
      MeasureTheory.volume.real (Set.sumsetNsmul 2 (A 1)) -
        MeasureTheory.volume.real (Set.sumsetNsmul 2 (A 2)) = Real.pi * 2 ∧
      MeasureTheory.volume.real (Set.sumsetNsmul 3 (A 1)) -
        MeasureTheory.volume.real (Set.sumsetNsmul 3 (A 2)) = Real.pi * (-3) := by
  let m : ℕ → ℕ → ℤ := fun i h ↦
    if i = 0 then (if h = 1 then 1 else if h = 2 then -2 else 3)
    else (if h = 1 then -1 else if h = 2 then 2 else -3)
  obtain ⟨A, hA_meas, hA_fin, hA_diff⟩ :=
    exists_measurable_sumset_measureReal_diff_eq 3 3 (by decide) (by decide) m Real.pi_pos
  refine ⟨A, hA_meas, hA_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [m] using hA_diff 0 (by decide) 1 (by decide) (by decide)
  · simpa [m] using hA_diff 0 (by decide) 2 (by decide) (by decide)
  · simpa [m] using hA_diff 0 (by decide) 3 (by decide) (by decide)
  · simpa [m] using hA_diff 1 (by decide) 1 (by decide) (by decide)
  · simpa [m] using hA_diff 1 (by decide) 2 (by decide) (by decide)
  · simpa [m] using hA_diff 1 (by decide) 3 (by decide) (by decide)

end Papers.arxiv_2601_11490
