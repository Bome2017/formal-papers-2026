module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_26219.Defs

/-!
# Retrospective Orthogonal Design: Probability Scale, Selection, and Lattice Completion

This module formalizes Steps 2, 3, 4, and 6 of the Retrospective Orthogonal Design (ROD)
pipeline from Lawrence V. Fulton, Christopher P. Fulton, Arvind Sharma, and Aleksandar Tomić,
*Retrospective Orthogonal Design: Response-Surface Reconstruction from Observational Data*
(`arXiv:2607.26219v1`) under standard Lean axioms:

* **Step 2 (Probability-scale mapping)**: unweighted and weighted mid-rank empirical CDFs
  (`midRankEmpiricalCdf`, `weightedMidRankEmpiricalCdf`), bridge to
  `ProbabilityTheory.empiricalCdfOfFintype`, strict `(0, 1)` and `(-a, a)` containment, tie
  invariance, and strict sample monotonicity.
* **Steps 3–4 (Grid, admissibility, and validation selection)**: reference grid (`gridPoint`),
  deterministic nearest level (`nearestGridLevel`), exact filtered contrast count
  (`card_nonInterceptContrast_filter_interactionOrder_le`), Gram rank admissibility
  (`IsRankAdmissible`), and validation selection (`selectValidationCandidate`).
* **Step 6 (Lattice completion rules)**: global main-effects WLS via `completeLattice`
  (`globalMainEffectsWlsSurface`, `globalMainEffectsWlsCompletion`,
  `globalWlsCompletionMatrix`), inverse-distance weighting (`idwCompletion`), and 2D columnwise
  linear interpolation (`columnwiseLinearCompletion`), with matrix forms, exact recovery, and
  convexity bounds.

## Source correspondence

* `arXiv:2607.26219v1`, Section 2 (`\label{sec-meth}`, Steps 2–6), Section 4.1, and Section 5.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_26219

/-! ### Step 2: Mid-Rank and Weighted Mid-Rank Empirical CDF -/

section MidRankEmpiricalCdf

private theorem midRankInd_mono (a : ℝ) :
    Monotone fun t : ℝ ↦ (if a < t then (1 : ℝ) else if a = t then 1 / 2 else 0) := by
  intro t₁ t₂ ht; dsimp only; rcases lt_trichotomy a t₁ with h1 | rfl | h1
  · simp [h1, h1.trans_le ht]
  · rcases eq_or_lt_of_le ht with rfl | hlt; · simp
    · simp [hlt]; norm_num
  · simp only [h1.not_gt, h1.ne', ↓reduceIte]; split_ifs <;> norm_num

private theorem midRankInd_mem (a t : ℝ) :
    (0 : ℝ) ≤ (if a < t then 1 else if a = t then 1 / 2 else 0) ∧
      (if a < t then (1 : ℝ) else if a = t then 1 / 2 else 0) ≤ 1 := by
  split_ifs <;> constructor <;> norm_num

/-- Unweighted mid-rank empirical CDF:
`|\iota|^{-1} \sum_i (\mathbf{1}_{x_i < t} + \tfrac{1}{2}\mathbf{1}_{x_i = t})`. -/
noncomputable def midRankEmpiricalCdf {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (t : ℝ) : ℝ := ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
  ∑ i : ι, (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0)

theorem midRankEmpiricalCdf_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    midRankEmpiricalCdf x = fun t ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
      ∑ i : ι, (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0) := by rfl

@[simp, grind =] theorem midRankEmpiricalCdf_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (t : ℝ) : midRankEmpiricalCdf x t = ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
      ∑ i : ι, (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0) := by rfl

/-- Bridge to `ProbabilityTheory.empiricalCdfOfFintype`: `midRankEmpiricalCdf` subtracts half
the tie mass at `t`. -/
theorem midRankEmpiricalCdf_eq_empiricalCdfOfFintype_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (t : ℝ) : midRankEmpiricalCdf x t = ProbabilityTheory.empiricalCdfOfFintype x t -
      (1 / 2 : ℝ) * (((Fintype.card ι : ℕ) : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : ι ↦ x i = t).card : ℝ)) := by
  classical
  rw [midRankEmpiricalCdf_apply, ProbabilityTheory.empiricalCdfOfFintype_apply]
  have hcard : ((Finset.univ.filter fun i : ι ↦ x i = t).card : ℝ) =
      ∑ i : ι, (if x i = t then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum : (∑ i : ι, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) =
      (∑ i : ι, (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0)) +
        (1 / 2 : ℝ) * ((Finset.univ.filter fun i : ι ↦ x i = t).card : ℝ) := by
    rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (x i) t with hlt | heq | hgt
    · simp [hlt, hlt.ne, hlt.le]
    · simp [heq]; norm_num
    · simp [hgt.not_gt, hgt.ne', not_le.mpr hgt]
  rw [hsum]; ring

/-- Outside `Set.range x`, `midRankEmpiricalCdf` coincides with `empiricalCdfOfFintype`. -/
theorem midRankEmpiricalCdf_eq_empiricalCdfOfFintype_of_notMem {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → ℝ) {t : ℝ} (ht : t ∉ Set.range x) :
    midRankEmpiricalCdf x t = ProbabilityTheory.empiricalCdfOfFintype x t := by
  rw [midRankEmpiricalCdf_eq_empiricalCdfOfFintype_sub,
    Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ ht ⟨i, hi⟩]; simp

/-- `midRankEmpiricalCdf x` is monotone nondecreasing on `ℝ`. -/
theorem monotone_midRankEmpiricalCdf {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Monotone (midRankEmpiricalCdf x) := fun _ _ ht ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ midRankInd_mono (x i) ht) (by positivity)

/-- At every observed sample value `x i`, `midRankEmpiricalCdf x (x i) ∈ (0, 1)`. -/
theorem midRankEmpiricalCdf_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (i : ι) :
    midRankEmpiricalCdf x (x i) ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f : ι → ℝ := fun j ↦ if x j < x i then 1 else if x j = x i then 1 / 2 else 0
  have hfi : f i = 1 / 2 := by simp [f]
  have hpos : 0 < ∑ j : ι, f j := lt_of_lt_of_le (show (0 : ℝ) < f i by rw [hfi]; norm_num)
    (Finset.single_le_sum (fun j _ ↦ (midRankInd_mem (x j) (x i)).1) (Finset.mem_univ i))
  have hlt : ∑ j : ι, f j < (Fintype.card ι : ℝ) := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have her : ∑ j ∈ Finset.univ.erase i, f j ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ (midRankInd_mem (x j) (x i)).2).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
    have hc : ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 = (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Fintype.card_pos (α := ι))
    linarith
  rw [Set.mem_Ioo, midRankEmpiricalCdf_apply, ← div_eq_inv_mul, div_pos_iff_of_pos_right hcard,
    div_lt_one hcard]; exact ⟨hpos, hlt⟩

/-- Strictly larger sample points receive strictly larger mid-rank ECDF values. -/
theorem midRankEmpiricalCdf_strictMono_sample {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) {i j : ι} (hij : x i < x j) :
    midRankEmpiricalCdf x (x i) < midRankEmpiricalCdf x (x j) := by
  rw [midRankEmpiricalCdf_apply, midRankEmpiricalCdf_apply]
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun h _ ↦ midRankInd_mono (x h) hij.le)
    ⟨i, Finset.mem_univ i, by simp [hij]; norm_num⟩)
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- Tied sample values receive identical mid-rank ECDF values. -/
theorem midRankEmpiricalCdf_eq_of_eq {ι : Type*} [Fintype ι] (x : ι → ℝ)
    {i j : ι} (hij : x i = x j) : midRankEmpiricalCdf x (x i) = midRankEmpiricalCdf x (x j) := by
  rw [hij]

/-- Under `a > 0`, `probScaleMap a` maps every mid-rank ECDF sample value into `(-a, a)`. -/
theorem probScaleMap_midRankEmpiricalCdf_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) (x : ι → ℝ) (i : ι) :
    probScaleMap a (midRankEmpiricalCdf x (x i)) ∈ Set.Ioo (-a) a :=
  probScaleMap_mem_Ioo ha (midRankEmpiricalCdf_mem_Ioo x i)

/-- Survey-weighted mid-rank empirical CDF using weights `s`:
`(\sum_i s_i (\mathbf{1}_{x_i < t} + \tfrac{1}{2}\mathbf{1}_{x_i = t})) / \sum_i s_i`. -/
noncomputable def weightedMidRankEmpiricalCdf {ι : Type*} [Fintype ι] (s x : ι → ℝ)
    (t : ℝ) : ℝ :=
  (∑ i : ι, s i * (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0)) / ∑ i : ι, s i

theorem weightedMidRankEmpiricalCdf_def {ι : Type*} [Fintype ι] (s x : ι → ℝ) :
    weightedMidRankEmpiricalCdf s x = fun t ↦ (∑ i : ι, s i *
      (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0)) / ∑ i : ι, s i := by rfl

@[simp, grind =] theorem weightedMidRankEmpiricalCdf_apply {ι : Type*} [Fintype ι]
    (s x : ι → ℝ) (t : ℝ) : weightedMidRankEmpiricalCdf s x t = (∑ i : ι, s i *
      (if x i < t then (1 : ℝ) else if x i = t then 1 / 2 else 0)) / ∑ i : ι, s i := by rfl

/-- Under unit weights `s = 1`, `weightedMidRankEmpiricalCdf` reduces to `midRankEmpiricalCdf`. -/
theorem weightedMidRankEmpiricalCdf_const_one {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (t : ℝ) :
    weightedMidRankEmpiricalCdf (fun _ ↦ (1 : ℝ)) x t = midRankEmpiricalCdf x t := by
  simp [weightedMidRankEmpiricalCdf_apply, midRankEmpiricalCdf_apply, div_eq_inv_mul]

/-- Under nonnegative weights, `weightedMidRankEmpiricalCdf s x` is monotone nondecreasing. -/
theorem monotone_weightedMidRankEmpiricalCdf {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (x : ι → ℝ) : Monotone (weightedMidRankEmpiricalCdf s x) := fun _ _ ht ↦
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (midRankInd_mono (x i) ht) (hs i))
    (Finset.sum_nonneg fun i _ ↦ hs i)

/-- Under strictly positive weights on a nonempty sample, every observed value maps strictly into
`(0, 1)`. -/
theorem weightedMidRankEmpiricalCdf_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι] {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) (x : ι → ℝ) (i : ι) :
    weightedMidRankEmpiricalCdf s x (x i) ∈ Set.Ioo (0 : ℝ) 1 := by
  let f : ι → ℝ := fun j ↦ if x j < x i then 1 else if x j = x i then 1 / 2 else 0
  have hfi : f i = 1 / 2 := by simp [f]
  have hden : 0 < ∑ j : ι, s j := Finset.sum_pos (fun j _ ↦ hs j) Finset.univ_nonempty
  have hpos : 0 < ∑ j : ι, s j * f j :=
    (show 0 < s i * f i by rw [hfi]; linarith [hs i]).trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hs j).le (midRankInd_mem (x j) (x i)).1)
        (Finset.mem_univ i))
  have hrem : 0 < ∑ j : ι, s j * (1 - f j) :=
    (show 0 < s i * (1 - f i) by rw [hfi]; nlinarith [hs i]).trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hs j).le
        (sub_nonneg.mpr (midRankInd_mem (x j) (x i)).2)) (Finset.mem_univ i))
  have hdiff : (∑ j : ι, s j) - (∑ j : ι, s j * f j) = ∑ j : ι, s j * (1 - f j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Set.mem_Ioo, weightedMidRankEmpiricalCdf_apply, div_pos_iff_of_pos_right hden,
    div_lt_one hden]; exact ⟨hpos, by linarith⟩

/-- Strictly larger sample points receive strictly larger weighted mid-rank ECDF values. -/
theorem weightedMidRankEmpiricalCdf_strictMono_sample {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) (x : ι → ℝ) {i j : ι} (hij : x i < x j) :
    weightedMidRankEmpiricalCdf s x (x i) < weightedMidRankEmpiricalCdf s x (x j) := by
  have : Nonempty ι := ⟨i⟩
  rw [weightedMidRankEmpiricalCdf_apply, weightedMidRankEmpiricalCdf_apply]
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum
    (fun h _ ↦ mul_le_mul_of_nonneg_left (midRankInd_mono (x h) hij.le) (hs h).le)
    ⟨i, Finset.mem_univ i, by simp only [lt_self_iff_false, ↓reduceIte, hij]; nlinarith [hs i]⟩)
    (Finset.sum_pos (fun h _ ↦ hs h) Finset.univ_nonempty)

/-- Tied sample values receive identical weighted mid-rank ECDF values. -/
theorem weightedMidRankEmpiricalCdf_eq_of_eq {ι : Type*} [Fintype ι] (s x : ι → ℝ) {i j : ι}
    (hij : x i = x j) :
    weightedMidRankEmpiricalCdf s x (x i) = weightedMidRankEmpiricalCdf s x (x j) := by rw [hij]

/-- Under `a > 0` and strictly positive weights `s`, `probScaleMap a` maps every weighted
mid-rank ECDF sample value into `(-a, a)`. -/
theorem probScaleMap_weightedMidRankEmpiricalCdf_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : ι → ℝ) (i : ι) :
    probScaleMap a (weightedMidRankEmpiricalCdf s x (x i)) ∈ Set.Ioo (-a) a :=
  probScaleMap_mem_Ioo ha (weightedMidRankEmpiricalCdf_mem_Ioo hs x i)

end MidRankEmpiricalCdf

/-! ### Steps 3–4: Reference Grid, Nearest Level, Filtered Count, Rank Admissibility, Selector -/

section GridAndSelection

/-- Equally spaced reference-grid coordinate on `[-a, a]` at level `ℓ : Fin L`. -/
noncomputable def gridPoint (a : ℝ) (L : ℕ) (ℓ : Fin L) : ℝ :=
  if L ≤ 1 then 0 else -a + (2 * a / ((L : ℝ) - 1)) * (ℓ : ℝ)

theorem gridPoint_def (a : ℝ) (L : ℕ) : gridPoint a L =
    fun ℓ : Fin L ↦ if L ≤ 1 then 0 else -a + (2 * a / ((L : ℝ) - 1)) * (ℓ : ℝ) := by rfl

theorem gridPoint_apply (a : ℝ) (L : ℕ) (ℓ : Fin L) :
    gridPoint a L ℓ = if L ≤ 1 then 0 else -a + (2 * a / ((L : ℝ) - 1)) * (ℓ : ℝ) := by rfl

/-- For `a > 0` and `2 ≤ L`, reference-grid coordinates are strictly increasing. -/
theorem gridPoint_strictMono {a : ℝ} {L : ℕ} (ha : 0 < a) (hL : 2 ≤ L) :
    StrictMono (gridPoint a L) := by
  intro ℓ₁ ℓ₂ hlt
  have hstep : 0 < 2 * a / ((L : ℝ) - 1) :=
    div_pos (by linarith) (sub_pos.mpr (by exact_mod_cast (by omega : 1 < L)))
  have hcast : (ℓ₁ : ℝ) < (ℓ₂ : ℝ) := by exact_mod_cast hlt
  rw [gridPoint_apply, gridPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; nlinarith

/-- For `a ≥ 0`, every reference-grid coordinate belongs to `[-a, a]`. -/
theorem gridPoint_mem_Icc {a : ℝ} (ha : 0 ≤ a) {L : ℕ} (ℓ : Fin L) :
    gridPoint a L ℓ ∈ Set.Icc (-a) a := by
  by_cases hL : L ≤ 1; · simp [gridPoint_apply, hL, ha]
  · have hden : (0 : ℝ) < (L : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
    have hℓ1 : (ℓ : ℝ) ≤ (L : ℝ) - 1 := by
      have hc : ((ℓ : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt ℓ.isLt)
      rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hc
    have hstep : 0 ≤ 2 * a / ((L : ℝ) - 1) := div_nonneg (by linarith) hden.le
    rw [gridPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hL), Set.mem_Icc]
    have hmul := mul_le_mul_of_nonneg_left hℓ1 hstep; rw [div_mul_cancel₀ _ hden.ne'] at hmul
    exact ⟨by nlinarith, by linarith⟩

@[simp, grind =] theorem gridPoint_zero (a : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    gridPoint a L ⟨0, by omega⟩ = -a := by
  rw [gridPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp

@[simp, grind =] theorem gridPoint_last (a : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    gridPoint a L ⟨L - 1, by omega⟩ = a := by
  have hden : (L : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))).ne'
  rw [gridPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  simp only [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; rw [div_mul_cancel₀ _ hden]; ring

theorem gridPoint_eq_probScaleMap (a : ℝ) {L : ℕ} (hL : 2 ≤ L) (ℓ : Fin L) :
    gridPoint a L ℓ = probScaleMap a ((ℓ : ℝ) / ((L : ℝ) - 1)) := by
  rw [gridPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), probScaleMap_def]; ring

private noncomputable def nearestGridDistMin (a : ℝ) {L : ℕ} (hL : 1 ≤ L) (z : ℝ) : ℝ :=
  (Finset.univ.image fun ℓ : Fin L ↦ |z - gridPoint a L ℓ|).min'
    (Finset.image_nonempty.mpr ⟨⟨0, hL⟩, Finset.mem_univ _⟩)

private theorem exists_nearestGridLevel (a : ℝ) {L : ℕ} (hL : 1 ≤ L) (z : ℝ) :
    ∃ n : ℕ, ∃ hn : n < L, |z - gridPoint a L ⟨n, hn⟩| = nearestGridDistMin a hL z := by
  rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image fun ℓ : Fin L ↦
    |z - gridPoint a L ℓ|) (Finset.image_nonempty.mpr ⟨⟨0, hL⟩, Finset.mem_univ _⟩)) with
    ⟨ℓ, _, hℓ⟩; exact ⟨ℓ.val, ℓ.isLt, hℓ⟩

/-- Deterministic nearest grid-point level on `Fin L`, breaking ties toward the smallest index. -/
noncomputable def nearestGridLevel (a : ℝ) {L : ℕ} (hL : 1 ≤ L) (z : ℝ) : Fin L := by
  classical
  have ex := exists_nearestGridLevel a hL z; exact ⟨Nat.find ex, (Nat.find_spec ex).choose⟩

theorem nearestGridLevel_min_dist (a : ℝ) {L : ℕ} (hL : 1 ≤ L) (z : ℝ) (ℓ : Fin L) :
    |z - gridPoint a L (nearestGridLevel a hL z)| ≤ |z - gridPoint a L ℓ| := by
  classical
  have hspec := (Nat.find_spec (exists_nearestGridLevel a hL z)).choose_spec
  change |z - gridPoint a L ⟨Nat.find _, _⟩| ≤ _; rw [hspec]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))

theorem nearestGridLevel_le_of_dist_eq (a : ℝ) {L : ℕ} (hL : 1 ≤ L) (z : ℝ) {ℓ : Fin L}
    (hle : |z - gridPoint a L ℓ| ≤ |z - gridPoint a L (nearestGridLevel a hL z)|) :
    (nearestGridLevel a hL z : ℕ) ≤ (ℓ : ℕ) := by
  classical
  have hspec := (Nat.find_spec (exists_nearestGridLevel a hL z)).choose_spec
  change |z - gridPoint a L ⟨Nat.find _, _⟩| = nearestGridDistMin a hL z at hspec
  exact Nat.find_min' (exists_nearestGridLevel a hL z)
    ⟨ℓ.isLt, (le_antisymm hle (nearestGridLevel_min_dist a hL z ℓ)).trans hspec⟩

theorem nearestGridLevel_gridPoint {a : ℝ} (ha : 0 < a) {L : ℕ} (hL : 1 ≤ L) (ℓ : Fin L) :
    nearestGridLevel a hL (gridPoint a L ℓ) = ℓ := by
  have h0 := nearestGridLevel_min_dist a hL (gridPoint a L ℓ) ℓ; rw [sub_self, abs_zero] at h0
  have heq : gridPoint a L (nearestGridLevel a hL (gridPoint a L ℓ)) = gridPoint a L ℓ := by
    linarith [sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))]
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2; · exact Subsingleton.elim _ _
  · exact (gridPoint_strictMono ha hL2).injective heq

private def activeFiberEquiv {k L : ℕ} (hL : 1 ≤ L) (S : Finset (Fin k)) :
    {m : Fin k → Fin L // activeFactors m = S} ≃ (↥S → NonZeroLevel L) where
  toFun m i := ⟨m.1 i.1, (mem_activeFactors m.1 i.1).mp (by rw [m.2]; exact i.2)⟩
  invFun f := ⟨fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).1 else ⟨0, hL⟩, by
    ext i; rw [mem_activeFactors]; by_cases hi : i ∈ S <;> simp [hi, (fun h ↦ (f h).2)]⟩
  left_inv m := by
    ext i; by_cases hi : i ∈ S; · simp [hi]
    · simp only [hi, ↓reduceDIte]
      exact (by by_contra hne; exact hi (m.2 ▸ (mem_activeFactors m.1 i).mpr hne) :
        (m.1 i).val = 0).symm
  right_inv f := by ext ⟨i, hi⟩; simp [hi]

private theorem card_contrast_order_eq (k L j : ℕ) (hL : 1 ≤ L) :
    (Finset.univ.filter fun m : Fin k → Fin L ↦ interactionOrder m = j).card =
      Nat.choose k j * (L - 1) ^ j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun m : Fin k → Fin L ↦ interactionOrder m = j)
    (t := (Finset.univ : Finset (Fin k)).powersetCard j) (f := activeFactors) fun m hm ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm
      rw [Finset.mem_coe, Finset.mem_powersetCard, ← interactionOrder_def, hm]
      exact ⟨Finset.subset_univ _, rfl⟩]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      ({m ∈ Finset.univ.filter (fun m : Fin k → Fin L ↦ interactionOrder m = j) |
        activeFactors m = S}).card = (L - 1) ^ j := by
    intro S hS; have hSc : S.card = j := (Finset.mem_powersetCard.mp hS).2
    rw [show ({m ∈ Finset.univ.filter (fun m : Fin k → Fin L ↦ interactionOrder m = j) |
          activeFactors m = S}) = Finset.univ.filter fun m : Fin k → Fin L ↦
          activeFactors m = S by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [interactionOrder_def, h, hSc], h⟩⟩,
      ← Fintype.card_coe, Fintype.card_congr (Equiv.subtypeEquivRight fun m ↦ by simp :
        {m : Fin k → Fin L // m ∈ Finset.univ.filter fun m ↦ activeFactors m = S} ≃
          {m : Fin k → Fin L // activeFactors m = S}),
      Fintype.card_congr (activeFiberEquiv hL S), Fintype.card_fun, card_nonZeroLevel,
      Fintype.card_coe, hSc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact cardinality of nonintercept contrasts with interaction order at most `r` equals
`retainedContrastCount k L (min r k)` for `1 ≤ L`. -/
theorem card_nonInterceptContrast_filter_interactionOrder_le (k L r : ℕ) (hL : 1 ≤ L) :
    Fintype.card {m : NonInterceptContrast k L // interactionOrder m.1 ≤ r} =
      retainedContrastCount k L (min r k) := by
  classical
  let heqv : {m : NonInterceptContrast k L // interactionOrder m.1 ≤ r} ≃
      {m : Fin k → Fin L // 1 ≤ interactionOrder m ∧ interactionOrder m ≤ min r k} :=
    { toFun := fun m ↦ ⟨m.1.1, one_le_interactionOrder m.1,
        le_min m.2 (interactionOrder_le k L m.1.1)⟩
      invFun := fun m ↦ ⟨⟨m.1, by
        have h1 := m.2.1; rw [interactionOrder_def, Finset.one_le_card] at h1
        rcases h1 with ⟨i, hi⟩; exact ⟨i, (mem_activeFactors m.1 i).mp hi⟩⟩,
        m.2.2.trans (min_le_left r k)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_subtype, retainedContrastCount_def,
    Finset.card_eq_sum_card_fiberwise (f := interactionOrder (k := k) (L := L))
      (t := Finset.Icc 1 (min r k)) fun m hm ↦ by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_Icc,
          Set.mem_Icc, Set.mem_ofPred_eq] at hm ⊢; exact hm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_icc := Finset.mem_Icc.mp hj
  rw [show ({m ∈ Finset.univ.filter (fun m : Fin k → Fin L ↦
      1 ≤ interactionOrder m ∧ interactionOrder m ≤ min r k) | interactionOrder m = j}) =
      Finset.univ.filter fun m : Fin k → Fin L ↦ interactionOrder m = j by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hj_icc.1, h ▸ hj_icc.2⟩, h⟩⟩,
    card_contrast_order_eq k L j hL]

/-- Corollary of `card_nonInterceptContrast_filter_interactionOrder_le` when `r ≤ k`. -/
theorem card_nonInterceptContrast_filter_interactionOrder_le_of_le (k L r : ℕ)
    (hL : 1 ≤ L) (hr : r ≤ k) : Fintype.card
      {m : NonInterceptContrast k L // interactionOrder m.1 ≤ r} =
      retainedContrastCount k L r := by
  rw [card_nonInterceptContrast_filter_interactionOrder_le k L r hL, min_eq_left hr]

/-- Step 3–4 rank admissibility condition: `Xᵀ W X` has unit determinant. -/
def IsRankAdmissible {G J : Type*} [Fintype G] [Fintype J] [DecidableEq J]
    (X : Matrix G J ℝ) (W : Matrix G G ℝ) : Prop := IsUnit (X.transpose * W * X).det

theorem isRankAdmissible_def {G J : Type*} [Fintype G] [Fintype J] [DecidableEq J]
    (X : Matrix G J ℝ) (W : Matrix G G ℝ) :
    IsRankAdmissible X W = IsUnit (X.transpose * W * X).det := by rfl

@[simp, grind =] theorem isRankAdmissible_iff {G J : Type*} [Fintype G] [Fintype J]
    [DecidableEq J] (X : Matrix G J ℝ) (W : Matrix G G ℝ) :
    IsRankAdmissible X W ↔ IsUnit (X.transpose * W * X).det := by exact Iff.rfl

/-- Under `W.PosDef`, `IsRankAdmissible X W ↔ Function.Injective X.mulVec`. -/
theorem isRankAdmissible_iff_injective {G J : Type*} [Fintype G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} (hW : W.PosDef) :
    IsRankAdmissible X W ↔ Function.Injective X.mulVec := by
  rw [isRankAdmissible_iff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ ?_⟩
  · simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, huv]
  · have hsub : (X.transpose * W * X) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h0 : (u - v) ⬝ᵥ ((X.transpose * W * X) *ᵥ (u - v)) = 0 := by simp [hsub]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
    have hxv : X *ᵥ (u - v) = 0 := by
      by_contra hne; have hpos := hW.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos; linarith
    rw [Matrix.mulVec_sub, sub_eq_zero] at hxv; exact hinj hxv

theorem IsAdmissibleOrthogonalLattice.isRankAdmissible {G J : Type*} [Fintype G] [Fintype J]
    [DecidableEq J] {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ}
    (h : IsAdmissibleOrthogonalLattice X W c) : IsRankAdmissible X W := by
  rw [isRankAdmissible_iff, h.gram_eq, Matrix.det_smul, Matrix.det_one, mul_one,
    isUnit_iff_ne_zero]; exact pow_ne_zero _ h.ne_zero

theorem IsRankAdmissible.card_le {G J : Type*} [Fintype G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} (h : IsRankAdmissible X W) :
    Fintype.card J ≤ Fintype.card G := by
  have hinjG := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h)
  have hinjX : Function.Injective X.mulVecLin := fun u v huv ↦ hinjG <| by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    change X.transpose *ᵥ (W *ᵥ X.mulVecLin u) = X.transpose *ᵥ (W *ᵥ X.mulVecLin v); rw [huv]
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinjX

private noncomputable def admMaxVaf {Γ ιVal : Type*} [Fintype ιVal] (cand : Finset Γ)
    (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) : ℝ := by
  classical
  exact ((cand.filter isAdm).image fun γ ↦ Statistics.varianceAccountedFor (pred γ) yVal).max'
    (Finset.image_nonempty.mpr (let ⟨γ, hγc, hγa⟩ := hadm
      ⟨γ, Finset.mem_filter.mpr ⟨hγc, hγa⟩⟩))

private noncomputable def admBestSet {Γ ιVal : Type*} [Fintype ιVal] (cand : Finset Γ)
    (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) : Finset Γ := by
  classical
  exact (cand.filter isAdm).filter (fun γ ↦
    Statistics.varianceAccountedFor (pred γ) yVal = admMaxVaf cand isAdm pred yVal hadm)

private theorem admBestSet_nonempty {Γ ιVal : Type*} [Fintype ιVal] (cand : Finset Γ)
    (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) : (admBestSet cand isAdm pred yVal hadm).Nonempty := by
  classical
  rcases Finset.mem_image.mp (Finset.max'_mem
    ((cand.filter isAdm).image fun γ ↦ Statistics.varianceAccountedFor (pred γ) yVal)
    (Finset.image_nonempty.mpr (let ⟨γ, hγc, hγa⟩ := hadm
      ⟨γ, Finset.mem_filter.mpr ⟨hγc, hγa⟩⟩))) with ⟨γ, hγ, hγv⟩
  exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hγv⟩⟩

/-- Deterministic validation selector maximizing `Statistics.varianceAccountedFor` among
admissible candidates in `cand`, breaking ties toward the smallest element of `Γ`. -/
noncomputable def selectValidationCandidate {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    (cand : Finset Γ) (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) : Γ :=
  (admBestSet cand isAdm pred yVal hadm).min' (admBestSet_nonempty cand isAdm pred yVal hadm)

private theorem selectValidationCandidate_spec {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    (cand : Finset Γ) (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) :
    let γStar := selectValidationCandidate cand isAdm pred yVal hadm
    (γStar ∈ cand ∧ isAdm γStar) ∧ Statistics.varianceAccountedFor (pred γStar) yVal =
      admMaxVaf cand isAdm pred yVal hadm := by
  classical
  have h := Finset.min'_mem (admBestSet cand isAdm pred yVal hadm)
    (admBestSet_nonempty cand isAdm pred yVal hadm)
  simp only [admBestSet, Finset.mem_filter] at h; exact h

theorem selectValidationCandidate_mem {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    (cand : Finset Γ) (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) : selectValidationCandidate cand isAdm pred yVal hadm ∈ cand :=
  (selectValidationCandidate_spec cand isAdm pred yVal hadm).1.1

theorem selectValidationCandidate_adm {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    (cand : Finset Γ) (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) :
    isAdm (selectValidationCandidate cand isAdm pred yVal hadm) :=
  (selectValidationCandidate_spec cand isAdm pred yVal hadm).1.2

theorem selectValidationCandidate_max_vaf {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    (cand : Finset Γ) (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) {γ : Γ} (hγc : γ ∈ cand) (hγa : isAdm γ) :
    Statistics.varianceAccountedFor (pred γ) yVal ≤ Statistics.varianceAccountedFor
      (pred (selectValidationCandidate cand isAdm pred yVal hadm)) yVal := by
  classical
  rw [(selectValidationCandidate_spec cand isAdm pred yVal hadm).2, admMaxVaf]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem
    (fun γ ↦ Statistics.varianceAccountedFor (pred γ) yVal) (Finset.mem_filter.mpr ⟨hγc, hγa⟩))

theorem selectValidationCandidate_tie_break {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    (cand : Finset Γ) (isAdm : Γ → Prop) (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, isAdm γ) {γ : Γ} (hγc : γ ∈ cand) (hγa : isAdm γ)
    (htie : Statistics.varianceAccountedFor (pred γ) yVal = Statistics.varianceAccountedFor
      (pred (selectValidationCandidate cand isAdm pred yVal hadm)) yVal) :
    selectValidationCandidate cand isAdm pred yVal hadm ≤ γ := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hγc, hγa⟩,
    htie.trans (selectValidationCandidate_spec cand isAdm pred yVal hadm).2⟩)

theorem selectValidationCandidate_isRankAdmissible {Γ ιVal : Type*} [LinearOrder Γ] [Fintype ιVal]
    {G J : Γ → Type*} [∀ γ, Fintype (G γ)] [∀ γ, Fintype (J γ)] [∀ γ, DecidableEq (J γ)]
    (cand : Finset Γ) (X : ∀ γ, Matrix (G γ) (J γ) ℝ) (W : ∀ γ, Matrix (G γ) (G γ) ℝ)
    (pred : Γ → ιVal → ℝ) (yVal : ιVal → ℝ)
    (hadm : ∃ γ ∈ cand, IsRankAdmissible (X γ) (W γ)) :
    let γStar := selectValidationCandidate cand (fun γ ↦ IsRankAdmissible (X γ) (W γ))
      pred yVal hadm
    γStar ∈ cand ∧ IsRankAdmissible (X γStar) (W γStar) ∧ ∀ γ ∈ cand,
      IsRankAdmissible (X γ) (W γ) → Statistics.varianceAccountedFor (pred γ) yVal ≤
        Statistics.varianceAccountedFor (pred γStar) yVal :=
  ⟨selectValidationCandidate_mem _ _ _ _ hadm, selectValidationCandidate_adm _ _ _ _ hadm,
   fun _ hγc hγa ↦ selectValidationCandidate_max_vaf _ _ _ _ hadm hγc hγa⟩

end GridAndSelection

/-! ### Step 6: Global WLS, IDW, and Columnwise Linear Completion Rules -/

section CompletionRules

/-- Additive main-effects design matrix (intercept plus `k * (L - 1)` 1D contrasts) on
`LatticeCell k L`. -/
def mainEffectsMatrix (k L : ℕ) (B : OrthonormalContrastBasis1D L) :
    Matrix (LatticeCell k L) (Unit ⊕ (Fin k × NonZeroLevel L)) ℝ :=
  Matrix.of fun g col ↦ match col with | Sum.inl () => 1 | Sum.inr (j, a) => B.contrast a (g j)

theorem mainEffectsMatrix_def (k L : ℕ) (B : OrthonormalContrastBasis1D L) :
    mainEffectsMatrix k L B = Matrix.of fun g col ↦ match col with
      | Sum.inl () => 1 | Sum.inr (j, a) => B.contrast a (g j) := by rfl

@[simp, grind =] theorem mainEffectsMatrix_apply_inl (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (g : LatticeCell k L) : mainEffectsMatrix k L B g (Sum.inl ()) = 1 := by rfl

@[simp, grind =] theorem mainEffectsMatrix_apply_inr (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (g : LatticeCell k L) (j : Fin k) (a : NonZeroLevel L) :
    mainEffectsMatrix k L B g (Sum.inr (j, a)) = B.contrast a (g j) := by rfl

/-- Restriction of `mainEffectsMatrix` to occupied cells `S`. -/
def mainEffectsSubmatrix {k L : ℕ} (S : Finset (LatticeCell k L))
    (B : OrthonormalContrastBasis1D L) : Matrix S (Unit ⊕ (Fin k × NonZeroLevel L)) ℝ :=
  Matrix.of fun s col ↦ mainEffectsMatrix k L B s.1 col

@[simp, grind =] theorem mainEffectsSubmatrix_apply {k L : ℕ} (S : Finset (LatticeCell k L))
    (B : OrthonormalContrastBasis1D L) (s : S) (col : Unit ⊕ (Fin k × NonZeroLevel L)) :
    mainEffectsSubmatrix S B s col = mainEffectsMatrix k L B s.1 col := by rfl

/-- Row-weighted main-effects design matrix on `S` with row weights `Real.sqrt (wS s)`. -/
noncomputable def weightedMainEffectsSubmatrix {k L : ℕ} (S : Finset (LatticeCell k L))
    (wS : LatticeCell k L → ℝ) (B : OrthonormalContrastBasis1D L) :
    Matrix S (Unit ⊕ (Fin k × NonZeroLevel L)) ℝ :=
  Matrix.of fun s col ↦ Real.sqrt (wS s.1) * mainEffectsMatrix k L B s.1 col

@[simp, grind =] theorem weightedMainEffectsSubmatrix_apply {k L : ℕ}
    (S : Finset (LatticeCell k L)) (wS : LatticeCell k L → ℝ) (B : OrthonormalContrastBasis1D L)
    (s : S) (col : Unit ⊕ (Fin k × NonZeroLevel L)) :
    weightedMainEffectsSubmatrix S wS B s col =
      Real.sqrt (wS s.1) * mainEffectsMatrix k L B s.1 col := by rfl

/-- Pure additive main-effects WLS fitted surface fitted on occupied cells `S` via
`ProbabilityTheory.multipleOlsEstimate`. -/
noncomputable def globalMainEffectsWlsSurface (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS yObs : LatticeCell k L → ℝ) : LatticeCell k L → ℝ :=
  (mainEffectsMatrix k L B).mulVec (ProbabilityTheory.multipleOlsEstimate
    (weightedMainEffectsSubmatrix S wS B) (fun s : S ↦ Real.sqrt (wS s.1) * yObs s.1))

theorem globalMainEffectsWlsSurface_def (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS yObs : LatticeCell k L → ℝ) :
    globalMainEffectsWlsSurface k L B S wS yObs = (mainEffectsMatrix k L B).mulVec
      (ProbabilityTheory.multipleOlsEstimate (weightedMainEffectsSubmatrix S wS B)
        (fun s : S ↦ Real.sqrt (wS s.1) * yObs s.1)) := by rfl

/-- Step 6 global main-effects WLS completion rule preserving observed means on `S` via
`completeLattice` and evaluating `globalMainEffectsWlsSurface` on empty cells `g ∉ S`. -/
noncomputable def globalMainEffectsWlsCompletion (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS yObs : LatticeCell k L → ℝ) : LatticeCell k L → ℝ :=
  completeLattice S yObs (globalMainEffectsWlsSurface k L B S wS yObs)

theorem globalMainEffectsWlsCompletion_def (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS yObs : LatticeCell k L → ℝ) :
    globalMainEffectsWlsCompletion k L B S wS yObs =
      completeLattice S yObs (globalMainEffectsWlsSurface k L B S wS yObs) := by rfl

@[simp, grind =] theorem globalMainEffectsWlsCompletion_of_mem {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (S : Finset (LatticeCell k L))
    (wS yObs : LatticeCell k L → ℝ) {g : LatticeCell k L} (hg : g ∈ S) :
    globalMainEffectsWlsCompletion k L B S wS yObs g = yObs g :=
  completeLattice_of_mem S yObs _ hg

theorem globalMainEffectsWlsCompletion_of_notMem {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS yObs : LatticeCell k L → ℝ) {g : LatticeCell k L}
    (hg : g ∉ S) : globalMainEffectsWlsCompletion k L B S wS yObs g =
      globalMainEffectsWlsSurface k L B S wS yObs g :=
  completeLattice_of_notMem S yObs _ hg

/-- Explicit linear completion matrix `M` preserving occupied cells `g ∈ S` and evaluating
global main-effects WLS on empty cells `g ∉ S`, so
`globalMainEffectsWlsCompletion ... yObs = M *ᵥ yObs`. -/
noncomputable def globalWlsCompletionMatrix (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS : LatticeCell k L → ℝ) :
    Matrix (LatticeCell k L) (LatticeCell k L) ℝ :=
  let Xw := weightedMainEffectsSubmatrix S wS B
  let H := mainEffectsMatrix k L B * (ProbabilityTheory.gramMatrix Xw)⁻¹ * Xw.transpose
  Matrix.of fun g h ↦
    if g ∈ S then (if h = g then 1 else 0)
    else if hh : h ∈ S then H g ⟨h, hh⟩ * Real.sqrt (wS h) else 0

theorem globalMainEffectsWlsCompletion_eq_mulVec (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS yObs : LatticeCell k L → ℝ) :
    globalMainEffectsWlsCompletion k L B S wS yObs =
      (globalWlsCompletionMatrix k L B S wS).mulVec yObs := by
  let Xw := weightedMainEffectsSubmatrix S wS B
  let H := mainEffectsMatrix k L B * (ProbabilityTheory.gramMatrix Xw)⁻¹ * Xw.transpose
  ext g; by_cases hg : g ∈ S
  · simp [Matrix.mulVec, dotProduct, globalWlsCompletionMatrix, hg, ite_mul]
  · rw [globalMainEffectsWlsCompletion_of_notMem B S wS yObs hg,
      globalMainEffectsWlsSurface_def, ProbabilityTheory.multipleOlsEstimate_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (H *ᵥ fun s : S ↦ Real.sqrt (wS s.1) * yObs s.1) g = _
    simp only [Matrix.mulVec, dotProduct, globalWlsCompletionMatrix, Matrix.of_apply, hg,
      ↓reduceIte]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_eq_zero (s := Finset.univ \ S)
      fun h hh ↦ by simp [(Finset.mem_sdiff.mp hh).2], zero_add, ← Finset.sum_attach S,
      ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [s.2, ↓reduceDIte]; change H g s * (Real.sqrt (wS s.1) * yObs s.1) = _; ring

theorem globalMainEffectsWlsCompletion_add (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS y₁ y₂ : LatticeCell k L → ℝ) :
    globalMainEffectsWlsCompletion k L B S wS (y₁ + y₂) =
      globalMainEffectsWlsCompletion k L B S wS y₁ +
        globalMainEffectsWlsCompletion k L B S wS y₂ := by
  simp only [globalMainEffectsWlsCompletion_eq_mulVec, Matrix.mulVec_add]

theorem globalMainEffectsWlsCompletion_smul (k L : ℕ) (B : OrthonormalContrastBasis1D L)
    (S : Finset (LatticeCell k L)) (wS : LatticeCell k L → ℝ) (c : ℝ)
    (yObs : LatticeCell k L → ℝ) : globalMainEffectsWlsCompletion k L B S wS (c • yObs) =
      c • globalMainEffectsWlsCompletion k L B S wS yObs := by
  simp only [globalMainEffectsWlsCompletion_eq_mulVec, Matrix.mulVec_smul]

theorem isUnit_det_gramMatrix_weightedMainEffectsSubmatrix {k L : ℕ}
    (S : Finset (LatticeCell k L)) {wS : LatticeCell k L → ℝ} (hw : ∀ s ∈ S, 0 < wS s)
    (B : OrthonormalContrastBasis1D L) :
    IsUnit (ProbabilityTheory.gramMatrix (weightedMainEffectsSubmatrix S wS B)).det ↔
      Function.Injective (mainEffectsSubmatrix S B).mulVec := by
  rw [ProbabilityTheory.isUnit_det_gramMatrix_iff_injective]
  have hmul (v) :
      weightedMainEffectsSubmatrix S wS B *ᵥ v = 0 ↔ mainEffectsSubmatrix S B *ᵥ v = 0 := by
    rw [funext_iff, funext_iff]; refine forall_congr' fun s ↦ ?_
    have hvec : (weightedMainEffectsSubmatrix S wS B *ᵥ v) s =
        Real.sqrt (wS s.1) * (mainEffectsSubmatrix S B *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct, weightedMainEffectsSubmatrix_apply,
        mainEffectsSubmatrix_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp [hvec, (Real.sqrt_pos.mpr (hw s.1 s.2)).ne']
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ hinj ?_⟩ <;>
    rw [← sub_eq_zero, ← Matrix.mulVec_sub] at huv ⊢ <;>
    [exact (hmul _).mpr huv; exact (hmul _).mp huv]

theorem globalMainEffectsWlsCompletion_exact_recovery {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (S : Finset (LatticeCell k L))
    (wS yObs : LatticeCell k L → ℝ) (β : Unit ⊕ (Fin k × NonZeroLevel L) → ℝ)
    (hfull : IsUnit (ProbabilityTheory.gramMatrix (weightedMainEffectsSubmatrix S wS B)).det)
    (hy : ∀ s ∈ S, yObs s = (mainEffectsMatrix k L B *ᵥ β) s) :
    globalMainEffectsWlsCompletion k L B S wS yObs = mainEffectsMatrix k L B *ᵥ β := by
  ext g; by_cases hg : g ∈ S
  · rw [globalMainEffectsWlsCompletion_of_mem B S wS yObs hg, hy g hg]
  · rw [globalMainEffectsWlsCompletion_of_notMem B S wS yObs hg,
      globalMainEffectsWlsSurface_def, show (fun s : S ↦ Real.sqrt (wS s.1) * yObs s.1) =
        weightedMainEffectsSubmatrix S wS B *ᵥ β by
      ext s; rw [hy s.1 s.2]
      simp only [Matrix.mulVec, dotProduct, weightedMainEffectsSubmatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ProbabilityTheory.multipleOlsEstimate_mulVec hfull]

/-- Euclidean lattice distance between two cells `g, s : LatticeCell k L`. -/
noncomputable def cellDist {k L : ℕ} (g s : LatticeCell k L) : ℝ :=
  Real.sqrt (∑ j : Fin k, ((g j : ℝ) - (s j : ℝ)) ^ 2)

theorem cellDist_def {k L : ℕ} (g s : LatticeCell k L) :
    cellDist g s = Real.sqrt (∑ j : Fin k, ((g j : ℝ) - (s j : ℝ)) ^ 2) := by rfl

theorem cellDist_nonneg {k L : ℕ} (g s : LatticeCell k L) : 0 ≤ cellDist g s := Real.sqrt_nonneg _

theorem cellDist_pos_of_ne {k L : ℕ} {g s : LatticeCell k L} (hne : g ≠ s) :
    0 < cellDist g s := by
  rw [cellDist_def, Real.sqrt_pos]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact lt_of_lt_of_le (sq_pos_of_ne_zero fun h0 ↦
      hj (Fin.ext (by exact_mod_cast sub_eq_zero.mp h0)))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ((g i : ℝ) - (s i : ℝ))) (Finset.mem_univ j))

/-- General kernel-weighted completion preserving `S` and averaging over `S` via kernel `K`. -/
noncomputable def kernelWeightedCompletion {G : Type*} [DecidableEq G] (K : G → G → ℝ)
    (S : Finset G) (yObs : G → ℝ) (g : G) : ℝ :=
  if g ∈ S then yObs g else (∑ s ∈ S, K g s * yObs s) / (∑ s ∈ S, K g s)

theorem kernelWeightedCompletion_def {G : Type*} [DecidableEq G] (K : G → G → ℝ)
    (S : Finset G) (yObs : G → ℝ) : kernelWeightedCompletion K S yObs = fun g ↦
      if g ∈ S then yObs g else (∑ s ∈ S, K g s * yObs s) / (∑ s ∈ S, K g s) := by rfl

/-- Matrix representation of `kernelWeightedCompletion` for finite index type `G`. -/
noncomputable def kernelCompletionMatrix {G : Type*} [DecidableEq G]
    (K : G → G → ℝ) (S : Finset G) : Matrix G G ℝ := Matrix.of fun g h ↦
  if g ∈ S then (if h = g then 1 else 0) else if h ∈ S then K g h / (∑ s ∈ S, K g s) else 0

theorem kernelWeightedCompletion_eq_mulVec {G : Type*} [Fintype G] [DecidableEq G]
    (K : G → G → ℝ) (S : Finset G) (yObs : G → ℝ) :
    kernelWeightedCompletion K S yObs = (kernelCompletionMatrix K S).mulVec yObs := by
  ext g; simp only [kernelWeightedCompletion_def, Matrix.mulVec, dotProduct,
    kernelCompletionMatrix, Matrix.of_apply]
  by_cases hg : g ∈ S; · simp [hg]
  · simp only [hg, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inverse-distance weighting (IDW) completion rule with exponent `p` over `S`. -/
noncomputable def idwCompletion (k L : ℕ) (p : ℝ) (S : Finset (LatticeCell k L))
    (yObs : LatticeCell k L → ℝ) (g : LatticeCell k L) : ℝ :=
  kernelWeightedCompletion (fun a b ↦ (cellDist a b) ^ (-p)) S yObs g

theorem idwCompletion_def (k L : ℕ) (p : ℝ) (S : Finset (LatticeCell k L))
    (yObs : LatticeCell k L → ℝ) : idwCompletion k L p S yObs =
      kernelWeightedCompletion (fun a b ↦ (cellDist a b) ^ (-p)) S yObs := by rfl

/-- Matrix representation of `idwCompletion`. -/
noncomputable def idwCompletionMatrix (k L : ℕ) (p : ℝ) (S : Finset (LatticeCell k L)) :
    Matrix (LatticeCell k L) (LatticeCell k L) ℝ :=
  kernelCompletionMatrix (fun a b ↦ (cellDist a b) ^ (-p)) S

theorem idwCompletion_eq_mulVec (k L : ℕ) (p : ℝ) (S : Finset (LatticeCell k L))
    (yObs : LatticeCell k L → ℝ) : idwCompletion k L p S yObs =
      (idwCompletionMatrix k L p S).mulVec yObs := kernelWeightedCompletion_eq_mulVec _ S yObs

theorem idwCompletion_of_mem {k L : ℕ} (p : ℝ) (S : Finset (LatticeCell k L))
    (yObs : LatticeCell k L → ℝ) {g : LatticeCell k L} (hg : g ∈ S) :
    idwCompletion k L p S yObs g = yObs g := by
  simp [idwCompletion_def, kernelWeightedCompletion_def, hg]

theorem idwCompletion_add (k L : ℕ) (p : ℝ) (S : Finset (LatticeCell k L))
    (y₁ y₂ : LatticeCell k L → ℝ) : idwCompletion k L p S (y₁ + y₂) =
      idwCompletion k L p S y₁ + idwCompletion k L p S y₂ := by
  simp only [idwCompletion_eq_mulVec, Matrix.mulVec_add]

theorem idwCompletion_smul (k L : ℕ) (p : ℝ) (S : Finset (LatticeCell k L)) (c : ℝ)
    (yObs : LatticeCell k L → ℝ) :
    idwCompletion k L p S (c • yObs) = c • idwCompletion k L p S yObs := by
  simp only [idwCompletion_eq_mulVec, Matrix.mulVec_smul]

private theorem idw_den_pos {k L : ℕ} {S : Finset (LatticeCell k L)} (hS : S.Nonempty)
    (p : ℝ) {g : LatticeCell k L} (hg : g ∉ S) : 0 < ∑ s ∈ S, (cellDist g s) ^ (-p) :=
  Finset.sum_pos
    (fun s _ ↦ Real.rpow_pos_of_pos (cellDist_pos_of_ne (fun h ↦ hg (by rwa [h]))) (-p)) hS

theorem idwCompletion_const {k L : ℕ} (p : ℝ) {S : Finset (LatticeCell k L)} (hS : S.Nonempty)
    (c : ℝ) (g : LatticeCell k L) : idwCompletion k L p S (fun _ ↦ c) g = c := by
  rw [idwCompletion_def, kernelWeightedCompletion_def]; by_cases hg : g ∈ S; · simp [hg]
  · simp only [hg, ↓reduceIte, ← Finset.sum_mul]
    exact mul_div_cancel_left₀ c (idw_den_pos hS p hg).ne'

theorem le_idwCompletion {k L : ℕ} (p : ℝ) {S : Finset (LatticeCell k L)} (hS : S.Nonempty)
    (yObs : LatticeCell k L → ℝ) {m : ℝ} (hm : ∀ s ∈ S, m ≤ yObs s) (g : LatticeCell k L) :
    m ≤ idwCompletion k L p S yObs g := by
  rw [idwCompletion_def, kernelWeightedCompletion_def]; by_cases hg : g ∈ S; · simp [hg, hm g hg]
  · simp only [hg, ↓reduceIte, le_div_iff₀ (idw_den_pos hS p hg), Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs ↦ by
      rw [mul_comm m _]; exact mul_le_mul_of_nonneg_left
        (hm s hs) (Real.rpow_nonneg (cellDist_nonneg g s) (-p))

theorem idwCompletion_le {k L : ℕ} (p : ℝ) {S : Finset (LatticeCell k L)} (hS : S.Nonempty)
    (yObs : LatticeCell k L → ℝ) {M : ℝ} (hM : ∀ s ∈ S, yObs s ≤ M) (g : LatticeCell k L) :
    idwCompletion k L p S yObs g ≤ M := by
  rw [idwCompletion_def, kernelWeightedCompletion_def]; by_cases hg : g ∈ S; · simp [hg, hM g hg]
  · simp only [hg, ↓reduceIte, div_le_iff₀ (idw_den_pos hS p hg), Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs ↦ by
      rw [mul_comm M _]; exact mul_le_mul_of_nonneg_left
        (hM s hs) (Real.rpow_nonneg (cellDist_nonneg g s) (-p))

/-- Convenience constructor for a 2D lattice cell `(i, j)`. -/
def cell2D {L : ℕ} (i j : Fin L) : LatticeCell 2 L := fun a ↦ if a = 0 then i else j

@[simp, grind =] theorem cell2D_zero {L : ℕ} (i j : Fin L) : cell2D i j 0 = i := by rfl

@[simp, grind =] theorem cell2D_one {L : ℕ} (i j : Fin L) : cell2D i j 1 = j := by rfl

@[simp] theorem cell2D_self {L : ℕ} (g : LatticeCell 2 L) : cell2D (g 0) (g 1) = g := by
  ext a; fin_cases a <;> rfl

/-- Occupied column indices in row `j₀` of a 2D cell set `S`. -/
def occCols {L : ℕ} (S : Finset (LatticeCell 2 L)) (j₀ : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ cell2D i j₀ ∈ S

@[simp, grind =] theorem mem_occCols {L : ℕ} (S : Finset (LatticeCell 2 L)) (j₀ i : Fin L) :
    i ∈ occCols S j₀ ↔ cell2D i j₀ ∈ S := by simp [occCols]

/-- 2D columnwise linear interpolation completion rule on `LatticeCell 2 L`. -/
noncomputable def columnwiseLinearCompletion (L : ℕ) (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) (g : LatticeCell 2 L) : ℝ :=
  if g ∈ S then yObs g else
    let i₀ := g 0; let j₀ := g 1
    let leftCols := (occCols S j₀).filter (· ≤ i₀)
    let rightCols := (occCols S j₀).filter (i₀ ≤ ·)
    if hL : leftCols.Nonempty then
      let i₁ := leftCols.max' hL
      if hR : rightCols.Nonempty then
        let i₂ := rightCols.min' hR
        let t : ℝ := ((i₀ : ℝ) - (i₁ : ℝ)) / ((i₂ : ℝ) - (i₁ : ℝ))
        (1 - t) * yObs (cell2D i₁ j₀) + t * yObs (cell2D i₂ j₀)
      else yObs (cell2D i₁ j₀)
    else if hR : rightCols.Nonempty then yObs (cell2D (rightCols.min' hR) j₀) else 0

/-- Matrix representation of `columnwiseLinearCompletion`. -/
noncomputable def columnwiseLinearCompletionMatrix (L : ℕ)
    (S : Finset (LatticeCell 2 L)) : Matrix (LatticeCell 2 L) (LatticeCell 2 L) ℝ :=
  Matrix.of fun g h ↦
    if g ∈ S then (if h = g then 1 else 0)
    else
      let i₀ := g 0; let j₀ := g 1
      let leftCols := (occCols S j₀).filter (· ≤ i₀)
      let rightCols := (occCols S j₀).filter (i₀ ≤ ·)
      if hL : leftCols.Nonempty then
        let i₁ := leftCols.max' hL
        if hR : rightCols.Nonempty then
          let i₂ := rightCols.min' hR
          let t : ℝ := ((i₀ : ℝ) - (i₁ : ℝ)) / ((i₂ : ℝ) - (i₁ : ℝ))
          (if h = cell2D i₁ j₀ then 1 - t else 0) +
            (if h = cell2D i₂ j₀ then t else 0)
        else if h = cell2D i₁ j₀ then 1 else 0
      else if hR : rightCols.Nonempty then
        if h = cell2D (rightCols.min' hR) j₀ then 1 else 0
      else 0

theorem columnwiseLinearCompletion_eq_mulVec (L : ℕ) (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) :
    columnwiseLinearCompletion L S yObs =
      (columnwiseLinearCompletionMatrix L S).mulVec yObs := by
  ext g
  simp only [columnwiseLinearCompletion, columnwiseLinearCompletionMatrix, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  split_ifs with hg hL hR hR2
  · simp [ite_mul]
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · simp [ite_mul]
  · simp [ite_mul]
  · simp

theorem columnwiseLinearCompletion_of_mem (L : ℕ) (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) {g : LatticeCell 2 L} (hg : g ∈ S) :
    columnwiseLinearCompletion L S yObs g = yObs g := by simp [columnwiseLinearCompletion, hg]

theorem columnwiseLinearCompletion_add (L : ℕ) (S : Finset (LatticeCell 2 L))
    (y₁ y₂ : LatticeCell 2 L → ℝ) (g : LatticeCell 2 L) :
    columnwiseLinearCompletion L S (y₁ + y₂) g =
      columnwiseLinearCompletion L S y₁ g + columnwiseLinearCompletion L S y₂ g := by
  simp only [columnwiseLinearCompletion, Pi.add_apply]; split_ifs <;> ring

theorem columnwiseLinearCompletion_smul (L : ℕ) (S : Finset (LatticeCell 2 L)) (c : ℝ)
    (yObs : LatticeCell 2 L → ℝ) (g : LatticeCell 2 L) :
    columnwiseLinearCompletion L S (c • yObs) g = c * columnwiseLinearCompletion L S yObs g := by
  simp only [columnwiseLinearCompletion, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private theorem columnwise_bracketing_bounds {L : ℕ} {S : Finset (LatticeCell 2 L)}
    {g : LatticeCell 2 L} (hg : g ∉ S) (hL : ((occCols S (g 1)).filter (· ≤ g 0)).Nonempty)
    (hR : ((occCols S (g 1)).filter (g 0 ≤ ·)).Nonempty) :
    let i₁ := ((occCols S (g 1)).filter (· ≤ g 0)).max' hL
    let i₂ := ((occCols S (g 1)).filter (g 0 ≤ ·)).min' hR
    i₁ < g 0 ∧ g 0 < i₂ ∧ ((g 0 : ℝ) - (i₁ : ℝ)) / ((i₂ : ℝ) - (i₁ : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro i₁ i₂
  have hi1 := Finset.mem_filter.mp (Finset.max'_mem _ hL)
  have hi2 := Finset.mem_filter.mp (Finset.min'_mem _ hR)
  have hlt1 : i₁ < g 0 := lt_of_le_of_ne hi1.2 fun h ↦ hg (by
    have hm := (mem_occCols S (g 1) i₁).mp hi1.1; rwa [h, cell2D_self] at hm)
  have hlt2 : g 0 < i₂ := lt_of_le_of_ne hi2.2 fun h ↦ hg (by
    have hm := (mem_occCols S (g 1) i₂).mp hi2.1; rwa [← h, cell2D_self] at hm)
  have h1r : (i₁ : ℝ) < (g 0 : ℝ) := by exact_mod_cast hlt1
  have h2r : (g 0 : ℝ) < (i₂ : ℝ) := by exact_mod_cast hlt2
  exact ⟨hlt1, hlt2, Set.mem_Ioo.mpr ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith)⟩⟩

theorem columnwiseLinearCompletion_eq_bracketed {L : ℕ} (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) {g : LatticeCell 2 L} (hg : g ∉ S)
    (hL : ((occCols S (g 1)).filter (· ≤ g 0)).Nonempty)
    (hR : ((occCols S (g 1)).filter (g 0 ≤ ·)).Nonempty) :
    let i₁ := ((occCols S (g 1)).filter (· ≤ g 0)).max' hL
    let i₂ := ((occCols S (g 1)).filter (g 0 ≤ ·)).min' hR
    let t := ((g 0 : ℝ) - (i₁ : ℝ)) / ((i₂ : ℝ) - (i₁ : ℝ))
    columnwiseLinearCompletion L S yObs g =
      (1 - t) * yObs (cell2D i₁ (g 1)) + t * yObs (cell2D i₂ (g 1)) := by
  simp [columnwiseLinearCompletion, hg, hL, hR]

theorem columnwiseLinearCompletion_affine_coord0 {L : ℕ} (S : Finset (LatticeCell 2 L))
    (a0 a1 : ℝ) {g : LatticeCell 2 L} (hbr : g ∈ S ∨ (((occCols S (g 1)).filter
      (· ≤ g 0)).Nonempty ∧ ((occCols S (g 1)).filter (g 0 ≤ ·)).Nonempty)) :
    columnwiseLinearCompletion L S (fun h ↦ a0 + a1 * (h 0 : ℝ)) g = a0 + a1 * (g 0 : ℝ) := by
  rcases hbr with hg | ⟨hL, hR⟩; · exact columnwiseLinearCompletion_of_mem L S _ hg
  · by_cases hg : g ∈ S; · exact columnwiseLinearCompletion_of_mem L S _ hg
    · obtain ⟨hlt1, hlt2, _⟩ := columnwise_bracketing_bounds hg hL hR
      rw [columnwiseLinearCompletion_eq_bracketed S _ hg hL hR]; simp only [cell2D_zero]
      let i₁ := ((occCols S (g 1)).filter (· ≤ g 0)).max' hL
      let i₂ := ((occCols S (g 1)).filter (g 0 ≤ ·)).min' hR
      have hden : (i₂ : ℝ) - (i₁ : ℝ) ≠ 0 := by
        have hlt : (i₁ : ℝ) < (i₂ : ℝ) := by exact_mod_cast hlt1.trans hlt2
        linarith
      dsimp only [i₁, i₂] at hden; field_simp [hden]; ring

private theorem columnwise_exists_convex_rep {L : ℕ} (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) {g : LatticeCell 2 L} (hrow : (occCols S (g 1)).Nonempty) :
    ∃ (i₁ i₂ : Fin L) (t : ℝ), i₁ ∈ occCols S (g 1) ∧ i₂ ∈ occCols S (g 1) ∧
      0 ≤ t ∧ t ≤ 1 ∧ columnwiseLinearCompletion L S yObs g =
        (1 - t) * yObs (cell2D i₁ (g 1)) + t * yObs (cell2D i₂ (g 1)) := by
  by_cases hg : g ∈ S
  · exact ⟨g 0, g 0, 0, (mem_occCols S (g 1) (g 0)).mpr (by simpa using hg),
      (mem_occCols S (g 1) (g 0)).mpr (by simpa using hg), le_rfl, zero_le_one,
      by rw [columnwiseLinearCompletion_of_mem L S yObs hg]; simp⟩
  · by_cases hL : ((occCols S (g 1)).filter (· ≤ g 0)).Nonempty
    · have hi1 := (Finset.mem_filter.mp (Finset.max'_mem _ hL)).1
      by_cases hR : ((occCols S (g 1)).filter (g 0 ≤ ·)).Nonempty
      · obtain ⟨_, _, ht⟩ := columnwise_bracketing_bounds hg hL hR
        exact ⟨_, _, _, hi1, (Finset.mem_filter.mp (Finset.min'_mem _ hR)).1, ht.1.le, ht.2.le,
          columnwiseLinearCompletion_eq_bracketed S yObs hg hL hR⟩
      · exact ⟨_, _, 0, hi1, hi1, le_rfl, zero_le_one,
          by simp [columnwiseLinearCompletion, hg, hL, hR]⟩
    · have hR : ((occCols S (g 1)).filter (g 0 ≤ ·)).Nonempty :=
        let ⟨i, hi⟩ := hrow; ⟨i, Finset.mem_filter.mpr ⟨hi,
          not_lt.mp fun h ↦ hL ⟨i, Finset.mem_filter.mpr ⟨hi, h.le⟩⟩⟩⟩
      have hi2 := (Finset.mem_filter.mp (Finset.min'_mem _ hR)).1
      exact ⟨_, _, 1, hi2, hi2, zero_le_one, le_rfl,
        by simp [columnwiseLinearCompletion, hg, hL, hR]⟩

theorem le_columnwiseLinearCompletion {L : ℕ} (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) {g : LatticeCell 2 L} (hrow : (occCols S (g 1)).Nonempty)
    {m : ℝ} (hm : ∀ i ∈ occCols S (g 1), m ≤ yObs (cell2D i (g 1))) :
    m ≤ columnwiseLinearCompletion L S yObs g := by
  obtain ⟨i₁, i₂, t, hi1, hi2, ht0, ht1, heq⟩ := columnwise_exists_convex_rep S yObs hrow
  have := hm i₁ hi1; have := hm i₂ hi2; rw [heq]; nlinarith

theorem columnwiseLinearCompletion_le {L : ℕ} (S : Finset (LatticeCell 2 L))
    (yObs : LatticeCell 2 L → ℝ) {g : LatticeCell 2 L} (hrow : (occCols S (g 1)).Nonempty)
    {M : ℝ} (hM : ∀ i ∈ occCols S (g 1), yObs (cell2D i (g 1)) ≤ M) :
    columnwiseLinearCompletion L S yObs g ≤ M := by
  obtain ⟨i₁, i₂, t, hi1, hi2, ht0, ht1, heq⟩ := columnwise_exists_convex_rep S yObs hrow
  have := hM i₁ hi1; have := hM i₂ hi2; rw [heq]; nlinarith

end CompletionRules

end Papers.arxiv_2607_26219
