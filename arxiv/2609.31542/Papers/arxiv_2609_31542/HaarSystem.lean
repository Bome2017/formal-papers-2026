module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dilworth, Denka Kutzarova, Mikhail
   Ostrovskii, Thomas Speckhofer, "Quotients of $L_1$ by subsequences of the Haar system have
   cotype 2", arXiv:2609.31542, https://arxiv.org/abs/2609.31542v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DyadicSquareFunction.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Dyadic Intervals, the Haar System on $[0, 1)$, and Finite-Level $L_1$ Subspaces

This module formalizes the dyadic interval hierarchy, unnormalized Haar system, finite-level step
subspaces $L_1^N \subset L_1([0, 1))$, $L_1$-density of $\bigcup_{N \ge 0} L_1^N$, and the standard
dyadic filtration with its atomic conditional expectation formula for Section 1 and Section 2 of
Dilworth, Kutzarova, Ostrovskii, and Speckhofer, *Quotients of $L_1$ by subsequences of the Haar
system have cotype 2* (`arXiv:2609.31542v1`).

## Main declarations

* `Papers.arxiv_2609_31542.unitIntervalMeasure`: Lebesgue probability measure restricted to
  $[0, 1)$.
* `Papers.arxiv_2609_31542.dyadicIntervals`, `Papers.arxiv_2609_31542.dyadicAtom`,
  `Papers.arxiv_2609_31542.dyadicIntervalsUpTo`,
  `Papers.arxiv_2609_31542.dyadicIntervalsUpToFinset`: the dyadic interval families
  $\mathcal{D}$ and $\mathcal{D}_N$, atomic indexing, and halving structure.
* `Papers.arxiv_2609_31542.haarFunc`, `Papers.arxiv_2609_31542.indLp`,
  `Papers.arxiv_2609_31542.constOneLp`, `Papers.arxiv_2609_31542.haarLp`: pointwise Haar
  functions $h_I = \mathbf{1}_{I^+} - \mathbf{1}_{I^-}$ and their classes in $L_1([0, 1))$.
* `Papers.arxiv_2609_31542.haarLevelSubspace`, `Papers.arxiv_2609_31542.haarSpan`,
  `Papers.arxiv_2609_31542.haarClosedSpan`: finite-level subspaces $L_1^N$ and linear/closed
  spans of Haar subcollections.
* `Papers.arxiv_2609_31542.dyadicStepEquiv`, `Papers.arxiv_2609_31542.haarLevelRep`: linear
  equivalence $\mathbb{R}^{2^{N+1}} \simeq_{\mathbb{R}} L_1^N$ and canonical step-function
  representative on atoms of level $N + 1$.
* `Papers.arxiv_2609_31542.exists_mem_haarLevelSubspace_norm_sub_lt`: $L_1$-density of
  $\bigcup_N L_1^N$.
* `Papers.arxiv_2609_31542.dyadicFiltration`,
  `Papers.arxiv_2609_31542.measurableSet_dyadicFiltration_iff`,
  `Papers.arxiv_2609_31542.condExp_dyadicFiltration_ae_eq`: standard dyadic filtration on
  $\mathbb{R}$ and conditional expectation formula on dyadic atoms.

## Source correspondence

* `main.tex` (Section 1, lines 93–130; Section 2, line 242):
  - Dyadic intervals $\mathcal{D}$ and $\mathcal{D}_N$ (lines 100–108): `dyadicIntervals`,
    `dyadicAtom`, `dyadicIntervalsUpTo`, `dyadicIntervalsUpToFinset`.
  - Haar system $(h_I)_{I \in \mathcal{D}}$ and subspaces $L_1^N$, $Y$ (lines 109–129):
    `unitIntervalMeasure`, `haarFunc`, `indLp`, `constOneLp`, `haarLp`, `haarLevelSubspace`,
    `haarSpan`, `haarClosedSpan`, `dyadicStepEquiv`, `haarLevelRep`,
    `exists_mem_haarLevelSubspace_norm_sub_lt`.
  - Standard dyadic filtration and atomic conditional expectation (Section 2, line 242):
    `dyadicFiltration`, `measurableSet_dyadicFiltration_iff`, `condExp_dyadicFiltration_ae_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_31542

/-! ### 1. Unit-Interval Lebesgue Probability Measure -/

/-- Lebesgue measure on $\mathbb{R}$ restricted to the half-open unit interval $[0, 1)$. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict unitIntervalIco

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict unitIntervalIco := rfl

/-- The half-open unit interval `[0, 1)` is Borel measurable. -/
@[scoped measurability] theorem measurableSet_unitIntervalIco :
    MeasurableSet unitIntervalIco := by
  rw [unitIntervalIco_def]; exact measurableSet_Ico

@[scoped simp] theorem volume_unitIntervalIco : volume unitIntervalIco = 1 := by
  rw [unitIntervalIco_def, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

@[scoped simp] theorem volume_real_unitIntervalIco : volume.real unitIntervalIco = 1 := by
  rw [measureReal_def, volume_unitIntervalIco, ENNReal.toReal_one]

/-- `unitIntervalMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, volume_unitIntervalIco]⟩

/-- Evaluation of `unitIntervalMeasure` on an arbitrary set `s ⊆ ℝ`. -/
theorem unitIntervalMeasure_apply (s : Set ℝ) :
    unitIntervalMeasure s = volume (s ∩ unitIntervalIco) := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply' measurableSet_unitIntervalIco]

/-- On subsets of `[0, 1)`, `unitIntervalMeasure` agrees with Lebesgue `volume`. -/
theorem unitIntervalMeasure_of_subset {s : Set ℝ} (hs : s ⊆ unitIntervalIco) :
    unitIntervalMeasure s = volume s := by
  rw [unitIntervalMeasure_apply, Set.inter_eq_left.mpr hs]

/-- On subsets of `[0, 1)`, `unitIntervalMeasure.real` agrees with `volume.real`. -/
theorem unitIntervalMeasure_real_of_subset {I : Set ℝ} (hI : I ⊆ unitIntervalIco) :
    unitIntervalMeasure.real I = volume.real I := by
  rw [measureReal_def, measureReal_def, unitIntervalMeasure_of_subset hI]

@[simp] theorem unitIntervalMeasure_unitIntervalIco : unitIntervalMeasure unitIntervalIco = 1 := by
  rw [unitIntervalMeasure_of_subset Subset.rfl, volume_unitIntervalIco]

@[simp] theorem unitIntervalMeasure_real_unitIntervalIco :
    unitIntervalMeasure.real unitIntervalIco = 1 := by
  rw [unitIntervalMeasure_real_of_subset Subset.rfl, volume_real_unitIntervalIco]

/-- Integration against `unitIntervalMeasure` equals set integration over `[0, 1)`. -/
theorem integral_unitIntervalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t, f t ∂unitIntervalMeasure = ∫ t in unitIntervalIco, f t := rfl

/-- Set integration against `unitIntervalMeasure` over `s ⊆ [0, 1)` equals Lebesgue set
integration over `s`. -/
theorem setIntegral_unitIntervalMeasure_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℝ} (hs : s ⊆ unitIntervalIco) (f : ℝ → E) :
    ∫ t in s, f t ∂unitIntervalMeasure = ∫ t in s, f t := by
  rw [unitIntervalMeasure_def, Measure.restrict_restrict_of_subset hs]

/-- The complement of `[0, 1)` has `unitIntervalMeasure` zero. -/
@[simp] theorem unitIntervalMeasure_compl : unitIntervalMeasure unitIntervalIcoᶜ = 0 := by
  rw [unitIntervalMeasure_apply, Set.compl_inter_self, measure_empty]

/-- Almost everywhere under `unitIntervalMeasure`, points belong to `[0, 1)`. -/
theorem ae_mem_unitIntervalIco : ∀ᵐ t ∂unitIntervalMeasure, t ∈ unitIntervalIco := by
  rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_unitIntervalIco

/-! ### 2. Dyadic Intervals $\mathcal{D}$, $\mathcal{D}_N$, Atoms, and Halving -/

/-- The family $\mathcal{D} = \{[(i - 1) / 2^n, i / 2^n) : 1 \le i \le 2^n, n \in \mathbb{N}_0\}$
of half-open dyadic subintervals of $[0, 1)$. -/
def dyadicIntervals : Set (Set ℝ) :=
  {I | ∃ (n i : ℕ), 1 ≤ i ∧ i ≤ 2 ^ n ∧
    I = Set.Ico (((i : ℝ) - 1) / (2 : ℝ) ^ n) ((i : ℝ) / (2 : ℝ) ^ n)}

theorem dyadicIntervals_def :
    dyadicIntervals = {I | ∃ (n i : ℕ), 1 ≤ i ∧ i ≤ 2 ^ n ∧
      I = Set.Ico (((i : ℝ) - 1) / (2 : ℝ) ^ n) ((i : ℝ) / (2 : ℝ) ^ n)} := rfl

@[simp, grind =] theorem mem_dyadicIntervals_iff {I : Set ℝ} :
    I ∈ dyadicIntervals ↔ ∃ (n i : ℕ), 1 ≤ i ∧ i ≤ 2 ^ n ∧
      I = Set.Ico (((i : ℝ) - 1) / (2 : ℝ) ^ n) ((i : ℝ) / (2 : ℝ) ^ n) := Iff.rfl

/-- The $j$-th dyadic atom $[j / 2^n, (j + 1) / 2^n)$ at level $n \in \mathbb{N}$. -/
noncomputable def dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  dyadicInterval1D (n : ℤ) (j : ℤ)

theorem dyadicAtom_def (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicAtom n j = dyadicInterval1D (n : ℤ) (j : ℤ) := rfl

/-- Explicit `Set.Ico` form of `dyadicAtom n j`. -/
theorem dyadicAtom_eq_Ico (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicAtom n j = Set.Ico ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n) := by
  rw [dyadicAtom_def, dyadicInterval1D_def, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    ← div_eq_mul_inv]; simp

/-- Every dyadic atom at level `n` is Borel measurable. -/
@[measurability] theorem measurableSet_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    MeasurableSet (dyadicAtom n j) := by
  rw [dyadicAtom_def]; exact measurableSet_dyadicInterval1D _ _

/-- Every dyadic atom is nonempty. -/
theorem dyadicAtom_nonempty (n : ℕ) (j : Fin (2 ^ n)) : (dyadicAtom n j).Nonempty := by
  rw [dyadicAtom_eq_Ico, Set.nonempty_Ico]
  exact div_lt_div_of_pos_right (lt_add_one (j : ℝ)) (by positivity)

/-- Every dyadic atom is contained in `[0, 1)`. -/
theorem dyadicAtom_subset_unitIntervalIco (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicAtom n j ⊆ unitIntervalIco := by
  rw [dyadicAtom_def, unitIntervalIco_def]
  exact dyadicInterval1D_subset_Ico (Int.natCast_nonneg j) (by exact_mod_cast j.isLt)

/-- Equality of dyadic atoms uniquely determines both level and index. -/
theorem dyadicAtom_inj {n₁ n₂ : ℕ} {j₁ : Fin (2 ^ n₁)} {j₂ : Fin (2 ^ n₂)}
    (h : dyadicAtom n₁ j₁ = dyadicAtom n₂ j₂) : n₁ = n₂ ∧ HEq j₁ j₂ := by
  rw [dyadicAtom_def, dyadicAtom_def] at h
  obtain ⟨hn, hj⟩ := dyadicInterval1D_inj h
  have hn' : n₁ = n₂ := Int.ofNat.inj hn
  subst hn'; exact ⟨rfl, heq_of_eq (Fin.ext (Int.ofNat.inj hj))⟩

/-- At a fixed level `n`, `dyadicAtom n` is injective. -/
theorem dyadicAtom_injective (n : ℕ) : Function.Injective (dyadicAtom n) :=
  fun _ _ h ↦ eq_of_heq (dyadicAtom_inj h).2

/-- Distinct dyadic atoms at the same level `n` are disjoint. -/
theorem disjoint_dyadicAtom_of_ne {n : ℕ} {j₁ j₂ : Fin (2 ^ n)} (hne : j₁ ≠ j₂) :
    Disjoint (dyadicAtom n j₁) (dyadicAtom n j₂) := by
  rw [dyadicAtom_def, dyadicAtom_def]
  exact disjoint_dyadicInterval1D_of_ne fun h ↦ hne (Fin.ext (Int.ofNat.inj h))

/-- Pairwise disjointness of `dyadicAtom n` across any set of indices. -/
theorem pairwiseDisjoint_dyadicAtom (n : ℕ) (s : Set (Fin (2 ^ n))) :
    s.PairwiseDisjoint (dyadicAtom n) := fun _ _ _ _ hne ↦ disjoint_dyadicAtom_of_ne hne

/-- The dyadic atoms at level `n` partition `[0, 1)`. -/
theorem iUnion_dyadicAtom (n : ℕ) : (⋃ j : Fin (2 ^ n), dyadicAtom n j) = unitIntervalIco := by
  refine Subset.antisymm (Set.iUnion_subset fun j ↦ dyadicAtom_subset_unitIntervalIco n j) ?_
  intro x hx; rw [mem_unitIntervalIco_iff] at hx
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hprod : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx.1 h2pos.le
  have hk : ⌊x * (2 : ℝ) ^ n⌋₊ < 2 ^ n := by
    rw [Nat.floor_lt hprod]; simpa using mul_lt_mul_of_pos_right hx.2 h2pos
  refine Set.mem_iUnion.mpr ⟨⟨⌊x * (2 : ℝ) ^ n⌋₊, hk⟩, ?_⟩
  rw [dyadicAtom_eq_Ico, Set.mem_Ico, div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
  exact ⟨Nat.floor_le hprod, Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)⟩

/-- Every `dyadicAtom n j` belongs to `dyadicIntervals`. -/
theorem dyadicAtom_mem_dyadicIntervals (n : ℕ) (j : Fin (2 ^ n)) :
    dyadicAtom n j ∈ dyadicIntervals := by
  refine ⟨n, j.val + 1, Nat.le_add_left 1 j.val, j.isLt, ?_⟩
  rw [dyadicAtom_eq_Ico]; push_cast; rw [add_sub_cancel_right]

/-- A set belongs to `dyadicIntervals` iff it equals `dyadicAtom n j` for some `n` and `j`. -/
theorem mem_dyadicIntervals_iff_exists_dyadicAtom {I : Set ℝ} :
    I ∈ dyadicIntervals ↔ ∃ (n : ℕ) (j : Fin (2 ^ n)), I = dyadicAtom n j := by
  refine ⟨?_, fun ⟨n, j, hEq⟩ ↦ hEq ▸ dyadicAtom_mem_dyadicIntervals n j⟩
  rintro ⟨n, i, hi1, hi2, rfl⟩
  refine ⟨n, ⟨i - 1, by omega⟩, ?_⟩
  rw [dyadicAtom_eq_Ico]
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
  simp [hcast]

@[simp] theorem dyadicAtom_zero (j : Fin (2 ^ 0)) : dyadicAtom 0 j = unitIntervalIco := by
  have hj : j.val = 0 := by have := j.isLt; omega
  rw [dyadicAtom_eq_Ico, hj, unitIntervalIco_def]; simp

/-- The unit interval `[0, 1)` is a dyadic interval. -/
theorem unitIntervalIco_mem_dyadicIntervals : unitIntervalIco ∈ dyadicIntervals :=
  dyadicAtom_zero 0 ▸ dyadicAtom_mem_dyadicIntervals 0 0

@[simp] theorem volume_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    volume (dyadicAtom n j) = ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n) := by
  rw [dyadicAtom_def, volume_dyadicInterval1D, zpow_neg, zpow_natCast, one_div]

@[simp] theorem volume_real_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    volume.real (dyadicAtom n j) = (1 : ℝ) / (2 : ℝ) ^ n := by
  rw [dyadicAtom_def, volume_real_dyadicInterval1D, zpow_neg, zpow_natCast, one_div]

@[simp] theorem unitIntervalMeasure_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    unitIntervalMeasure (dyadicAtom n j) = ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n) := by
  rw [unitIntervalMeasure_of_subset (dyadicAtom_subset_unitIntervalIco n j), volume_dyadicAtom]

@[simp] theorem unitIntervalMeasure_real_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    unitIntervalMeasure.real (dyadicAtom n j) = (1 : ℝ) / (2 : ℝ) ^ n := by
  rw [unitIntervalMeasure_real_of_subset (dyadicAtom_subset_unitIntervalIco n j),
    volume_real_dyadicAtom]

/-- The left half of `dyadicAtom n j` is the even child atom at level `n + 1`. -/
@[simp] theorem leftHalfSet_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    leftHalfSet (dyadicAtom n j) =
      dyadicAtom (n + 1) ⟨2 * j.val, by have := j.isLt; rw [pow_succ]; omega⟩ := by
  have hlt : ((j : ℝ) / (2 : ℝ) ^ n) < ((j : ℝ) + 1) / (2 : ℝ) ^ n :=
    div_lt_div_of_pos_right (lt_add_one (j : ℝ)) (by positivity)
  rw [dyadicAtom_eq_Ico n j, leftHalfSet_Ico hlt, leftHalfIco_def, dyadicAtom_eq_Ico]; push_cast
  congr 1
  · rw [pow_succ]; field_simp
  · rw [pow_succ]; field_simp; ring

/-- The right half of `dyadicAtom n j` is the odd child atom at level `n + 1`. -/
@[simp] theorem rightHalfSet_dyadicAtom (n : ℕ) (j : Fin (2 ^ n)) :
    rightHalfSet (dyadicAtom n j) =
      dyadicAtom (n + 1) ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ]; omega⟩ := by
  have hlt : ((j : ℝ) / (2 : ℝ) ^ n) < ((j : ℝ) + 1) / (2 : ℝ) ^ n :=
    div_lt_div_of_pos_right (lt_add_one (j : ℝ)) (by positivity)
  rw [dyadicAtom_eq_Ico n j, rightHalfSet_Ico hlt, rightHalfIco_def, dyadicAtom_eq_Ico]; push_cast
  congr 1
  · rw [pow_succ]; field_simp; ring
  · rw [pow_succ]; field_simp; ring

/-- The left half `leftHalfSet I` of any set `I ⊆ ℝ` is Borel measurable. -/
@[scoped measurability] theorem measurableSet_leftHalfSet (I : Set ℝ) :
    MeasurableSet (leftHalfSet I) := by
  rw [leftHalfSet_def, leftHalfIco_def]; exact measurableSet_Ico

/-- The right half `rightHalfSet I` of any set `I ⊆ ℝ` is Borel measurable. -/
@[scoped measurability] theorem measurableSet_rightHalfSet (I : Set ℝ) :
    MeasurableSet (rightHalfSet I) := by
  rw [rightHalfSet_def, rightHalfIco_def]; exact measurableSet_Ico

/-- For every set `I ⊆ ℝ`, `leftHalfSet I` and `rightHalfSet I` are disjoint. -/
theorem disjoint_leftHalfSet_rightHalfSet (I : Set ℝ) :
    Disjoint (leftHalfSet I) (rightHalfSet I) := by
  rw [leftHalfSet_def, rightHalfSet_def, leftHalfIco_def, rightHalfIco_def]
  exact Set.disjoint_left.2 fun _ hL hR ↦ not_lt_of_ge hR.1 hL.2

/-- Every dyadic interval is Borel measurable. -/
theorem measurableSet_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    MeasurableSet I := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  exact measurableSet_dyadicAtom n j

/-- Every dyadic interval is contained in `[0, 1)`. -/
theorem subset_unitIntervalIco_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    I ⊆ unitIntervalIco := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  exact dyadicAtom_subset_unitIntervalIco n j

/-- Every dyadic interval has strictly positive Lebesgue volume. -/
theorem volume_real_pos_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    0 < volume.real I := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  rw [volume_real_dyadicAtom]; positivity

/-- The left half of a dyadic interval is a dyadic interval. -/
theorem leftHalfSet_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    leftHalfSet I ∈ dyadicIntervals := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  rw [leftHalfSet_dyadicAtom]; exact dyadicAtom_mem_dyadicIntervals _ _

/-- The right half of a dyadic interval is a dyadic interval. -/
theorem rightHalfSet_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    rightHalfSet I ∈ dyadicIntervals := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  rw [rightHalfSet_dyadicAtom]; exact dyadicAtom_mem_dyadicIntervals _ _

/-- Every dyadic interval is the union of its left and right halves. -/
theorem leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals {I : Set ℝ}
    (hI : I ∈ dyadicIntervals) : leftHalfSet I ∪ rightHalfSet I = I := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  have hlt : ((j : ℝ) / (2 : ℝ) ^ n) < ((j : ℝ) + 1) / (2 : ℝ) ^ n :=
    div_lt_div_of_pos_right (lt_add_one (j : ℝ)) (by positivity)
  rw [dyadicAtom_eq_Ico, leftHalfSet_Ico hlt, rightHalfSet_Ico hlt, leftHalfIco_def,
    rightHalfIco_def]
  exact Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)

/-- Both halves of a dyadic interval have volume equal to half the parent volume. -/
theorem volume_real_leftHalfSet_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    volume.real (leftHalfSet I) = volume.real I / 2 := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  rw [leftHalfSet_dyadicAtom, volume_real_dyadicAtom, volume_real_dyadicAtom, pow_succ]; ring

/-- The right half of a dyadic interval has volume equal to half the parent volume. -/
theorem volume_real_rightHalfSet_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    volume.real (rightHalfSet I) = volume.real I / 2 := by
  obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  rw [rightHalfSet_dyadicAtom, volume_real_dyadicAtom, volume_real_dyadicAtom, pow_succ]; ring

/-- Nested/disjoint dichotomy for dyadic atoms when `m ≤ k`: every atom at level `k` is either a
subset of or disjoint from `dyadicAtom m i`. -/
theorem dyadicAtom_subset_or_disjoint {m k : ℕ} (hmk : m ≤ k) (i : Fin (2 ^ m))
    (j : Fin (2 ^ k)) :
    dyadicAtom k j ⊆ dyadicAtom m i ∨ Disjoint (dyadicAtom k j) (dyadicAtom m i) := by
  rw [dyadicAtom_def, dyadicAtom_def]
  exact dyadicInterval1D_subset_or_disjoint (by exact_mod_cast hmk)

/-- Tree dichotomy on `dyadicIntervals`: if `K, I ∈ dyadicIntervals` satisfy `K ⊆ I`, then either
`K = I`, `K ⊆ leftHalfSet I`, or `K ⊆ rightHalfSet I`. -/
theorem eq_or_subset_leftHalfSet_or_subset_rightHalfSet_of_subset {K I : Set ℝ}
    (hK : K ∈ dyadicIntervals) (hI : I ∈ dyadicIntervals) (hsub : K ⊆ I) :
    K = I ∨ K ⊆ leftHalfSet I ∨ K ⊆ rightHalfSet I := by
  obtain ⟨k, jK, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hK
  obtain ⟨m, jI, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  have hvol : volume.real (dyadicAtom k jK) ≤ volume.real (dyadicAtom m jI) :=
    measureReal_mono hsub (by rw [volume_dyadicAtom]; exact ENNReal.ofReal_ne_top)
  rw [volume_real_dyadicAtom, volume_real_dyadicAtom] at hvol
  have hmk : m ≤ k := by
    by_contra hlt
    have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ m := pow_lt_pow_right₀ one_lt_two (by omega)
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hpow]
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · obtain ⟨x, hx⟩ := dyadicAtom_nonempty m jK
    by_contra hne
    have hne_idx : jK ≠ jI := fun hEq ↦ hne (Or.inl (hEq ▸ rfl))
    exact Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hne_idx) hx (hsub hx)
  · right; rw [leftHalfSet_dyadicAtom, rightHalfSet_dyadicAtom]
    obtain ⟨x, hx⟩ := dyadicAtom_nonempty k jK
    have hxI : x ∈ leftHalfSet (dyadicAtom m jI) ∪ rightHalfSet (dyadicAtom m jI) := by
      rw [leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals
        (dyadicAtom_mem_dyadicIntervals m jI)]; exact hsub hx
    rw [leftHalfSet_dyadicAtom, rightHalfSet_dyadicAtom] at hxI
    rcases hxI with hxL | hxR
    · exact Or.inl ((dyadicAtom_subset_or_disjoint hlt _ jK).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hx hxL)
    · exact Or.inr ((dyadicAtom_subset_or_disjoint hlt _ jK).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hx hxR)

/-- The finite collection $\mathcal{D}_N = \{I \in \mathcal{D} : |I| \ge 2^{-N}\}$ of dyadic
intervals of length at least $2^{-N}$. -/
noncomputable def dyadicIntervalsUpTo (N : ℕ) : Set (Set ℝ) :=
  {I ∈ dyadicIntervals | (1 : ℝ) / (2 : ℝ) ^ N ≤ volume.real I}

theorem dyadicIntervalsUpTo_def (N : ℕ) :
    dyadicIntervalsUpTo N = {I ∈ dyadicIntervals | (1 : ℝ) / (2 : ℝ) ^ N ≤ volume.real I} := rfl

@[simp, grind =] theorem mem_dyadicIntervalsUpTo_iff {N : ℕ} {I : Set ℝ} :
    I ∈ dyadicIntervalsUpTo N ↔ I ∈ dyadicIntervals ∧ (1 : ℝ) / (2 : ℝ) ^ N ≤ volume.real I :=
  Iff.rfl

/-- Every finite-level collection $\mathcal{D}_N$ is a subset of $\mathcal{D}$. -/
theorem dyadicIntervalsUpTo_subset_dyadicIntervals (N : ℕ) :
    dyadicIntervalsUpTo N ⊆ dyadicIntervals := fun _ h ↦ h.1

/-- Atomic characterization of $\mathcal{D}_N$: `I ∈ dyadicIntervalsUpTo N` iff
`I = dyadicAtom n j` for some `n ≤ N` and `j : Fin (2 ^ n)`. -/
theorem mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom {N : ℕ} {I : Set ℝ} :
    I ∈ dyadicIntervalsUpTo N ↔ ∃ n ≤ N, ∃ j : Fin (2 ^ n), I = dyadicAtom n j := by
  rw [mem_dyadicIntervalsUpTo_iff, mem_dyadicIntervals_iff_exists_dyadicAtom]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, j, rfl⟩, hle⟩
    rw [volume_real_dyadicAtom] at hle
    have hnN : n ≤ N := by
      by_contra hgt
      have hpow : (2 : ℝ) ^ N < (2 : ℝ) ^ n := pow_lt_pow_right₀ one_lt_two (by omega)
      linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ N) hpow]
    exact ⟨n, hnN, j, rfl⟩
  · rintro ⟨n, hnN, j, rfl⟩
    refine ⟨⟨n, j, rfl⟩, ?_⟩; rw [volume_real_dyadicAtom]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hnN)

/-- Explicit `Finset` enumerating $\mathcal{D}_N$. -/
noncomputable def dyadicIntervalsUpToFinset (N : ℕ) : Finset (Set ℝ) :=
  (Finset.univ : Finset (Σ n : Fin (N + 1), Fin (2 ^ n.val))).map
    ⟨fun p ↦ dyadicAtom p.1.val p.2, fun p₁ p₂ h ↦ by
      obtain ⟨hn, hj⟩ := dyadicAtom_inj h
      cases p₁ with
      | mk n₁ j₁ =>
        cases p₂ with
        | mk n₂ j₂ =>
          have hn' : n₁ = n₂ := Fin.ext hn
          subst hn'; exact congrArg (Sigma.mk n₁) (eq_of_heq hj)⟩

@[simp, grind =] theorem mem_dyadicIntervalsUpToFinset_iff {N : ℕ} {I : Set ℝ} :
    I ∈ dyadicIntervalsUpToFinset N ↔ I ∈ dyadicIntervalsUpTo N := by
  rw [mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom]
  simp only [dyadicIntervalsUpToFinset, Finset.mem_map, Finset.mem_univ, true_and, Sigma.exists]
  exact ⟨fun ⟨n, j, hEq⟩ ↦ ⟨n.val, Nat.lt_succ_iff.mp n.isLt, j, hEq.symm⟩,
    fun ⟨n, hn, j, hEq⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, j, hEq.symm⟩⟩

@[simp] theorem coe_dyadicIntervalsUpToFinset (N : ℕ) :
    (dyadicIntervalsUpToFinset N : Set (Set ℝ)) = dyadicIntervalsUpTo N := by ext I; simp

/-- Every $\mathcal{D}_N$ is a finite set. -/
theorem finite_dyadicIntervalsUpTo (N : ℕ) : (dyadicIntervalsUpTo N).Finite := by
  rw [← coe_dyadicIntervalsUpToFinset]; exact Finset.finite_toSet _

/-- Subtype finiteness instance for `dyadicIntervalsUpTo N`. -/
instance instFiniteDyadicIntervalsUpTo (N : ℕ) : Finite (dyadicIntervalsUpTo N) :=
  (finite_dyadicIntervalsUpTo N).to_subtype

/-- Monotonicity of $\mathcal{D}_N$ in the cutoff level $N$. -/
theorem dyadicIntervalsUpTo_mono : Monotone dyadicIntervalsUpTo := by
  intro M N hMN I hI
  rw [mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom] at hI ⊢
  obtain ⟨n, hnM, j, rfl⟩ := hI; exact ⟨n, hnM.trans hMN, j, rfl⟩

/-- The union of $\mathcal{D}_N$ over all $N \in \mathbb{N}$ equals $\mathcal{D}$. -/
theorem iUnion_dyadicIntervalsUpTo : (⋃ N : ℕ, dyadicIntervalsUpTo N) = dyadicIntervals := by
  refine Subset.antisymm (Set.iUnion_subset dyadicIntervalsUpTo_subset_dyadicIntervals) ?_
  intro I hI; obtain ⟨n, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  exact Set.mem_iUnion.mpr
    ⟨n, mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr ⟨n, le_rfl, j, rfl⟩⟩

/-- The unit interval `[0, 1)` belongs to $\mathcal{D}_N$ for every $N$. -/
theorem unitIntervalIco_mem_dyadicIntervalsUpTo (N : ℕ) :
    unitIntervalIco ∈ dyadicIntervalsUpTo N :=
  mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr
    ⟨0, Nat.zero_le N, 0, (dyadicAtom_zero 0).symm⟩

@[simp] theorem dyadicIntervalsUpTo_zero : dyadicIntervalsUpTo 0 = {unitIntervalIco} := by
  ext I; rw [mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, le_rfl, 0, (dyadicAtom_zero 0).symm⟩⟩
  rintro ⟨n, hn, j, rfl⟩; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  exact dyadicAtom_zero j

/-- If `I ∈ dyadicIntervalsUpTo N`, then `leftHalfSet I ∈ dyadicIntervalsUpTo (N + 1)`. -/
theorem leftHalfSet_mem_dyadicIntervalsUpTo {N : ℕ} {I : Set ℝ}
    (hI : I ∈ dyadicIntervalsUpTo N) : leftHalfSet I ∈ dyadicIntervalsUpTo (N + 1) := by
  obtain ⟨n, hnN, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
  rw [leftHalfSet_dyadicAtom]
  exact mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr
    ⟨n + 1, Nat.add_le_add_right hnN 1, _, rfl⟩

/-- If `I ∈ dyadicIntervalsUpTo N`, then `rightHalfSet I ∈ dyadicIntervalsUpTo (N + 1)`. -/
theorem rightHalfSet_mem_dyadicIntervalsUpTo {N : ℕ} {I : Set ℝ}
    (hI : I ∈ dyadicIntervalsUpTo N) : rightHalfSet I ∈ dyadicIntervalsUpTo (N + 1) := by
  obtain ⟨n, hnN, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
  rw [rightHalfSet_dyadicAtom]
  exact mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr
    ⟨n + 1, Nat.add_le_add_right hnN 1, _, rfl⟩

/-- At level `N + 1` (where `volume.real I = 1 / 2 ^ (N + 1)`), no interval
`K ∈ dyadicIntervalsUpTo N` can be contained in `I`. -/
theorem not_subset_of_mem_dyadicIntervalsUpTo_of_volume_real_eq {N : ℕ} {I K : Set ℝ}
    (hI : I ∈ dyadicIntervals) (hvol : volume.real I = (1 : ℝ) / (2 : ℝ) ^ (N + 1))
    (hK : K ∈ dyadicIntervalsUpTo N) : ¬ K ⊆ I := by
  intro hsub
  obtain ⟨m, jI, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  have hle : volume.real K ≤ volume.real (dyadicAtom m jI) :=
    measureReal_mono hsub (by rw [volume_dyadicAtom]; exact ENNReal.ofReal_ne_top)
  have hge : (1 : ℝ) / (2 : ℝ) ^ N ≤ volume.real K := hK.2
  have hlt : (1 : ℝ) / (2 : ℝ) ^ (N + 1) < (1 : ℝ) / (2 : ℝ) ^ N :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self N))
  linarith

/-- No interval `K ∈ dyadicIntervalsUpTo N` is contained in a level-`N + 1` atom
`dyadicAtom (N + 1) j`. -/
theorem not_subset_dyadicAtom_succ_of_mem_dyadicIntervalsUpTo {N : ℕ} (j : Fin (2 ^ (N + 1)))
    {K : Set ℝ} (hK : K ∈ dyadicIntervalsUpTo N) : ¬ K ⊆ dyadicAtom (N + 1) j :=
  not_subset_of_mem_dyadicIntervalsUpTo_of_volume_real_eq
    (dyadicAtom_mem_dyadicIntervals (N + 1) j) (volume_real_dyadicAtom (N + 1) j) hK

/-! ### 3. The Haar System $(h_I)_{I \in \mathcal{D}}$ and Subspaces of $L_1([0, 1))$ -/

/-- The unnormalized Haar function $h_I = \mathbf{1}_{I^+} - \mathbf{1}_{I^-}$ associated with an
interval $I \subseteq \mathbb{R}$. -/
noncomputable def haarFunc (I : Set ℝ) : ℝ → ℝ :=
  (leftHalfSet I).indicator 1 - (rightHalfSet I).indicator 1

theorem haarFunc_def (I : Set ℝ) :
    haarFunc I = (leftHalfSet I).indicator 1 - (rightHalfSet I).indicator 1 := rfl

@[simp, grind =] theorem haarFunc_apply (I : Set ℝ) (x : ℝ) :
    haarFunc I x = (leftHalfSet I).indicator 1 x - (rightHalfSet I).indicator 1 x := rfl

/-- On the left half of `I`, `haarFunc I` takes the value `1`. -/
theorem haarFunc_of_mem_leftHalfSet {I : Set ℝ} {x : ℝ} (hx : x ∈ leftHalfSet I) :
    haarFunc I x = 1 := by
  simp [hx, Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet I) hx]

/-- On the right half of `I`, `haarFunc I` takes the value `-1`. -/
theorem haarFunc_of_mem_rightHalfSet {I : Set ℝ} {x : ℝ} (hx : x ∈ rightHalfSet I) :
    haarFunc I x = -1 := by
  simp [Set.disjoint_right.mp (disjoint_leftHalfSet_rightHalfSet I) hx, hx]

/-- Outside a dyadic interval `I ∈ dyadicIntervals`, `haarFunc I` vanishes. -/
theorem haarFunc_of_notMem {I : Set ℝ} (hI : I ∈ dyadicIntervals) {x : ℝ} (hx : x ∉ I) :
    haarFunc I x = 0 := by
  rw [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI, Set.mem_union, not_or] at hx
  simp [hx.1, hx.2]

/-- For `I ∈ dyadicIntervals`, `|haarFunc I x|` equals the indicator $\mathbf{1}_I(x)$. -/
theorem abs_haarFunc_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) (x : ℝ) :
    |haarFunc I x| = I.indicator 1 x := by
  by_cases hx : x ∈ I
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    rcases (leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI ▸ hx) with hxL | hxR
    · rw [haarFunc_of_mem_leftHalfSet hxL, abs_one]
    · rw [haarFunc_of_mem_rightHalfSet hxR, abs_neg, abs_one]
  · rw [haarFunc_of_notMem hI hx, Set.indicator_of_notMem hx, abs_zero]

/-- Every pointwise Haar function `haarFunc I` is Borel measurable. -/
@[fun_prop] theorem measurable_haarFunc (I : Set ℝ) : Measurable (haarFunc I) :=
  (measurable_const.indicator (measurableSet_leftHalfSet I)).sub
    (measurable_const.indicator (measurableSet_rightHalfSet I))

/-- Every measurable indicator $\mathbf{1}_E$ belongs to `MemLp · 1 unitIntervalMeasure`. -/
theorem memLp_indicator_one {E : Set ℝ} (hE : MeasurableSet E) :
    MemLp (E.indicator (1 : ℝ → ℝ)) 1 unitIntervalMeasure :=
  MemLp.indicator hE.nullMeasurableSet (memLp_const (1 : ℝ))

/-- The class of $\mathbf{1}_E$ in $L_1([0, 1)) = \mathrm{Lp}\,\mathbb{R}\,1\,\mu_{[0,1)}$. -/
noncomputable def indLp (E : Set ℝ) (hE : MeasurableSet E) : Lp ℝ 1 unitIntervalMeasure :=
  (memLp_indicator_one hE).toLp (E.indicator 1)

theorem indLp_def (E : Set ℝ) (hE : MeasurableSet E) :
    indLp E hE = (memLp_indicator_one hE).toLp (E.indicator 1) := rfl

/-- Equal measurable sets define the same indicator class `indLp` in $L_1([0, 1))$. -/
theorem indLp_congr {E₁ E₂ : Set ℝ} {h₁ : MeasurableSet E₁} {h₂ : MeasurableSet E₂}
    (h : E₁ = E₂) : indLp E₁ h₁ = indLp E₂ h₂ := by
  subst h; rfl

/-- Almost-everywhere representative of `indLp E hE` as `E.indicator 1`. -/
theorem coeFn_indLp (E : Set ℝ) (hE : MeasurableSet E) :
    (indLp E hE : ℝ → ℝ) =ᵐ[unitIntervalMeasure] E.indicator 1 :=
  (memLp_indicator_one hE).coeFn_toLp

/-- Disjoint union additivity for `indLp`. -/
theorem indLp_union_of_disjoint {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    indLp (A ∪ B) (hA.union hB) = indLp A hA + indLp B hB := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_indLp (A ∪ B) (hA.union hB), Lp.coeFn_add (indLp A hA) (indLp B hB),
    coeFn_indLp A hA, coeFn_indLp B hB] with x hxU hxAdd hxA hxB
  rw [hxU, hxAdd, Set.indicator_union_of_disjoint hAB 1]
  change A.indicator 1 x + B.indicator 1 x = (indLp A hA : ℝ → ℝ) x + (indLp B hB : ℝ → ℝ) x
  rw [hxA, hxB]

/-- Norm of `indLp E hE` in `Lp ℝ 1 unitIntervalMeasure`. -/
theorem norm_indLp (E : Set ℝ) (hE : MeasurableSet E) :
    ‖indLp E hE‖ = unitIntervalMeasure.real E := by
  rw [L1.norm_eq_integral_norm]
  have hae : (fun t ↦ ‖(indLp E hE : ℝ → ℝ) t‖) =ᵐ[unitIntervalMeasure]
      E.indicator (1 : ℝ → ℝ) := by
    filter_upwards [coeFn_indLp E hE] with t ht; rw [ht]; by_cases hmem : t ∈ E <;> simp [hmem]
  rw [integral_congr_ae hae, integral_indicator_one hE]

/-- The constant-one class $\mathbf{1}_{[0, 1)} \in L_1([0, 1))$. -/
noncomputable def constOneLp : Lp ℝ 1 unitIntervalMeasure :=
  indLp unitIntervalIco measurableSet_unitIntervalIco

theorem constOneLp_def : constOneLp = indLp unitIntervalIco measurableSet_unitIntervalIco := rfl

/-- Almost-everywhere representative of `constOneLp` as `unitIntervalIco.indicator 1`. -/
theorem coeFn_constOneLp :
    (constOneLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] unitIntervalIco.indicator 1 :=
  coeFn_indLp unitIntervalIco measurableSet_unitIntervalIco

@[simp] theorem norm_constOneLp : ‖constOneLp‖ = 1 := by
  rw [constOneLp_def, norm_indLp, unitIntervalMeasure_real_unitIntervalIco]

/-- Every pointwise Haar function `haarFunc I` belongs to $L_1([0, 1))$. -/
theorem memLp_haarFunc (I : Set ℝ) : MemLp (haarFunc I) 1 unitIntervalMeasure :=
  (memLp_indicator_one (measurableSet_leftHalfSet I)).sub
    (memLp_indicator_one (measurableSet_rightHalfSet I))

/-- The Haar vector $h_I \in L_1([0, 1))$ for an interval $I \subseteq \mathbb{R}$. -/
noncomputable def haarLp (I : Set ℝ) : Lp ℝ 1 unitIntervalMeasure :=
  (memLp_haarFunc I).toLp (haarFunc I)

theorem haarLp_def (I : Set ℝ) : haarLp I = (memLp_haarFunc I).toLp (haarFunc I) := rfl

/-- Almost-everywhere representative of `haarLp I` as the pointwise function `haarFunc I`. -/
theorem coeFn_haarLp (I : Set ℝ) : (haarLp I : ℝ → ℝ) =ᵐ[unitIntervalMeasure] haarFunc I :=
  (memLp_haarFunc I).coeFn_toLp

/-- Decomposition of `haarLp I` as the difference of half-interval indicators in $L_1([0, 1))$. -/
theorem haarLp_eq_sub_indLp (I : Set ℝ) :
    haarLp I =
      indLp (leftHalfSet I) (measurableSet_leftHalfSet I) -
        indLp (rightHalfSet I) (measurableSet_rightHalfSet I) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_haarLp I,
    Lp.coeFn_sub (indLp (leftHalfSet I) (measurableSet_leftHalfSet I))
      (indLp (rightHalfSet I) (measurableSet_rightHalfSet I)),
    coeFn_indLp (leftHalfSet I) (measurableSet_leftHalfSet I),
    coeFn_indLp (rightHalfSet I) (measurableSet_rightHalfSet I)] with t ht hsub hL hR
  rw [ht, haarFunc_apply, hsub, Pi.sub_apply, hL, hR]

/-- For every dyadic interval $I \in \mathcal{D}$, $\|h_I\|_{L_1} = |I|$. -/
theorem norm_haarLp_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    ‖haarLp I‖ = volume.real I := by
  rw [L1.norm_eq_integral_norm]
  have hae : (fun t ↦ ‖(haarLp I : ℝ → ℝ) t‖) =ᵐ[unitIntervalMeasure]
      I.indicator (1 : ℝ → ℝ) := by
    filter_upwards [coeFn_haarLp I] with t ht
    rw [ht, Real.norm_eq_abs, abs_haarFunc_of_mem_dyadicIntervals hI]
  rw [integral_congr_ae hae, integral_indicator_one (measurableSet_of_mem_dyadicIntervals hI),
    unitIntervalMeasure_real_of_subset (subset_unitIntervalIco_of_mem_dyadicIntervals hI)]

/-- Every Haar function $h_I$ for $I \in \mathcal{D}$ is nonzero in $L_1([0, 1))$. -/
theorem haarLp_ne_zero_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    haarLp I ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_haarLp_of_mem_dyadicIntervals hI]
  exact (volume_real_pos_of_mem_dyadicIntervals hI).ne'

/-- The finite-level subspace
$L_1^N = \mathrm{span}(\{\mathbf{1}_{[0, 1)}\} \cup \{h_I : I \in \mathcal{D}_N\})$
of $L_1([0, 1))$. -/
noncomputable def haarLevelSubspace (N : ℕ) : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure) :=
  Submodule.span ℝ ({constOneLp} ∪ haarLp '' dyadicIntervalsUpTo N)

theorem haarLevelSubspace_def (N : ℕ) :
    haarLevelSubspace N =
      Submodule.span ℝ ({constOneLp} ∪ haarLp '' dyadicIntervalsUpTo N) := rfl

/-- The algebraic linear span $\mathrm{span}\{h_I : I \in \mathcal{A}\}$ in $L_1([0, 1))$. -/
noncomputable def haarSpan (𝒜 : Set (Set ℝ)) : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure) :=
  Submodule.span ℝ (haarLp '' 𝒜)

theorem haarSpan_def (𝒜 : Set (Set ℝ)) : haarSpan 𝒜 = Submodule.span ℝ (haarLp '' 𝒜) := rfl

/-- The closed linear span $\overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ in
$L_1([0, 1))$. -/
noncomputable def haarClosedSpan (𝒜 : Set (Set ℝ)) : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure) :=
  (haarSpan 𝒜).topologicalClosure

theorem haarClosedSpan_def (𝒜 : Set (Set ℝ)) :
    haarClosedSpan 𝒜 = (haarSpan 𝒜).topologicalClosure := rfl

/-- The constant-one class `constOneLp` belongs to every finite-level subspace $L_1^N$. -/
theorem constOneLp_mem_haarLevelSubspace (N : ℕ) : constOneLp ∈ haarLevelSubspace N :=
  Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton constOneLp))

/-- Every Haar vector `haarLp I` with $I \in \mathcal{D}_N$ belongs to $L_1^N$. -/
theorem haarLp_mem_haarLevelSubspace {N : ℕ} {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) :
    haarLp I ∈ haarLevelSubspace N :=
  Submodule.subset_span (Set.mem_union_right _ ⟨I, hI, rfl⟩)

/-- Every Haar vector `haarLp I` with $I \in \mathcal{A}$ belongs to `haarSpan 𝒜`. -/
theorem haarLp_mem_haarSpan {𝒜 : Set (Set ℝ)} {I : Set ℝ} (hI : I ∈ 𝒜) :
    haarLp I ∈ haarSpan 𝒜 := Submodule.subset_span ⟨I, hI, rfl⟩

/-- The algebraic Haar span `haarSpan 𝒜` is contained in its closure `haarClosedSpan 𝒜`. -/
theorem le_haarClosedSpan (𝒜 : Set (Set ℝ)) : haarSpan 𝒜 ≤ haarClosedSpan 𝒜 :=
  (haarSpan 𝒜).le_topologicalClosure

/-- The closed Haar span `haarClosedSpan 𝒜` is topologically closed in $L_1([0, 1))$. -/
theorem isClosed_haarClosedSpan (𝒜 : Set (Set ℝ)) :
    IsClosed (haarClosedSpan 𝒜 : Set (Lp ℝ 1 unitIntervalMeasure)) :=
  (haarSpan 𝒜).isClosed_topologicalClosure

/-- Monotonicity of $L_1^N$ in the cutoff level $N$. -/
theorem haarLevelSubspace_mono : Monotone haarLevelSubspace := fun _ _ hMN ↦
  Submodule.span_mono
    (Set.union_subset_union_right _ (Set.image_mono (dyadicIntervalsUpTo_mono hMN)))

/-- Monotonicity of `haarSpan` with respect to inclusion of dyadic subcollections. -/
theorem haarSpan_mono : Monotone haarSpan := fun _ _ h ↦ Submodule.span_mono (Set.image_mono h)

/-- Monotonicity of `haarClosedSpan` with respect to inclusion of dyadic subcollections. -/
theorem haarClosedSpan_mono : Monotone haarClosedSpan :=
  fun _ _ h ↦ Submodule.topologicalClosure_mono (haarSpan_mono h)

/-- For $\mathcal{A} \subseteq \mathcal{D}_N$, the span of $\{h_I : I \in \mathcal{A}\}$ lies in
$L_1^N$. -/
theorem haarSpan_le_haarLevelSubspace {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) : haarSpan 𝒜 ≤ haarLevelSubspace N :=
  Submodule.span_mono ((Set.image_mono h𝒜).trans Set.subset_union_right)

/-- Every finite-level Haar subspace $L_1^N$ is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalHaarLevelSubspace (N : ℕ) :
    FiniteDimensional ℝ (haarLevelSubspace N) :=
  FiniteDimensional.span_of_finite ℝ
    ((Set.finite_singleton constOneLp).union ((finite_dyadicIntervalsUpTo N).image haarLp))

/-- Every finite-level Haar subspace $L_1^N$ is closed in $L_1([0, 1))$. -/
theorem isClosed_haarLevelSubspace (N : ℕ) :
    IsClosed (haarLevelSubspace N : Set (Lp ℝ 1 unitIntervalMeasure)) :=
  (haarLevelSubspace N).isClosed_of_finiteDimensional

/-- For any subcollection $\mathcal{A} \subseteq \mathcal{D}_N$, `haarSpan 𝒜` is closed in
$L_1([0, 1))$. -/
theorem isClosed_haarSpan_of_subset_dyadicIntervalsUpTo {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) :
    IsClosed (haarSpan 𝒜 : Set (Lp ℝ 1 unitIntervalMeasure)) := by
  have : FiniteDimensional ℝ (haarSpan 𝒜) :=
    FiniteDimensional.span_of_finite ℝ (((finite_dyadicIntervalsUpTo N).subset h𝒜).image haarLp)
  exact (haarSpan 𝒜).isClosed_of_finiteDimensional

/-- For $\mathcal{A} \subseteq \mathcal{D}_N$, `haarClosedSpan 𝒜` coincides with `haarSpan 𝒜`. -/
theorem haarClosedSpan_eq_haarSpan_of_subset_dyadicIntervalsUpTo {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) : haarClosedSpan 𝒜 = haarSpan 𝒜 :=
  (isClosed_haarSpan_of_subset_dyadicIntervalsUpTo h𝒜).submodule_topologicalClosure_eq

/-! ### 4. Step Equivalence `dyadicStepEquiv` and Canonical Representative `haarLevelRep` -/

private lemma indLp_eq_add_halves {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    indLp I (measurableSet_of_mem_dyadicIntervals hI) =
      indLp (leftHalfSet I) (measurableSet_leftHalfSet I) +
        indLp (rightHalfSet I) (measurableSet_rightHalfSet I) :=
  (indLp_congr (leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI).symm).trans
    (indLp_union_of_disjoint _ _ (disjoint_leftHalfSet_rightHalfSet I))

private lemma indLp_leftHalfSet_eq {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    indLp (leftHalfSet I) (measurableSet_leftHalfSet I) =
      (1 / 2 : ℝ) • (indLp I (measurableSet_of_mem_dyadicIntervals hI) + haarLp I) := by
  rw [indLp_eq_add_halves hI, haarLp_eq_sub_indLp]; module

private lemma indLp_rightHalfSet_eq {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    indLp (rightHalfSet I) (measurableSet_rightHalfSet I) =
      (1 / 2 : ℝ) • (indLp I (measurableSet_of_mem_dyadicIntervals hI) - haarLp I) := by
  rw [indLp_eq_add_halves hI, haarLp_eq_sub_indLp]; module

/-- Every dyadic atom indicator up to level `N + 1` belongs to `haarLevelSubspace N`. -/
theorem indLp_dyadicAtom_mem_haarLevelSubspace {N k : ℕ} (hk : k ≤ N + 1) (j : Fin (2 ^ k)) :
    indLp (dyadicAtom k j) (measurableSet_dyadicAtom k j) ∈ haarLevelSubspace N := by
  induction k with
  | zero =>
    have hEq : indLp (dyadicAtom 0 j) (measurableSet_dyadicAtom 0 j) = constOneLp := by
      rw [constOneLp_def]; exact indLp_congr (dyadicAtom_zero j)
    rw [hEq]; exact constOneLp_mem_haarLevelSubspace N
  | succ m ih =>
    have hmN : m ≤ N := Nat.succ_le_succ_iff.mp hk
    let p : Fin (2 ^ m) := ⟨j.val / 2, by have hj := j.isLt.trans_eq (pow_succ 2 m); omega⟩
    have hp_ind : indLp (dyadicAtom m p) (measurableSet_dyadicAtom m p) ∈ haarLevelSubspace N :=
      ih (Nat.le_succ_of_le hmN) p
    have hp_haar : haarLp (dyadicAtom m p) ∈ haarLevelSubspace N :=
      haarLp_mem_haarLevelSubspace
        (mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr ⟨m, hmN, p, rfl⟩)
    by_cases hpar : j.val % 2 = 0
    · have hj_eq : dyadicAtom (m + 1) j = leftHalfSet (dyadicAtom m p) := by
        rw [leftHalfSet_dyadicAtom]
        exact congrArg (dyadicAtom (m + 1)) (Fin.ext (by dsimp [p]; omega))
      rw [indLp_congr hj_eq (h₂ := measurableSet_leftHalfSet _),
        indLp_leftHalfSet_eq (dyadicAtom_mem_dyadicIntervals m p)]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hp_ind hp_haar)
    · have hj_eq : dyadicAtom (m + 1) j = rightHalfSet (dyadicAtom m p) := by
        rw [rightHalfSet_dyadicAtom]
        exact congrArg (dyadicAtom (m + 1)) (Fin.ext (by dsimp [p]; omega))
      rw [indLp_congr hj_eq (h₂ := measurableSet_rightHalfSet _),
        indLp_rightHalfSet_eq (dyadicAtom_mem_dyadicIntervals m p)]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hp_ind hp_haar)

private lemma indLp_dyadicAtom_mem_span_atoms {k M : ℕ} (hk : k ≤ M) (j : Fin (2 ^ k)) :
    indLp (dyadicAtom k j) (measurableSet_dyadicAtom k j) ∈
      Submodule.span ℝ (Set.range fun m : Fin (2 ^ M) ↦
        indLp (dyadicAtom M m) (measurableSet_dyadicAtom M m)) := by
  induction hk with
  | refl => exact Submodule.subset_span ⟨j, rfl⟩
  | @step m _ ih =>
    have hsplit : ∀ i : Fin (2 ^ m),
        indLp (dyadicAtom m i) (measurableSet_dyadicAtom m i) ∈
          Submodule.span ℝ (Set.range fun r : Fin (2 ^ (m + 1)) ↦
            indLp (dyadicAtom (m + 1) r) (measurableSet_dyadicAtom (m + 1) r)) := fun i ↦ by
      let iL : Fin (2 ^ (m + 1)) := ⟨2 * i.val, by have := i.isLt; rw [pow_succ]; omega⟩
      let iR : Fin (2 ^ (m + 1)) := ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ]; omega⟩
      have hEq : dyadicAtom m i = dyadicAtom (m + 1) iL ∪ dyadicAtom (m + 1) iR := by
        rw [← leftHalfSet_dyadicAtom, ← rightHalfSet_dyadicAtom,
          leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals
            (dyadicAtom_mem_dyadicIntervals m i)]
      have hdisj : Disjoint (dyadicAtom (m + 1) iL) (dyadicAtom (m + 1) iR) :=
        disjoint_dyadicAtom_of_ne fun h ↦ by
          have := congrArg Fin.val h; dsimp [iL, iR] at this; omega
      rw [(indLp_congr hEq).trans (indLp_union_of_disjoint
        (measurableSet_dyadicAtom (m + 1) iL) (measurableSet_dyadicAtom (m + 1) iR) hdisj)]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨iL, rfl⟩) (Submodule.subset_span ⟨iR, rfl⟩)
    refine Submodule.span_le.mpr ?_ ih
    rintro _ ⟨i, rfl⟩
    exact hsplit i

/-- `haarLevelSubspace N` equals the linear span of the $2^{N+1}$ atom indicators at level
$N + 1$. -/
theorem haarLevelSubspace_eq_span_dyadicAtom (N : ℕ) :
    haarLevelSubspace N =
      Submodule.span ℝ (Set.range fun j : Fin (2 ^ (N + 1)) ↦
        indLp (dyadicAtom (N + 1) j) (measurableSet_dyadicAtom (N + 1) j)) := by
  refine le_antisymm ?_ ?_
  · rw [haarLevelSubspace_def, Submodule.span_le]
    rintro x (hx | ⟨I, hI, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [constOneLp_def, indLp_congr (dyadicAtom_zero 0).symm (h₂ := measurableSet_dyadicAtom 0 0)]
      exact indLp_dyadicAtom_mem_span_atoms (Nat.zero_le (N + 1)) 0
    · obtain ⟨n, hnN, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
      rw [haarLp_eq_sub_indLp,
        indLp_congr (leftHalfSet_dyadicAtom n j) (h₂ := measurableSet_dyadicAtom _ _),
        indLp_congr (rightHalfSet_dyadicAtom n j) (h₂ := measurableSet_dyadicAtom _ _)]
      exact Submodule.sub_mem _
        (indLp_dyadicAtom_mem_span_atoms (Nat.add_le_add_right hnN 1) _)
        (indLp_dyadicAtom_mem_span_atoms (Nat.add_le_add_right hnN 1) _)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact indLp_dyadicAtom_mem_haarLevelSubspace le_rfl j

private lemma setIntegral_dyadicAtom_indLp (M : ℕ) (i j : Fin (2 ^ M)) :
    ∫ t in dyadicAtom M j,
        (indLp (dyadicAtom M i) (measurableSet_dyadicAtom M i) : ℝ → ℝ) t
          ∂unitIntervalMeasure =
      if i = j then (1 : ℝ) / (2 : ℝ) ^ M else 0 := by
  have hae : (indLp (dyadicAtom M i) (measurableSet_dyadicAtom M i) : ℝ → ℝ)
      =ᵐ[unitIntervalMeasure.restrict (dyadicAtom M j)] (dyadicAtom M i).indicator (1 : ℝ → ℝ) :=
    ae_restrict_of_ae (coeFn_indLp _ _)
  rw [integral_congr_ae hae, setIntegral_indicator (measurableSet_dyadicAtom M i)]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [Set.inter_self, show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      setIntegral_const, smul_eq_mul, mul_one, unitIntervalMeasure_real_dyadicAtom]
  · simp only [hij, ↓reduceIte]
    rw [(disjoint_dyadicAtom_of_ne (Ne.symm hij)).inter_eq, setIntegral_empty]

private lemma coeFn_sum_smul_indLp (M : ℕ) (c : Fin (2 ^ M) → ℝ) :
    ((∑ i : Fin (2 ^ M),
        c i • indLp (dyadicAtom M i) (measurableSet_dyadicAtom M i) :
          Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ ∑ i : Fin (2 ^ M), c i * (dyadicAtom M i).indicator 1 t := by
  suffices ∀ s : Finset (Fin (2 ^ M)),
      ((∑ i ∈ s, c i • indLp (dyadicAtom M i) (measurableSet_dyadicAtom M i) :
          Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
        fun t ↦ ∑ i ∈ s, c i * (dyadicAtom M i).indicator 1 t from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 1 unitIntervalMeasure] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let fa : Lp ℝ 1 unitIntervalMeasure :=
      indLp (dyadicAtom M a) (measurableSet_dyadicAtom M a)
    let fs : Lp ℝ 1 unitIntervalMeasure :=
      ∑ i ∈ s, c i • indLp (dyadicAtom M i) (measurableSet_dyadicAtom M i)
    filter_upwards [Lp.coeFn_add (c a • fa) fs, Lp.coeFn_smul (c a) fa,
      coeFn_indLp (dyadicAtom M a) (measurableSet_dyadicAtom M a), ih]
      with t hadd hsmul hind hs
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hind, smul_eq_mul, hs, Finset.sum_insert ha]

private lemma dyadicStep_left_inv (N : ℕ) (c : Fin (2 ^ (N + 1)) → ℝ) :
    (fun j : Fin (2 ^ (N + 1)) ↦
      (2 : ℝ) ^ (N + 1) *
        ∫ t in dyadicAtom (N + 1) j,
          (∑ i : Fin (2 ^ (N + 1)),
            c i • indLp (dyadicAtom (N + 1) i) (measurableSet_dyadicAtom (N + 1) i) :
              Lp ℝ 1 unitIntervalMeasure) t ∂unitIntervalMeasure) = c := by
  ext j
  have hae := ae_restrict_of_ae (s := dyadicAtom (N + 1) j) (coeFn_sum_smul_indLp (N + 1) c)
  rw [integral_congr_ae hae,
    integral_finsetSum Finset.univ (f := fun i t ↦ c i * (dyadicAtom (N + 1) i).indicator 1 t)
      fun i _ ↦ (((integrable_const (1 : ℝ)).indicator
        (measurableSet_dyadicAtom (N + 1) i)).const_mul (c i)).integrableOn]
  have hterm : ∀ i : Fin (2 ^ (N + 1)),
      (∫ t in dyadicAtom (N + 1) j, c i * (dyadicAtom (N + 1) i).indicator 1 t
        ∂unitIntervalMeasure) =
        if i = j then c i * ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) else 0 := fun i ↦ by
    rw [integral_const_mul]
    have h1 := setIntegral_dyadicAtom_indLp (N + 1) i j
    have hae_i := ae_restrict_of_ae (s := dyadicAtom (N + 1) j)
      (coeFn_indLp (dyadicAtom (N + 1) i) (measurableSet_dyadicAtom (N + 1) i))
    rw [integral_congr_ae hae_i] at h1; rw [h1]; split_ifs <;> ring
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ↓reduceIte]; field_simp

/-- Linear equivalence $\mathbb{R}^{2^{N+1}} \simeq_{\mathbb{R}} L_1^N$ identifying a coefficient
vector $c$ with $\sum_{j} c_j \mathbf{1}_{\mathrm{dyadicAtom}(N + 1, j)}$ in $L_1^N$. -/
noncomputable def dyadicStepEquiv (N : ℕ) :
    (Fin (2 ^ (N + 1)) → ℝ) ≃ₗ[ℝ] haarLevelSubspace N :=
  { toFun := fun c ↦ ⟨∑ i : Fin (2 ^ (N + 1)),
      c i • indLp (dyadicAtom (N + 1) i) (measurableSet_dyadicAtom (N + 1) i),
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i)
        (indLp_dyadicAtom_mem_haarLevelSubspace le_rfl i)⟩
    map_add' := fun c₁ c₂ ↦ by
      ext1; simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r c ↦ by
      ext1
      simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
        Finset.smul_sum]
    invFun := fun f j ↦ (2 : ℝ) ^ (N + 1) *
      ∫ t in dyadicAtom (N + 1) j, (f : Lp ℝ 1 unitIntervalMeasure) t ∂unitIntervalMeasure
    left_inv := by intro c; exact dyadicStep_left_inv N c
    right_inv := by
      intro f
      have hmem : (f : Lp ℝ 1 unitIntervalMeasure) ∈
          Submodule.span ℝ (Set.range fun j : Fin (2 ^ (N + 1)) ↦
            indLp (dyadicAtom (N + 1) j) (measurableSet_dyadicAtom (N + 1) j)) :=
        haarLevelSubspace_eq_span_dyadicAtom N ▸ f.2
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
      ext1; dsimp only
      rw [← hc]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [congrFun (dyadicStep_left_inv N c) i] }

@[simp] theorem coe_dyadicStepEquiv_apply (N : ℕ) (c : Fin (2 ^ (N + 1)) → ℝ) :
    (dyadicStepEquiv N c : Lp ℝ 1 unitIntervalMeasure) =
      ∑ j : Fin (2 ^ (N + 1)),
        c j • indLp (dyadicAtom (N + 1) j) (measurableSet_dyadicAtom (N + 1) j) := rfl

@[simp] theorem dyadicStepEquiv_symm_apply (N : ℕ) (f : haarLevelSubspace N)
    (j : Fin (2 ^ (N + 1))) :
    (dyadicStepEquiv N).symm f j =
      (2 : ℝ) ^ (N + 1) *
        ∫ t in dyadicAtom (N + 1) j, (f : Lp ℝ 1 unitIntervalMeasure) t ∂unitIntervalMeasure := rfl

/-- Canonical pointwise step-function representative on $\mathbb{R}$ for $f \in L_1([0, 1))$ at
dyadic resolution $N + 1$: constant on each `dyadicAtom (N + 1) j` with value equal to the
cell average $2^{N+1} \int_{\mathrm{dyadicAtom}(N+1, j)} f\, d\mu_{[0,1)}$, and $0$ outside
$[0, 1)$. -/
noncomputable def haarLevelRep (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ (N + 1)),
    (dyadicAtom (N + 1) j).indicator
      (fun _ ↦ (2 : ℝ) ^ (N + 1) * ∫ t in dyadicAtom (N + 1) j, f t ∂unitIntervalMeasure) x

theorem haarLevelRep_def (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure) (x : ℝ) :
    haarLevelRep N f x =
      ∑ j : Fin (2 ^ (N + 1)),
        (dyadicAtom (N + 1) j).indicator
          (fun _ ↦ (2 : ℝ) ^ (N + 1) * ∫ t in dyadicAtom (N + 1) j, f t ∂unitIntervalMeasure) x :=
  rfl

/-- Evaluation of `haarLevelRep N f` on `dyadicAtom (N + 1) j`. -/
theorem haarLevelRep_of_mem_dyadicAtom (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure)
    {j : Fin (2 ^ (N + 1))} {x : ℝ} (hx : x ∈ dyadicAtom (N + 1) j) :
    haarLevelRep N f x =
      (2 : ℝ) ^ (N + 1) * ∫ t in dyadicAtom (N + 1) j, f t ∂unitIntervalMeasure := by
  rw [haarLevelRep_def, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · exact fun i _ hij ↦
      Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hx) _
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- Outside `[0, 1)`, `haarLevelRep N f` vanishes identically. -/
theorem haarLevelRep_of_notMem_unitIntervalIco (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure)
    {x : ℝ} (hx : x ∉ unitIntervalIco) : haarLevelRep N f x = 0 := by
  rw [haarLevelRep_def]
  exact Finset.sum_eq_zero fun j _ ↦
    Set.indicator_of_notMem (fun hj ↦ hx (dyadicAtom_subset_unitIntervalIco (N + 1) j hj)) _

/-- The canonical step representative `haarLevelRep N f` is Borel measurable. -/
@[fun_prop] theorem measurable_haarLevelRep (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure) :
    Measurable (haarLevelRep N f) :=
  Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator (measurableSet_dyadicAtom (N + 1) j)

/-- For every `f ∈ haarLevelSubspace N`, `haarLevelRep N f` agrees with `f` almost everywhere
under `unitIntervalMeasure`. -/
theorem haarLevelRep_ae_eq {N : ℕ} {f : Lp ℝ 1 unitIntervalMeasure}
    (hf : f ∈ haarLevelSubspace N) : haarLevelRep N f =ᵐ[unitIntervalMeasure] f := by
  let c : Fin (2 ^ (N + 1)) → ℝ := (dyadicStepEquiv N).symm ⟨f, hf⟩
  have hf_sum : f = ∑ j : Fin (2 ^ (N + 1)),
      c j • indLp (dyadicAtom (N + 1) j) (measurableSet_dyadicAtom (N + 1) j) := by
    have h := congrArg Subtype.val ((dyadicStepEquiv N).apply_symm_apply ⟨f, hf⟩)
    rw [coe_dyadicStepEquiv_apply] at h
    exact h.symm
  filter_upwards [hf_sum ▸ coeFn_sum_smul_indLp (N + 1) c] with x hx
  rw [hx, haarLevelRep_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hmem : x ∈ dyadicAtom (N + 1) j
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    simp [c]
  · simp [hmem]

@[simp] theorem haarLevelRep_zero (N : ℕ) : haarLevelRep N 0 = 0 := by
  ext x; rw [haarLevelRep_def, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hae : ((0 : Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ)
      =ᵐ[unitIntervalMeasure.restrict (dyadicAtom (N + 1) j)] 0 :=
    ae_restrict_of_ae (Lp.coeFn_zero ℝ 1 unitIntervalMeasure)
  rw [integral_congr_ae hae]; simp

/-- Linearity of `haarLevelRep N` under addition. -/
@[simp] theorem haarLevelRep_add (N : ℕ) (f g : Lp ℝ 1 unitIntervalMeasure) :
    haarLevelRep N (f + g) = haarLevelRep N f + haarLevelRep N g := by
  ext x
  rw [Pi.add_apply, haarLevelRep_def, haarLevelRep_def, haarLevelRep_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hae : ((f + g : Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ)
      =ᵐ[unitIntervalMeasure.restrict (dyadicAtom (N + 1) j)] (f : ℝ → ℝ) + (g : ℝ → ℝ) :=
    ae_restrict_of_ae (Lp.coeFn_add f g)
  by_cases hx : x ∈ dyadicAtom (N + 1) j
  · simp only [Set.indicator_of_mem hx, integral_congr_ae hae, Pi.add_def,
      integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn,
      mul_add]
  · simp [hx]

/-- Linearity of `haarLevelRep N` under real scalar multiplication. -/
@[simp] theorem haarLevelRep_smul (N : ℕ) (r : ℝ) (f : Lp ℝ 1 unitIntervalMeasure) :
    haarLevelRep N (r • f) = r • haarLevelRep N f := by
  ext x; rw [Pi.smul_apply, smul_eq_mul, haarLevelRep_def, haarLevelRep_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hae : ((r • f : Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ)
      =ᵐ[unitIntervalMeasure.restrict (dyadicAtom (N + 1) j)] r • (f : ℝ → ℝ) :=
    ae_restrict_of_ae (Lp.coeFn_smul r f)
  by_cases hx : x ∈ dyadicAtom (N + 1) j
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, integral_congr_ae hae, Pi.smul_def]
    simp only [smul_eq_mul, integral_const_mul]; ring
  · simp [hx]

@[simp] theorem haarLevelRep_neg (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure) :
    haarLevelRep N (-f) = -haarLevelRep N f := by simpa using haarLevelRep_smul N (-1 : ℝ) f

@[simp] theorem haarLevelRep_sub (N : ℕ) (f g : Lp ℝ 1 unitIntervalMeasure) :
    haarLevelRep N (f - g) = haarLevelRep N f - haarLevelRep N g := by
  rw [sub_eq_add_neg, haarLevelRep_add, haarLevelRep_neg, sub_eq_add_neg]

/-- Linearity of `haarLevelRep N` over finite sums. -/
theorem haarLevelRep_sum {ι : Type*} (N : ℕ) (s : Finset ι)
    (v : ι → Lp ℝ 1 unitIntervalMeasure) :
    haarLevelRep N (∑ i ∈ s, v i) = ∑ i ∈ s, haarLevelRep N (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, haarLevelRep_add, ih, Finset.sum_insert ha]

/-- For `k ≤ N + 1`, the canonical step representative of `indLp (dyadicAtom k m) _` is the exact
pointwise indicator `(dyadicAtom k m).indicator 1`. -/
theorem haarLevelRep_indLp_dyadicAtom {N k : ℕ} (hk : k ≤ N + 1) (m : Fin (2 ^ k)) :
    haarLevelRep N (indLp (dyadicAtom k m) (measurableSet_dyadicAtom k m)) =
      (dyadicAtom k m).indicator 1 := by
  ext x; by_cases hxI : x ∈ unitIntervalIco
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ hxI)
    rw [haarLevelRep_of_mem_dyadicAtom N _ hj]
    have hae := ae_restrict_of_ae (s := dyadicAtom (N + 1) j)
      (coeFn_indLp (dyadicAtom k m) (measurableSet_dyadicAtom k m))
    rw [integral_congr_ae hae, setIntegral_indicator (measurableSet_dyadicAtom k m)]
    rcases dyadicAtom_subset_or_disjoint hk m j with hsub | hdisj
    · rw [Set.inter_eq_left.mpr hsub, Set.indicator_of_mem (hsub hj), Pi.one_apply,
        show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl, setIntegral_const, smul_eq_mul, mul_one,
        unitIntervalMeasure_real_dyadicAtom]; field_simp
    · rw [hdisj.inter_eq, setIntegral_empty, mul_zero,
        Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hj)]
  · rw [haarLevelRep_of_notMem_unitIntervalIco N _ hxI,
      Set.indicator_of_notMem (fun hm ↦ hxI (dyadicAtom_subset_unitIntervalIco k m hm))]

/-- The canonical representative of `constOneLp` is `unitIntervalIco.indicator 1`. -/
@[simp] theorem haarLevelRep_constOneLp (N : ℕ) :
    haarLevelRep N constOneLp = unitIntervalIco.indicator 1 := by
  rw [constOneLp_def, indLp_congr (dyadicAtom_zero 0).symm (h₂ := measurableSet_dyadicAtom 0 0),
    haarLevelRep_indLp_dyadicAtom (Nat.zero_le (N + 1)), dyadicAtom_zero]

/-- For every `I ∈ dyadicIntervalsUpTo N`, the canonical step representative of `haarLp I` is
the exact pointwise Haar function `haarFunc I`. -/
theorem haarLevelRep_haarLp {N : ℕ} {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) :
    haarLevelRep N (haarLp I) = haarFunc I := by
  obtain ⟨n, hnN, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
  rw [haarLp_eq_sub_indLp,
    indLp_congr (leftHalfSet_dyadicAtom n j) (h₂ := measurableSet_dyadicAtom _ _),
    indLp_congr (rightHalfSet_dyadicAtom n j) (h₂ := measurableSet_dyadicAtom _ _),
    haarLevelRep_sub, haarLevelRep_indLp_dyadicAtom (Nat.add_le_add_right hnN 1),
    haarLevelRep_indLp_dyadicAtom (Nat.add_le_add_right hnN 1),
    ← leftHalfSet_dyadicAtom, ← rightHalfSet_dyadicAtom, haarFunc_def]

/-- For `f ∈ haarLevelSubspace N`, `f` is almost everywhere strictly positive on `[0, 1)` iff
`haarLevelRep N f` is strictly positive everywhere on `[0, 1)`. -/
theorem ae_pos_iff_forall_haarLevelRep_pos {N : ℕ} {f : Lp ℝ 1 unitIntervalMeasure}
    (hf : f ∈ haarLevelSubspace N) :
    (∀ᵐ t ∂unitIntervalMeasure, 0 < f t) ↔ ∀ t ∈ unitIntervalIco, 0 < haarLevelRep N f t := by
  refine ⟨fun hpos t ht ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ ht)
    have hae : ∀ᵐ s ∂unitIntervalMeasure, 0 < haarLevelRep N f s := by
      filter_upwards [haarLevelRep_ae_eq hf, hpos] with s hs hfs; rwa [hs]
    have hmeas_pos : unitIntervalMeasure (dyadicAtom (N + 1) j) ≠ 0 := by
      rw [unitIntervalMeasure_dyadicAtom]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hne : (dyadicAtom (N + 1) j ∩ {s | 0 < haarLevelRep N f s}).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : dyadicAtom (N + 1) j ⊆ {s | ¬ 0 < haarLevelRep N f s} := fun s hs hlt ↦
        Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hs, hlt⟩
      exact hmeas_pos (measure_mono_null hsub (ae_iff.mp hae))
    obtain ⟨s, hs_atom, hs_pos⟩ := hne
    rwa [haarLevelRep_of_mem_dyadicAtom N f hj, ← haarLevelRep_of_mem_dyadicAtom N f hs_atom]
  · filter_upwards [haarLevelRep_ae_eq hf, ae_mem_unitIntervalIco] with t ht_eq ht_mem
    rw [← ht_eq]; exact hpos t ht_mem

/-- Every `haarLevelRep N f` is uniformly bounded on $\mathbb{R}$. -/
theorem exists_abs_haarLevelRep_le (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |haarLevelRep N f t| ≤ M := by
  let j₀ : Fin (2 ^ (N + 1)) := ⟨0, by positivity⟩
  have hne : (Finset.univ : Finset (Fin (2 ^ (N + 1)))).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  let c : Fin (2 ^ (N + 1)) → ℝ := fun j ↦
    |(2 : ℝ) ^ (N + 1) * ∫ s in dyadicAtom (N + 1) j, f s ∂unitIntervalMeasure|
  refine ⟨Finset.univ.sup' hne c, le_trans (abs_nonneg _) (Finset.le_sup' c (Finset.mem_univ j₀)),
    fun t ↦ ?_⟩
  by_cases ht : t ∈ unitIntervalIco
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ ht)
    rw [haarLevelRep_of_mem_dyadicAtom N f hj]; exact Finset.le_sup' c (Finset.mem_univ j)
  · rw [haarLevelRep_of_notMem_unitIntervalIco N f ht, abs_zero]
    exact le_trans (abs_nonneg _) (Finset.le_sup' c (Finset.mem_univ j₀))

/-- If `haarLevelRep N f` is strictly positive on `[0, 1)`, then it is uniformly bounded away from
`0` and `∞` on `[0, 1)`. -/
theorem exists_pos_bounds_haarLevelRep {N : ℕ} {f : Lp ℝ 1 unitIntervalMeasure}
    (hpos : ∀ t ∈ unitIntervalIco, 0 < haarLevelRep N f t) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ unitIntervalIco, m ≤ haarLevelRep N f t ∧ haarLevelRep N f t ≤ M := by
  have hne : (Finset.univ : Finset (Fin (2 ^ (N + 1)))).Nonempty := ⟨⟨0, by positivity⟩, by simp⟩
  let c : Fin (2 ^ (N + 1)) → ℝ := fun j ↦
    (2 : ℝ) ^ (N + 1) * ∫ s in dyadicAtom (N + 1) j, f s ∂unitIntervalMeasure
  have hc_pos : ∀ j : Fin (2 ^ (N + 1)), 0 < c j := fun j ↦ by
    obtain ⟨s, hs⟩ := dyadicAtom_nonempty (N + 1) j
    have hs_pos := hpos s (dyadicAtom_subset_unitIntervalIco (N + 1) j hs)
    rwa [haarLevelRep_of_mem_dyadicAtom N f hs] at hs_pos
  refine ⟨Finset.univ.inf' hne c, Finset.univ.sup' hne c,
    (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hc_pos j, fun t ht ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ ht)
  rw [haarLevelRep_of_mem_dyadicAtom N f hj]
  exact ⟨Finset.inf'_le c (Finset.mem_univ j), Finset.le_sup' c (Finset.mem_univ j)⟩

/-- Uniform positive lower and upper bounds on `[0, 1)` for `haarLevelRep N f` when
`f ∈ haarLevelSubspace N` satisfies `0 < f` almost everywhere. -/
theorem exists_pos_bounds_haarLevelRep_of_ae_pos {N : ℕ} {f : Lp ℝ 1 unitIntervalMeasure}
    (hf : f ∈ haarLevelSubspace N) (hpos : ∀ᵐ t ∂unitIntervalMeasure, 0 < f t) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ unitIntervalIco, m ≤ haarLevelRep N f t ∧ haarLevelRep N f t ≤ M :=
  exists_pos_bounds_haarLevelRep ((ae_pos_iff_forall_haarLevelRep_pos hf).mp hpos)

/-! ### 5. $L_1$-Density of $\bigcup_{N \ge 0} L_1^N$ -/

/-- The union $\bigcup_{N \in \mathbb{N}} L_1^N$ of finite-level Haar subspaces is dense in
$L_1([0, 1))$: every $f \in L_1([0, 1))$ can be approximated within any $\varepsilon > 0$ by some
$g \in L_1^N$. -/
theorem exists_mem_haarLevelSubspace_norm_sub_lt (f : Lp ℝ 1 unitIntervalMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ g ∈ haarLevelSubspace N, ‖f - g‖ < ε := by
  have : unitIntervalMeasure.WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top
      (by rw [volume_unitIntervalIco]; exact ENNReal.one_ne_top)
  have hdense :=
    BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ (p := 1) ENNReal.one_ne_top
  obtain ⟨u, hu_dist⟩ := Metric.denseRange_iff.mp hdense f (ε / 3) (by positivity)
  rw [dist_eq_norm] at hu_dist
  have huc : UniformContinuousOn u (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous u.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / δ) one_lt_two
  have hmesh : (1 : ℝ) / (2 : ℝ) ^ (N + 1) < δ := by
    have hpow_lt : 1 / δ < (2 : ℝ) ^ (N + 1) :=
      hN.trans (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self N))
    rwa [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hδ_pos]
  let c : Fin (2 ^ (N + 1)) → ℝ := fun j ↦ u ((j : ℝ) / (2 : ℝ) ^ (N + 1))
  let g : Lp ℝ 1 unitIntervalMeasure := dyadicStepEquiv N c
  have hg_mem : g ∈ haarLevelSubspace N := (dyadicStepEquiv N c).2
  have hae_bound : ∀ᵐ t ∂unitIntervalMeasure,
      ‖(BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u - g) t‖ ≤ ε / 3 := by
    filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u) g,
      BoundedContinuousFunction.coeFn_toLp 1 unitIntervalMeasure ℝ u,
      coe_dyadicStepEquiv_apply N c ▸ coeFn_sum_smul_indLp (N + 1) c,
      ae_mem_unitIntervalIco] with t hsub hu hg ht
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ ht)
    have hgt : g t = c j := by
      rw [hg, Finset.sum_eq_single j]
      · simp [hj]
      · exact fun i _ hij ↦ by
          rw [Set.indicator_of_notMem
            (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hj), mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    rw [hsub, Pi.sub_apply, hu, hgt]
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hj_Icc : ((j : ℝ) / (2 : ℝ) ^ (N + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)⟩
    have hdist_lt : dist t ((j : ℝ) / (2 : ℝ) ^ (N + 1)) < δ := by
      rw [dyadicAtom_eq_Ico, Set.mem_Ico] at hj
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
      have hlen : ((j : ℝ) + 1) / (2 : ℝ) ^ (N + 1) - (j : ℝ) / (2 : ℝ) ^ (N + 1) =
          1 / (2 : ℝ) ^ (N + 1) := by ring
      linarith
    rw [← dist_eq_norm]
    exact (hδ t ht_Icc _ hj_Icc hdist_lt).le
  have huniv : measureUnivNNReal unitIntervalMeasure = 1 := by ext; simp [measureUnivNNReal]
  have hnorm_ug : ‖BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u - g‖ ≤ ε / 3 := by
    simpa [huniv] using Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε / 3) hae_bound
  refine ⟨N, g, hg_mem, ?_⟩
  calc ‖f - g‖
      = ‖(f - BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u) +
          (BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u - g)‖ := by abel_nf
    _ ≤ ‖f - BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u‖ +
          ‖BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ u - g‖ := norm_add_le _ _
    _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le hu_dist hnorm_ug
    _ < ε := by linarith

/-! ### 6. Standard Dyadic Filtration and Conditional Expectation on Atoms -/

/-- The standard dyadic filtration on $\mathbb{R}$, where $\mathcal{F}_k$ is generated by the
$2^k$ dyadic atoms at level $k$. -/
noncomputable def dyadicFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq k := MeasurableSpace.generateFrom (Set.range (dyadicAtom k))
  mono' := monotone_nat_of_le_succ fun k ↦ MeasurableSpace.generateFrom_le <| by
    rintro _ ⟨j, rfl⟩
    rw [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals
      (dyadicAtom_mem_dyadicIntervals k j), leftHalfSet_dyadicAtom, rightHalfSet_dyadicAtom]
    exact MeasurableSet.union
      (MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩)
      (MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩)
  le' k := MeasurableSpace.generateFrom_le <| by
    rintro _ ⟨j, rfl⟩; exact measurableSet_dyadicAtom k j

@[simp] theorem dyadicFiltration_apply (k : ℕ) :
    dyadicFiltration k = MeasurableSpace.generateFrom (Set.range (dyadicAtom k)) := rfl

/-- Every level-`k` dyadic atom is measurable with respect to `dyadicFiltration k`. -/
@[measurability] theorem measurableSet_dyadicFiltration_dyadicAtom (k : ℕ) (j : Fin (2 ^ k)) :
    MeasurableSet[dyadicFiltration k] (dyadicAtom k j) :=
  MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩

/-- Any dyadic atom at level `m ≤ k` is `dyadicFiltration k`-measurable. -/
theorem measurableSet_dyadicFiltration_of_le {m k : ℕ} (hmk : m ≤ k) (j : Fin (2 ^ m)) :
    MeasurableSet[dyadicFiltration k] (dyadicAtom m j) :=
  dyadicFiltration.mono hmk _ (measurableSet_dyadicFiltration_dyadicAtom m j)

/-- The unit interval `[0, 1)` is `dyadicFiltration k`-measurable for every level `k`. -/
@[measurability] theorem measurableSet_dyadicFiltration_unitIntervalIco (k : ℕ) :
    MeasurableSet[dyadicFiltration k] unitIntervalIco := by
  rw [← dyadicAtom_zero 0]; exact measurableSet_dyadicFiltration_of_le (Nat.zero_le k) 0

private noncomputable def dyadicCellUnion (k : ℕ) (S : Finset (Fin (2 ^ k))) (b : Bool) :
    Set ℝ :=
  (⋃ j ∈ S, dyadicAtom k j) ∪ (if b then unitIntervalIcoᶜ else ∅)

private lemma mem_dyadicCellUnion_of_mem_atom {k : ℕ} {S : Finset (Fin (2 ^ k))} {b : Bool}
    {j : Fin (2 ^ k)} {x : ℝ} (hx : x ∈ dyadicAtom k j) :
    x ∈ dyadicCellUnion k S b ↔ j ∈ S := by
  have hxI : x ∈ unitIntervalIco := dyadicAtom_subset_unitIntervalIco k j hx
  rw [dyadicCellUnion, Set.mem_union]
  refine ⟨?_, fun hj ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩)⟩
  rintro (hxU | hb)
  · obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp hxU
    obtain rfl : i = j := by
      by_contra hne; exact Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hne) hxi hx
    exact hiS
  · cases b
    · exact False.elim hb
    · exact (hb hxI).elim

private lemma mem_dyadicCellUnion_of_notMem {k : ℕ} {S : Finset (Fin (2 ^ k))} {b : Bool}
    {x : ℝ} (hx : x ∉ unitIntervalIco) :
    x ∈ dyadicCellUnion k S b ↔ b = true := by
  rw [dyadicCellUnion, Set.mem_union]
  refine ⟨?_, fun hb ↦ Or.inr (by subst hb; exact hx)⟩
  rintro (hxU | hb)
  · obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hxU
    exact (hx (dyadicAtom_subset_unitIntervalIco k i hxi)).elim
  · cases b
    · exact False.elim hb
    · rfl

/-- Exact description of `dyadicFiltration k`-measurable sets: unions of a finite collection of
level-`k` dyadic atoms together with optionally `[0, 1)ᶜ`. -/
theorem measurableSet_dyadicFiltration_iff (k : ℕ) (B : Set ℝ) :
    MeasurableSet[dyadicFiltration k] B ↔
      ∃ (S : Finset (Fin (2 ^ k))) (b : Bool),
        B = (⋃ j ∈ S, dyadicAtom k j) ∪ (if b then unitIntervalIcoᶜ else ∅) := by
  classical
  let mCell : MeasurableSpace ℝ :=
    { MeasurableSet' := fun A ↦ ∃ S b, A = dyadicCellUnion k S b
      measurableSet_empty := ⟨∅, false, by simp [dyadicCellUnion]⟩
      measurableSet_compl := fun A ⟨S, b, hA⟩ ↦ by
        refine ⟨Finset.univ \ S, !b, ?_⟩; ext x; rw [hA, Set.mem_compl_iff]
        by_cases hx : x ∈ unitIntervalIco
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom k ▸ hx)
          rw [mem_dyadicCellUnion_of_mem_atom hj, mem_dyadicCellUnion_of_mem_atom hj]; simp
        · rw [mem_dyadicCellUnion_of_notMem hx, mem_dyadicCellUnion_of_notMem hx]
          cases b <;> simp
      measurableSet_iUnion := fun f hf ↦ by
        choose S b hfb using hf
        refine ⟨Finset.univ.filter (fun j ↦ ∃ n : ℕ, j ∈ S n), decide (∃ n : ℕ, b n = true), ?_⟩
        ext x; rw [Set.mem_iUnion]
        by_cases hx : x ∈ unitIntervalIco
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom k ▸ hx)
          simp_rw [hfb, mem_dyadicCellUnion_of_mem_atom hj]; simp
        · simp_rw [hfb, mem_dyadicCellUnion_of_notMem hx]; simp }
  have hm_eq : dyadicFiltration k = mCell := by
    refine le_antisymm ?_ ?_
    · rw [dyadicFiltration_apply]; refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨j, rfl⟩; exact ⟨{j}, false, by simp [dyadicCellUnion]⟩
    · intro A ⟨S, b, hA⟩; rw [hA]
      refine MeasurableSet.union
        (Finset.measurableSet_biUnion S fun j _ ↦ measurableSet_dyadicFiltration_dyadicAtom k j) ?_
      cases b
      · exact @MeasurableSet.empty _ (dyadicFiltration k)
      · exact (measurableSet_dyadicFiltration_unitIntervalIco k).compl
  change MeasurableSet[dyadicFiltration k] B ↔ ∃ S b, B = dyadicCellUnion k S b
  rw [hm_eq]; rfl

/-- Conditional expectation with respect to `dyadicFiltration k` for any finite measure `ν` on
`ℝ` concentrated on `[0, 1)` (`ν unitIntervalIcoᶜ = 0`): almost everywhere under `ν`,
`ν[g | dyadicFiltration k]` equals the step function taking the `ν`-average of `g` on each
`dyadicAtom k j`. -/
theorem condExp_dyadicFiltration_ae_eq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν unitIntervalIcoᶜ = 0) {g : ℝ → ℝ} (hg : Integrable g ν) (k : ℕ) :
    ν[g | dyadicFiltration k] =ᵐ[ν] fun x ↦
      ∑ j : Fin (2 ^ k),
        (dyadicAtom k j).indicator
          (fun _ ↦ (ν.real (dyadicAtom k j))⁻¹ * ∫ t in dyadicAtom k j, g t ∂ν) x := by
  let c : Fin (2 ^ k) → ℝ :=
    fun j ↦ (ν.real (dyadicAtom k j))⁻¹ * ∫ t in dyadicAtom k j, g t ∂ν
  let step : ℝ → ℝ := fun x ↦ ∑ j : Fin (2 ^ k), (dyadicAtom k j).indicator (fun _ ↦ c j) x
  have hstep_meas : StronglyMeasurable[dyadicFiltration k] step :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      stronglyMeasurable_const.indicator (measurableSet_dyadicFiltration_dyadicAtom k j)
  have hstep_int : Integrable step ν :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_const (c j)).indicator (measurableSet_dyadicAtom k j)
  have hstep_atom : ∀ j : Fin (2 ^ k),
      ∫ x in dyadicAtom k j, step x ∂ν = ∫ x in dyadicAtom k j, g x ∂ν := fun j ↦ by
    have hcongr : EqOn step (fun _ ↦ c j) (dyadicAtom k j) := fun x hx ↦ by
      dsimp [step]; rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hx _
      · exact fun i _ hij ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hx) _
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    rw [setIntegral_congr_fun (measurableSet_dyadicAtom k j) hcongr, setIntegral_const,
      smul_eq_mul]
    by_cases h0 : ν (dyadicAtom k j) = 0
    · have hr0 : ν.real (dyadicAtom k j) = 0 := by simp [measureReal_def, h0]
      rw [hr0, zero_mul, setIntegral_measure_zero _ h0]
    · have hr_ne : ν.real (dyadicAtom k j) ≠ 0 := by
        rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨h0, measure_ne_top ν _⟩
      exact mul_inv_cancel_left₀ hr_ne _
  refine (ae_eq_condExp_of_forall_setIntegral_eq (dyadicFiltration.le k) hg
    (fun _ _ _ ↦ hstep_int.integrableOn) (fun B hB _ ↦ ?_) hstep_meas.aestronglyMeasurable).symm
  obtain ⟨S, b, rfl⟩ := (measurableSet_dyadicFiltration_iff k B).mp hB
  let A : Set ℝ := ⋃ j ∈ S, dyadicAtom k j
  let C : Set ℝ := if b then unitIntervalIcoᶜ else ∅
  have hC_meas : MeasurableSet C := by
    cases b
    · exact MeasurableSet.empty
    · exact measurableSet_unitIntervalIco.compl
  have hAC_disj : Disjoint A C := Set.disjoint_left.2 fun x hxA hxC ↦ by
    obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hxA
    have hxI : x ∈ unitIntervalIco := dyadicAtom_subset_unitIntervalIco k j hxj
    cases b <;> simp [C, hxI] at hxC
  have hC_null : ν C = 0 := by cases b <;> simp [C, hν]
  rw [show (⋃ j ∈ S, dyadicAtom k j) ∪ (if b then unitIntervalIcoᶜ else ∅) = A ∪ C from rfl,
    setIntegral_union hAC_disj hC_meas hstep_int.integrableOn hstep_int.integrableOn,
    setIntegral_union hAC_disj hC_meas hg.integrableOn hg.integrableOn,
    setIntegral_measure_zero _ hC_null, setIntegral_measure_zero _ hC_null, add_zero, add_zero,
    integral_biUnion_finset S (fun j _ ↦ measurableSet_dyadicAtom k j)
      (pairwiseDisjoint_dyadicAtom k ↑S) (fun j _ ↦ hstep_int.integrableOn),
    integral_biUnion_finset S (fun j _ ↦ measurableSet_dyadicAtom k j)
      (pairwiseDisjoint_dyadicAtom k ↑S) (fun j _ ↦ hg.integrableOn)]
  exact Finset.sum_congr rfl fun j _ ↦ hstep_atom j

/-- At level `0`, `ν[g | dyadicFiltration 0]` is almost everywhere equal to the constant
`(ν.real Set.univ)⁻¹ * ∫ t, g t ∂ν` when `ν unitIntervalIcoᶜ = 0`. -/
theorem condExp_dyadicFiltration_zero_ae_eq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν unitIntervalIcoᶜ = 0) {g : ℝ → ℝ} (hg : Integrable g ν) :
    ν[g | dyadicFiltration 0] =ᵐ[ν] fun _ ↦ (ν.real Set.univ)⁻¹ * ∫ t, g t ∂ν := by
  have huniv_ae : ∀ᵐ x ∂ν, x ∈ unitIntervalIco := mem_ae_iff.mpr hν
  have hmeas_eq : ν.real unitIntervalIco = ν.real Set.univ := by
    have hu : unitIntervalIco ∪ unitIntervalIcoᶜ = Set.univ := Set.union_compl_self _
    rw [← hu, measureReal_union disjoint_compl_right measurableSet_unitIntervalIco.compl]
    simp [measureReal_def, hν]
  have hint_eq : ∫ t in unitIntervalIco, g t ∂ν = ∫ t, g t ∂ν := by
    have hu : ∫ t in unitIntervalIco ∪ unitIntervalIcoᶜ, g t ∂ν = ∫ t, g t ∂ν := by
      rw [Set.union_compl_self, setIntegral_univ]
    rw [← hu, setIntegral_union disjoint_compl_right measurableSet_unitIntervalIco.compl
      hg.integrableOn hg.integrableOn, setIntegral_measure_zero _ hν, add_zero]
  filter_upwards [condExp_dyadicFiltration_ae_eq hν hg 0, huniv_ae] with x hx hxI
  rw [hx]
  let j₀ : Fin (2 ^ 0) := ⟨0, by simp⟩
  rw [Finset.sum_eq_single j₀
    (fun j _ hj ↦ absurd (Fin.ext (by have := j.isLt; omega)) hj)
    (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
  change (dyadicAtom 0 ⟨0, by simp⟩).indicator _ x = _
  rw [dyadicAtom_zero, Set.indicator_of_mem hxI, hmeas_eq, hint_eq]

end Papers.arxiv_2609_31542
