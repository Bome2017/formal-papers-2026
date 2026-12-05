module

/- Source paper attribution (adapted work):
   Authors: Sorina Barza and Martin Lind.
   Title: "Eliminating positive-measure level sets by small Lipschitz perturbations",
   arXiv:2607.02348v1 (https://arxiv.org/abs/2607.02348).
   Copyright © 2026 Sorina Barza, Martin Lind. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2607_02348.LevelSets

/-!
# Constructive Lipschitz Tent Perturbations Eliminating Almost All Positive Level Sets

This module formalizes the constructive Lipschitz tent perturbation lemma from Section 2 of
`arXiv:2607.02348v1` (*Eliminating positive-measure level sets by small Lipschitz perturbations* by
Sorina Barza and Martin Lind), proved under standard Lean axioms.

First, we define the unit-height open-interval tent function `openIntervalTent` on `(a₀, b₀)` and
the open-set distance tent `openSetTent lam U` given by `x ↦ lam * Metric.infDist x Uᶜ`. On every
nondegenerate open interval `(a₀, b₀)` (`a₀ < b₀`), we prove the exact bridge identity
`openSetTent lam (Set.Ioo a₀ b₀) x = (lam * (b₀ - a₀) / 2) * openIntervalTent a₀ b₀ x`, compute
the support `Function.support (openIntervalTent a₀ b₀) = Set.Ioo a₀ b₀`, and record the explicit
degenerate-interval formula when `b₀ ≤ a₀`.

Second, we establish the regularity and level-set properties of `openSetTent`: global Lipschitz
continuity on `ℝ`, optimal Lipschitz seminorm equal to `lam` on `Set.Icc a b` whenever `0 < lam`,
`U` is open with `Uᶜ.Nonempty`, and `(U ∩ Set.Ioo a b).Nonempty`, uniform pointwise bound
`|openSetTent lam U x| ≤ lam * (b - a)` on `Set.Icc a b` whenever
`U ⊆ Set.Ioo (a - (b - a) / 4) (b + (b - a) / 4)`, and countability (hence Lebesgue measure zero)
of every positive-slope fiber `U ∩ openSetTent lam U ⁻¹' {r}` via rational separation of boundary
intervals.

Third, given `a < b`, `u : C(Set.Icc a b, ℝ)`, `0 < lam`, and `0 < δ`, we prove the constructive
perturbation existence theorem both on `Set.Icc a b → ℝ` and in bundled `C(Set.Icc a b, ℝ)`
supremum-norm form, together with the `[0, 1]` boundary witness for `idIccUnit` when
`positiveLevelValues (⇑u)` is empty.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2607_02348`:

* `openIntervalTent`, `openIntervalTent_def`, `openIntervalTent_nonneg`, `openIntervalTent_of_le`,
  `openIntervalTent_same`, `openIntervalTent_eq_zero_of_notMem_Ioo`, `support_openIntervalTent`:
  unit-height open-interval tent function, degenerate guard, vanishing outside `(a₀, b₀)`, and
  exact support.
* `openSetTent`, `openSetTent_def`, `openSetTent_zero_left`, `openSetTent_univ`,
  `openSetTent_nonneg`, `openSetTent_eq_zero_of_notMem`, `openSetTent_Ioo_eq`: open-set distance
  tent and its exact scaling identity with `openIntervalTent` on `Set.Ioo a₀ b₀`.
* `isLipschitz_openSetTent`, `lipschitzSeminorm_openSetTent_le`,
  `lipschitzSeminorm_restrict_openSetTent_le`, `lipschitzSeminorm_restrict_openSetTent_eq`,
  `abs_openSetTent_le_of_subset`, `countable_inter_preimage_openSetTent`,
  `volume_inter_preimage_openSetTent_eq_zero`: Lipschitz regularity, exact interval Lipschitz
  seminorm, uniform bound, and countable measure-zero fibers of `openSetTent`.
* `exists_lipschitz_eq_and_measurableSet_volume_lt`,
  `exists_continuousMap_lipschitz_eq_and_norm_le`: constructive Lipschitz perturbation eliminating
  positive-measure level sets outside an arbitrarily small measurable exceptional set `G`.
* `lipschitzSeminorm_sum_positiveLevelValues_idIccUnit_ne`: boundary witness showing that for
  `idIccUnit` on `[0, 1]`, any finite sum indexed by a subset of `positiveLevelValues (⇑idIccUnit)`
  vanishes and cannot have Lipschitz seminorm `lam > 0`.

## Source correspondence

* Lemma 2.2 (`arXiv:2607.02348v1`, Section 2, lines 106--174) —
  `openIntervalTent`, `openSetTent`, `openSetTent_Ioo_eq`, `isLipschitz_openSetTent`,
  `lipschitzSeminorm_restrict_openSetTent_le`, `lipschitzSeminorm_restrict_openSetTent_eq`,
  `abs_openSetTent_le_of_subset`, `countable_inter_preimage_openSetTent`,
  `volume_inter_preimage_openSetTent_eq_zero`,
  `exists_lipschitz_eq_and_measurableSet_volume_lt`,
  `exists_continuousMap_lipschitz_eq_and_norm_le`.

## Implementation notes

Achieving a strictly positive Lipschitz seminorm `|h|_{Lip(I)} = λ > 0` requires the interval
`I = [a, b]` to be nondegenerate (`a < b`, cf. `lipschitzSeminorm_icc_eq_zero_of_ge`). Moreover,
when `positiveLevelValues (⇑u) = ∅` (for instance for `u(x) = x` on `[0, 1]`, witnessed by
`lipschitzSeminorm_sum_positiveLevelValues_idIccUnit_ne`), any finite sum over elements of
`positiveLevelValues (⇑u)` vanishes identically and has Lipschitz seminorm `0 ≠ λ`. In
`exists_lipschitz_eq_and_measurableSet_volume_lt`, when the truncated finite subset
`F ⊆ positiveLevelValues (⇑u)` is empty, placing a single small open-interval tent inside `G`
gives `|h|_{Lip(I)} = λ` while keeping `volume G < ENNReal.ofReal δ`.
-/

@[expose] public section

namespace Papers.arxiv_2607_02348

open Function Set MeasureTheory
open scoped ENNReal NNReal Topology

section TentFunctions

/-- The unit-height tent function on the open interval `(a₀, b₀)`, defined by
`max 0 (1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀))`. -/
noncomputable def openIntervalTent (a₀ b₀ x : ℝ) : ℝ :=
  max 0 (1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀))

/-- Explicit equational unfolding of `openIntervalTent`. -/
lemma openIntervalTent_def (a₀ b₀ x : ℝ) :
    openIntervalTent a₀ b₀ x = max 0 (1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀)) :=
  rfl

/-- The tent function `openIntervalTent a₀ b₀` is everywhere nonnegative. -/
theorem openIntervalTent_nonneg (a₀ b₀ x : ℝ) : 0 ≤ openIntervalTent a₀ b₀ x :=
  le_max_left 0 _

/-- Totalized-value guard on degenerate intervals: when `b₀ ≤ a₀`, division by `b₀ - a₀ ≤ 0` is
nonpositive (and vanishes at `b₀ = a₀`), so `openIntervalTent a₀ b₀ x` simplifies to
`1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀)`. -/
theorem openIntervalTent_of_le {a₀ b₀ : ℝ} (h : b₀ ≤ a₀) (x : ℝ) :
    openIntervalTent a₀ b₀ x = 1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀) := by
  rw [openIntervalTent_def, max_eq_right]
  have hdiv : 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
  linarith

@[simp, grind =]
lemma openIntervalTent_same (a₀ x : ℝ) : openIntervalTent a₀ a₀ x = 1 := by
  simp only [openIntervalTent_of_le le_rfl, sub_self, div_zero, sub_zero]

/-- For `a₀ < b₀`, `openIntervalTent a₀ b₀ x` vanishes whenever `x ∉ Set.Ioo a₀ b₀`. -/
theorem openIntervalTent_eq_zero_of_notMem_Ioo {a₀ b₀ : ℝ} (h : a₀ < b₀) {x : ℝ}
    (hx : x ∉ Set.Ioo a₀ b₀) : openIntervalTent a₀ b₀ x = 0 := by
  rw [openIntervalTent_def, max_eq_left_iff, sub_nonpos]
  have hpos : 0 < b₀ - a₀ := sub_pos.mpr h
  rw [one_le_div hpos]
  have hbound : b₀ - a₀ ≤ 2 * (|x - (a₀ + b₀) / 2|) := by
    rcases le_or_gt x a₀ with hxa | hxa
    · have hge : (a₀ + b₀) / 2 - x ≤ |x - (a₀ + b₀) / 2| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    · have hbx : b₀ ≤ x := le_of_not_gt fun hxb ↦ hx ⟨hxa, hxb⟩
      have hge : x - (a₀ + b₀) / 2 ≤ |x - (a₀ + b₀) / 2| := le_abs_self _
      linarith
  exact hbound

/-- On a nondegenerate open interval `(a₀, b₀)` (`a₀ < b₀`), the support of
`openIntervalTent a₀ b₀` is `Set.Ioo a₀ b₀`. -/
theorem support_openIntervalTent {a₀ b₀ : ℝ} (h : a₀ < b₀) :
    Function.support (openIntervalTent a₀ b₀) = Set.Ioo a₀ b₀ := by
  ext x
  rw [Function.mem_support]
  constructor
  · intro hx
    by_contra hnot
    exact hx (openIntervalTent_eq_zero_of_notMem_Ioo h hnot)
  · rintro ⟨hax, hxb⟩
    have hpos : 0 < b₀ - a₀ := sub_pos.mpr h
    have habs : 2 * |x - (a₀ + b₀) / 2| < b₀ - a₀ := by
      rcases abs_cases (x - (a₀ + b₀) / 2) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    have hdiv : 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀) < 1 := (div_lt_one hpos).mpr habs
    have hlt : 0 < openIntervalTent a₀ b₀ x := by
      rw [openIntervalTent_def]
      exact lt_max_of_lt_right (sub_pos.mpr hdiv)
    exact hlt.ne'

/-- Distance-tent perturbation supported on `U : Set ℝ` with slope scale `lam`, defined by
`lam * Metric.infDist x Uᶜ`. -/
noncomputable def openSetTent (lam : ℝ) (U : Set ℝ) (x : ℝ) : ℝ :=
  lam * Metric.infDist x Uᶜ

/-- Explicit equational unfolding of `openSetTent`. -/
lemma openSetTent_def (lam : ℝ) (U : Set ℝ) (x : ℝ) :
    openSetTent lam U x = lam * Metric.infDist x Uᶜ :=
  rfl

@[simp, grind =]
lemma openSetTent_zero_left (U : Set ℝ) (x : ℝ) : openSetTent 0 U x = 0 := by
  simp only [openSetTent_def, zero_mul]

@[simp, grind =]
lemma openSetTent_univ (lam x : ℝ) : openSetTent lam Set.univ x = 0 := by
  simp only [openSetTent_def, compl_univ, Metric.infDist_empty, mul_zero]

/-- For `0 ≤ lam`, `openSetTent lam U` is everywhere nonnegative. -/
theorem openSetTent_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (U : Set ℝ) (x : ℝ) :
    0 ≤ openSetTent lam U x :=
  mul_nonneg hlam Metric.infDist_nonneg

/-- Outside `U`, `openSetTent lam U` vanishes identically. -/
theorem openSetTent_eq_zero_of_notMem (lam : ℝ) {U : Set ℝ} {x : ℝ} (hx : x ∉ U) :
    openSetTent lam U x = 0 := by
  rw [openSetTent_def, Metric.infDist_zero_of_mem (mem_compl hx), mul_zero]

private lemma infDist_compl_Ioo_of_mem {a₀ b₀ x : ℝ} (hx : x ∈ Set.Ioo a₀ b₀) :
    Metric.infDist x (Set.Ioo a₀ b₀)ᶜ = min (x - a₀) (b₀ - x) := by
  have ha₀ : a₀ ∈ (Set.Ioo a₀ b₀)ᶜ := fun h ↦ lt_irrefl a₀ h.1
  have hb₀ : b₀ ∈ (Set.Ioo a₀ b₀)ᶜ := fun h ↦ lt_irrefl b₀ h.2
  refine le_antisymm (le_min ?_ ?_) ?_
  · calc Metric.infDist x (Set.Ioo a₀ b₀)ᶜ
      _ ≤ dist x a₀ := Metric.infDist_le_dist_of_mem ha₀
      _ = x - a₀ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
  · calc Metric.infDist x (Set.Ioo a₀ b₀)ᶜ
      _ ≤ dist x b₀ := Metric.infDist_le_dist_of_mem hb₀
      _ = b₀ - x := by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]
  · refine (Metric.le_infDist ⟨a₀, ha₀⟩).mpr fun z hz ↦ ?_
    rw [Real.dist_eq]
    rcases le_or_gt z a₀ with hza | hza
    · calc min (x - a₀) (b₀ - x)
        _ ≤ x - a₀ := min_le_left _ _
        _ ≤ x - z := by linarith
        _ ≤ |x - z| := le_abs_self _
    · have hbz : b₀ ≤ z := le_of_not_gt fun hzb ↦ hz ⟨hza, hzb⟩
      calc min (x - a₀) (b₀ - x)
        _ ≤ b₀ - x := min_le_right _ _
        _ ≤ z - x := by linarith
        _ ≤ |x - z| := by rw [abs_sub_comm]; exact le_abs_self _

/-- Exact bridge between the open-set distance tent `openSetTent` on `Set.Ioo a₀ b₀` (`a₀ < b₀`)
and the scaled unit open-interval tent `openIntervalTent a₀ b₀`. -/
theorem openSetTent_Ioo_eq {a₀ b₀ : ℝ} (h : a₀ < b₀) (lam x : ℝ) :
    openSetTent lam (Set.Ioo a₀ b₀) x = (lam * (b₀ - a₀) / 2) * openIntervalTent a₀ b₀ x := by
  by_cases hx : x ∈ Set.Ioo a₀ b₀
  · rw [openSetTent_def, infDist_compl_Ioo_of_mem hx, openIntervalTent_def]
    have hpos : 0 < b₀ - a₀ := sub_pos.mpr h
    have hne : b₀ - a₀ ≠ 0 := hpos.ne'
    have habs : 2 * |x - (a₀ + b₀) / 2| < b₀ - a₀ := by
      rcases abs_cases (x - (a₀ + b₀) / 2) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith [hx.1, hx.2]
    have hdiv : 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀) < 1 := (div_lt_one hpos).mpr habs
    rw [max_eq_right (sub_nonneg.mpr hdiv.le)]
    have hmin : min (x - a₀) (b₀ - x) =
        ((b₀ - a₀) / 2) * (1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀)) := by
      have hrhs : ((b₀ - a₀) / 2) * (1 - 2 * |x - (a₀ + b₀) / 2| / (b₀ - a₀)) =
          (b₀ - a₀) / 2 - |x - (a₀ + b₀) / 2| := by
        field_simp [hne]
      rw [hrhs]
      rcases le_total x ((a₀ + b₀) / 2) with hmid | hmid
      · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
    rw [hmin]
    ring
  · rw [openSetTent_eq_zero_of_notMem lam hx, openIntervalTent_eq_zero_of_notMem_Ioo h hx,
      mul_zero]

end TentFunctions

section TentRegularity

/-- For any `lam : ℝ` and `U : Set ℝ`, `openSetTent lam U` is globally Lipschitz on `ℝ`. -/
theorem isLipschitz_openSetTent (lam : ℝ) (U : Set ℝ) :
    Metric.IsLipschitz (openSetTent lam U) := by
  have hfun : openSetTent lam U = lam • (fun x : ℝ ↦ Metric.infDist x Uᶜ) :=
    funext fun x ↦ openSetTent_def lam U x
  rw [hfun]
  exact (Metric.lipschitz_infDist_pt Uᶜ).isLipschitz.smul lam

/-- On `ℝ`, `openSetTent lam U` has Lipschitz seminorm at most `|lam|`. -/
theorem lipschitzSeminorm_openSetTent_le (lam : ℝ) (U : Set ℝ) :
    Metric.lipschitzSeminorm (openSetTent lam U) ≤ |lam| := by
  have hfun : openSetTent lam U = lam • (fun x : ℝ ↦ Metric.infDist x Uᶜ) :=
    funext fun x ↦ openSetTent_def lam U x
  rw [hfun, Metric.lipschitzSeminorm_smul]
  have h1 : Metric.lipschitzSeminorm (fun x : ℝ ↦ Metric.infDist x Uᶜ) ≤ (1 : ℝ≥0) :=
    Metric.lipschitzSeminorm_le_coe (Metric.lipschitz_infDist_pt Uᶜ)
  simpa only [NNReal.coe_one, mul_one] using mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)

/-- For `0 ≤ lam` and any `U : Set ℝ`, the restriction of `openSetTent lam U` to `Set.Icc a b` has
Lipschitz seminorm at most `lam`. -/
theorem lipschitzSeminorm_restrict_openSetTent_le {a b lam : ℝ} (hlam : 0 ≤ lam) (U : Set ℝ) :
    Metric.lipschitzSeminorm ((Set.Icc a b).domRestrict (openSetTent lam U)) ≤ lam := by
  calc Metric.lipschitzSeminorm ((Set.Icc a b).domRestrict (openSetTent lam U))
    _ ≤ Metric.lipschitzSeminorm (openSetTent lam U) :=
      Metric.lipschitzSeminorm_restrict_le (isLipschitz_openSetTent lam U) (Set.Icc a b)
    _ ≤ |lam| := lipschitzSeminorm_openSetTent_le lam U
    _ = lam := abs_of_nonneg hlam

private lemma infDist_eq_sub_of_left_mem {U : Set ℝ} {x₀ d₀ t : ℝ}
    (hd₀ : Metric.infDist x₀ Uᶜ = d₀) (hz : x₀ - d₀ ∈ Uᶜ) (ht : t ∈ Set.Icc (x₀ - d₀) x₀) :
    Metric.infDist t Uᶜ = t - (x₀ - d₀) := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist t Uᶜ
      _ ≤ dist t (x₀ - d₀) := Metric.infDist_le_dist_of_mem hz
      _ = t - (x₀ - d₀) := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  · have htri : d₀ ≤ Metric.infDist t Uᶜ + (x₀ - t) := by
      calc d₀ = Metric.infDist x₀ Uᶜ := hd₀.symm
        _ ≤ Metric.infDist t Uᶜ + dist x₀ t := Metric.infDist_le_infDist_add_dist
        _ = Metric.infDist t Uᶜ + (x₀ - t) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith

private lemma infDist_eq_sub_of_right_mem {U : Set ℝ} {x₀ d₀ t : ℝ}
    (hd₀ : Metric.infDist x₀ Uᶜ = d₀) (hz : x₀ + d₀ ∈ Uᶜ) (ht : t ∈ Set.Icc x₀ (x₀ + d₀)) :
    Metric.infDist t Uᶜ = x₀ + d₀ - t := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist t Uᶜ
      _ ≤ dist t (x₀ + d₀) := Metric.infDist_le_dist_of_mem hz
      _ = x₀ + d₀ - t := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  · have htri : d₀ ≤ Metric.infDist t Uᶜ + (t - x₀) := by
      calc d₀ = Metric.infDist x₀ Uᶜ := hd₀.symm
        _ ≤ Metric.infDist t Uᶜ + dist x₀ t := Metric.infDist_le_infDist_add_dist
        _ = Metric.infDist t Uᶜ + (t - x₀) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith

/-- Whenever `a < b`, `0 < lam`, `U` is open with `Uᶜ.Nonempty`, and `U` meets `Set.Ioo a b`, the
restriction of `openSetTent lam U` to `Set.Icc a b` has optimal Lipschitz seminorm equal to
`lam`. -/
theorem lipschitzSeminorm_restrict_openSetTent_eq {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam)
    {U : Set ℝ} (hU : IsOpen U) (hUc : Uᶜ.Nonempty) (hinter : (U ∩ Set.Ioo a b).Nonempty) :
    Metric.lipschitzSeminorm ((Set.Icc a b).domRestrict (openSetTent lam U)) = lam := by
  let f : Set.Icc a b → ℝ := (Set.Icc a b).domRestrict (openSetTent lam U)
  have hf : Metric.IsLipschitz f := (isLipschitz_openSetTent lam U).restrict (Set.Icc a b)
  refine le_antisymm (lipschitzSeminorm_restrict_openSetTent_le hlam.le U) ?_
  obtain ⟨x₀, hx₀U, hx₀I⟩ := hinter
  let d₀ : ℝ := Metric.infDist x₀ Uᶜ
  have hd₀_pos : 0 < d₀ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp fun hx₀Uc ↦ hx₀Uc hx₀U
  obtain ⟨z, hzUc, hz_dist⟩ := hU.isClosed_compl.exists_infDist_eq_dist hUc x₀
  have habs_z : |x₀ - z| = d₀ := by rw [← Real.dist_eq, ← hz_dist]
  rcases abs_cases (x₀ - z) with ⟨hcase, _⟩ | ⟨hcase, _⟩
  · have hz_eq : z = x₀ - d₀ := by linarith
    rw [hz_eq] at hzUc
    let p_val : ℝ := max a (x₀ - d₀)
    have hpI : p_val ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab.le (by linarith [hx₀I.2])⟩
    have hqI : x₀ ∈ Set.Icc a b := ⟨hx₀I.1.le, hx₀I.2.le⟩
    have hpq_lt : p_val < x₀ := max_lt hx₀I.1 (by linarith)
    let p : Set.Icc a b := ⟨p_val, hpI⟩
    let q : Set.Icc a b := ⟨x₀, hqI⟩
    have hp_seg : p_val ∈ Set.Icc (x₀ - d₀) x₀ := ⟨le_max_right _ _, hpq_lt.le⟩
    have hq_seg : x₀ ∈ Set.Icc (x₀ - d₀) x₀ := ⟨by linarith, le_rfl⟩
    have hdist_pq : dist p q = x₀ - p_val := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hpq_lt)]
    have hdist_fpq : dist (f p) (f q) = lam * dist p q := by
      have hfp : f p = lam * (p_val - (x₀ - d₀)) := by
        simp only [f, domRestrict_apply, openSetTent_def]
        rw [infDist_eq_sub_of_left_mem rfl hzUc hp_seg]
      have hfq : f q = lam * (x₀ - (x₀ - d₀)) := by
        simp only [f, domRestrict_apply, openSetTent_def]
        rw [infDist_eq_sub_of_left_mem rfl hzUc hq_seg]
      rw [Real.dist_eq, hfp, hfq, hdist_pq, abs_sub_comm]
      have heq : lam * (x₀ - (x₀ - d₀)) - lam * (p_val - (x₀ - d₀)) = lam * (x₀ - p_val) := by
        ring
      rw [heq, abs_of_pos (mul_pos hlam (sub_pos.mpr hpq_lt))]
    refine Metric.le_lipschitzSeminorm_of_mul_dist_le hf ?_ hdist_fpq.symm.le
    rw [hdist_pq]
    exact sub_pos.mpr hpq_lt
  · have hz_eq : z = x₀ + d₀ := by linarith
    rw [hz_eq] at hzUc
    let q_val : ℝ := min b (x₀ + d₀)
    have hpI : x₀ ∈ Set.Icc a b := ⟨hx₀I.1.le, hx₀I.2.le⟩
    have hqI : q_val ∈ Set.Icc a b := ⟨le_min hab.le (by linarith [hx₀I.1]), min_le_left _ _⟩
    have hpq_lt : x₀ < q_val := lt_min hx₀I.2 (by linarith)
    let p : Set.Icc a b := ⟨x₀, hpI⟩
    let q : Set.Icc a b := ⟨q_val, hqI⟩
    have hp_seg : x₀ ∈ Set.Icc x₀ (x₀ + d₀) := ⟨le_rfl, by linarith⟩
    have hq_seg : q_val ∈ Set.Icc x₀ (x₀ + d₀) := ⟨hpq_lt.le, min_le_right _ _⟩
    have hdist_pq : dist p q = q_val - x₀ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hpq_lt)]
    have hdist_fpq : dist (f p) (f q) = lam * dist p q := by
      simp only [f, domRestrict_apply]
      rw [Real.dist_eq, openSetTent_def, openSetTent_def,
        infDist_eq_sub_of_right_mem rfl hzUc hp_seg, infDist_eq_sub_of_right_mem rfl hzUc hq_seg,
        hdist_pq]
      have heq : lam * (x₀ + d₀ - x₀) - lam * (x₀ + d₀ - q_val) = lam * (q_val - x₀) := by ring
      rw [heq, abs_of_pos (mul_pos hlam (sub_pos.mpr hpq_lt))]
    refine Metric.le_lipschitzSeminorm_of_mul_dist_le hf ?_ hdist_fpq.symm.le
    rw [hdist_pq]
    exact sub_pos.mpr hpq_lt

/-- Uniform bound on `Set.Icc a b`: if `a < b`, `0 ≤ lam`, and
`U ⊆ Set.Ioo (a - (b - a) / 4) (b + (b - a) / 4)`, then `|openSetTent lam U x| ≤ lam * (b - a)`
for every `x ∈ Set.Icc a b`. -/
theorem abs_openSetTent_le_of_subset {a b lam : ℝ} (hab : a < b) (hlam : 0 ≤ lam) {U : Set ℝ}
    (hU : U ⊆ Set.Ioo (a - (b - a) / 4) (b + (b - a) / 4)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |openSetTent lam U x| ≤ lam * (b - a) := by
  rw [abs_of_nonneg (openSetTent_nonneg hlam U x), openSetTent_def]
  have hl : a - (b - a) / 4 ∈ Uᶜ := fun h ↦ lt_irrefl _ (hU h).1
  have hr : b + (b - a) / 4 ∈ Uᶜ := fun h ↦ lt_irrefl _ (hU h).2
  have hdl : Metric.infDist x Uᶜ ≤ x - (a - (b - a) / 4) := by
    calc Metric.infDist x Uᶜ
      _ ≤ dist x (a - (b - a) / 4) := Metric.infDist_le_dist_of_mem hl
      _ = x - (a - (b - a) / 4) := by rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
  have hdr : Metric.infDist x Uᶜ ≤ b + (b - a) / 4 - x := by
    calc Metric.infDist x Uᶜ
      _ ≤ dist x (b + (b - a) / 4) := Metric.infDist_le_dist_of_mem hr
      _ = b + (b - a) / 4 - x := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.2])]
  have hd_le : Metric.infDist x Uᶜ ≤ b - a := by linarith
  exact mul_le_mul_of_nonneg_left hd_le hlam

private lemma countable_left_gap_set (V : Set ℝ) {d : ℝ} (hd : 0 < d) :
    {x : ℝ | x - d ∈ Vᶜ ∧ Set.Ioo (x - d) x ⊆ V}.Countable := by
  let L : Set ℝ := {x : ℝ | x - d ∈ Vᶜ ∧ Set.Ioo (x - d) x ⊆ V}
  rw [← Set.countable_coe_iff]
  let q : L → ℚ := fun x ↦ (exists_rat_btwn (sub_lt_self x.1 hd)).choose
  have hq : ∀ x : L, x.1 - d < (q x : ℝ) ∧ (q x : ℝ) < x.1 :=
    fun x ↦ (exists_rat_btwn (sub_lt_self x.1 hd)).choose_spec
  have hlt_imp : ∀ x y : L, x.1 < y.1 → (q x : ℝ) < (q y : ℝ) := by
    intro x y hxy
    have hsep : x.1 ≤ y.1 - d := by
      by_contra hlt
      push Not at hlt
      exact y.2.1 (x.2.2 ⟨by linarith, hlt⟩)
    exact (hq x).2.trans (hsep.trans_lt (hq y).1)
  refine Function.Injective.countable (f := q) fun x y hqxy ↦ ?_
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact False.elim ((hlt_imp x y hlt).ne (congrArg (fun r : ℚ ↦ (r : ℝ)) hqxy))
  · exact Subtype.ext heq
  · exact False.elim ((hlt_imp y x hgt).ne (congrArg (fun r : ℚ ↦ (r : ℝ)) hqxy.symm))

/-- For `0 < lam` and an open set `U : Set ℝ` with `Uᶜ.Nonempty`, every fiber
`U ∩ openSetTent lam U ⁻¹' {r}` is countable. -/
theorem countable_inter_preimage_openSetTent {lam : ℝ} (hlam : 0 < lam) {U : Set ℝ}
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) (r : ℝ) :
    (U ∩ openSetTent lam U ⁻¹' {r}).Countable := by
  rcases le_or_gt r 0 with hr | hr
  · have hempty : U ∩ openSetTent lam U ⁻¹' {r} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      rcases hx with ⟨hxU, hxr⟩
      rw [mem_preimage, mem_singleton_iff, openSetTent_def] at hxr
      have hd_pos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp fun hxUc ↦ hxUc hxU
      linarith [mul_pos hlam hd_pos]
    rw [hempty]
    exact Set.countable_empty
  · let d : ℝ := r / lam
    have hd : 0 < d := div_pos hr hlam
    let L : Set ℝ := {x : ℝ | x - d ∈ Uᶜ ∧ Set.Ioo (x - d) x ⊆ U}
    let V : Set ℝ := (fun t : ℝ ↦ -t) ⁻¹' U
    let R : Set ℝ := (fun t : ℝ ↦ -t) '' {y : ℝ | y - d ∈ Vᶜ ∧ Set.Ioo (y - d) y ⊆ V}
    have hL : L.Countable := countable_left_gap_set U hd
    have hR : R.Countable := (countable_left_gap_set V hd).image _
    refine (hL.union hR).mono fun x hx ↦ ?_
    rcases hx with ⟨hxU, hxr⟩
    rw [mem_preimage, mem_singleton_iff, openSetTent_def] at hxr
    have hd_eq : Metric.infDist x Uᶜ = d := by
      have hne : lam ≠ 0 := hlam.ne'
      calc Metric.infDist x Uᶜ = (lam * Metric.infDist x Uᶜ) / lam := by field_simp [hne]
        _ = d := by rw [hxr]
    have hball : Set.Ioo (x - d) (x + d) ⊆ U := by
      rw [← Real.ball_eq_Ioo, ← hd_eq]
      exact Metric.ball_infDist_compl_subset
    obtain ⟨z, hzUc, hz_dist⟩ := hU.isClosed_compl.exists_infDist_eq_dist hUc x
    have habs_z : |x - z| = d := by rw [← Real.dist_eq, ← hz_dist, hd_eq]
    rcases abs_cases (x - z) with ⟨hcase, _⟩ | ⟨hcase, _⟩
    · left
      have hz_eq : z = x - d := by linarith
      rw [hz_eq] at hzUc
      exact ⟨hzUc, fun t ht ↦ hball ⟨ht.1, by linarith [ht.2]⟩⟩
    · right
      have hz_eq : z = x + d := by linarith
      rw [hz_eq] at hzUc
      refine ⟨-x, ⟨?_, fun t ht ↦ ?_⟩, neg_neg x⟩
      · intro hmem
        rw [mem_preimage] at hmem
        have heq : -(-x - d) = x + d := by ring
        rw [heq] at hmem
        exact hzUc hmem
      · rw [mem_preimage]
        exact hball ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- For `0 < lam` and an open set `U : Set ℝ` with `Uᶜ.Nonempty`, every fiber
`U ∩ openSetTent lam U ⁻¹' {r}` has Lebesgue measure zero. -/
theorem volume_inter_preimage_openSetTent_eq_zero {lam : ℝ} (hlam : 0 < lam) {U : Set ℝ}
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) (r : ℝ) :
    volume (U ∩ openSetTent lam U ⁻¹' {r}) = 0 :=
  (countable_inter_preimage_openSetTent hlam hU hUc r).measure_zero volume

end TentRegularity

section ConstructivePerturbation

private lemma exists_lipschitz_eq_of_empty_finset {a b : ℝ} (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (htail : volume (⋃ y ∈ positiveLevelValues (⇑u), intervalLevelSet (⇑u) y) <
      ENNReal.ofReal (δ / 3)) :
    ∃ (h : Set.Icc a b → ℝ) (G : Set ℝ),
      MeasurableSet G ∧
      (Metric.IsLipschitz h ∧ Metric.lipschitzSeminorm h = lam ∧
        ∀ x : Set.Icc a b, |h x| ≤ lam * (b - a)) ∧
      volume G < ENNReal.ofReal δ ∧
      ∀ y : ℝ, volume (intervalLevelSet (fun x ↦ u x + h x) y \ G) = 0 := by
  let B : Set ℝ := positiveLevelValues (⇑u)
  let tailSet : Set ℝ := ⋃ y ∈ B, intervalLevelSet (⇑u) y
  let d : ℝ := min ((b - a) / 2) (δ / 3)
  have hd_pos : 0 < d := lt_min (by linarith) (by positivity)
  have hd_le_half : d ≤ (b - a) / 2 := min_le_left _ _
  have hd_le_δ : d ≤ δ / 3 := min_le_right _ _
  let U : Set ℝ := Set.Ioo a (a + d)
  have hU_open : IsOpen U := isOpen_Ioo
  have hUc : Uᶜ.Nonempty := ⟨a, fun h ↦ lt_irrefl a h.1⟩
  have hU_sub : U ⊆ Set.Ioo (a - (b - a) / 4) (b + (b - a) / 4) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinter : (U ∩ Set.Ioo a b).Nonempty :=
    ⟨a + d / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let h : Set.Icc a b → ℝ := (Set.Icc a b).domRestrict (openSetTent lam U)
  let G : Set ℝ := U ∪ tailSet
  have htail_meas : MeasurableSet tailSet :=
    MeasurableSet.biUnion (countable_positiveLevelValues (⇑u)) fun y _ ↦
      measurableSet_intervalLevelSet u.continuous.measurable y
  refine ⟨h, G, hU_open.measurableSet.union htail_meas,
    ⟨(isLipschitz_openSetTent lam U).restrict (Set.Icc a b),
      lipschitzSeminorm_restrict_openSetTent_eq hab hlam hU_open hUc hinter,
      fun x ↦ abs_openSetTent_le_of_subset hab hlam.le hU_sub x.2⟩, ?_, ?_⟩
  · have hvolU : volume U ≤ ENNReal.ofReal (δ / 3) := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal hd_le_δ
    calc volume G
      _ ≤ volume U + volume tailSet := measure_union_le U tailSet
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := add_le_add hvolU htail.le
      _ = ENNReal.ofReal (δ / 3 + δ / 3) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  · intro y
    have hsub : intervalLevelSet (fun x ↦ u x + h x) y \ G ⊆ intervalLevelSet (⇑u) y := by
      intro x hx
      rcases hx with ⟨hxv, hxG⟩
      rw [mem_intervalLevelSet_iff] at hxv ⊢
      rcases hxv with ⟨hxI, hvx⟩
      have hxU : x ∉ U := fun hm ↦ hxG (Or.inl hm)
      have hh0 : h ⟨x, hxI⟩ = 0 := openSetTent_eq_zero_of_notMem lam hxU
      exact ⟨hxI, by linarith⟩
    by_cases hyB : y ∈ B
    · have hempty : intervalLevelSet (fun x ↦ u x + h x) y \ G = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        exact hx.2 (Or.inr (mem_biUnion hyB (hsub hx)))
      simp only [hempty, measure_empty]
    · have hvol0 : volume (intervalLevelSet (⇑u) y) = 0 := by
        dsimp only [B] at hyB
        rw [positiveLevelValues_coe_continuousMap, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hyB
        exact hyB
      exact measure_mono_null hsub hvol0

private lemma exists_lipschitz_eq_of_nonempty_finset {a b : ℝ} (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {F : Finset ℝ}
    (hF_ne : F.Nonempty) (hFB : (↑F : Set ℝ) ⊆ positiveLevelValues (⇑u))
    (htail : volume (⋃ y ∈ positiveLevelValues (⇑u) \ ↑F, intervalLevelSet (⇑u) y) <
      ENNReal.ofReal (δ / 3)) :
    ∃ (h : Set.Icc a b → ℝ) (G : Set ℝ),
      MeasurableSet G ∧
      (Metric.IsLipschitz h ∧ Metric.lipschitzSeminorm h = lam ∧
        ∀ x : Set.Icc a b, |h x| ≤ lam * (b - a)) ∧
      volume G < ENNReal.ofReal δ ∧
      ∀ y : ℝ, volume (intervalLevelSet (fun x ↦ u x + h x) y \ G) = 0 := by
  classical
  let B : Set ℝ := positiveLevelValues (⇑u)
  let E : ℝ → Set ℝ := intervalLevelSet (⇑u)
  let I_pad : Set ℝ := Set.Ioo (a - (b - a) / 4) (b + (b - a) / 4)
  have hIcc_pad : Set.Icc a b ⊆ I_pad := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF_ne.card_pos
  let η : ℝ := δ / (3 * (F.card : ℝ))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  have hex_open : ∀ y : ℝ, ∃ O : Set ℝ, E y ⊆ O ∧ IsOpen O ∧
      volume O < ⊤ ∧ volume (O \ E y) < ENNReal.ofReal η := by
    intro y
    have hfin : volume (E y) ≠ ⊤ :=
      ((measure_mono (intervalLevelSet_subset_Icc (⇑u) y)).trans_lt measure_Icc_lt_top).ne
    exact (measurableSet_intervalLevelSet u.continuous.measurable y).exists_isOpen_sdiff_lt hfin
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  choose O hEO hO_open _ hO_diff using hex_open
  let G_set : ℝ → Set ℝ := fun y ↦ O y ∩ I_pad
  have hEG : ∀ y : ℝ, E y ⊆ G_set y := fun y ↦
    subset_inter (hEO y) ((intervalLevelSet_subset_Icc (⇑u) y).trans hIcc_pad)
  let U : Set ℝ := ⋃ y ∈ F, G_set y
  have hU_open : IsOpen U := isOpen_biUnion fun y _ ↦ (hO_open y).inter isOpen_Ioo
  have hU_sub : U ⊆ I_pad := iUnion₂_subset fun _ _ ↦ inter_subset_right
  have hUc : Uᶜ.Nonempty := ⟨a - (b - a) / 4, fun h ↦ lt_irrefl _ (hU_sub h).1⟩
  have hinter : (U ∩ Set.Ioo a b).Nonempty := by
    obtain ⟨y₁, hy₁F⟩ := hF_ne
    have hy₁_pos : 0 < volume (E y₁) := (mem_positiveLevelValues_iff.mp (hFB hy₁F)).2
    have hEy₁_ne : (E y₁ ∩ Set.Ioo a b).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_end : E y₁ ⊆ ({a, b} : Set ℝ) := by
        intro x hx
        have hxI : x ∈ Set.Icc a b := intervalLevelSet_subset_Icc (⇑u) y₁ hx
        rcases eq_or_lt_of_le hxI.1 with hxa_eq | hax
        · rw [← hxa_eq]
          exact mem_insert a {b}
        · rcases eq_or_lt_of_le hxI.2 with hxb_eq | hxb
          · rw [hxb_eq]
            exact mem_insert_of_mem a (mem_singleton b)
          · exact False.elim (hempty.subset ⟨hx, hax, hxb⟩)
      have hzero : volume (E y₁) = 0 :=
        measure_mono_null hsub_end ((Set.toFinite ({a, b} : Set ℝ)).countable.measure_zero volume)
      exact hy₁_pos.ne' hzero
    obtain ⟨x₀, hx₀E, hx₀I⟩ := hEy₁_ne
    exact ⟨x₀, mem_biUnion hy₁F (hEG y₁ hx₀E), hx₀I⟩
  let h : Set.Icc a b → ℝ := (Set.Icc a b).domRestrict (openSetTent lam U)
  let tailSet : Set ℝ := ⋃ y ∈ B \ ↑F, E y
  let finUnion : Set ℝ := ⋃ y ∈ F, E y
  let G : Set ℝ := tailSet ∪ (U \ finUnion)
  have htail_meas : MeasurableSet tailSet :=
    MeasurableSet.biUnion ((countable_positiveLevelValues (⇑u)).mono sdiff_subset) fun y _ ↦
      measurableSet_intervalLevelSet u.continuous.measurable y
  have hfin_meas : MeasurableSet finUnion :=
    F.measurableSet_biUnion fun y _ ↦ measurableSet_intervalLevelSet u.continuous.measurable y
  refine ⟨h, G, htail_meas.union (hU_open.measurableSet.diff hfin_meas),
    ⟨(isLipschitz_openSetTent lam U).restrict (Set.Icc a b),
      lipschitzSeminorm_restrict_openSetTent_eq hab hlam hU_open hUc hinter,
      fun x ↦ abs_openSetTent_le_of_subset hab hlam.le hU_sub x.2⟩, ?_, ?_⟩
  · have hdiff_sub : U \ finUnion ⊆ ⋃ y ∈ F, (O y \ E y) := by
      rintro x ⟨hxU, hxF⟩
      rcases mem_iUnion₂.mp hxU with ⟨y, hyF, hxy⟩
      exact mem_biUnion hyF ⟨hxy.1, fun hxEy ↦ hxF (mem_biUnion hyF hxEy)⟩
    have hvol_diff : volume (U \ finUnion) ≤ ENNReal.ofReal (δ / 3) := by
      calc volume (U \ finUnion)
        _ ≤ volume (⋃ y ∈ F, (O y \ E y)) := measure_mono hdiff_sub
        _ ≤ ∑ y ∈ F, volume (O y \ E y) := measure_biUnion_finset_le F fun y ↦ O y \ E y
        _ ≤ ∑ _ ∈ F, ENNReal.ofReal η := Finset.sum_le_sum fun y _ ↦ (hO_diff y).le
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((F.card : ℝ) * η) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (δ / 3) := by
          congr 1
          dsimp only [η]
          have hne : (F.card : ℝ) ≠ 0 := hF_pos.ne'
          field_simp [hne]
    calc volume G
      _ ≤ volume tailSet + volume (U \ finUnion) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := add_le_add htail.le hvol_diff
      _ = ENNReal.ofReal (δ / 3 + δ / 3) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  · intro c₁
    let A : Set ℝ := intervalLevelSet (fun x ↦ u x + h x) c₁ \ G
    let A₁ : Set ℝ := A \ finUnion
    have hA_cov : A ⊆ A₁ ∪ ⋃ y ∈ F, (A ∩ E y) := by
      intro x hxA
      by_cases hxF : x ∈ finUnion
      · rcases mem_iUnion₂.mp hxF with ⟨y, hyF, hxEy⟩
        exact Or.inr (mem_biUnion hyF ⟨hxA, hxEy⟩)
      · exact Or.inl ⟨hxA, hxF⟩
    have hA₁_sub : A₁ ⊆ E c₁ := by
      rintro x ⟨⟨hxv, hxG⟩, hxF⟩
      rw [mem_intervalLevelSet_iff] at hxv ⊢
      rcases hxv with ⟨hxI, hvx⟩
      have hxU : x ∉ U := fun hm ↦ hxG (Or.inr ⟨hm, hxF⟩)
      have hh0 : h ⟨x, hxI⟩ = 0 := openSetTent_eq_zero_of_notMem lam hxU
      exact ⟨hxI, by linarith⟩
    have hvol_A₁ : volume A₁ = 0 := by
      by_cases hc₁B : c₁ ∈ B
      · have hempty : A₁ = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
          by_cases hc₁F : c₁ ∈ F
          · exact hx.2 (mem_biUnion hc₁F (hA₁_sub hx))
          · exact hx.1.2 (Or.inl (mem_biUnion ⟨hc₁B, hc₁F⟩ (hA₁_sub hx)))
        simp only [hempty, measure_empty]
      · have hvol0 : volume (E c₁) = 0 := by
          dsimp only [B, E] at hc₁B ⊢
          rw [positiveLevelValues_coe_continuousMap, mem_ofPred_eq, not_lt,
            nonpos_iff_eq_zero] at hc₁B
          exact hc₁B
        exact measure_mono_null hA₁_sub hvol0
    have hvol_A₂ : volume (⋃ y ∈ F, (A ∩ E y)) = 0 := by
      refine (measure_biUnion_null_iff F.countable_toSet).mpr fun y hyF ↦ ?_
      have hsub_tent : A ∩ E y ⊆ U ∩ openSetTent lam U ⁻¹' {c₁ - y} := by
        rintro x ⟨⟨hxv, _⟩, hxEy⟩
        have hxU : x ∈ U := mem_biUnion hyF (hEG y hxEy)
        rw [mem_intervalLevelSet_iff] at hxv hxEy
        rcases hxv with ⟨hxI, hvx⟩
        rcases hxEy with ⟨hxI', hux⟩
        have hsub_eq : (⟨x, hxI⟩ : Set.Icc a b) = ⟨x, hxI'⟩ := rfl
        have hh_eq : h ⟨x, hxI'⟩ = openSetTent lam U x := rfl
        rw [hsub_eq, hux, hh_eq] at hvx
        exact ⟨hxU, by rw [mem_preimage, mem_singleton_iff]; linarith [hvx]⟩
      exact measure_mono_null hsub_tent
        (volume_inter_preimage_openSetTent_eq_zero hlam hU_open hUc (c₁ - y))
    exact measure_mono_null hA_cov (measure_union_null hvol_A₁ hvol_A₂)

/-- Constructive Lipschitz perturbation on a nondegenerate closed interval `Set.Icc a b` (`a < b`):
for every continuous function `u : C(Set.Icc a b, ℝ)` and all `0 < lam`, `0 < δ`, there exist a
Lipschitz function `h : Set.Icc a b → ℝ` and a Borel measurable set `G : Set ℝ` such that
`Metric.lipschitzSeminorm h = lam`, `|h x| ≤ lam * (b - a)` on `Set.Icc a b`,
`volume G < ENNReal.ofReal δ`, and every level set of `u + h` has measure zero outside `G`. -/
theorem exists_lipschitz_eq_and_measurableSet_volume_lt {a b : ℝ} (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ (h : Set.Icc a b → ℝ) (G : Set ℝ),
      MeasurableSet G ∧
      (Metric.IsLipschitz h ∧ Metric.lipschitzSeminorm h = lam ∧
        ∀ x : Set.Icc a b, |h x| ≤ lam * (b - a)) ∧
      volume G < ENNReal.ofReal δ ∧
      ∀ y : ℝ, volume (intervalLevelSet (fun x ↦ u x + h x) y \ G) = 0 := by
  obtain ⟨F, hFB, htail⟩ :=
    exists_finset_biUnion_compl_volume_lt hab.le u (by positivity : 0 < δ / 3)
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp only [Finset.coe_empty, sdiff_empty] at htail
    exact exists_lipschitz_eq_of_empty_finset hab u hlam hδ htail
  · exact exists_lipschitz_eq_of_nonempty_finset hab u hlam hδ hF_ne hFB htail

/-- Bundled `C(Set.Icc a b, ℝ)` supremum-norm formulation of
`exists_lipschitz_eq_and_measurableSet_volume_lt`: for `a < b`,
`u : C(Set.Icc a b, ℝ)`, `0 < lam`, and `0 < δ`, there exist `h : C(Set.Icc a b, ℝ)` and a
measurable set `G : Set ℝ` with `Metric.lipschitzSeminorm ⇑h = lam`, `‖h‖ ≤ lam * (b - a)`,
`volume G < ENNReal.ofReal δ`, and `volume (intervalLevelSet (⇑(u + h)) y \ G) = 0` for all
`y : ℝ`. -/
theorem exists_continuousMap_lipschitz_eq_and_norm_le {a b : ℝ} (hab : a < b)
    (u : C(Set.Icc a b, ℝ)) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ (h : C(Set.Icc a b, ℝ)) (G : Set ℝ),
      MeasurableSet G ∧
      Metric.IsLipschitz ⇑h ∧
      Metric.lipschitzSeminorm ⇑h = lam ∧
      ‖h‖ ≤ lam * (b - a) ∧
      volume G < ENNReal.ofReal δ ∧
      ∀ y : ℝ, volume (intervalLevelSet (⇑(u + h)) y \ G) = 0 := by
  obtain ⟨h₀, G, hG_meas, ⟨hh₀_lip, hh₀_semi, hh₀_bound⟩, hG_vol, hlevel⟩ :=
    exists_lipschitz_eq_and_measurableSet_volume_lt hab u hlam hδ
  let h : C(Set.Icc a b, ℝ) := ⟨h₀, hh₀_lip.continuous⟩
  have hnorm : ‖h‖ ≤ lam * (b - a) := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hlam.le (sub_nonneg.mpr hab.le))).mpr fun x ↦ ?_
    simpa only [h, ContinuousMap.coe_mk, Real.norm_eq_abs] using hh₀_bound x
  exact ⟨h, G, hG_meas, hh₀_lip, hh₀_semi, hnorm, hG_vol, hlevel⟩

/-- For the identity map `idIccUnit` on `Set.Icc (0 : ℝ) 1`, every finite subset `F` of
`positiveLevelValues (⇑idIccUnit)` is empty, so any finite sum `∑ y ∈ F, hFam y` vanishes and has
Lipschitz seminorm `0 ≠ lam` whenever `0 < lam`. -/
theorem lipschitzSeminorm_sum_positiveLevelValues_idIccUnit_ne
    (hFam : ℝ → Set.Icc (0 : ℝ) 1 → ℝ) {F : Finset ℝ}
    (hF : (↑F : Set ℝ) ⊆ positiveLevelValues (⇑idIccUnit)) {lam : ℝ} (hlam : 0 < lam) :
    F = ∅ ∧ Metric.lipschitzSeminorm (∑ y ∈ F, hFam y) ≠ lam := by
  have hF_empty : F = ∅ := by
    rwa [positiveLevelValues_idIccUnit, subset_empty_iff, Finset.coe_eq_empty] at hF
  refine ⟨hF_empty, ?_⟩
  rw [hF_empty, Finset.sum_empty, Metric.lipschitzSeminorm_zero]
  exact hlam.ne

end ConstructivePerturbation

end Papers.arxiv_2607_02348
