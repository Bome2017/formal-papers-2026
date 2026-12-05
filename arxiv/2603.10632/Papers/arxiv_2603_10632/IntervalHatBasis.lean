module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import Papers.arxiv_2603_10632.FiniteElementBasis

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Clamped 1D Hat Basis and Conforming `P¹` Interval Mesh

Globally continuous clamped piecewise-linear (`P¹`) hat functions on `ℝ`, piecewise-constant
weak derivatives, cell-wise orthogonality and pairing integrals, and concrete instantiation of
`IsConformingLagrangeBasis` on 1D intervals `[a, b] ⊂ EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* Clamped 1D hat functions: `clampedHatBasis`, `clampedHatDeriv`, `clampedHatBasis_eq_of_mem_Icc`,
  `clampedHatBasis_knot`, `continuous_clampedHatBasis`, `clampedHatBasis_nonneg`,
  `clampedHatBasis_le_one`, `sum_clampedHatBasis_eq_one`, `measurable_clampedHatDeriv`,
  `abs_clampedHatDeriv_le`, `sum_clampedHatDeriv_eq_zero`,
  `clampedHatDeriv_eq_zero_of_basis_eq_zero`, `support_inter_clampedHatBasis_iff`.
* 1D `P¹` mesh instantiation: `p1Domain`, `p1Nodes`, `p1MeshBasis`, `p1Grad`,
  `isConformingLagrangeBasis_p1`, `mem_nodeStencil_p1Basis_iff`,
  `puncturedStencil_p1Basis_nonempty`, `graphViscosity_p1Basis_pos`,
  `massMatrix_p1_eq_p1MassMatrix`, `posDef_massMatrix_p1`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:highorder}` and Section 4.1 1D
  mesh discretizations, lines 372–446 and 775–806 of `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open FiniteElement MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_10632

/-! ### 1. Clamped 1D Hat Functions and Weak Derivatives -/

section ClampedHat1D

/-- Clamped 1D `P¹` hat basis function on `ℝ`, agreeing with `globalHatBasis y i` on
`[y 0, y (Fin.last (M + 1))]` and constant outside so it is globally continuous on `ℝ`. -/
def clampedHatBasis {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) (t : ℝ) : ℝ :=
  globalHatBasis y i (max (y 0) (min (y (Fin.last (M + 1))) t))

theorem clampedHatBasis_def {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) (t : ℝ) :
    clampedHatBasis y i t =
      globalHatBasis y i (max (y 0) (min (y (Fin.last (M + 1))) t)) := by rfl

theorem clampedHatBasis_eq_of_mem_Icc {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (i : Fin (M + 2))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : clampedHatBasis y i t = globalHatBasis y i t := by
  have ht' : t ∈ Set.Icc (y 0) (y (Fin.last (M + 1))) := by
    rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]
  rw [clampedHatBasis_def, min_eq_right ht'.2, max_eq_right ht'.1]

theorem clampedHatBasis_knot {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i j : Fin (M + 2)) : clampedHatBasis y i (y j) = if i = j then 1 else 0 := by
  have hj : y j ∈ Set.Icc (y 0) (y (Fin.last (M + 1))) :=
    ⟨hy.monotone (Fin.zero_le j), hy.monotone (Fin.le_last j)⟩
  rw [clampedHatBasis_def, min_eq_right hj.2, max_eq_right hj.1, globalHatBasis_knot hy i j]

theorem continuous_clampedHatBasis {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (i : Fin (M + 2)) :
    Continuous (clampedHatBasis y i) := by
  have hc : Continuous fun t : ℝ ↦ max (y 0) (min (y (Fin.last (M + 1))) t) := by fun_prop
  have hm : ∀ t : ℝ, max (y 0) (min (y (Fin.last (M + 1))) t) ∈ Set.Icc a b := fun t ↦ by
    rw [← hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
    exact ⟨le_max_left _ _, max_le (hy.strictMono.monotone (Fin.zero_le _)) (min_le_left _ _)⟩
  rw [show clampedHatBasis y i = fun t ↦ globalHatBasis y i
      (max (y 0) (min (y (Fin.last (M + 1))) t)) from funext (clampedHatBasis_def y i)]
  exact (continuousOn_globalHatBasis hy i).comp_continuous hc hm

theorem clampedHatBasis_nonneg {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i : Fin (M + 2)) (t : ℝ) : 0 ≤ clampedHatBasis y i t := by
  rw [clampedHatBasis_def]; exact globalHatBasis_nonneg hy i _

theorem clampedHatBasis_le_one {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i : Fin (M + 2)) (t : ℝ) : clampedHatBasis y i t ≤ 1 := by
  rw [clampedHatBasis_def]; exact globalHatBasis_le_one hy i _

theorem sum_clampedHatBasis_eq_one {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ i : Fin (M + 2), clampedHatBasis y i t = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ clampedHatBasis_eq_of_mem_Icc hy i ht,
    sum_globalHatBasis hy ht]

/-- Piecewise constant weak derivative of `clampedHatBasis y i`, given on each open cell
`(y e.castSucc, y e.succ)` by `linearLagrangeShapeDeriv` and `0` at nodes and outside `[a, b]`. -/
def clampedHatDeriv {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) (t : ℝ) : ℝ := by
  classical
  exact ∑ e : Fin (M + 1),
    if t ∈ Set.Ioo (y e.castSucc) (y e.succ) then
      (if i = e.castSucc then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0
       else if i = e.succ then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1 else 0)
    else 0

theorem clampedHatDeriv_def {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) (t : ℝ) :
    clampedHatDeriv y i t = by
      classical
      exact ∑ e : Fin (M + 1),
        if t ∈ Set.Ioo (y e.castSucc) (y e.succ) then
          (if i = e.castSucc then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0
           else if i = e.succ then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1 else 0)
        else 0 := by rfl

private lemma clampedHatDeriv_eq_of_mem_Ioo {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i : Fin (M + 2)) {e : Fin (M + 1)} {t : ℝ} (ht : t ∈ Set.Ioo (y e.castSucc) (y e.succ)) :
    clampedHatDeriv y i t =
      if i = e.castSucc then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0
      else if i = e.succ then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1 else 0 := by
  classical
  rw [clampedHatDeriv_def, Finset.sum_eq_single e]
  · rw [ite_eq_left ht]
  · intro e' _ hne
    have hnot : t ∉ Set.Ioo (y e'.castSucc) (y e'.succ) := fun ht' ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : e'.succ ≤ e.castSucc :=
          Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact hlt)
        linarith [hy.monotone hle, ht.1, ht'.2]
      · have hle : e.succ ≤ e'.castSucc :=
          Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ, Fin.val_castSucc]; exact hgt)
        linarith [hy.monotone hle, ht'.1, ht.2]
    rw [ite_eq_right hnot]
  · exact fun he ↦ absurd (Finset.mem_univ e) he

theorem measurable_clampedHatDeriv {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    Measurable (clampedHatDeriv y i) := by
  classical
  rw [show clampedHatDeriv y i = fun t ↦ ∑ e : Fin (M + 1),
      if t ∈ Set.Ioo (y e.castSucc) (y e.succ) then
        (if i = e.castSucc then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0
         else if i = e.succ then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1 else 0)
      else 0 from funext (clampedHatDeriv_def y i)]
  exact Finset.measurable_sum _ fun _ _ ↦ Measurable.ite measurableSet_Ioo measurable_const
    measurable_const

theorem abs_clampedHatDeriv_le {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) (t : ℝ) :
    |clampedHatDeriv y i t| ≤ ∑ e : Fin (M + 1), |y e.succ - y e.castSucc|⁻¹ := by
  classical
  rw [clampedHatDeriv_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  split_ifs
  · rw [linearLagrangeShapeDeriv_zero, abs_neg, abs_inv]
  · rw [linearLagrangeShapeDeriv_one, abs_inv]
  · simp [inv_nonneg]
  · simp [inv_nonneg]

theorem sum_clampedHatDeriv_eq_zero {M : ℕ} (y : Fin (M + 2) → ℝ) (t : ℝ) :
    ∑ i : Fin (M + 2), clampedHatDeriv y i t = 0 := by
  classical
  simp_rw [clampedHatDeriv_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with ht
  · have hne : e.castSucc ≠ e.succ := Fin.castSucc_lt_succ.ne
    have hsplit : ∑ i : Fin (M + 2),
        (if i = e.castSucc then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0
         else if i = e.succ then linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1 else 0) =
        linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0 +
          linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.castSucc), ite_eq_left rfl]
      congr 1
      rw [Finset.sum_eq_single e.succ (fun i hi hne2 ↦ by
        rw [ite_eq_right (Finset.ne_of_mem_erase hi), ite_eq_right hne2])
        (fun hns ↦ absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hns),
        ite_eq_right hne.symm, ite_eq_left rfl]
    rw [hsplit, ← Fin.sum_univ_two, sum_linearLagrangeShapeDeriv]
  · exact Finset.sum_const_zero

theorem clampedHatDeriv_eq_zero_of_basis_eq_zero {M : ℕ} {y : Fin (M + 2) → ℝ}
    (hy : StrictMono y) (i : Fin (M + 2)) {t : ℝ} (ht0 : clampedHatBasis y i t = 0) :
    clampedHatDeriv y i t = 0 := by
  classical
  rw [clampedHatDeriv_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases hte : t ∈ Set.Ioo (y e.castSucc) (y e.succ)
  · have htIcc : t ∈ Set.Icc (y 0) (y (Fin.last (M + 1))) :=
      ⟨(hy.monotone (Fin.zero_le _)).trans hte.1.le, hte.2.le.trans (hy.monotone (Fin.le_last _))⟩
    have hmem : t ∈ elemCell y e := (mem_elemCell_iff).mpr ⟨hte.1.le, hte.2.le⟩
    have hne : y e.succ - y e.castSucc ≠ 0 := sub_ne_zero.mpr (hy e.castSucc_lt_succ).ne'
    rw [ite_eq_left hte]; split_ifs with h1 h2
    · exfalso
      rw [clampedHatBasis_def, min_eq_right htIcc.2, max_eq_right htIcc.1, h1,
        ← p1LocalToGlobal_zero e, globalHatBasis_eq_linearLagrangeShape hy e 0 hmem,
        linearLagrangeShape_zero] at ht0
      linarith [(div_eq_zero_iff.mp ht0).resolve_right hne, hte.2]
    · exfalso
      rw [clampedHatBasis_def, min_eq_right htIcc.2, max_eq_right htIcc.1, h2,
        ← p1LocalToGlobal_one e, globalHatBasis_eq_linearLagrangeShape hy e 1 hmem,
        linearLagrangeShape_one] at ht0
      linarith [(div_eq_zero_iff.mp ht0).resolve_right hne, hte.1]
    · rfl
  · rw [ite_eq_right hte]

private lemma clamp_mem_elemCell {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y) (t : ℝ) :
    ∃ e : Fin (M + 1), max (y 0) (min (y (Fin.last (M + 1))) t) ∈ elemCell y e := by
  have ht'_mem : max (y 0) (min (y (Fin.last (M + 1))) t) ∈
      Set.Icc (y 0) (y (Fin.last (M + 1))) :=
    ⟨le_max_left _ _, max_le (hy.monotone (Fin.zero_le _)) (min_le_left _ _)⟩
  rw [← iUnion_elemCell (Order.isIntervalSubdivision_iff.mpr ⟨hy.monotone, rfl, rfl⟩),
    Set.mem_iUnion] at ht'_mem
  exact ht'_mem

private lemma clampedHatBasis_eq_zero_of_le_pred {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    {i : Fin (M + 2)} (hi : 0 < i.val) {t : ℝ} (ht : t ≤ y ⟨i.val - 1, by omega⟩) :
    clampedHatBasis y i t = 0 := by
  obtain ⟨e, he⟩ := clamp_mem_elemCell hy t
  set t' := max (y 0) (min (y (Fin.last (M + 1))) t)
  have ht'_le : t' ≤ y ⟨i.val - 1, by omega⟩ :=
    max_le (hy.monotone (Fin.zero_le _)) ((min_le_right _ _).trans ht)
  rw [mem_elemCell_iff] at he
  have hle_e : e.castSucc ≤ ⟨i.val - 1, by omega⟩ := hy.le_iff_le.mp (he.1.trans ht'_le)
  rw [clampedHatBasis_def]; change globalHatBasis y i t' = 0
  by_cases heq : e.succ = i
  · have hec : e.castSucc = ⟨i.val - 1, by omega⟩ := Fin.ext (by
      have hv := congrArg Fin.val heq; simp only [Fin.val_succ, Fin.val_castSucc] at hv ⊢; omega)
    rw [le_antisymm ht'_le (hec ▸ he.1), globalHatBasis_knot hy i ⟨i.val - 1, by omega⟩,
      ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)]
  · exact globalHatBasis_eq_zero_of_ne_endpoints hy
      (fun h ↦ by
        have hv1 := congrArg Fin.val h; have hv2 := Fin.le_iff_val_le_val.mp hle_e
        rw [Fin.val_castSucc] at hv2; simp at hv1 hv2; omega)
      (Ne.symm heq) ((mem_elemCell_iff).mpr he)

private lemma clampedHatBasis_eq_zero_of_succ_le {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    {i : Fin (M + 2)} (hi : i.val < M + 1) {t : ℝ} (ht : y ⟨i.val + 1, by omega⟩ ≤ t) :
    clampedHatBasis y i t = 0 := by
  obtain ⟨e, he⟩ := clamp_mem_elemCell hy t
  set t' := max (y 0) (min (y (Fin.last (M + 1))) t)
  have hle_t' : y ⟨i.val + 1, by omega⟩ ≤ t' :=
    (le_min (hy.monotone (Fin.le_last _)) ht).trans (le_max_right _ _)
  rw [mem_elemCell_iff] at he
  have hle_e : (⟨i.val + 1, by omega⟩ : Fin (M + 2)) ≤ e.succ := hy.le_iff_le.mp (hle_t'.trans he.2)
  rw [clampedHatBasis_def]; change globalHatBasis y i t' = 0
  by_cases heq : e.castSucc = i
  · have hes : e.succ = ⟨i.val + 1, by omega⟩ := Fin.ext (by
      have hv := congrArg Fin.val heq; simp only [Fin.val_succ, Fin.val_castSucc] at hv ⊢; omega)
    rw [le_antisymm (hes ▸ he.2) hle_t', globalHatBasis_knot hy i ⟨i.val + 1, by omega⟩,
      ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; simp at hv)]
  · exact globalHatBasis_eq_zero_of_ne_endpoints hy (Ne.symm heq)
      (fun h ↦ by
        have hv1 := congrArg Fin.val h; have hv2 := Fin.le_iff_val_le_val.mp hle_e
        rw [Fin.val_succ] at hv2; simp at hv1 hv2; omega)
      ((mem_elemCell_iff).mpr he)

theorem support_inter_clampedHatBasis_iff {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i j : Fin (M + 2)) :
    (Function.support (clampedHatBasis y j) ∩ Function.support (clampedHatBasis y i)).Nonempty ↔
      i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  constructor
  · rintro ⟨t, hjt, hit⟩
    rw [Function.mem_support] at hjt hit
    by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hlt
    · rcases le_or_gt t (y ⟨j.val + 1, by omega⟩) with hle | hgt
      · exact hit (clampedHatBasis_eq_zero_of_le_pred hy (by omega)
          (hle.trans (hy.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))))
      · exact hjt (clampedHatBasis_eq_zero_of_succ_le hy (by omega) hgt.le)
    · rcases le_or_gt t (y ⟨i.val + 1, by omega⟩) with hle | hgt
      · exact hjt (clampedHatBasis_eq_zero_of_le_pred hy (by omega)
          (hle.trans (hy.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))))
      · exact hit (clampedHatBasis_eq_zero_of_succ_le hy (by omega) hgt.le)
  · rintro ⟨hij, hji⟩
    by_cases heq : i = j
    · subst heq; exact ⟨y i, by simp [clampedHatBasis_knot hy], by simp [clampedHatBasis_knot hy]⟩
    · wlog hlt : i.val < j.val generalizing i j
      · obtain ⟨t, ht1, ht2⟩ := this j i hji hij (Ne.symm heq)
          (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ heq (Fin.ext h.symm))
        exact ⟨t, ht2, ht1⟩
      let e : Fin (M + 1) := ⟨i.val, by omega⟩
      have hec : e.castSucc = i := Fin.ext rfl
      have hes : e.succ = j := Fin.ext (by simp [e]; omega)
      let t : ℝ := (y e.castSucc + y e.succ) / 2
      have hlt_e : y e.castSucc < y e.succ := hy e.castSucc_lt_succ
      have ht_mem : t ∈ elemCell y e :=
        (mem_elemCell_iff).mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      have ht_Icc := elemCell_subset_Icc hy.monotone e ht_mem
      have hne_e : y e.succ - y e.castSucc ≠ 0 := sub_ne_zero.mpr hlt_e.ne'
      refine ⟨t, ?_, ?_⟩
      · change clampedHatBasis y j t ≠ 0
        rw [clampedHatBasis_def, min_eq_right ht_Icc.2, max_eq_right ht_Icc.1, ← hes,
          ← p1LocalToGlobal_one e, globalHatBasis_eq_linearLagrangeShape hy e 1 ht_mem,
          linearLagrangeShape_one]
        exact div_ne_zero (by dsimp [t]; linarith) hne_e
      · change clampedHatBasis y i t ≠ 0
        rw [clampedHatBasis_def, min_eq_right ht_Icc.2, max_eq_right ht_Icc.1, ← hec,
          ← p1LocalToGlobal_zero e, globalHatBasis_eq_linearLagrangeShape hy e 0 ht_mem,
          linearLagrangeShape_zero]
        exact div_ne_zero (by dsimp [t]; linarith) hne_e

private lemma integral_subdivision_eq_sum_local {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {f : ℝ → ℝ}
    (hf : ∀ e : Fin (M + 1), IntervalIntegrable f volume (y e.castSucc) (y e.succ)) :
    (∫ t in a..b, f t) = ∑ e : Fin (M + 1), ∫ t in y e.castSucc..y e.succ, f t := by
  let s : ℕ → ℝ := fun k ↦ if h : k < M + 2 then y ⟨k, h⟩ else y (Fin.last (M + 1))
  have hs : ∀ k (hk : k < M + 2), s k = y ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := s) (f := f) (n := M + 1)
    fun k hk ↦ by rw [hs k (by omega), hs (k + 1) (by omega)]; exact hf ⟨k, hk⟩
  rw [hs 0 (by omega), hs (M + 1) (by omega),
    show y ⟨0, by omega⟩ = a from hy.isIntervalSubdivision.apply_zero,
    show y ⟨M + 1, by omega⟩ = b from hy.isIntervalSubdivision.apply_last] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [hs e.val (by omega), hs (e.val + 1) (by omega)]; rfl

private lemma intervalIntegrable_and_eq_of_eqOn_Ioo {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (hg : Continuous g) (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  have hnull : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → t ∈ Set.Ioo a b := by
    rw [Set.uIoc_of_le hab.le, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton b)
    simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, not_and_or, not_lt] at ht
    exact le_antisymm ht.1.2 (ht.2.resolve_left (not_le_of_gt ht.1.1))
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = g t := by
    filter_upwards [hnull] with t ht hmem using heq t (ht hmem)
  exact ⟨(hg.intervalIntegrable a b).congr_ae (by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with t ht hmem using (ht hmem).symm),
    intervalIntegral.integral_congr_ae hae⟩

private lemma integral_linearLagrangeShape_mul_deriv_offdiag {α β : ℝ} (hab : α < β) :
    (∫ t in α..β, linearLagrangeShape α β 0 t * linearLagrangeShapeDeriv α β 1) = 1 / 2 ∧
    (∫ t in α..β, linearLagrangeShape α β 1 t * linearLagrangeShapeDeriv α β 0) = -1 / 2 := by
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hab.ne'
  constructor
  · have hF : ∀ t ∈ Set.uIcc α β, HasDerivAt (fun t ↦ -((β - t) ^ 2) / (2 * (β - α) ^ 2))
        (linearLagrangeShape α β 0 t * linearLagrangeShapeDeriv α β 1) t := fun t _ ↦ by
      refine (((((hasDerivAt_id' t).const_sub β).pow 2).neg).div_const
        (2 * (β - α) ^ 2)).congr_deriv ?_
      rw [linearLagrangeShape_zero, linearLagrangeShapeDeriv_one]; field_simp [hba]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_linearLagrangeShape α β 0).mul continuous_const).intervalIntegrable α β)]
    field_simp [hba]; ring
  · have hF : ∀ t ∈ Set.uIcc α β, HasDerivAt (fun t ↦ -((t - α) ^ 2) / (2 * (β - α) ^ 2))
        (linearLagrangeShape α β 1 t * linearLagrangeShapeDeriv α β 0) t := fun t _ ↦ by
      refine (((((hasDerivAt_id' t).sub_const α).pow 2).neg).div_const
        (2 * (β - α) ^ 2)).congr_deriv ?_
      rw [linearLagrangeShape_one, linearLagrangeShapeDeriv_zero]; field_simp [hba]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_linearLagrangeShape α β 1).mul continuous_const).intervalIntegrable α β)]
    field_simp [hba]; ring

private lemma elementP1MassMatrix_pos {a b : ℝ} (hab : a < b) (r s : Fin 2) :
    0 < elementP1MassMatrix a b r s := by
  rw [elementP1MassMatrix_eq hab.ne]; fin_cases r <;> fin_cases s <;> simp <;> linarith

theorem integral_globalHatBasis_mul_pos_of_adj {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {i j : Fin (M + 2)}
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1) :
    0 < ∫ t in a..b, globalHatBasis y i t * globalHatBasis y j t := by
  rw [← p1MassMatrix_apply_eq_integral hy i j, p1MassMatrix_eq_sum_elem hy.strictMono i j]
  have hnn : ∀ e ∈ (Finset.univ : Finset (Fin (M + 1))), 0 ≤ ∑ r : Fin 2, ∑ s : Fin 2,
      if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
        elementP1MassMatrix (y e.castSucc) (y e.succ) r s else 0 := fun e _ ↦
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by
      split_ifs
      · exact (elementP1MassMatrix_pos (hy.apply_castSucc_lt_succ e) r s).le
      · exact le_rfl
  have hex : ∃ e : Fin (M + 1), ∃ r s : Fin 2,
      p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j := by
    by_cases heq : i = j
    · subst heq
      by_cases hlast : i.val < M + 1
      · exact ⟨⟨i.val, hlast⟩, 0, 0, by rw [p1LocalToGlobal_zero]; rfl,
          by rw [p1LocalToGlobal_zero]; rfl⟩
      · have hil : i = Fin.last (M + 1) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
        exact ⟨Fin.last M, 1, 1, by rw [p1LocalToGlobal_one, hil, Fin.succ_last],
          by rw [p1LocalToGlobal_one, hil, Fin.succ_last]⟩
    · rcases lt_or_gt_of_ne (fun h ↦ heq (Fin.ext h)) with hlt | hgt
      · exact ⟨⟨i.val, by omega⟩, 0, 1, by rw [p1LocalToGlobal_zero]; rfl,
          by rw [p1LocalToGlobal_one]; exact Fin.ext (by simp; omega)⟩
      · exact ⟨⟨j.val, by omega⟩, 1, 0,
          by rw [p1LocalToGlobal_one]; exact Fin.ext (by simp; omega),
          by rw [p1LocalToGlobal_zero]; rfl⟩
  obtain ⟨e₀, r₀, s₀, hr₀, hs₀⟩ := hex
  refine Finset.sum_pos' hnn ⟨e₀, Finset.mem_univ e₀,
    Finset.sum_pos' (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ by
      split_ifs; exacts [(elementP1MassMatrix_pos (hy.apply_castSucc_lt_succ e₀) r s).le, le_rfl])
      ⟨r₀, Finset.mem_univ r₀, Finset.sum_pos' (fun s _ ↦ by
        split_ifs
        · exact (elementP1MassMatrix_pos (hy.apply_castSucc_lt_succ e₀) r₀ s).le
        · exact le_rfl) ⟨s₀, Finset.mem_univ s₀, ?_⟩⟩⟩
  rw [ite_eq_left ⟨hr₀, hs₀⟩]; exact elementP1MassMatrix_pos (hy.apply_castSucc_lt_succ e₀) r₀ s₀

theorem integral_globalHatBasis_mul_clampedHatDeriv_offdiag {M : ℕ} {a b : ℝ}
    {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y a b)
    {i j : Fin (M + 2)} (hne : i ≠ j) (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1) :
    (∫ t in a..b, globalHatBasis y i t * clampedHatDeriv y j t) =
      if i.val + 1 = j.val then (1 / 2 : ℝ) else (-1 / 2 : ℝ) := by
  have hcell (e : Fin (M + 1)) :
      IntervalIntegrable (fun t ↦ globalHatBasis y i t * clampedHatDeriv y j t) volume
        (y e.castSucc) (y e.succ) ∧
      (∫ t in y e.castSucc..y e.succ, globalHatBasis y i t * clampedHatDeriv y j t) =
        if i = e.castSucc ∧ j = e.succ then (1 / 2 : ℝ)
        else if i = e.succ ∧ j = e.castSucc then (-1 / 2 : ℝ) else 0 := by
    have hlt := hy.apply_castSucc_lt_succ e
    by_cases h1 : i = e.castSucc ∧ j = e.succ
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨hI, hE⟩ := intervalIntegrable_and_eq_of_eqOn_Ioo hlt
        (fun t ↦ globalHatBasis y e.castSucc t * clampedHatDeriv y e.succ t)
        (fun t ↦ linearLagrangeShape (y e.castSucc) (y e.succ) 0 t *
          linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 1)
        ((continuous_linearLagrangeShape _ _ 0).mul continuous_const) fun t ht ↦ by
          have hg := globalHatBasis_eq_linearLagrangeShape hy.strictMono e 0
            ((mem_elemCell_iff).mpr (Ioo_subset_Icc_self ht))
          rw [p1LocalToGlobal_zero] at hg
          rw [hg, clampedHatDeriv_eq_of_mem_Ioo hy.strictMono e.succ ht,
            ite_eq_right Fin.castSucc_lt_succ.ne', ite_eq_left rfl]
      exact ⟨hI, hE.trans (by rw [(integral_linearLagrangeShape_mul_deriv_offdiag hlt).1]; simp)⟩
    · by_cases h2 : i = e.succ ∧ j = e.castSucc
      · obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨hI, hE⟩ := intervalIntegrable_and_eq_of_eqOn_Ioo hlt
          (fun t ↦ globalHatBasis y e.succ t * clampedHatDeriv y e.castSucc t)
          (fun t ↦ linearLagrangeShape (y e.castSucc) (y e.succ) 1 t *
            linearLagrangeShapeDeriv (y e.castSucc) (y e.succ) 0)
          ((continuous_linearLagrangeShape _ _ 1).mul continuous_const) fun t ht ↦ by
            have hg := globalHatBasis_eq_linearLagrangeShape hy.strictMono e 1
              ((mem_elemCell_iff).mpr (Ioo_subset_Icc_self ht))
            rw [p1LocalToGlobal_one] at hg
            rw [hg, clampedHatDeriv_eq_of_mem_Ioo hy.strictMono e.castSucc ht, ite_eq_left rfl]
        exact ⟨hI, hE.trans (by
          rw [(integral_linearLagrangeShape_mul_deriv_offdiag hlt).2,
            ite_eq_right (fun h ↦ Fin.castSucc_lt_succ.ne h.1.symm), ite_eq_left ⟨rfl, rfl⟩])⟩
      · have hz : ∀ t ∈ Set.Ioo (y e.castSucc) (y e.succ),
            globalHatBasis y i t * clampedHatDeriv y j t = 0 := fun t ht ↦ by
          by_cases hic : i = e.castSucc
          · rw [clampedHatDeriv_eq_of_mem_Ioo hy.strictMono j ht,
              ite_eq_right (fun h ↦ hne (hic.trans h.symm)),
              ite_eq_right (fun h ↦ h1 ⟨hic, h⟩), mul_zero]
          · by_cases his : i = e.succ
            · rw [clampedHatDeriv_eq_of_mem_Ioo hy.strictMono j ht,
                ite_eq_right (fun h ↦ h2 ⟨his, h⟩),
                ite_eq_right (fun h ↦ hne (his.trans h.symm)), mul_zero]
            · rw [globalHatBasis_eq_zero_of_ne_endpoints hy.strictMono hic his
                ((mem_elemCell_iff).mpr (Ioo_subset_Icc_self ht)), zero_mul]
        obtain ⟨hI, hE⟩ := intervalIntegrable_and_eq_of_eqOn_Ioo hlt
          (fun t ↦ globalHatBasis y i t * clampedHatDeriv y j t) (fun _ ↦ 0) continuous_const hz
        exact ⟨hI, by rw [hE, intervalIntegral.integral_zero, ite_eq_right h1, ite_eq_right h2]⟩
  rw [integral_subdivision_eq_sum_local hy fun e ↦ (hcell e).1]; simp_rw [fun e ↦ (hcell e).2]
  have hsum_zero (e₀ : Fin (M + 1)) (hother : ∀ e ≠ e₀,
      ¬ (i = e.castSucc ∧ j = e.succ) ∧ ¬ (i = e.succ ∧ j = e.castSucc)) :
      (∑ e : Fin (M + 1), if i = e.castSucc ∧ j = e.succ then (1 / 2 : ℝ)
        else if i = e.succ ∧ j = e.castSucc then (-1 / 2 : ℝ) else 0) =
      if i = e₀.castSucc ∧ j = e₀.succ then (1 / 2 : ℝ)
      else if i = e₀.succ ∧ j = e₀.castSucc then (-1 / 2 : ℝ) else 0 :=
    Finset.sum_eq_single e₀ (fun e _ hne_e ↦ by
      rw [ite_eq_right (hother e hne_e).1, ite_eq_right (hother e hne_e).2])
      (fun h ↦ absurd (Finset.mem_univ e₀) h)
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have hsucc : i.val + 1 = j.val := by omega
    rw [ite_eq_left hsucc]
    let e₀ : Fin (M + 1) := ⟨i.val, by omega⟩
    rw [hsum_zero e₀ fun e hne_e ↦ ⟨fun ⟨hc, _⟩ ↦
        hne_e (Fin.ext (by simpa [e₀] using congrArg Fin.val hc.symm)),
      fun ⟨hs, hc⟩ ↦ by
        have := congrArg Fin.val hs; have := congrArg Fin.val hc
        simp only [Fin.val_succ, Fin.val_castSucc] at *; omega⟩,
      ite_eq_left ⟨Fin.ext rfl, Fin.ext hsucc.symm⟩]
  · have hsucc : j.val + 1 = i.val := by omega
    rw [ite_eq_right (by omega : ¬ i.val + 1 = j.val)]
    let e₀ : Fin (M + 1) := ⟨j.val, by omega⟩
    rw [hsum_zero e₀ fun e hne_e ↦ ⟨fun ⟨hc, hs⟩ ↦ by
        have := congrArg Fin.val hc; have := congrArg Fin.val hs
        simp only [Fin.val_succ, Fin.val_castSucc] at *; omega,
      fun ⟨_, hc⟩ ↦ hne_e (Fin.ext (by simpa [e₀] using congrArg Fin.val hc.symm))⟩,
      ite_eq_right (fun ⟨hc, _⟩ ↦ Fin.castSucc_lt_succ.ne (hc.symm.trans (Fin.ext hsucc.symm))),
      ite_eq_left ⟨Fin.ext hsucc.symm, Fin.ext rfl⟩]

theorem integral_globalHatBasis_pos {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (i : Fin (M + 2)) :
    0 < ∫ t in a..b, clampedHatBasis y i t := by
  have hcongr : (∫ t in a..b, clampedHatBasis y i t) = ∫ t in a..b, globalHatBasis y i t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hy.isIntervalSubdivision.le] at ht
      exact clampedHatBasis_eq_of_mem_Icc hy i ht
  rw [hcongr]
  refine intervalIntegral.integral_pos (hy.lt_of_pos (Nat.succ_pos M))
    (continuousOn_globalHatBasis hy i) (fun t _ ↦ globalHatBasis_nonneg hy.strictMono i t)
    ⟨y i, hy.isIntervalSubdivision.mem_Icc i, ?_⟩
  rw [globalHatBasis_knot hy.strictMono i i, ite_eq_left rfl]; exact zero_lt_one

end ClampedHat1D

/-! ### 2. Concrete 1D `P¹` Conforming Basis Instantiation -/

section ConcreteP1

/-- One-dimensional spatial domain `[a, b] ⊂ EuclideanSpace ℝ (Fin 1)`. -/
def p1Domain (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc a b}

theorem p1Domain_def (a b : ℝ) : p1Domain a b = {x | x 0 ∈ Set.Icc a b} := by rfl

@[simp, grind =]
theorem mem_p1Domain_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ p1Domain a b ↔ a ≤ x 0 ∧ x 0 ≤ b := by rfl

/-- Vertex nodes in `EuclideanSpace ℝ (Fin 1)` for a 1D `P¹` subdivision `y`. -/
def p1Nodes {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (y i)

theorem p1Nodes_def {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    p1Nodes y i = EuclideanSpace.single 0 (y i) := by rfl

@[simp, grind =]
theorem p1Nodes_apply {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    p1Nodes y i 0 = y i := by rw [p1Nodes_def, EuclideanSpace.single, PiLp.single_eq_same]

/-- Global continuous 1D `P¹` basis functions on `EuclideanSpace ℝ (Fin 1)`. -/
def p1MeshBasis {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2))
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ := clampedHatBasis y i (x 0)

theorem p1MeshBasis_def {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2))
    (x : EuclideanSpace ℝ (Fin 1)) : p1MeshBasis y i x = clampedHatBasis y i (x 0) := by rfl

/-- Weak/a.e. spatial gradient of `p1MeshBasis y i` in `EuclideanSpace ℝ (Fin 1)`. -/
def p1Grad {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2))
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (clampedHatDeriv y i (x 0))

theorem p1Grad_def {M : ℕ} (y : Fin (M + 2) → ℝ) (i : Fin (M + 2))
    (x : EuclideanSpace ℝ (Fin 1)) :
    p1Grad y i x = EuclideanSpace.single 0 (clampedHatDeriv y i (x 0)) := by rfl

private lemma isCompact_p1Domain (a b : ℝ) : IsCompact (p1Domain a b) := by
  let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm).toHomeomorph
  have heq : p1Domain a b = e '' Set.Icc a b := by
    ext x
    simp only [mem_p1Domain_iff, Set.mem_image, Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨x 0, hx, ?_⟩, fun ⟨t, ht, htx⟩ ↦ ?_⟩
    · ext k; fin_cases k; simp [e]
    · rw [← htx]; simpa [e] using ht
  rw [heq]; exact isCompact_Icc.image e.continuous

private lemma setIntegral_p1Domain {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in p1Domain a b, f (x 0)) = ∫ t in a..b, f t := by
  let e : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  have hpre : WithLp.toLp 2 ⁻¹' p1Domain a b =
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b := by
    ext y; simp [mem_p1Domain_iff, Pi.le_def, Fin.forall_fin_one]
  have heq := ((PiLp.volume_preserving_toLp (Fin 1)).setIntegral_preimage_emb e.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) (p1Domain a b)).symm
  rw [hpre] at heq
  have h1 : (fun y : Fin 1 → ℝ ↦ f ((WithLp.toLp 2 y) 0)) =
      fun y : Fin 1 → ℝ ↦ ∏ k : Fin 1, f (y k) := by
    ext y; rw [Fin.prod_univ_one]
  have hprod : (∫ y in Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b,
      ∏ k : Fin 1, f (y k)) = ∫ t in a..b, f t := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    have hind : (fun y : Fin 1 → ℝ ↦
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b).indicator (fun y ↦ ∏ k, f (y k)) y) =
        fun y : Fin 1 → ℝ ↦ ∏ k : Fin 1, (Set.Icc a b).indicator (f) (y k) := by
      ext y
      by_cases hy : y ∈ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b
      · rw [Set.indicator_of_mem hy]
        exact Finset.prod_congr rfl fun k _ ↦
          (Set.indicator_of_mem (hy k (Set.mem_univ k)) f).symm
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
        obtain ⟨k₀, hk₀⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ f)).symm
    rw [hind, integral_fin_nat_prod_volume_eq_prod, Fin.prod_univ_one,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  calc (∫ x in p1Domain a b, f (x 0))
      = ∫ y in Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b,
          f ((WithLp.toLp 2 y) 0) := by simpa using heq
    _ = ∫ t in a..b, f t := by rw [h1, hprod]

private lemma continuous_p1MeshBasis {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (i : Fin (M + 2)) :
    Continuous (p1MeshBasis y i) := by
  rw [show p1MeshBasis y i = fun x ↦ clampedHatBasis y i (x 0) from funext (p1MeshBasis_def y i)]
  exact (continuous_clampedHatBasis hy i).comp (EuclideanSpace.proj 0).continuous

/-- Every 1D `P¹` nodal hat family on a strict interval subdivision forms a
`IsConformingLagrangeBasis`. -/
theorem isConformingLagrangeBasis_p1 {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) :
    IsConformingLagrangeBasis (p1Domain a b) (p1Nodes y) (p1MeshBasis y) (p1Grad y) where
  measurableSet_domain := measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable
  nodes_mem i := by rw [mem_p1Domain_iff, p1Nodes_apply]; exact hy.isIntervalSubdivision.mem_Icc i
  continuous_basis i := continuous_p1MeshBasis hy i
  nodal_kronecker i j := by
    rw [p1MeshBasis_def, p1Nodes_apply, clampedHatBasis_knot hy.strictMono i j]
  basis_nonneg i x _ := clampedHatBasis_nonneg hy.strictMono i (x 0)
  partition_of_unity x hx := by
    simp only [p1MeshBasis_def]; exact sum_clampedHatBasis_eq_one hy ((mem_p1Domain_iff).mp hx)
  integrableOn_basis i :=
    (continuous_p1MeshBasis hy i).continuousOn.integrableOn_compact (isCompact_p1Domain a b)
  integral_basis_pos i := by
    rw [show (fun x ↦ p1MeshBasis y i x) = fun x ↦ clampedHatBasis y i (x 0) from
      funext (p1MeshBasis_def y i), setIntegral_p1Domain hy.isIntervalSubdivision.le]
    exact integral_globalHatBasis_pos hy i
  integrableOn_mul_grad i j := by
    let C : ℝ := ∑ e : Fin (M + 1), |y e.succ - y e.castSucc|⁻¹
    have hmeas_c : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦
        p1MeshBasis y i x * clampedHatDeriv y j (x 0) :=
      (continuous_p1MeshBasis hy i).measurable.mul
        ((measurable_clampedHatDeriv y j).comp (EuclideanSpace.proj 0).continuous.measurable)
    have hmeas : AEStronglyMeasurable (fun x ↦ p1MeshBasis y i x • p1Grad y j x)
        (volume.restrict (p1Domain a b)) := by
      rw [show (fun x ↦ p1MeshBasis y i x • p1Grad y j x) = fun x ↦
          EuclideanSpace.single (0 : Fin 1) (p1MeshBasis y i x * clampedHatDeriv y j (x 0)) from by
        ext x k; fin_cases k; simp [p1Grad_def, EuclideanSpace.single, PiLp.single_eq_same]]
      have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ by
          fin_cases k; simpa using continuous_id')
      exact (hsingle.measurable.comp hmeas_c).aestronglyMeasurable
    refine IntegrableOn.of_bound (isCompact_p1Domain a b).measure_lt_top hmeas C
      (ae_restrict_of_forall_mem
      (measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable) fun x _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, p1MeshBasis_def,
      abs_of_nonneg (clampedHatBasis_nonneg hy.strictMono i (x 0)),
      p1Grad_def, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul (clampedHatBasis_le_one hy.strictMono i (x 0))
      (abs_clampedHatDeriv_le y j (x 0)) (abs_nonneg _) zero_le_one
  sum_grad_ae_zero := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    ext k; fin_cases k; rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
    simp [p1Grad_def, EuclideanSpace.single, sum_clampedHatDeriv_eq_zero]
  grad_zero_ae_outside_support j := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [p1MeshBasis_def] at hx; ext k; fin_cases k
    simp [p1Grad_def, clampedHatDeriv_eq_zero_of_basis_eq_zero hy.strictMono j hx,
      EuclideanSpace.single]

/-- Characterization of the 1D `P¹` node stencil: `j ∈ \mathcal{N}_i ↔ |i - j| ≤ 1`. -/
theorem mem_nodeStencil_p1Basis_iff {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i j : Fin (M + 2)) :
    j ∈ nodeStencil (p1MeshBasis y) i ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  rw [mem_nodeStencil_iff, ← support_inter_clampedHatBasis_iff hy i j]
  constructor
  · rintro ⟨x, hxj, hxi⟩; exact ⟨x 0, hxj, hxi⟩
  · rintro ⟨t, htj, hti⟩
    exact ⟨EuclideanSpace.single 0 t,
      by simpa [p1MeshBasis_def, EuclideanSpace.single, PiLp.single_eq_same] using htj,
      by simpa [p1MeshBasis_def, EuclideanSpace.single, PiLp.single_eq_same] using hti⟩

/-- Every node in a 1D `P¹` mesh has a nonempty punctured stencil. -/
theorem puncturedStencil_p1Basis_nonempty {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : StrictMono y)
    (i : Fin (M + 2)) : (puncturedStencil (p1MeshBasis y) i).Nonempty := by
  by_cases hi0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [mem_puncturedStencil_iff, mem_nodeStencil_p1Basis_iff hy]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, by simp [hi0], by simp [hi0]⟩
  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    rw [mem_puncturedStencil_iff, mem_nodeStencil_p1Basis_iff hy]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      by simp; omega, by simp; omega⟩

/-- Strict off-diagonal GLF graph viscosity positivity on 1D `P¹` meshes: for every
`j ∈ \mathcal{N}_i^*`, `0 < graphViscosity 1 (p1Domain a b) (p1MeshBasis y) (p1Grad y) i j`. -/
theorem graphViscosity_p1Basis_pos {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (i : Fin (M + 2))
    {j : Fin (M + 2)} (hj : j ∈ puncturedStencil (p1MeshBasis y) i) :
    0 < graphViscosity 1 (p1Domain a b) (p1MeshBasis y) (p1Grad y) i j := by
  have hBasis := isConformingLagrangeBasis_p1 hy
  have hmem := hj
  rw [mem_puncturedStencil_iff, mem_nodeStencil_p1Basis_iff hy.strictMono] at hj
  rcases hj with ⟨hji_ne, hij, hji⟩
  rw [graphViscosity_of_mem_puncturedStencil 1 (p1Domain a b) (p1MeshBasis y) (p1Grad y) hmem,
    one_mul]
  have hcomp : (convectionMatrix (p1Domain a b) (p1MeshBasis y) (p1Grad y) i j) 0 =
      if i.val + 1 = j.val then (1 / 2 : ℝ) else (-1 / 2 : ℝ) := by
    rw [convectionMatrix_def]
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
      (hBasis.integrableOn_mul_grad i j)
    change (∫ x in p1Domain a b, (p1MeshBasis y i x • p1Grad y j x) 0) = _ at hL
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (p1MeshBasis y i x • p1Grad y j x) 0) =
        fun x ↦ (fun t ↦ clampedHatBasis y i t * clampedHatDeriv y j t) (x 0) := by
      ext x; simp [p1MeshBasis_def, p1Grad_def, EuclideanSpace.single, PiLp.single_eq_same]
    rw [heq, setIntegral_p1Domain hy.isIntervalSubdivision.le
      (fun t ↦ clampedHatBasis y i t * clampedHatDeriv y j t)] at hL
    change (∫ t in a..b, clampedHatBasis y i t * clampedHatDeriv y j t) =
      (∫ x in p1Domain a b, p1MeshBasis y i x • p1Grad y j x).ofLp 0 at hL
    have hcongr : (∫ t in a..b, clampedHatBasis y i t * clampedHatDeriv y j t) =
        ∫ t in a..b, globalHatBasis y i t * clampedHatDeriv y j t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hy.isIntervalSubdivision.le] at ht
        rw [clampedHatBasis_eq_of_mem_Icc hy i ht]
    rw [← hL, hcongr]
    exact integral_globalHatBasis_mul_clampedHatDeriv_offdiag hy hji_ne.symm hij hji
  have hle := PiLp.norm_apply_le (convectionMatrix (p1Domain a b) (p1MeshBasis y) (p1Grad y) i j) 0
  rw [hcomp, Real.norm_eq_abs] at hle
  have hnorm_pos : 0 < ‖convectionMatrix (p1Domain a b) (p1MeshBasis y) (p1Grad y) i j‖ := by
    split_ifs at hle <;> norm_num at hle <;> linarith
  exact lt_max_of_lt_left hnorm_pos

/-- Strict positivity of `massMatrix` on 1D `P¹` meshes (`posDef_massMatrix_p1`): for any strict
interval subdivision `y` of `[a, b]`, `massMatrix (p1Domain a b) (p1MeshBasis y)` equals
`p1MassMatrix y` and is symmetric positive definite. -/
theorem massMatrix_p1_eq_p1MassMatrix {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) :
    massMatrix (p1Domain a b) (p1MeshBasis y) = p1MassMatrix y := by
  ext i j
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ p1MeshBasis y i x * p1MeshBasis y j x) =
      fun x ↦ (fun t ↦ clampedHatBasis y i t * clampedHatBasis y j t) (x 0) := by
    ext x; rw [p1MeshBasis_def, p1MeshBasis_def]
  rw [massMatrix_apply, consistentMass_def, heq,
    setIntegral_p1Domain hy.isIntervalSubdivision.le
      (fun t ↦ clampedHatBasis y i t * clampedHatBasis y j t),
    p1MassMatrix_apply_eq_integral hy i j]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [Set.uIcc_of_le hy.isIntervalSubdivision.le] at ht
    rw [clampedHatBasis_eq_of_mem_Icc hy i ht, clampedHatBasis_eq_of_mem_Icc hy j ht]

/-- Positive definiteness of the consistent mass matrix on any 1D `P¹` mesh. -/
theorem posDef_massMatrix_p1 {M : ℕ} {a b : ℝ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) :
    (massMatrix (p1Domain a b) (p1MeshBasis y)).PosDef := by
  rw [massMatrix_p1_eq_p1MassMatrix hy]
  exact posDef_p1MassMatrix hy.strictMono

end ConcreteP1

end Papers.arxiv_2603_10632
