module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13164.ImaginaryRoots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Five-Regime Classification of Imaginary Roots and Appendix A.1 Errata

This module completes Appendix A.1 (`Imaginary eigenvalues`) of Mátyás Szücs and Tamás Fülöp,
*Exact analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
conduction with heat-transfer boundary condition* (`arXiv:2608.13164v1`, lines 1732--1831),
building on `Papers.arxiv_2608_13164.ImaginaryRoots` under standard Lean axioms:

* Exact root-set and `Nat.card` lemmas for `imagRootFn` under monotonicity and unimodality.
* Existence and uniqueness of the tangency threshold `εtilde ∈ (sepEps2 Bi, min 0 (sepEps3 Bi))`
  for `0 < Bi < 3`.
* Complete 5-regime root count across `Bi ∈ (0, 1)`, `{1}`, `(1, 3)`, `{3}`, `(3, ∞)` and all
  `ε ∈ (-1, 1)`, including every separating boundary point `0`, `sepEps2 Bi`, `sepEps3 Bi`.
* Formal refutations and numeric counterexamples for all six Appendix A.1 errata (`mcv-dual.tex`,
  lines 1732, 1753, 1781, 1799, 1806, and 1814).
-/

public section

namespace Papers.arxiv_2608_13164

open Filter Set
open scoped Topology

/-! ### General root-count extraction under monotonicity and unimodality -/

private theorem natCard_posRoots_empty {Bi ε : ℝ}
    (h : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 := by
  rw [h, Nat.card_coe_set_eq, Set.ncard_empty]

private theorem natCard_posRoots_unique {Bi ε : ℝ}
    (h : ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 := by
  obtain ⟨β₀, hβ₀, huniq⟩ := h
  have heq : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₀} := by
    ext β; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hβ ↦ huniq β hβ, fun hβ ↦ hβ ▸ hβ₀⟩
  rw [heq, Nat.card_coe_set_eq, Set.ncard_singleton]

private theorem natCard_posRoots_pair {Bi ε β₁ β₂ : ℝ} (hlt : β₁ < β₂)
    (h : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂}) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 := by
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair hlt.ne]

private theorem posRoots_empty_of_pos {Bi ε : ℝ} (hpos : ∀ β > 0, 0 < imagRootFn Bi ε β) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := by
  have he : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := by
    ext β; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hβ ↦ (hpos β hβ).ne'
  exact ⟨natCard_posRoots_empty he, he⟩

private theorem posRoots_empty_of_neg {Bi ε : ℝ} (hneg : ∀ β > 0, imagRootFn Bi ε β < 0) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := by
  have he : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := by
    ext β; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hβ ↦ (hneg β hβ).ne
  exact ⟨natCard_posRoots_empty he, he⟩

private theorem posRoots_unique_of_strictAnti {Bi ε : ℝ}
    (hanti : StrictAntiOn (imagRootFn Bi ε) (Ici 0)) (h0 : 0 < imagRootFn Bi ε 0)
    (htop : Tendsto (imagRootFn Bi ε) atTop atBot) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
      ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := by
  obtain ⟨B, hB⟩ := (htop.eventually (eventually_lt_atBot 0) |>.and
    (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' (lt_of_lt_of_le zero_lt_one hB.2).le
    (continuous_imagRootFn Bi ε).continuousOn ⟨hB.1.le, h0.le⟩
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_mem.1 fun h0eq ↦ by
    rw [← h0eq] at hβ_eq; rw [hβ_eq] at h0; exact lt_irrefl 0 h0
  have hu : ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := by
    refine ⟨β, ⟨hβ_pos, hβ_eq⟩, fun β' ⟨hβ'_pos, hβ'_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy β' β with hlt | rfl | hgt
    · exact absurd (hβ'_eq.trans hβ_eq.symm) (hanti hβ'_pos.le hβ_pos.le hlt).ne'
    · rfl
    · exact absurd (hβ_eq.trans hβ'_eq.symm) (hanti hβ_pos.le hβ'_pos.le hgt).ne'
  exact ⟨natCard_posRoots_unique hu, hu⟩

private theorem posRoots_unique_of_strictMono {Bi ε : ℝ}
    (hmono : StrictMonoOn (imagRootFn Bi ε) (Ici 0)) (h0 : imagRootFn Bi ε 0 < 0)
    (htop : Tendsto (imagRootFn Bi ε) atTop atTop) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
      ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := by
  obtain ⟨B, hB⟩ := (htop.eventually (eventually_gt_atTop 0) |>.and
    (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc (lt_of_lt_of_le zero_lt_one hB.2).le
    (continuous_imagRootFn Bi ε).continuousOn ⟨h0.le, hB.1.le⟩
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_mem.1 fun h0eq ↦ by
    rw [← h0eq] at hβ_eq; rw [hβ_eq] at h0; exact lt_irrefl 0 h0
  have hu : ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := by
    refine ⟨β, ⟨hβ_pos, hβ_eq⟩, fun β' ⟨hβ'_pos, hβ'_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy β' β with hlt | rfl | hgt
    · exact absurd (hβ'_eq.trans hβ_eq.symm) (hmono hβ'_pos.le hβ_pos.le hlt).ne
    · rfl
    · exact absurd (hβ_eq.trans hβ'_eq.symm) (hmono hβ_pos.le hβ'_pos.le hgt).ne
  exact ⟨natCard_posRoots_unique hu, hu⟩

private theorem posRoots_unique_of_unimodal_nonpos_zero {Bi ε : ℝ} (hBi : 0 < Bi)
    (hε2 : sepEps2 Bi < ε) (hε0 : ε < 0) (h0 : imagRootFn Bi ε 0 ≤ 0) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
      ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := by
  obtain ⟨βstar, ⟨hβstar_pos, _, _, _, hanti, hmono, hmin⟩, -⟩ :=
    imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi hε2 hε0
  have hε1 : -1 ≤ ε := (sepEps2_mem_Ioo hBi).1.le.trans hε2.le
  have hstar_neg : imagRootFn Bi ε βstar < 0 :=
    (hmin 0 le_rfl hβstar_pos.ne).trans_le h0
  obtain ⟨B, hB⟩ := ((tendsto_imagRootFn_atTop_pos Bi hε1 hε0).eventually
    (eventually_gt_atTop 0) |>.and (eventually_ge_atTop (βstar + 1))).exists
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc (by linarith [hB.2] : βstar ≤ B)
    (continuous_imagRootFn Bi ε).continuousOn ⟨hstar_neg.le, hB.1.le⟩
  have hβ_gt : βstar < β := lt_of_le_of_ne hβ_mem.1 fun heq ↦ by
    rw [← heq] at hβ_eq; rw [hβ_eq] at hstar_neg; exact lt_irrefl 0 hstar_neg
  have hu : ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := by
    refine ⟨β, ⟨hβstar_pos.trans hβ_gt, hβ_eq⟩, fun β' ⟨hβ'_pos, hβ'_eq⟩ ↦ ?_⟩
    by_cases hle : β' ≤ βstar
    · have hlt_zero : imagRootFn Bi ε β' < 0 :=
        (hanti ⟨le_rfl, hβstar_pos.le⟩ ⟨hβ'_pos.le, hle⟩ hβ'_pos).trans_le h0
      exact absurd hβ'_eq hlt_zero.ne
    · have hgt' : βstar < β' := not_le.mp hle
      rcases lt_trichotomy β' β with hlt | rfl | hgt
      · exact absurd (hβ'_eq.trans hβ_eq.symm) (hmono hgt'.le hβ_gt.le hlt).ne
      · rfl
      · exact absurd (hβ_eq.trans hβ'_eq.symm) (hmono hβ_gt.le hgt'.le hgt).ne
  exact ⟨natCard_posRoots_unique hu, hu⟩

private theorem posRoots_pair_of_unimodal_crit_neg {Bi ε βstar : ℝ} (hBi : 0 < Bi)
    (hε2 : sepEps2 Bi < ε) (hε0 : ε < 0) (hβstar_pos : 0 < βstar)
    (hd : deriv (imagRootFn Bi ε) βstar = 0) (h0 : 0 < imagRootFn Bi ε 0)
    (hstar : imagRootFn Bi ε βstar < 0) :
    ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < βstar ∧ βstar < β₂ ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂} ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 := by
  obtain ⟨_, _, hanti, hmono, _⟩ := imagRootFn_unimodal_at_crit hBi hε2 hε0 hβstar_pos hd
  have hε1 : -1 ≤ ε := (sepEps2_mem_Ioo hBi).1.le.trans hε2.le
  obtain ⟨β₁, hβ₁_mem, hβ₁_eq⟩ := intermediate_value_Icc' hβstar_pos.le
    (continuous_imagRootFn Bi ε).continuousOn ⟨hstar.le, h0.le⟩
  have hβ₁_pos : 0 < β₁ := lt_of_le_of_ne hβ₁_mem.1 fun heq ↦ by
    rw [← heq] at hβ₁_eq; rw [hβ₁_eq] at h0; exact lt_irrefl 0 h0
  have hβ₁_lt : β₁ < βstar := lt_of_le_of_ne hβ₁_mem.2 fun heq ↦ by
    rw [heq] at hβ₁_eq; rw [hβ₁_eq] at hstar; exact lt_irrefl 0 hstar
  obtain ⟨B, hB⟩ := ((tendsto_imagRootFn_atTop_pos Bi hε1 hε0).eventually
    (eventually_gt_atTop 0) |>.and (eventually_ge_atTop (βstar + 1))).exists
  obtain ⟨β₂, hβ₂_mem, hβ₂_eq⟩ := intermediate_value_Icc (by linarith [hB.2] : βstar ≤ B)
    (continuous_imagRootFn Bi ε).continuousOn ⟨hstar.le, hB.1.le⟩
  have hβ₂_gt : βstar < β₂ := lt_of_le_of_ne hβ₂_mem.1 fun heq ↦ by
    rw [← heq] at hβ₂_eq; rw [hβ₂_eq] at hstar; exact lt_irrefl 0 hstar
  have hset : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂} := by
    ext β
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hβ_pos, hβ_eq⟩
      rcases lt_trichotomy β βstar with hlt | rfl | hgt
      · left
        rcases lt_trichotomy β β₁ with h1 | rfl | h1
        · exact absurd (hβ_eq.trans hβ₁_eq.symm)
            (hanti ⟨hβ_pos.le, hlt.le⟩ ⟨hβ₁_pos.le, hβ₁_lt.le⟩ h1).ne'
        · rfl
        · exact absurd (hβ₁_eq.trans hβ_eq.symm)
            (hanti ⟨hβ₁_pos.le, hβ₁_lt.le⟩ ⟨hβ_pos.le, hlt.le⟩ h1).ne'
      · exact absurd hβ_eq hstar.ne
      · right
        rcases lt_trichotomy β β₂ with h2 | rfl | h2
        · exact absurd (hβ_eq.trans hβ₂_eq.symm) (hmono hgt.le hβ₂_gt.le h2).ne
        · rfl
        · exact absurd (hβ₂_eq.trans hβ_eq.symm) (hmono hβ₂_gt.le hgt.le h2).ne
    · rintro (rfl | rfl)
      · exact ⟨hβ₁_pos, hβ₁_eq⟩
      · exact ⟨hβstar_pos.trans hβ₂_gt, hβ₂_eq⟩
  exact ⟨β₁, β₂, hβ₁_pos, hβ₁_lt, hβ₂_gt, hset,
    natCard_posRoots_pair (hβ₁_lt.trans hβ₂_gt) hset⟩

private theorem imagRootFn_zero_pos_iff_sepEps3 {Bi : ℝ} (hBi : 0 < Bi) (ε : ℝ) :
    0 < imagRootFn Bi ε 0 ↔ ε < sepEps3 Bi := by
  rw [sepEps3_apply]; exact imagRootFn_zero_pos_iff hBi ε

private theorem imagRootFn_zero_nonneg_iff_sepEps3 {Bi : ℝ} (hBi : 0 < Bi) (ε : ℝ) :
    0 ≤ imagRootFn Bi ε 0 ↔ ε ≤ sepEps3 Bi := by
  rw [sepEps3_apply]; exact imagRootFn_zero_nonneg_iff hBi ε

private theorem imagRootFn_zero_neg_iff_sepEps3 {Bi : ℝ} (hBi : 0 < Bi) (ε : ℝ) :
    imagRootFn Bi ε 0 < 0 ↔ sepEps3 Bi < ε := by
  rw [sepEps3_apply]; exact imagRootFn_zero_neg_iff hBi ε

/-! ### Existence and uniqueness of the tangency threshold `εtilde` for `0 < Bi < 3` -/

private theorem sinhc_le_sinhc_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sinhc a ≤ Real.sinhc b := by
  have ha_s := Real.hasSum_sinhc a
  have hb_s := Real.hasSum_sinhc b
  rw [← ha_s.tsum_eq, ← hb_s.tsum_eq]
  exact ha_s.summable.tsum_le_tsum (fun r ↦
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (Nat.cast_nonneg _)) hb_s.summable

private theorem sinhc_le_cosh_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : Real.sinhc β ≤ Real.cosh β := by
  have hs := Real.hasSum_sinhc β
  have hc := Real.hasSum_cosh β
  rw [← hs.tsum_eq, ← hc.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun r ↦ ?_) hc.summable
  exact div_le_div_of_nonneg_left (pow_nonneg hβ _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr (Nat.factorial_le (by omega)))

private theorem imagRootFn_diff_eps (Bi ε₁ ε₂ β : ℝ) :
    imagRootFn Bi ε₁ β - imagRootFn Bi ε₂ β =
      (ε₂ - ε₁) * (Real.cosh β + Bi * Real.sinhc β) := by
  simp only [imagRootFn_apply]; ring

private theorem imagRootFn_minVal_eq {Bi ε βstar : ℝ} (hBi : 0 < Bi) (hε2 : sepEps2 Bi < ε)
    (hε0 : ε < 0) (hβstar_pos : 0 < βstar) (hd : deriv (imagRootFn Bi ε) βstar = 0) :
    sInf (imagRootFn Bi ε '' Ici 0) = imagRootFn Bi ε βstar := by
  obtain ⟨_, _, _, _, hmin⟩ := imagRootFn_unimodal_at_crit hBi hε2 hε0 hβstar_pos hd
  refine IsGLB.csInf_eq ⟨fun y ⟨β, hβ, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
    ⟨imagRootFn Bi ε βstar, βstar, hβstar_pos.le, rfl⟩
  · subst hy
    by_cases h : β = βstar
    · subst h; exact le_rfl
    · exact (hmin β hβ h).le
  · exact hy ⟨βstar, hβstar_pos.le, rfl⟩

/-- Existence and uniqueness of the tangency threshold `εtilde ∈ (sepEps2 Bi, min 0 (sepEps3 Bi))`
for `0 < Bi < 3`, separating zero-root, one-root (double tangency root), and two-root behavior. -/
theorem existsUnique_imagRootThreshold {Bi : ℝ} (hBi0 : 0 < Bi) (hBi3 : Bi < 3) :
    ∃! εtilde : ℝ, εtilde ∈ Ioo (sepEps2 Bi) (min 0 (sepEps3 Bi)) ∧
      (∃ βstar > 0, deriv (imagRootFn Bi εtilde) βstar = 0 ∧ imagRootFn Bi εtilde βstar = 0) ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi εtilde β = 0} = 1) ∧
      (∀ ε ∈ Ioo (sepEps2 Bi) εtilde,
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) ∧
      (∀ ε ∈ Ioo εtilde (min 0 (sepEps3 Bi)),
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 ∧
          ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
            {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂}) := by
  let u : ℝ := min 0 (sepEps3 Bi)
  have hu_le0 : u ≤ 0 := min_le_left _ _
  have hu_le3 : u ≤ sepEps3 Bi := min_le_right _ _
  have h2u : sepEps2 Bi < u := by
    refine lt_min (sepEps2_mem_Ioo hBi0).2 ?_
    rw [sepEps2_apply, sepEps3_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  let m : ℝ → ℝ := fun ε ↦ sInf (imagRootFn Bi ε '' Ici 0)
  have hm_anti : StrictAntiOn m (Ioo (sepEps2 Bi) 0) := by
    intro ε₁ hε₁ ε₂ hε₂ hlt
    obtain ⟨β₁, ⟨hβ₁_pos, hd₁, _⟩, -⟩ := imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hε₁.1 hε₁.2
    obtain ⟨β₂, ⟨hβ₂_pos, hd₂, _, _, _, _, hmin₂⟩, -⟩ :=
      imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hε₂.1 hε₂.2
    dsimp only [m]
    rw [imagRootFn_minVal_eq hBi0 hε₁.1 hε₁.2 hβ₁_pos hd₁,
      imagRootFn_minVal_eq hBi0 hε₂.1 hε₂.2 hβ₂_pos hd₂]
    have hdiff := imagRootFn_diff_eps Bi ε₁ ε₂ β₁
    have hpos_fac : 0 < Real.cosh β₁ + Bi * Real.sinhc β₁ :=
      add_pos (Real.cosh_pos β₁) (mul_pos hBi0 (Real.sinhc_pos β₁))
    have hstrict : imagRootFn Bi ε₂ β₁ < imagRootFn Bi ε₁ β₁ := by
      have hmul : 0 < (ε₂ - ε₁) * (Real.cosh β₁ + Bi * Real.sinhc β₁) :=
        mul_pos (sub_pos.mpr hlt) hpos_fac
      linarith
    have hle : imagRootFn Bi ε₂ β₂ ≤ imagRootFn Bi ε₂ β₁ := by
      by_cases heq : β₁ = β₂
      · subst heq; exact le_rfl
      · exact (hmin₂ β₁ hβ₁_pos.le heq).le
    exact hle.trans_lt hstrict
  have hm_cont : ContinuousOn m (Ioo (sepEps2 Bi) 0) := by
    intro ε₀ hε₀
    refine ContinuousAt.continuousWithinAt ?_
    let δ : ℝ := min ((ε₀ - sepEps2 Bi) / 2) ((-ε₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hε₀.1)) (half_pos (neg_pos.mpr hε₀.2))
    let εlo : ℝ := ε₀ - δ
    let εhi : ℝ := ε₀ + δ
    have hlo_gt : sepEps2 Bi < εlo := by
      linarith [min_le_left ((ε₀ - sepEps2 Bi) / 2) ((-ε₀) / 2)]
    have hhi_lt : εhi < 0 := by
      linarith [min_le_right ((ε₀ - sepEps2 Bi) / 2) ((-ε₀) / 2)]
    have hεhi1 : -1 ≤ εhi := (sepEps2_mem_Ioo hBi0).1.le.trans (by linarith)
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
      ((tendsto_imagRootFn_atTop_pos Bi hεhi1 hhi_lt).eventually
        (eventually_ge_atTop (imagRootFn Bi εlo 0 + 1)))
    let B : ℝ := max B₀ 1
    have hB : ∀ β ≥ B, imagRootFn Bi εlo 0 + 1 ≤ imagRootFn Bi εhi β := fun β hβ ↦
      hB₀ β ((le_max_left _ _).trans hβ)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let L : ℝ := Real.cosh B + Bi * Real.sinhc B
    have hL_pos : 0 < L := add_pos (Real.cosh_pos B) (mul_pos hBi0 (Real.sinhc_pos B))
    rw [Metric.continuousAt_iff]
    intro η hη
    refine ⟨min δ (η / (2 * L)), lt_min hδ_pos (div_pos hη (by linarith)), fun {ε} hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hε_in : ε ∈ Icc εlo εhi := by
      have h1 : |ε - ε₀| < δ := hdist.trans_le (min_le_left _ _)
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
    have hε0_in : ε₀ ∈ Icc εlo εhi := ⟨by linarith, by linarith⟩
    have hcrit_bound : ∀ {γ : ℝ}, γ ∈ Icc εlo εhi →
        ∃ βstar ∈ Icc 0 B, deriv (imagRootFn Bi γ) βstar = 0 ∧
          m γ = imagRootFn Bi γ βstar := fun {γ} hγ ↦ by
      have hγ2 : sepEps2 Bi < γ := hlo_gt.trans_le hγ.1
      have hγ0 : γ < 0 := hγ.2.trans_lt hhi_lt
      obtain ⟨βstar, ⟨hβstar_pos, hd, _, _, _, _, hmin⟩, -⟩ :=
        imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hγ2 hγ0
      have hβ_le : βstar ≤ B := by
        by_contra hgt
        have hB_lt : B < βstar := not_le.mp hgt
        have h1 : imagRootFn Bi εlo 0 + 1 ≤ imagRootFn Bi εhi βstar := hB βstar hB_lt.le
        have h2 : imagRootFn Bi εhi βstar ≤ imagRootFn Bi γ βstar := by
          have := imagRootFn_diff_eps Bi γ εhi βstar
          have hpos_f : 0 < Real.cosh βstar + Bi * Real.sinhc βstar :=
            add_pos (Real.cosh_pos _) (mul_pos hBi0 (Real.sinhc_pos _))
          nlinarith [hγ.2]
        have h3 : imagRootFn Bi γ 0 ≤ imagRootFn Bi εlo 0 := by
          have := imagRootFn_diff_eps Bi εlo γ 0
          have hpos_f : 0 < Real.cosh 0 + Bi * Real.sinhc 0 := by simp; linarith
          nlinarith [hγ.1]
        have h4 : imagRootFn Bi γ βstar < imagRootFn Bi γ 0 := hmin 0 le_rfl hβstar_pos.ne
        linarith
      exact ⟨βstar, ⟨hβstar_pos.le, hβ_le⟩, hd,
        imagRootFn_minVal_eq hBi0 hγ2 hγ0 hβstar_pos hd⟩
    obtain ⟨β₀, hβ₀_mem, _, hm₀⟩ := hcrit_bound hε0_in
    obtain ⟨β₁, hβ₁_mem, _, hm₁⟩ := hcrit_bound hε_in
    have hlip : ∀ {γ₁ γ₂ β : ℝ}, β ∈ Icc 0 B →
        |imagRootFn Bi γ₁ β - imagRootFn Bi γ₂ β| ≤ L * |γ₁ - γ₂| := fun {γ₁ γ₂ β} hβ ↦ by
      rw [imagRootFn_diff_eps, abs_mul, abs_sub_comm γ₂ γ₁]
      have hfac_le : |Real.cosh β + Bi * Real.sinhc β| ≤ L := by
        have hpos_f : 0 ≤ Real.cosh β + Bi * Real.sinhc β :=
          add_nonneg (Real.cosh_pos β).le (mul_nonneg hBi0.le (Real.sinhc_pos β).le)
        rw [abs_of_nonneg hpos_f]
        have hc : Real.cosh β ≤ Real.cosh B :=
          Real.cosh_strictMonoOn.monotoneOn hβ.1 hB_pos.le hβ.2
        have hs : Real.sinhc β ≤ Real.sinhc B := sinhc_le_sinhc_of_nonneg_le hβ.1 hβ.2
        dsimp [L]; linarith [mul_le_mul_of_nonneg_left hs hBi0.le]
      rw [mul_comm L |γ₁ - γ₂|]
      exact mul_le_mul_of_nonneg_left hfac_le (abs_nonneg _)
    have hε_in2 : sepEps2 Bi < ε := hlo_gt.trans_le hε_in.1
    have hε_in0 : ε < 0 := hε_in.2.trans_lt hhi_lt
    have hmin_le : ∀ {γ₁ β : ℝ}, sepEps2 Bi < γ₁ → γ₁ < 0 → 0 ≤ β →
        m γ₁ ≤ imagRootFn Bi γ₁ β := fun {γ₁ β} h1 h2 hβ ↦ by
      obtain ⟨β', ⟨hβ'_pos, hd', _, _, _, _, hmin'⟩, -⟩ :=
        imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 h1 h2
      dsimp only [m]
      rw [imagRootFn_minVal_eq hBi0 h1 h2 hβ'_pos hd']
      by_cases heq : β = β'
      · subst heq; exact le_rfl
      · exact (hmin' β hβ heq).le
    have hup : m ε - m ε₀ ≤ L * |ε - ε₀| := by
      have h1 : m ε ≤ imagRootFn Bi ε β₀ := hmin_le hε_in2 hε_in0 hβ₀_mem.1
      have h2 := (abs_le.mp (hlip hβ₀_mem (γ₁ := ε) (γ₂ := ε₀))).2
      linarith
    have hdn : m ε₀ - m ε ≤ L * |ε - ε₀| := by
      have h1 : m ε₀ ≤ imagRootFn Bi ε₀ β₁ := hmin_le hε₀.1 hε₀.2 hβ₁_mem.1
      have h2 := (abs_le.mp (hlip hβ₁_mem (γ₁ := ε₀) (γ₂ := ε))).2
      rw [abs_sub_comm ε₀ ε] at h2
      linarith
    have hdist2 : |ε - ε₀| < η / (2 * L) := hdist.trans_le (min_le_right _ _)
    have hmul_lt : L * |ε - ε₀| < η := by
      calc L * |ε - ε₀| < L * (η / (2 * L)) := mul_lt_mul_of_pos_left hdist2 hL_pos
        _ = η / 2 := by field_simp
        _ < η := half_lt_self hη
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let ε_u : ℝ := (sepEps2 Bi + u) / 2
  have hεu_mem : ε_u ∈ Ioo (sepEps2 Bi) u := by dsimp only [ε_u]; exact ⟨by linarith, by linarith⟩
  have hεu1 : -1 ≤ ε_u := (sepEps2_mem_Ioo hBi0).1.le.trans hεu_mem.1.le
  have hεu0 : ε_u < 0 := hεu_mem.2.trans_le hu_le0
  obtain ⟨Bu₀, hBu₀⟩ := eventually_atTop.mp
    ((tendsto_imagRootFn_atTop_pos Bi hεu1 hεu0).eventually (eventually_ge_atTop (1 : ℝ)))
  let Bu : ℝ := max Bu₀ 1
  have hBu : ∀ β ≥ Bu, 1 ≤ imagRootFn Bi ε_u β := fun β hβ ↦ hBu₀ β ((le_max_left _ _).trans hβ)
  have hBu_pos : 0 < Bu := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c0 : ℝ := (3 - Bi) / (3 + Bi)
  have hc0_pos : 0 < c0 := div_pos (by linarith) (by linarith)
  let Lu : ℝ := Real.cosh Bu + Bi * Real.sinhc Bu
  have hLu_pos : 0 < Lu := add_pos (Real.cosh_pos Bu) (mul_pos hBi0 (Real.sinhc_pos Bu))
  let ε_a : ℝ := sepEps2 Bi + min ((ε_u - sepEps2 Bi) / 2) (c0 / (2 * Lu))
  have hεa_gt : sepEps2 Bi < ε_a := by
    dsimp [ε_a]
    linarith [lt_min (half_pos (sub_pos.mpr hεu_mem.1))
      (div_pos hc0_pos (mul_pos zero_lt_two hLu_pos))]
  have hεa_lt_u : ε_a < ε_u := by
    dsimp [ε_a]; linarith [min_le_left ((ε_u - sepEps2 Bi) / 2) (c0 / (2 * Lu))]
  have hεa_mem : ε_a ∈ Ioo (sepEps2 Bi) u := ⟨hεa_gt, hεa_lt_u.trans hεu_mem.2⟩
  have hεa_pos : 0 < m ε_a := by
    have hεa0 : ε_a < 0 := hεa_mem.2.trans_le hu_le0
    obtain ⟨βa, ⟨hβa_pos, hda, _⟩, -⟩ := imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hεa_gt hεa0
    dsimp only [m]
    rw [imagRootFn_minVal_eq hBi0 hεa_gt hεa0 hβa_pos hda]
    by_cases hle : βa ≤ Bu
    · have hmono2 := strictMonoOn_imagRootFn_of_le_sepEps2 (le_refl (sepEps2 Bi)) hBi0
      have hge2 : c0 ≤ imagRootFn Bi (sepEps2 Bi) βa := by
        dsimp only [c0]
        rw [← imagRootFn_sepEps2_zero (by linarith : Bi ≠ -3)]
        exact hmono2.monotoneOn le_rfl hβa_pos.le hβa_pos.le
      have hdiff := imagRootFn_diff_eps Bi (sepEps2 Bi) ε_a βa
      have hfac : Real.cosh βa + Bi * Real.sinhc βa ≤ Lu := by
        have hc : Real.cosh βa ≤ Real.cosh Bu :=
          Real.cosh_strictMonoOn.monotoneOn hβa_pos.le hBu_pos.le hle
        have hs : Real.sinhc βa ≤ Real.sinhc Bu := sinhc_le_sinhc_of_nonneg_le hβa_pos.le hle
        dsimp [Lu]; linarith [mul_le_mul_of_nonneg_left hs hBi0.le]
      have hstep : ε_a - sepEps2 Bi ≤ c0 / (2 * Lu) := by
        dsimp [ε_a]; linarith [min_le_right ((ε_u - sepEps2 Bi) / 2) (c0 / (2 * Lu))]
      have hpos_f : 0 ≤ Real.cosh βa + Bi * Real.sinhc βa :=
        add_nonneg (Real.cosh_pos βa).le (mul_nonneg hBi0.le (Real.sinhc_pos βa).le)
      have hmul : (ε_a - sepEps2 Bi) * (Real.cosh βa + Bi * Real.sinhc βa) ≤ c0 / 2 :=
        (mul_le_mul hstep hfac hpos_f (div_nonneg hc0_pos.le (by linarith))).trans_eq
          (by field_simp)
      linarith
    · have hgt : Bu ≤ βa := (not_le.mp hle).le
      have h1 : 1 ≤ imagRootFn Bi ε_u βa := hBu βa hgt
      have h2 : imagRootFn Bi ε_u βa ≤ imagRootFn Bi ε_a βa := by
        have := imagRootFn_diff_eps Bi ε_a ε_u βa
        have hpos_f : 0 ≤ Real.cosh βa + Bi * Real.sinhc βa :=
          add_nonneg (Real.cosh_pos βa).le (mul_nonneg hBi0.le (Real.sinhc_pos βa).le)
        nlinarith [hεa_lt_u]
      linarith
  have hex_neg_u : ∃ β₀ : ℝ, 0 < β₀ ∧ imagRootFn Bi u β₀ < 0 := by
    rcases le_or_gt Bi 1 with hBi1 | hBi1
    · have hu0 : u = 0 := by
        dsimp only [u]; rw [sepEps3_apply]
        exact min_eq_left (div_nonneg (by linarith) (by linarith))
      rw [hu0]
      obtain ⟨β₀, hβ₀⟩ := ((tendsto_imagRootFn_atTop_neg le_rfl hBi0).eventually
        (eventually_lt_atBot 0) |>.and (eventually_ge_atTop (1 : ℝ))).exists
      exact ⟨β₀, lt_of_lt_of_le zero_lt_one hβ₀.2, hβ₀.1⟩
    · have hu_eq : u = sepEps3 Bi := by
        dsimp only [u]; rw [sepEps3_apply]
        exact min_eq_right (div_neg_of_neg_of_pos (by linarith) (by linarith)).le
      have hord := sepEps_order_regime3 hBi1 hBi3
      rw [hu_eq]
      obtain ⟨β₀, ⟨hβ₀_pos, _, _, _, _, _, hmin⟩, -⟩ :=
        imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hord.1 (sepEps1_apply ▸ hord.2)
      have hz := imagRootFn_sepEps3_zero (by linarith : Bi ≠ -1)
      exact ⟨β₀, hβ₀_pos, hz ▸ hmin 0 le_rfl hβ₀_pos.ne⟩
  obtain ⟨β₀, hβ₀_pos, hβ₀_neg⟩ := hex_neg_u
  have hcont_eps : Continuous (fun ε : ℝ ↦ imagRootFn Bi ε β₀) := by
    simp only [imagRootFn_def]; fun_prop
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (hcont_eps.continuousAt.eventually (Iio_mem_nhds hβ₀_neg))
  let ε_b : ℝ := max ((ε_a + u) / 2) (u - r / 2)
  have hεa_lt_b : ε_a < ε_b := lt_of_lt_of_le (by linarith [hεa_mem.2]) (le_max_left _ _)
  have hεb_lt_u : ε_b < u := max_lt (by linarith [hεa_mem.2]) (by linarith)
  have hεb_gt_2 : sepEps2 Bi < ε_b := hεa_gt.trans hεa_lt_b
  have hεb_lt_0 : ε_b < 0 := hεb_lt_u.trans_le hu_le0
  have hεb_dist : dist ε_b u < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hεb_lt_u)]
    have hge : u - r / 2 ≤ ε_b := le_max_right _ _
    linarith
  have hεb_val_neg : imagRootFn Bi ε_b β₀ < 0 := hr_sub hεb_dist
  have hεb_neg : m ε_b < 0 := by
    obtain ⟨βb, ⟨hβb_pos, hdb, _, _, _, _, hmin⟩, -⟩ :=
      imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hεb_gt_2 hεb_lt_0
    dsimp only [m]
    rw [imagRootFn_minVal_eq hBi0 hεb_gt_2 hεb_lt_0 hβb_pos hdb]
    have hle : imagRootFn Bi ε_b βb ≤ imagRootFn Bi ε_b β₀ := by
      by_cases heq : β₀ = βb
      · subst heq; exact le_rfl
      · exact (hmin β₀ hβ₀_pos.le heq).le
    exact hle.trans_lt hεb_val_neg
  have hsub_cont : Icc ε_a ε_b ⊆ Ioo (sepEps2 Bi) 0 := fun x hx ↦
    ⟨hεa_gt.trans_le hx.1, (hx.2.trans_lt hεb_lt_u).trans_le hu_le0⟩
  obtain ⟨εtilde, hεt_mem, hεt_eq⟩ := intermediate_value_Icc' hεa_lt_b.le
    (hm_cont.mono hsub_cont) ⟨hεb_neg.le, hεa_pos.le⟩
  have hεt_in : εtilde ∈ Ioo (sepEps2 Bi) u :=
    ⟨hεa_gt.trans_le hεt_mem.1, hεt_mem.2.trans_lt hεb_lt_u⟩
  have hεt_0 : εtilde < 0 := hεt_in.2.trans_le hu_le0
  obtain ⟨βstar, ⟨hβstar_pos, hd_star, _, _, _, _, hmin_star⟩, -⟩ :=
    imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hεt_in.1 hεt_0
  have hval_star : imagRootFn Bi εtilde βstar = 0 := by
    rw [← imagRootFn_minVal_eq hBi0 hεt_in.1 hεt_0 hβstar_pos hd_star]; exact hεt_eq
  have hcard_star : Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi εtilde β = 0} = 1 := by
    refine natCard_posRoots_unique ⟨βstar, ⟨hβstar_pos, hval_star⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ ?_⟩
    by_contra hne
    have hlt := hmin_star β hβ_pos.le hne
    rw [hval_star, hβ_eq] at hlt
    exact lt_irrefl 0 hlt
  have hleft : ∀ ε ∈ Ioo (sepEps2 Bi) εtilde,
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := fun ε hε ↦ by
    have hε0 : ε < 0 := (hε.2.trans hεt_in.2).trans_le hu_le0
    have hm_pos : 0 < m ε := hεt_eq ▸ hm_anti ⟨hε.1, hε0⟩ ⟨hεt_in.1, hεt_0⟩ hε.2
    obtain ⟨βe, ⟨hβe_pos, hde, _, _, _, _, hmin_e⟩, -⟩ :=
      imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hε.1 hε0
    dsimp only [m] at hm_pos
    rw [imagRootFn_minVal_eq hBi0 hε.1 hε0 hβe_pos hde] at hm_pos
    refine posRoots_empty_of_pos fun β _ ↦ ?_
    by_cases heq : β = βe
    · subst heq; exact hm_pos
    · exact hm_pos.trans (hmin_e β (by linarith) heq)
  have hright : ∀ ε ∈ Ioo εtilde u,
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 ∧
        ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂} := fun ε hε ↦ by
    have hε2 : sepEps2 Bi < ε := hεt_in.1.trans hε.1
    have hε0 : ε < 0 := hε.2.trans_le hu_le0
    have hm_neg : m ε < 0 := hεt_eq ▸ hm_anti ⟨hεt_in.1, hεt_0⟩ ⟨hε2, hε0⟩ hε.1
    obtain ⟨βe, ⟨hβe_pos, hde, _⟩, -⟩ := imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi0 hε2 hε0
    dsimp only [m] at hm_neg
    rw [imagRootFn_minVal_eq hBi0 hε2 hε0 hβe_pos hde] at hm_neg
    have h0_pos : 0 < imagRootFn Bi ε 0 :=
      (imagRootFn_zero_pos_iff_sepEps3 hBi0 ε).mpr (hε.2.trans_le hu_le3)
    obtain ⟨β₁, β₂, hβ₁_pos, hβ₁_lt, hβ₂_gt, hset, hcard⟩ :=
      posRoots_pair_of_unimodal_crit_neg hBi0 hε2 hε0 hβe_pos hde h0_pos hm_neg
    exact ⟨hcard, β₁, β₂, hβ₁_pos, hβ₁_lt.trans hβ₂_gt, hset⟩
  refine ⟨εtilde, ⟨hεt_in, ⟨βstar, hβstar_pos, hd_star, hval_star⟩, hcard_star, hleft, hright⟩,
    fun ε' ⟨hε'_in, _, hcard', _⟩ ↦ ?_⟩
  rcases lt_trichotomy ε' εtilde with hlt | rfl | hgt
  · exact absurd ((hleft ε' ⟨hε'_in.1, hlt⟩).1 ▸ hcard') (by norm_num)
  · rfl
  · exact absurd ((hright ε' ⟨hgt, hε'_in.2⟩).1 ▸ hcard') (by norm_num)

/-! ### Complete 5-regime root count classification (`0 < Bi`, `-1 < ε < 1`) -/

/-- **Regime 1 (`0 < Bi < 1`)**: `sepEps2 Bi < sepEps1 = 0 < sepEps3 Bi`, with threshold
`εtilde ∈ (sepEps2 Bi, 0)` separating `0`, `1` (tangent), and `2` roots on `(sepEps2 Bi, 0)`,
`1` root on `[0, sepEps3 Bi)`, and `0` roots elsewhere in `(-1, 1)`. -/
theorem imagRoot_regime1 {Bi : ℝ} (hBi0 : 0 < Bi) (hBi1 : Bi < 1) :
    ∃! εtilde : ℝ, εtilde ∈ Ioo (sepEps2 Bi) sepEps1 ∧
      (∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 Bi →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) ∧
      (∀ ε : ℝ, sepEps2 Bi < ε → ε < εtilde →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi εtilde β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn Bi εtilde β = 0) ∧
      (∀ ε : ℝ, εtilde < ε → ε < sepEps1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 ∧
          ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
            {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂}) ∧
      (∀ ε : ℝ, sepEps1 ≤ ε → ε < sepEps3 Bi →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
          ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0) ∧
      (∀ ε : ℝ, sepEps3 Bi ≤ ε → ε < 1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) := by
  have hord := sepEps_order_regime1 hBi0 hBi1
  have hmin : min 0 (sepEps3 Bi) = sepEps1 := by
    rw [sepEps1_apply]; exact min_eq_left (sepEps1_apply ▸ hord.2).le
  obtain ⟨εtilde, ⟨hmem, hstar, hcard, hleft, hright⟩, -⟩ :=
    existsUnique_imagRootThreshold hBi0 (by linarith)
  rw [hmin] at hmem hright
  have hc1 : ∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 Bi →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := fun ε _ hε2 ↦ by
    have hmono := strictMonoOn_imagRootFn_of_le_sepEps2 hε2 hBi0
    have h0 : 0 < imagRootFn Bi ε 0 :=
      (imagRootFn_zero_pos_iff_sepEps3 hBi0 ε).mpr (hε2.trans_lt (hord.1.trans hord.2))
    exact posRoots_empty_of_pos fun β hβ ↦ h0.trans (hmono self_mem_Ici hβ.le hβ)
  have hc3 : Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi εtilde β = 0} = 1 ∧
      ∃! β : ℝ, 0 < β ∧ imagRootFn Bi εtilde β = 0 := by
    obtain ⟨βs, hβs_pos, hds, hvs⟩ := hstar
    obtain ⟨_, _, _, _, hmin⟩ :=
      imagRootFn_unimodal_at_crit hBi0 hmem.1 (sepEps1_apply ▸ hmem.2) hβs_pos hds
    exact ⟨hcard, βs, ⟨hβs_pos, hvs⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ by
      by_contra hne; linarith [hmin β hβ_pos.le hne]⟩
  have hc5 : ∀ ε : ℝ, sepEps1 ≤ ε → ε < sepEps3 Bi →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := fun ε hε1 hε3 ↦ by
    have hε0 : 0 ≤ ε := sepEps1_apply ▸ hε1
    exact posRoots_unique_of_strictAnti (strictAntiOn_imagRootFn_of_nonneg hε0 hBi0)
      ((imagRootFn_zero_pos_iff_sepEps3 hBi0 ε).mpr hε3) (tendsto_imagRootFn_atTop_neg hε0 hBi0)
  have hc6 : ∀ ε : ℝ, sepEps3 Bi ≤ ε → ε < 1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := fun ε hε3 _ ↦ by
    have hε0 : 0 ≤ ε := (sepEps1_apply ▸ hord.2).le.trans hε3
    have hanti := strictAntiOn_imagRootFn_of_nonneg hε0 hBi0
    have h0 : imagRootFn Bi ε 0 ≤ 0 := by
      by_contra hgt
      exact absurd ((imagRootFn_zero_pos_iff_sepEps3 hBi0 ε).mp (not_le.mp hgt)) hε3.not_gt
    exact posRoots_empty_of_neg fun β hβ ↦ (hanti self_mem_Ici hβ.le hβ).trans_le h0
  refine ⟨εtilde, ⟨hmem, hc1, fun ε h1 h2 ↦ hleft ε ⟨h1, h2⟩, hc3,
      fun ε h1 h2 ↦ hright ε ⟨h1, h2⟩, hc5, hc6⟩,
    fun ε' ⟨hmem', _, _, ⟨hcard', _⟩, _⟩ ↦ ?_⟩
  rcases lt_trichotomy ε' εtilde with hlt | rfl | hgt
  · exact absurd ((hleft ε' ⟨hmem'.1, hlt⟩).1 ▸ hcard') (by norm_num)
  · rfl
  · exact absurd ((hright ε' ⟨hgt, hmem'.2⟩).1 ▸ hcard') (by norm_num)

/-- **Regime 2 (`Bi = 1`)**: `sepEps2 1 < sepEps3 1 = sepEps1 = 0`, with threshold
`εtilde ∈ (sepEps2 1, 0)` separating `0`, `1` (tangent), and `2` roots on `(sepEps2 1, 0)`,
and `0` roots on `(-1, sepEps2 1]` and `[0, 1)`. -/
theorem imagRoot_regime2 :
    ∃! εtilde : ℝ, εtilde ∈ Ioo (sepEps2 1) (sepEps3 1) ∧
      (∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = ∅) ∧
      (∀ ε : ℝ, sepEps2 1 < ε → ε < εtilde →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = ∅) ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 εtilde β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn 1 εtilde β = 0) ∧
      (∀ ε : ℝ, εtilde < ε → ε < sepEps3 1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = 2 ∧
          ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
            {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = {β₁, β₂}) ∧
      (∀ ε : ℝ, sepEps1 ≤ ε → ε < 1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = ∅) := by
  have hord := sepEps_order_regime2
  have hmin : min 0 (sepEps3 1) = sepEps3 1 := by
    rw [hord.2, sepEps1_apply, min_self]
  obtain ⟨εtilde, ⟨hmem, hstar, hcard, hleft, hright⟩, -⟩ :=
    existsUnique_imagRootThreshold (Bi := 1) zero_lt_one (by norm_num)
  rw [hmin] at hmem hright
  have hc1 : ∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = ∅ := fun ε _ hε2 ↦ by
    have hmono := strictMonoOn_imagRootFn_of_le_sepEps2 hε2 zero_lt_one
    have h0 : 0 < imagRootFn 1 ε 0 :=
      (imagRootFn_zero_pos_iff_sepEps3 zero_lt_one ε).mpr (hε2.trans_lt hord.1)
    exact posRoots_empty_of_pos fun β hβ ↦ h0.trans (hmono self_mem_Ici hβ.le hβ)
  have hc3 : Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 εtilde β = 0} = 1 ∧
      ∃! β : ℝ, 0 < β ∧ imagRootFn 1 εtilde β = 0 := by
    obtain ⟨βs, hβs_pos, hds, hvs⟩ := hstar
    have hεt_neg : εtilde < 0 := by rw [← sepEps1_apply, ← hord.2]; exact hmem.2
    obtain ⟨_, _, _, _, hmin_s⟩ :=
      imagRootFn_unimodal_at_crit zero_lt_one hmem.1 hεt_neg hβs_pos hds
    exact ⟨hcard, βs, ⟨hβs_pos, hvs⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ by
      by_contra hne; linarith [hmin_s β hβ_pos.le hne]⟩
  have hc5 : ∀ ε : ℝ, sepEps1 ≤ ε → ε < 1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn 1 ε β = 0} = ∅ := fun ε hε1 _ ↦ by
    have hε0 : 0 ≤ ε := sepEps1_apply ▸ hε1
    have hanti := strictAntiOn_imagRootFn_of_nonneg hε0 zero_lt_one
    have h0 : imagRootFn 1 ε 0 ≤ 0 := by
      by_contra hgt
      have hlt := (imagRootFn_zero_pos_iff_sepEps3 zero_lt_one ε).mp (not_le.mp hgt)
      rw [hord.2] at hlt
      exact absurd hlt hε1.not_gt
    exact posRoots_empty_of_neg fun β hβ ↦ (hanti self_mem_Ici hβ.le hβ).trans_le h0
  refine ⟨εtilde, ⟨hmem, hc1, fun ε h1 h2 ↦ hleft ε ⟨h1, h2⟩, hc3,
      fun ε h1 h2 ↦ hright ε ⟨h1, h2⟩, hc5⟩,
    fun ε' ⟨hmem', _, _, ⟨hcard', _⟩, _⟩ ↦ ?_⟩
  rcases lt_trichotomy ε' εtilde with hlt | rfl | hgt
  · exact absurd ((hleft ε' ⟨hmem'.1, hlt⟩).1 ▸ hcard') (by norm_num)
  · rfl
  · exact absurd ((hright ε' ⟨hgt, hmem'.2⟩).1 ▸ hcard') (by norm_num)

/-- **Regime 3 (`1 < Bi < 3`)**: `sepEps2 Bi < sepEps3 Bi < sepEps1 = 0`, with threshold
`εtilde ∈ (sepEps2 Bi, sepEps3 Bi)` separating `0`, `1` (tangent), and `2` roots on
`(sepEps2 Bi, sepEps3 Bi)`, `1` root on `[sepEps3 Bi, 0)`, and `0` roots elsewhere. -/
theorem imagRoot_regime3 {Bi : ℝ} (hBi1 : 1 < Bi) (hBi3 : Bi < 3) :
    ∃! εtilde : ℝ, εtilde ∈ Ioo (sepEps2 Bi) (sepEps3 Bi) ∧
      (∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 Bi →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) ∧
      (∀ ε : ℝ, sepEps2 Bi < ε → ε < εtilde →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi εtilde β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn Bi εtilde β = 0) ∧
      (∀ ε : ℝ, εtilde < ε → ε < sepEps3 Bi →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 ∧
          ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
            {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂}) ∧
      (∀ ε : ℝ, sepEps3 Bi ≤ ε → ε < sepEps1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
          ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0) ∧
      (∀ ε : ℝ, sepEps1 ≤ ε → ε < 1 →
        Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
          {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) := by
  have hBi0 : 0 < Bi := by linarith
  have hord := sepEps_order_regime3 hBi1 hBi3
  have hmin : min 0 (sepEps3 Bi) = sepEps3 Bi :=
    min_eq_right (sepEps1_apply ▸ hord.2).le
  obtain ⟨εtilde, ⟨hmem, hstar, hcard, hleft, hright⟩, -⟩ :=
    existsUnique_imagRootThreshold hBi0 hBi3
  rw [hmin] at hmem hright
  have hc1 : ∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 Bi →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := fun ε _ hε2 ↦ by
    have hmono := strictMonoOn_imagRootFn_of_le_sepEps2 hε2 hBi0
    have h0 : 0 < imagRootFn Bi ε 0 :=
      (imagRootFn_zero_pos_iff_sepEps3 hBi0 ε).mpr (hε2.trans_lt hord.1)
    exact posRoots_empty_of_pos fun β hβ ↦ h0.trans (hmono self_mem_Ici hβ.le hβ)
  have hc3 : Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi εtilde β = 0} = 1 ∧
      ∃! β : ℝ, 0 < β ∧ imagRootFn Bi εtilde β = 0 := by
    obtain ⟨βs, hβs_pos, hds, hvs⟩ := hstar
    have hεt_neg : εtilde < 0 := hmem.2.trans (sepEps1_apply ▸ hord.2)
    obtain ⟨_, _, _, _, hmin_s⟩ :=
      imagRootFn_unimodal_at_crit hBi0 hmem.1 hεt_neg hβs_pos hds
    exact ⟨hcard, βs, ⟨hβs_pos, hvs⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ by
      by_contra hne; linarith [hmin_s β hβ_pos.le hne]⟩
  have hc5 : ∀ ε : ℝ, sepEps3 Bi ≤ ε → ε < sepEps1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0 := fun ε hε3 hε1 ↦ by
    have hε2 : sepEps2 Bi < ε := hord.1.trans_le hε3
    have hε0 : ε < 0 := sepEps1_apply ▸ hε1
    have h0 : imagRootFn Bi ε 0 ≤ 0 := by
      by_contra hgt
      exact absurd ((imagRootFn_zero_pos_iff_sepEps3 hBi0 ε).mp (not_le.mp hgt)) hε3.not_gt
    exact posRoots_unique_of_unimodal_nonpos_zero hBi0 hε2 hε0 h0
  have hc6 : ∀ ε : ℝ, sepEps1 ≤ ε → ε < 1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := fun ε hε1 _ ↦ by
    have hε0 : 0 ≤ ε := sepEps1_apply ▸ hε1
    have hanti := strictAntiOn_imagRootFn_of_nonneg hε0 hBi0
    have h0 : imagRootFn Bi ε 0 < 0 :=
      (imagRootFn_zero_neg_iff_sepEps3 hBi0 ε).mpr (hord.2.trans_le hε1)
    exact posRoots_empty_of_neg fun β hβ ↦ (hanti self_mem_Ici hβ.le hβ).trans h0
  refine ⟨εtilde, ⟨hmem, hc1, fun ε h1 h2 ↦ hleft ε ⟨h1, h2⟩, hc3,
      fun ε h1 h2 ↦ hright ε ⟨h1, h2⟩, hc5, hc6⟩,
    fun ε' ⟨hmem', _, _, ⟨hcard', _⟩, _⟩ ↦ ?_⟩
  rcases lt_trichotomy ε' εtilde with hlt | rfl | hgt
  · exact absurd ((hleft ε' ⟨hmem'.1, hlt⟩).1 ▸ hcard') (by norm_num)
  · rfl
  · exact absurd ((hright ε' ⟨hgt, hmem'.2⟩).1 ▸ hcard') (by norm_num)

/-- **Regime 4 (`Bi = 3`)**: `sepEps2 3 = sepEps3 3 = -1 / 2 < sepEps1 = 0`, with `1` positive
root on `(sepEps3 3, 0)` and `0` roots elsewhere in `(-1, 1)`. -/
theorem imagRoot_regime4 :
    (∀ ε : ℝ, -1 < ε → ε ≤ sepEps2 3 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 3 ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn 3 ε β = 0} = ∅) ∧
    (∀ ε : ℝ, sepEps3 3 < ε → ε < sepEps1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 3 ε β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn 3 ε β = 0) ∧
    (∀ ε : ℝ, sepEps1 ≤ ε → ε < 1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 3 ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn 3 ε β = 0} = ∅) := by
  have hord := sepEps_order_regime4
  refine ⟨fun ε _ hε2 ↦ ?_, fun ε hε3 hε1 ↦ ?_, fun ε hε1 _ ↦ ?_⟩
  · have hmono := strictMonoOn_imagRootFn_of_le_sepEps2 hε2 (by norm_num)
    have h0 : 0 ≤ imagRootFn 3 ε 0 :=
      (imagRootFn_zero_nonneg_iff_sepEps3 (Bi := 3) (by norm_num) ε).mpr (hord.1 ▸ hε2)
    exact posRoots_empty_of_pos fun β hβ ↦ h0.trans_lt (hmono self_mem_Ici hβ.le hβ)
  · have hε2 : sepEps2 3 < ε := hord.1.symm ▸ hε3
    have hε0 : ε < 0 := sepEps1_apply ▸ hε1
    have h0 : imagRootFn 3 ε 0 ≤ 0 :=
      ((imagRootFn_zero_neg_iff_sepEps3 (Bi := 3) (by norm_num) ε).mpr hε3).le
    exact posRoots_unique_of_unimodal_nonpos_zero (by norm_num) hε2 hε0 h0
  · have hε0 : 0 ≤ ε := sepEps1_apply ▸ hε1
    have hanti := strictAntiOn_imagRootFn_of_nonneg (Bi := 3) hε0 (by norm_num)
    have h0 : imagRootFn 3 ε 0 < 0 :=
      (imagRootFn_zero_neg_iff_sepEps3 (Bi := 3) (by norm_num) ε).mpr (hord.2.trans_le hε1)
    exact posRoots_empty_of_neg fun β hβ ↦ (hanti self_mem_Ici hβ.le hβ).trans h0

/-- **Regime 5 (`Bi > 3`)**: `sepEps3 Bi < sepEps2 Bi < sepEps1 = 0`, with `1` positive root on
`(sepEps3 Bi, 0)` and `0` roots elsewhere in `(-1, 1)`. -/
theorem imagRoot_regime5 {Bi : ℝ} (hBi3 : 3 < Bi) :
    (∀ ε : ℝ, -1 < ε → ε ≤ sepEps3 Bi →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) ∧
    (∀ ε : ℝ, sepEps3 Bi < ε → ε < sepEps1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 1 ∧
        ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0) ∧
    (∀ ε : ℝ, sepEps1 ≤ ε → ε < 1 →
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅) := by
  have hBi0 : 0 < Bi := by linarith
  have hord := sepEps_order_regime5 hBi3
  refine ⟨fun ε _ hε3 ↦ ?_, fun ε hε3 hε1 ↦ ?_, fun ε hε1 _ ↦ ?_⟩
  · have hmono := strictMonoOn_imagRootFn_of_le_sepEps2 (hε3.trans hord.1.le) hBi0
    have h0 : 0 ≤ imagRootFn Bi ε 0 := (imagRootFn_zero_nonneg_iff_sepEps3 hBi0 ε).mpr hε3
    exact posRoots_empty_of_pos fun β hβ ↦ h0.trans_lt (hmono self_mem_Ici hβ.le hβ)
  · have hε0 : ε < 0 := sepEps1_apply ▸ hε1
    have h0 : imagRootFn Bi ε 0 < 0 := (imagRootFn_zero_neg_iff_sepEps3 hBi0 ε).mpr hε3
    rcases le_or_gt ε (sepEps2 Bi) with hε2 | hε2
    · have hε_neg1 : -1 ≤ ε := (sepEps3_mem_Ioo hBi0).1.le.trans hε3.le
      exact posRoots_unique_of_strictMono (strictMonoOn_imagRootFn_of_le_sepEps2 hε2 hBi0)
        h0 (tendsto_imagRootFn_atTop_pos Bi hε_neg1 hε0)
    · exact posRoots_unique_of_unimodal_nonpos_zero hBi0 hε2 hε0 h0.le
  · have hε0 : 0 ≤ ε := sepEps1_apply ▸ hε1
    have hanti := strictAntiOn_imagRootFn_of_nonneg hε0 hBi0
    have h0 : imagRootFn Bi ε 0 < 0 :=
      (imagRootFn_zero_neg_iff_sepEps3 hBi0 ε).mpr ((hord.1.trans hord.2).trans_le hε1)
    exact posRoots_empty_of_neg fun β hβ ↦ (hanti self_mem_Ici hβ.le hβ).trans h0

/-! ### Global finiteness, at-most-two bound, and transcendental-equation bridge -/

private theorem finite_posRoots_of_existsUnique {Bi ε : ℝ}
    (h : ∃! β : ℝ, 0 < β ∧ imagRootFn Bi ε β = 0) :
    {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0}.Finite := by
  obtain ⟨β₀, hβ₀, huniq⟩ := h
  have heq : {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₀} := by
    ext β; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hβ ↦ huniq β hβ, fun hβ ↦ hβ ▸ hβ₀⟩
  rw [heq]; exact finite_singleton β₀

private theorem finite_posRoots_of_pair {Bi ε : ℝ}
    (h : ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂}) :
    {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0}.Finite := by
  obtain ⟨β₁, β₂, _, _, hset⟩ := h
  rw [hset]; exact (finite_singleton β₂).insert β₁

private theorem imagRoot_posRoots_finite_and_card_le_two {Bi ε : ℝ} (hBi : 0 < Bi)
    (hε1 : -1 ≤ ε) (hε2 : ε ≤ 1) :
    {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0}.Finite ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} ≤ 2 := by
  rcases eq_or_lt_of_le hε1 with rfl | hgt1
  · have h := (imagRootFn_neg_one_no_roots Bi).2.2
    exact ⟨h ▸ finite_empty, (natCard_posRoots_empty h).le.trans (by decide)⟩
  rcases eq_or_lt_of_le hε2 with rfl | hlt1
  · have h := (imagRootFn_one_no_roots hBi).2.2
    exact ⟨h ▸ finite_empty, (natCard_posRoots_empty h).le.trans (by decide)⟩
  rcases lt_trichotomy Bi 1 with hBi1 | rfl | hBi1
  · obtain ⟨εtilde, ⟨_, hc1, hc2, hc3, hc4, hc5, hc6⟩, -⟩ := imagRoot_regime1 hBi hBi1
    rcases le_or_gt ε (sepEps2 Bi) with h2 | h2
    · exact ⟨(hc1 ε hgt1 h2).2 ▸ finite_empty, by rw [(hc1 ε hgt1 h2).1]; decide⟩
    rcases lt_trichotomy ε εtilde with ht | rfl | ht
    · exact ⟨(hc2 ε h2 ht).2 ▸ finite_empty, by rw [(hc2 ε h2 ht).1]; decide⟩
    · exact ⟨finite_posRoots_of_existsUnique hc3.2, by rw [hc3.1]; decide⟩
    rcases lt_or_ge ε sepEps1 with h1 | h1
    · exact ⟨finite_posRoots_of_pair (hc4 ε ht h1).2, (hc4 ε ht h1).1.le⟩
    rcases lt_or_ge ε (sepEps3 Bi) with h3 | h3
    · exact ⟨finite_posRoots_of_existsUnique (hc5 ε h1 h3).2, by rw [(hc5 ε h1 h3).1]; decide⟩
    · exact ⟨(hc6 ε h3 hlt1).2 ▸ finite_empty, by rw [(hc6 ε h3 hlt1).1]; decide⟩
  · obtain ⟨εtilde, ⟨_, hc1, hc2, hc3, hc4, hc5⟩, -⟩ := imagRoot_regime2
    rcases le_or_gt ε (sepEps2 1) with h2 | h2
    · exact ⟨(hc1 ε hgt1 h2).2 ▸ finite_empty, by rw [(hc1 ε hgt1 h2).1]; decide⟩
    rcases lt_trichotomy ε εtilde with ht | rfl | ht
    · exact ⟨(hc2 ε h2 ht).2 ▸ finite_empty, by rw [(hc2 ε h2 ht).1]; decide⟩
    · exact ⟨finite_posRoots_of_existsUnique hc3.2, by rw [hc3.1]; decide⟩
    rcases lt_or_ge ε (sepEps3 1) with h3 | h3
    · exact ⟨finite_posRoots_of_pair (hc4 ε ht h3).2, (hc4 ε ht h3).1.le⟩
    · have h1 : sepEps1 ≤ ε := sepEps_order_regime2.2 ▸ h3
      exact ⟨(hc5 ε h1 hlt1).2 ▸ finite_empty, by rw [(hc5 ε h1 hlt1).1]; decide⟩
  · rcases lt_trichotomy Bi 3 with hBi3 | rfl | hBi3
    · obtain ⟨εtilde, ⟨_, hc1, hc2, hc3, hc4, hc5, hc6⟩, -⟩ := imagRoot_regime3 hBi1 hBi3
      rcases le_or_gt ε (sepEps2 Bi) with h2 | h2
      · exact ⟨(hc1 ε hgt1 h2).2 ▸ finite_empty, by rw [(hc1 ε hgt1 h2).1]; decide⟩
      rcases lt_trichotomy ε εtilde with ht | rfl | ht
      · exact ⟨(hc2 ε h2 ht).2 ▸ finite_empty, by rw [(hc2 ε h2 ht).1]; decide⟩
      · exact ⟨finite_posRoots_of_existsUnique hc3.2, by rw [hc3.1]; decide⟩
      rcases lt_or_ge ε (sepEps3 Bi) with h3 | h3
      · exact ⟨finite_posRoots_of_pair (hc4 ε ht h3).2, (hc4 ε ht h3).1.le⟩
      rcases lt_or_ge ε sepEps1 with h1 | h1
      · exact ⟨finite_posRoots_of_existsUnique (hc5 ε h3 h1).2, by rw [(hc5 ε h3 h1).1]; decide⟩
      · exact ⟨(hc6 ε h1 hlt1).2 ▸ finite_empty, by rw [(hc6 ε h1 hlt1).1]; decide⟩
    · obtain ⟨hc1, hc2, hc3⟩ := imagRoot_regime4
      rcases le_or_gt ε (sepEps2 3) with h2 | h2
      · exact ⟨(hc1 ε hgt1 h2).2 ▸ finite_empty, by rw [(hc1 ε hgt1 h2).1]; decide⟩
      rcases lt_or_ge ε sepEps1 with h1 | h1
      · have h3 : sepEps3 3 < ε := sepEps_order_regime4.1 ▸ h2
        exact ⟨finite_posRoots_of_existsUnique (hc2 ε h3 h1).2, by rw [(hc2 ε h3 h1).1]; decide⟩
      · exact ⟨(hc3 ε h1 hlt1).2 ▸ finite_empty, by rw [(hc3 ε h1 hlt1).1]; decide⟩
    · obtain ⟨hc1, hc2, hc3⟩ := imagRoot_regime5 hBi3
      rcases le_or_gt ε (sepEps3 Bi) with h3 | h3
      · exact ⟨(hc1 ε hgt1 h3).2 ▸ finite_empty, by rw [(hc1 ε hgt1 h3).1]; decide⟩
      rcases lt_or_ge ε sepEps1 with h1 | h1
      · exact ⟨finite_posRoots_of_existsUnique (hc2 ε h3 h1).2, by rw [(hc2 ε h3 h1).1]; decide⟩
      · exact ⟨(hc3 ε h1 hlt1).2 ▸ finite_empty, by rw [(hc3 ε h1 hlt1).1]; decide⟩

/-- Finiteness of the set of positive roots of `imagRootFn Bi ε` for `Bi > 0` and
`-1 ≤ ε ≤ 1`. -/
theorem imagRoot_finite_posRoots {Bi ε : ℝ} (hBi : 0 < Bi) (hε1 : -1 ≤ ε) (hε2 : ε ≤ 1) :
    {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0}.Finite :=
  (imagRoot_posRoots_finite_and_card_le_two hBi hε1 hε2).1

/-- Finiteness and cardinality bound (`≤ 2`) for positive roots `β > 0` of `imagRootFn Bi ε` for
any `Bi > 0` and `-1 ≤ ε ≤ 1`. -/
theorem imagRoot_card_le_two {Bi ε : ℝ} (hBi : 0 < Bi) (hε1 : -1 ≤ ε) (hε2 : ε ≤ 1) :
    {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0}.Finite ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} ≤ 2 :=
  imagRoot_posRoots_finite_and_card_le_two hBi hε1 hε2

/-- At most two purely imaginary eigenvalue roots `ν ∈ InRootHalfPlane` (`ν.re = 0`) of
`transcendentalEq τHat Bi ν = 0` exist whenever `τHat ≥ 0` and `Bi > 0`. -/
theorem imagRoot_inRootHalfPlane_card_le_two {τHat Bi : ℝ} (hτ : 0 ≤ τHat) (hBi : 0 < Bi) :
    {ν : ℂ | InRootHalfPlane ν ∧ ν.re = 0 ∧ transcendentalEq τHat Bi ν = 0}.Finite ∧
      Nat.card {ν : ℂ | InRootHalfPlane ν ∧ ν.re = 0 ∧ transcendentalEq τHat Bi ν = 0} ≤ 2 := by
  have hε : -1 ≤ epsParam τHat Bi ∧ epsParam τHat Bi ≤ 1 := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · have h1 : epsParam 0 Bi = 1 := by simp
      rw [h1]; exact ⟨by norm_num, le_rfl⟩
    · have hb := epsParam_bounds hτ_pos hBi
      exact ⟨hb.1.le, hb.2.le⟩
  obtain ⟨hT_fin, hT_card⟩ := imagRoot_posRoots_finite_and_card_le_two hBi hε.1 hε.2
  let f : {ν : ℂ | InRootHalfPlane ν ∧ ν.re = 0 ∧ transcendentalEq τHat Bi ν = 0} →
      {β : ℝ | 0 < β ∧ imagRootFn Bi (epsParam τHat Bi) β = 0} := fun ⟨ν, hν⟩ ↦
    ⟨2 * ν.im, by
      have hν_im : 0 < ν.im := by
        rcases (inRootHalfPlane_iff ν).mp hν.1 with hre | ⟨_, him⟩
        · linarith [hν.2.1]
        · exact him
      have hβ_pos : 0 < 2 * ν.im := by linarith
      have hν_eq : ν = Complex.I * (((2 * ν.im : ℝ) : ℂ) / 2) := by
        apply Complex.ext <;> simp [hν.2.1]
      have hroot : imagRootFn Bi (epsParam τHat Bi) (2 * ν.im) = 0 := by
        rw [← transcendentalEq_I_mul_half_iff hτ hβ_pos.ne', ← hν_eq]
        exact hν.2.2
      exact ⟨hβ_pos, hroot⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨ν₁, h₁⟩ ⟨ν₂, h₂⟩ heq
    have him : ν₁.im = ν₂.im := by
      have hval := congrArg Subtype.val heq
      dsimp [f] at hval
      linarith
    exact Subtype.ext (Complex.ext (h₁.2.1.trans h₂.2.1.symm) him)
  have : Finite {β : ℝ | 0 < β ∧ imagRootFn Bi (epsParam τHat Bi) β = 0} := hT_fin.to_subtype
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj),
    (Nat.card_le_card_of_injective f hinj).trans hT_card⟩

/-! ### Appendix A.1 errata counterexamples and corrections -/

private theorem cosh_four_lt_32 : Real.cosh 4 < 32 := by
  have he1 : Real.exp 1 < 28 / 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he4 : Real.exp 4 < 62 := by
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpow : Real.exp 1 ^ 4 < (28 / 10 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (28 / 10 : ℝ) ^ 4 < 62 by norm_num]
  have hem4 : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq]; linarith

private theorem exp_two_gt_7 : (7 : ℝ) < Real.exp 2 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (7 : ℝ) < (27 / 10) ^ 2 := by norm_num
    _ < Real.exp 1 ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)

private theorem exp_three_gt_19 : (19 : ℝ) < Real.exp 3 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc (19 : ℝ) < (27 / 10) ^ 3 := by norm_num
    _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)

private theorem imagRootFn_no_roots_near_sepEps2 {Bi ε : ℝ} (hBi : 0 < Bi)
    (hε_gt : sepEps2 Bi < ε) (hsmall : (ε - sepEps2 Bi) * (1 + Bi) * 32 < (3 - Bi) / (3 + Bi))
    (hlarge : Bi * (1 + ε) ≤ 4 * (-ε)) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 0 ∧
      {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = ∅ := by
  refine posRoots_empty_of_pos fun β hβ ↦ ?_
  rcases le_or_gt β 4 with hle4 | hgt4
  · have hmono2 := strictMonoOn_imagRootFn_of_le_sepEps2 (le_refl (sepEps2 Bi)) hBi
    have hge2 : (3 - Bi) / (3 + Bi) ≤ imagRootFn Bi (sepEps2 Bi) β := by
      rw [← imagRootFn_sepEps2_zero (by linarith : Bi ≠ -3)]
      exact hmono2.monotoneOn le_rfl hβ.le hβ.le
    have hfac : Real.cosh β + Bi * Real.sinhc β ≤ (1 + Bi) * 32 := by
      have hc : Real.cosh β ≤ Real.cosh 4 :=
        Real.cosh_strictMonoOn.monotoneOn hβ.le (by norm_num) hle4
      have hs : Real.sinhc β ≤ Real.cosh 4 := (sinhc_le_cosh_of_nonneg hβ.le).trans hc
      have hlt := cosh_four_lt_32
      nlinarith
    have hbound : imagRootFn Bi (sepEps2 Bi) β - imagRootFn Bi ε β ≤
        (ε - sepEps2 Bi) * (1 + Bi) * 32 := by
      rw [imagRootFn_diff_eps]
      calc (ε - sepEps2 Bi) * (Real.cosh β + Bi * Real.sinhc β)
          ≤ (ε - sepEps2 Bi) * ((1 + Bi) * 32) :=
            mul_le_mul_of_nonneg_left hfac (sub_pos.mpr hε_gt).le
        _ = (ε - sepEps2 Bi) * (1 + Bi) * 32 := by ring
    linarith
  · have hsinhc : Real.sinhc β ≤ Real.cosh β / 4 := by
      rw [Real.sinhc_of_ne_zero hβ.ne']
      calc Real.sinh β / β ≤ Real.cosh β / β :=
          div_le_div_of_nonneg_right (Real.sinh_lt_cosh (x := β)).le hβ.le
        _ ≤ Real.cosh β / 4 :=
          div_le_div_of_nonneg_left (Real.cosh_pos β).le (by norm_num) hgt4.le
    have h1e : 0 ≤ 1 + ε := by linarith [(sepEps2_mem_Ioo hBi).1]
    have hcosh : 0 < Real.cosh β := Real.cosh_pos β
    have hprod : Bi * (1 + ε) * Real.sinhc β ≤ -ε * Real.cosh β := by
      calc Bi * (1 + ε) * Real.sinhc β
          ≤ Bi * (1 + ε) * (Real.cosh β / 4) :=
            mul_le_mul_of_nonneg_left hsinhc (mul_nonneg hBi.le h1e)
        _ = (Bi * (1 + ε) / 4) * Real.cosh β := by ring
        _ ≤ (-ε) * Real.cosh β :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num)).mpr (by linarith)) hcosh.le
    rw [imagRootFn_apply]; linarith

private theorem posRoots_pair_of_neg_at {Bi ε β₀ : ℝ} (hBi : 0 < Bi) (hε2 : sepEps2 Bi < ε)
    (hε0 : ε < 0) (h0 : 0 < imagRootFn Bi ε 0) (hβ₀ : 0 ≤ β₀)
    (hneg : imagRootFn Bi ε β₀ < 0) :
    Nat.card {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = 2 ∧
      ∃ β₁ β₂ : ℝ, 0 < β₁ ∧ β₁ < β₂ ∧
        {β : ℝ | 0 < β ∧ imagRootFn Bi ε β = 0} = {β₁, β₂} := by
  obtain ⟨βstar, ⟨hβstar_pos, hd, _, _, _, _, hmin⟩, -⟩ :=
    imagRootFn_unimodal_of_sepEps2_lt_of_neg hBi hε2 hε0
  have hstar : imagRootFn Bi ε βstar < 0 := by
    by_cases heq : β₀ = βstar
    · subst heq; exact hneg
    · exact (hmin β₀ hβ₀ heq).trans hneg
  obtain ⟨β₁, β₂, hβ₁_pos, hβ₁_lt, hβ₂_gt, hset, hcard⟩ :=
    posRoots_pair_of_unimodal_crit_neg hBi hε2 hε0 hβstar_pos hd h0 hstar
  exact ⟨hcard, β₁, β₂, hβ₁_pos, hβ₁_lt.trans hβ₂_gt, hset⟩

/-- Along the purely imaginary axis `ω = i β`, `(omegaTranscendental Bi ε (Complex.I * β)).im`
vanishes identically (whereas the real part equals `imagRootFn`). -/
theorem imagRoot_line1732_im_zero (Bi ε β : ℝ) :
    (omegaTranscendental Bi ε (Complex.I * β)).im = 0 :=
  omegaTranscendental_I_mul_im_eq_zero Bi ε β

/-- For every `Bi > 0` and every `ε` strictly between `sepEps2 Bi` and `0`, the Maclaurin tail
factor `(1 + 2 * k + Bi) * ε + Bi` eventually becomes strictly negative (`k ≥ 1`). -/
theorem imagRoot_line1753_tail_coeff_negative {Bi ε : ℝ} (hBi : 0 < Bi)
    (_hε2 : sepEps2 Bi < ε) (hε0 : ε < 0) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 + 2 * (k : ℝ) + Bi) * ε + Bi < 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Bi / (2 * (-ε)))
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have hNk : Bi / (2 * (-ε)) < (max N 1 : ℕ) :=
    hN.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hmul : Bi < 2 * ((max N 1 : ℕ) : ℝ) * (-ε) := by
    have h := (div_lt_iff₀ (by linarith : 0 < 2 * (-ε))).mp hNk; linarith
  have hneg : (1 + Bi) * ε < 0 := mul_neg_of_pos_of_neg (by linarith) hε0
  linarith

/-- Concrete counterexample showing `g(β; sepEps2 (1/2))` has positive derivative at `β = 1`
despite `Bi = 1/2 ≤ 1` (the `Bi ≤ 1` negative-slope claim applies to `sepEps3`, not `sepEps2`). -/
theorem imagRoot_line1781_sepEps2_slope_counterexample :
    (1 / 2 : ℝ) ≤ 1 ∧ 0 < deriv (imagRootFn (1 / 2) (sepEps2 (1 / 2))) 1 :=
  ⟨by norm_num, deriv_imagRootFn_pos_of_le_sepEps2 le_rfl (by norm_num) zero_lt_one⟩

/-- Concrete Regime 1 (`Bi = 1/2`) witness showing the root-count threshold ordering:
`-1/7 + 1/1000 < εtilde < -1/100`, with zero positive roots at `-1/7 + 1/1000`, two positive roots
at `-1/100`, and one positive root at `ε = 0`. -/
theorem imagRoot_line1799_regime1_counterexample :
    ∃ εtilde : ℝ,
      εtilde ∈ Ioo (sepEps2 (1 / 2)) sepEps1 ∧
      (-1 / 7 + 1 / 1000 < εtilde ∧ εtilde < -1 / 100) ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) (-1 / 100) β = 0} = 2 ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) (-1 / 7 + 1 / 1000) β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) (-1 / 7 + 1 / 1000) β = 0} = ∅) ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) 0 β = 0} = 1 := by
  obtain ⟨εtilde, ⟨hmem, _, hc2, hc3, hc4, hc5, _⟩, -⟩ :=
    imagRoot_regime1 (Bi := 1 / 2) (by norm_num) (by norm_num)
  have hsep2 : sepEps2 (1 / 2) = -1 / 7 := by norm_num [sepEps2_apply]
  have hsep3 : (0 : ℝ) < sepEps3 (1 / 2) := by norm_num [sepEps3_apply]
  have htwo : Nat.card {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) (-1 / 100) β = 0} = 2 := by
    have hval3 : imagRootFn (1 / 2) (-1 / 100) 3 < 0 := by
      have he3 := exp_three_gt_19
      have hinv : (Real.exp 3)⁻¹ < (19 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he3
      rw [imagRootFn_eq_of_ne_zero (by norm_num), Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      linarith
    exact (posRoots_pair_of_neg_at (by norm_num) (by norm_num [hsep2]) (by norm_num)
      (by norm_num [imagRootFn_zero]) (by norm_num) hval3).1
  have hzero_pair := imagRootFn_no_roots_near_sepEps2 (Bi := 1 / 2) (ε := -1 / 7 + 1 / 1000)
    (by norm_num) (by norm_num [hsep2]) (by norm_num [hsep2]) (by norm_num)
  have hzero : Nat.card {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) (-1 / 7 + 1 / 1000) β = 0} = 0 :=
    hzero_pair.1
  have hone : Nat.card {β : ℝ | 0 < β ∧ imagRootFn (1 / 2) 0 β = 0} = 1 :=
    (hc5 0 (by simp [sepEps1_apply]) hsep3).1
  have hord_l : -1 / 7 + 1 / 1000 < εtilde := by
    by_contra hle
    have h1 : εtilde ≤ -1 / 7 + 1 / 1000 := not_lt.mp hle
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [← heq] at hzero; exact absurd (hzero ▸ hc3.1) (by norm_num)
    · have h2 := (hc4 (-1 / 7 + 1 / 1000) hlt (by norm_num [sepEps1_apply])).1
      exact absurd (hzero ▸ h2) (by norm_num)
  have hord_r : εtilde < -1 / 100 := by
    by_contra hle
    have h1 : -1 / 100 ≤ εtilde := not_lt.mp hle
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [heq] at htwo; exact absurd (htwo ▸ hc3.1) (by norm_num)
    · have h0 := (hc2 (-1 / 100) (by norm_num [hsep2]) hlt).1
      exact absurd (htwo ▸ h0) (by norm_num)
  exact ⟨εtilde, hmem, ⟨hord_l, hord_r⟩, htwo, hzero_pair, hone⟩

/-- Concrete Regime 2 (`Bi = 1`) witness showing the root-count threshold ordering:
`-1/4 + 1/1000 < εtilde < -1/100`, with zero positive roots at `-1/4 + 1/1000` and two positive
roots at `-1/100`. -/
theorem imagRoot_line1806_regime2_counterexample :
    ∃ εtilde : ℝ,
      εtilde ∈ Ioo (sepEps2 1) (sepEps3 1) ∧
      (-1 / 4 + 1 / 1000 < εtilde ∧ εtilde < -1 / 100) ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 (-1 / 100) β = 0} = 2 ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 (-1 / 4 + 1 / 1000) β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn 1 (-1 / 4 + 1 / 1000) β = 0} = ∅) := by
  obtain ⟨εtilde, ⟨hmem, _, hc2, hc3, hc4, _⟩, -⟩ := imagRoot_regime2
  have hsep2 : sepEps2 1 = -1 / 4 := by norm_num [sepEps2_apply]
  have hsep3 : sepEps3 1 = 0 := by norm_num [sepEps3_apply]
  have htwo : Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 (-1 / 100) β = 0} = 2 := by
    have hval3 : imagRootFn 1 (-1 / 100) 3 < 0 := by
      have he3 := exp_three_gt_19
      have hinv : (Real.exp 3)⁻¹ < (19 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he3
      rw [imagRootFn_eq_of_ne_zero (by norm_num), Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      linarith
    exact (posRoots_pair_of_neg_at zero_lt_one (by norm_num [hsep2]) (by norm_num)
      (by norm_num [imagRootFn_zero]) (by norm_num) hval3).1
  have hzero_pair := imagRootFn_no_roots_near_sepEps2 (Bi := 1) (ε := -1 / 4 + 1 / 1000)
    zero_lt_one (by norm_num [hsep2]) (by norm_num [hsep2]) (by norm_num)
  have hzero : Nat.card {β : ℝ | 0 < β ∧ imagRootFn 1 (-1 / 4 + 1 / 1000) β = 0} = 0 :=
    hzero_pair.1
  have hord_l : -1 / 4 + 1 / 1000 < εtilde := by
    by_contra hle
    have h1 : εtilde ≤ -1 / 4 + 1 / 1000 := not_lt.mp hle
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [← heq] at hzero; exact absurd (hzero ▸ hc3.1) (by norm_num)
    · have h2 := (hc4 (-1 / 4 + 1 / 1000) hlt (by norm_num [hsep3])).1
      exact absurd (hzero ▸ h2) (by norm_num)
  have hord_r : εtilde < -1 / 100 := by
    by_contra hle
    have h1 : -1 / 100 ≤ εtilde := not_lt.mp hle
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [heq] at htwo; exact absurd (htwo ▸ hc3.1) (by norm_num)
    · have h0 := (hc2 (-1 / 100) (by norm_num [hsep2]) hlt).1
      exact absurd (htwo ▸ h0) (by norm_num)
  exact ⟨εtilde, hmem, ⟨hord_l, hord_r⟩, htwo, hzero_pair⟩

/-- Concrete Regime 3 (`Bi = 2`) witness showing the root-count threshold ordering:
`-2/5 + 1/1000 < εtilde < -17/50`, with zero positive roots at `-2/5 + 1/1000`, two positive
roots at `-17/50`, and one positive root at the boundary `ε = sepEps3 2 = -1/3`. -/
theorem imagRoot_line1814_regime3_counterexample :
    ∃ εtilde : ℝ,
      εtilde ∈ Ioo (sepEps2 2) (sepEps3 2) ∧
      (-2 / 5 + 1 / 1000 < εtilde ∧ εtilde < -17 / 50) ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 2 (-17 / 50) β = 0} = 2 ∧
      (Nat.card {β : ℝ | 0 < β ∧ imagRootFn 2 (-2 / 5 + 1 / 1000) β = 0} = 0 ∧
        {β : ℝ | 0 < β ∧ imagRootFn 2 (-2 / 5 + 1 / 1000) β = 0} = ∅) ∧
      Nat.card {β : ℝ | 0 < β ∧ imagRootFn 2 (sepEps3 2) β = 0} = 1 := by
  obtain ⟨εtilde, ⟨hmem, _, hc2, hc3, hc4, hc5, _⟩, -⟩ :=
    imagRoot_regime3 (Bi := 2) (by norm_num) (by norm_num)
  have hsep2 : sepEps2 2 = -2 / 5 := by norm_num [sepEps2_apply]
  have hsep3 : sepEps3 2 = -1 / 3 := by norm_num [sepEps3_apply]
  have htwo : Nat.card {β : ℝ | 0 < β ∧ imagRootFn 2 (-17 / 50) β = 0} = 2 := by
    have hval2 : imagRootFn 2 (-17 / 50) 2 < 0 := by
      have he2 := exp_two_gt_7
      have hinv : (Real.exp 2)⁻¹ < (7 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he2
      rw [imagRootFn_eq_of_ne_zero (by norm_num), Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      linarith
    exact (posRoots_pair_of_neg_at (by norm_num) (by norm_num [hsep2]) (by norm_num)
      (by norm_num [imagRootFn_zero]) (by norm_num) hval2).1
  have hzero_pair := imagRootFn_no_roots_near_sepEps2 (Bi := 2) (ε := -2 / 5 + 1 / 1000)
    (by norm_num) (by norm_num [hsep2]) (by norm_num [hsep2]) (by norm_num)
  have hzero : Nat.card {β : ℝ | 0 < β ∧ imagRootFn 2 (-2 / 5 + 1 / 1000) β = 0} = 0 :=
    hzero_pair.1
  have hone : Nat.card {β : ℝ | 0 < β ∧ imagRootFn 2 (sepEps3 2) β = 0} = 1 :=
    (hc5 (sepEps3 2) le_rfl (by norm_num [hsep3, sepEps1_apply])).1
  have hord_l : -2 / 5 + 1 / 1000 < εtilde := by
    by_contra hle
    have h1 : εtilde ≤ -2 / 5 + 1 / 1000 := not_lt.mp hle
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [← heq] at hzero; exact absurd (hzero ▸ hc3.1) (by norm_num)
    · have h2 := (hc4 (-2 / 5 + 1 / 1000) hlt (by norm_num [hsep3])).1
      exact absurd (hzero ▸ h2) (by norm_num)
  have hord_r : εtilde < -17 / 50 := by
    by_contra hle
    have h1 : -17 / 50 ≤ εtilde := not_lt.mp hle
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [heq] at htwo; exact absurd (htwo ▸ hc3.1) (by norm_num)
    · have h0 := (hc2 (-17 / 50) (by norm_num [hsep2]) hlt).1
      exact absurd (htwo ▸ h0) (by norm_num)
  exact ⟨εtilde, hmem, ⟨hord_l, hord_r⟩, htwo, hzero_pair, hone⟩

end Papers.arxiv_2608_13164

end
