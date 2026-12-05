module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Papers.arxiv_2606_08581.Potential

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hole-Coordinate Drift Accounting for the Cycle Pile Process

Formalizes the hole-coordinate drift estimate (`\label{lem:drift}`, lines 394–438) of *The Pile
Process on a Cycle*:

* `deltaZero_ge_of_high_to_hole`: any transition from a vertex `x` of height `η(x) ≥ 2` into a
  hole `y` (`η(y) = 0`) satisfies `Δ_0(x, y) ≥ 127 n^2`.
* `deltaZero_nonneg_of_two_le`: every transition from a vertex `x` of height `η(x) ≥ 2` satisfies
  `Δ_0(x, y) ≥ 0`.
* `deltaZero_weighted_sum_ge`: whenever `IsValidPileState n η` and `1 < holeCount η`, the
  weighted sum of `Δ_0(x, y)` over all transition atoms is at least `(1 / 2)` times the total
  weight of height-one free vertices.

## Main declarations

* `Papers.arxiv_2606_08581.deltaZero_ge_of_high_to_hole`: high-to-hole estimate `(4.5)`.
* `Papers.arxiv_2606_08581.deltaZero_nonneg_of_two_le`: nonnegativity of `Δ_0` on high sources.
* `Papers.arxiv_2606_08581.deltaZero_weighted_sum_ge`: hole-coordinate drift lower bound
  (`\label{lem:drift}`, lines 394–438).

## Source correspondence

* `\label{lem:drift}` (lines 394–438) in `Pile2.tex`
  (`arXiv:2606.08581`).

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Multiset ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section HoleCoordinateAccounting

private lemma holeCount_stepConfig_of_hy_zero {n : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hx : 2 ≤ η x) (hy : η y = 0) :
    holeCount (stepConfig η x y) + 1 = holeCount η := by
  have hxy : x ≠ y := fun heq ↦ by rw [heq] at hx; omega
  have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
      (Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hzy : z = y
    · subst hzy
      rw [stepConfig_apply_right_of_ne hxy]
      omega
    · by_cases hzx : z = x
      · subst hzx
        rw [stepConfig_apply_left hxy]
        omega
      · rw [stepConfig_apply_of_ne hzx hzy]
        tauto
  have hymem : y ∈ Finset.univ.filter fun z : Fin n ↦ η z = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  rw [holeCount_def, holeCount_def, hset]
  exact Finset.card_erase_add_one hymem

private lemma holeCount_stepConfig_of_hy_pos {n : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hxy : x ≠ y) (hx : 2 ≤ η x) (hy : 1 ≤ η y) :
    holeCount (stepConfig η x y) = holeCount η := by
  have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
      (Finset.univ.filter fun z : Fin n ↦ η z = 0) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hzy : z = y
    · subst hzy
      rw [stepConfig_apply_right_of_ne hxy]
      omega
    · by_cases hzx : z = x
      · subst hzx
        rw [stepConfig_apply_left hxy]
        omega
      · rw [stepConfig_apply_of_ne hzx hzy]
  rw [holeCount_def, holeCount_def, hset]

private lemma holeMultisetAt_stepConfig_of_hy_zero {n : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hx : 2 ≤ η x) (hy : η y = 0) :
    holeMultisetAt x (stepConfig η x y) =
      (holeMultisetAt x η).erase (cutCoord n x y : ℝ) := by
  have hxy : x ≠ y := fun heq ↦ by rw [heq] at hx; omega
  have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
      (Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hzy : z = y
    · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
    · by_cases hzx : z = x
      · subst hzx; rw [stepConfig_apply_left hxy]; omega
      · rw [stepConfig_apply_of_ne hzx hzy]; tauto
  have hymem : y ∈ Finset.univ.filter fun z : Fin n ↦ η z = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  rw [holeMultisetAt_def, holeMultisetAt_def, hset]
  conv_rhs =>
    rw [← Finset.insert_erase hymem, Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
      Multiset.map_cons, Multiset.erase_cons_head]

private lemma cutCoord_eq_add_of_mem_openFwdArc_local {n : ℕ} {a b h : Fin n}
    (hab : a ≠ b) (hh : h ∈ openFwdArc n a b) :
    (cutCoord n b h : ℝ) = (cutCoord n a h : ℝ) + ((a - b).val : ℝ) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt a.isLt
  have : NeZero n := ⟨by omega⟩
  rw [mem_openFwdArc] at hh
  have hsum_ab : (a - b).val + (b - a).val = n := by
    have hne : (a - b).val ≠ 0 := by
      intro h0
      have hs : a - b = 0 := Fin.ext h0
      exact hab (sub_eq_zero.mp hs)
    have hlt1 : (a - b).val < n := (a - b).isLt
    have hlt2 : (b - a).val < n := (b - a).isLt
    have hzero : ((a - b) + (b - a)).val = 0 := by
      have : (a - b) + (b - a) = 0 := sub_add_sub_cancel a b a ▸ sub_self a
      rw [this]; rfl
    rw [Fin.val_add] at hzero
    by_cases hlt : (a - b).val + (b - a).val < n
    · rw [Nat.mod_eq_of_lt hlt] at hzero; omega
    · have hlt' : (a - b).val + (b - a).val - n < n := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt'] at hzero
      omega
  have hhb_ne : (h - b).val ≠ 0 := by
    intro h0
    have hhb : h = b := sub_eq_zero.mp (Fin.ext h0)
    rw [hhb] at hh
    omega
  have hval : (h - b).val = ((h - a).val + (a - b).val) % n := by
    have heq : h - b = (h - a) + (a - b) := (sub_add_sub_cancel h a b).symm
    rw [heq, Fin.val_add]
  have hlt_n : (h - a).val + (a - b).val < n := by
    by_contra hge
    have heq_n : (h - a).val + (a - b).val = n := by omega
    rw [heq_n, Nat.mod_self] at hval
    exact hhb_ne hval
  have hnat : cutCoord n b h = cutCoord n a h + (a - b).val := by
    rw [cutCoord_def, cutCoord_def, hval, Nat.mod_eq_of_lt hlt_n]
  exact_mod_cast hnat

private lemma momentInertia_holeMultisetAt_eq_of_adj {n : ℕ} {η : Fin n → ℕ}
    {x y : Fin n} (hadj : (SimpleGraph.cycleGraph n).Adj x y) (hx : 1 ≤ η x) (hy : 1 ≤ η y) :
    momentInertia (holeMultisetAt y η) = momentInertia (holeMultisetAt x η) := by
  have hxy : x ≠ y := (SimpleGraph.cycleGraph n).ne_of_adj hadj
  rcases openFwdArc_eq_empty_or_swap_of_adj hadj with hemp1 | hemp2
  · have hmap : holeMultisetAt x η =
        (holeMultisetAt y η).map (· + ((y - x).val : ℝ)) := by
      rw [holeMultisetAt_def, holeMultisetAt_def, Multiset.map_map]
      refine Multiset.map_congr rfl fun h hh ↦ ?_
      have hh0 : η h = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr hh)).2
      have hhx : h ≠ x := fun heq ↦ by rw [heq] at hh0; omega
      have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
      have h_in : h ∈ openFwdArc n y x := by
        rcases mem_openFwdArc_or_swap hxy h with h1 | h2 | h3 | h4
        · exact False.elim (hhx h1)
        · simp [hemp1] at h2
        · exact False.elim (hhy h3)
        · exact h4
      exact cutCoord_eq_add_of_mem_openFwdArc_local hxy.symm h_in
    rw [hmap, momentInertia_map_add]
  · have hmap : holeMultisetAt y η =
        (holeMultisetAt x η).map (· + ((x - y).val : ℝ)) := by
      rw [holeMultisetAt_def, holeMultisetAt_def, Multiset.map_map]
      refine Multiset.map_congr rfl fun h hh ↦ ?_
      have hh0 : η h = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr hh)).2
      have hhx : h ≠ x := fun heq ↦ by rw [heq] at hh0; omega
      have hhy : h ≠ y := fun heq ↦ by rw [heq] at hh0; omega
      have h_in : h ∈ openFwdArc n x y := by
        rcases mem_openFwdArc_or_swap hxy h with h1 | h2 | h3 | h4
        · exact False.elim (hhx h1)
        · exact h2
        · exact False.elim (hhy h3)
        · simp [hemp2] at h4
      exact cutCoord_eq_add_of_mem_openFwdArc_local hxy h_in
    rw [hmap, momentInertia_map_add]

private lemma holeMultisetAt_diam_le_n {n : ℕ} (v₀ : Fin n) (η : Fin n → ℕ) :
    ∀ a ∈ holeMultisetAt v₀ η, ∀ b ∈ holeMultisetAt v₀ η, |a - b| ≤ (n : ℝ) := by
  intro a ha b hb
  rw [holeMultisetAt_def] at ha hb
  obtain ⟨va, _, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨vb, _, rfl⟩ := Multiset.mem_map.mp hb
  have ha0 : (0 : ℝ) ≤ (cutCoord n v₀ va : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (cutCoord n v₀ vb : ℝ) := Nat.cast_nonneg _
  have han : (cutCoord n v₀ va : ℝ) ≤ (n : ℝ) := le_of_lt (Nat.cast_lt.mpr (cutCoord_lt n v₀ va))
  have hbn : (cutCoord n v₀ vb : ℝ) ≤ (n : ℝ) := le_of_lt (Nat.cast_lt.mpr (cutCoord_lt n v₀ vb))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- High-to-hole estimate (`\label{lem:drift}`, `(4.5)`): when `2 ≤ η x` and `η y = 0`,
`127 n^2 ≤ Δ_0(x, y)`. -/
theorem deltaZero_ge_of_high_to_hole {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {x y : Fin n} (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hx2 : 2 ≤ η x) (hy0 : η y = 0) :
    127 * (n : ℝ) ^ 2 ≤ deltaZero n η x y := by
  have hvalid' := isValidPileState_step hvalid hx hy
  have hxy : x ≠ y := (lt_of_mem_minNeighbors _ hx hy).2
  have hM_eq : (holeCount (stepConfig η x y) : ℝ) - (holeCount η : ℝ) = -1 := by
    have hnat := holeCount_stepConfig_of_hy_zero hx2 hy0
    have hcast : ((holeCount (stepConfig η x y) + 1 : ℕ) : ℝ) = (holeCount η : ℝ) :=
      Nat.cast_inj.mpr hnat
    rw [Nat.cast_add, Nat.cast_one] at hcast
    linarith
  have hI_eta : holeMomentInertia η = momentInertia (holeMultisetAt x η) :=
    holeMomentInertia_eq_of_ge_two hvalid hx2
  have hI_eta' : holeMomentInertia (stepConfig η x y) =
      momentInertia (holeMultisetAt x (stepConfig η x y)) := by
    rcases le_or_gt (holeCount (stepConfig η x y)) 1 with hle1 | hgt1
    · rw [holeMomentInertia_eq_zero_of_holeCount_le_one hle1]
      have hcard : (holeMultisetAt x (stepConfig η x y)).card ≤ 1 := by
        rw [card_holeMultisetAt]; exact hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
      · rw [Multiset.card_eq_zero.mp hc0, momentInertia_zero]
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        rw [ha, momentInertia_singleton]
    · have hex_v : ∃ v₀ : Fin n, 2 ≤ stepConfig η x y v₀ := by
        by_contra hall
        push Not at hall
        have hsum0 : holeCount (stepConfig η x y) = 0 := by
          rw [holeCount_eq_sum_sub_one ((isValidPileState_def n _).mp hvalid').1]
          exact Finset.sum_eq_zero fun v _ ↦ by have := hall v; omega
        omega
      obtain ⟨v₀, hv₀⟩ := hex_v
      rw [holeMomentInertia_eq_of_ge_two hvalid' hv₀]
      by_cases hvx : v₀ = x
      · subst hvx; rfl
      · have hvy : v₀ ≠ y := fun heq ↦ by
          rw [heq, stepConfig_apply_right_of_ne hxy, hy0] at hv₀
          omega
        have hv₀_eta : 2 ≤ η v₀ := by
          rwa [stepConfig_apply_of_ne hvx hvy] at hv₀
        have hmin : 1 < min (η x) (η v₀) := by omega
        rcases ((isValidPileState_def n η).mp hvalid).2 x v₀ (Ne.symm hvx) hmin with
          ⟨_, hall⟩ | ⟨_, hall⟩
        · have hmap : holeMultisetAt v₀ (stepConfig η x y) =
              (holeMultisetAt x (stepConfig η x y)).map (· + ((x - v₀).val : ℝ)) := by
            rw [holeMultisetAt_def, holeMultisetAt_def, Multiset.map_map]
            refine Multiset.map_congr rfl fun h hh ↦ ?_
            have hh0' : stepConfig η x y h = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr hh)).2
            have hhx : h ≠ x := fun heq ↦ by
              rw [heq, stepConfig_apply_left hxy] at hh0'; omega
            have hhy : h ≠ y := fun heq ↦ by
              rw [heq, stepConfig_apply_right_of_ne hxy, hy0] at hh0'; omega
            have hh0 : η h = 0 := by rwa [stepConfig_apply_of_ne hhx hhy] at hh0'
            have hhv : h ≠ v₀ := fun heq ↦ by rw [heq] at hh0; omega
            have h_in : h ∈ openFwdArc n x v₀ := by
              rcases mem_openFwdArc_or_swap (Ne.symm hvx) h with h1 | h2 | h3 | h4
              · exact False.elim (hhx h1)
              · exact h2
              · exact False.elim (hhv h3)
              · have := hall h h4; omega
            exact cutCoord_eq_add_of_mem_openFwdArc_local (Ne.symm hvx) h_in
          rw [hmap, momentInertia_map_add]
        · have hmap : holeMultisetAt x (stepConfig η x y) =
              (holeMultisetAt v₀ (stepConfig η x y)).map (· + ((v₀ - x).val : ℝ)) := by
            rw [holeMultisetAt_def, holeMultisetAt_def, Multiset.map_map]
            refine Multiset.map_congr rfl fun h hh ↦ ?_
            have hh0' : stepConfig η x y h = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr hh)).2
            have hhx : h ≠ x := fun heq ↦ by
              rw [heq, stepConfig_apply_left hxy] at hh0'; omega
            have hhy : h ≠ y := fun heq ↦ by
              rw [heq, stepConfig_apply_right_of_ne hxy, hy0] at hh0'; omega
            have hh0 : η h = 0 := by rwa [stepConfig_apply_of_ne hhx hhy] at hh0'
            have hhv : h ≠ v₀ := fun heq ↦ by rw [heq] at hh0; omega
            have h_in : h ∈ openFwdArc n v₀ x := by
              rcases mem_openFwdArc_or_swap (Ne.symm hvx) h with h1 | h2 | h3 | h4
              · exact False.elim (hhx h1)
              · have := hall h h2; omega
              · exact False.elim (hhv h3)
              · exact h4
            exact cutCoord_eq_add_of_mem_openFwdArc_local hvx h_in
          rw [hmap, momentInertia_map_add]
  have hymem : (cutCoord n x y : ℝ) ∈ holeMultisetAt x η := by
    rw [holeMultisetAt_def]
    exact Multiset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩, rfl⟩
  have hloss : holeMomentInertia η - holeMomentInertia (stepConfig η x y) ≤ (n : ℝ) ^ 2 := by
    rw [hI_eta, hI_eta', holeMultisetAt_stepConfig_of_hy_zero hx2 hy0]
    exact momentInertia_sub_erase_le hymem (holeMultisetAt_diam_le_n x η)
  rw [deltaZero_def]
  rw [hM_eq]
  linarith

/-- For every atom `(x, y)` with `2 ≤ η x`, `0 ≤ Δ_0(x, y)`. -/
theorem deltaZero_nonneg_of_two_le {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {x y : Fin n} (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hx2 : 2 ≤ η x) :
    0 ≤ deltaZero n η x y := by
  rcases Nat.eq_zero_or_pos (η y) with hy0 | hy1
  · have h := deltaZero_ge_of_high_to_hole hvalid hx hy hx2 hy0
    have hnn : (0 : ℝ) ≤ 127 * (n : ℝ) ^ 2 := by positivity
    linarith
  · have hvalid' := isValidPileState_step hvalid hx hy
    have hadj : (SimpleGraph.cycleGraph n).Adj x y := ((mem_minNeighbors _).mp hy).1
    have hxy : x ≠ y := (SimpleGraph.cycleGraph n).ne_of_adj hadj
    have hM_eq : holeCount (stepConfig η x y) = holeCount η :=
      holeCount_stepConfig_of_hy_pos hxy hx2 hy1
    have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
        (Finset.univ.filter fun z : Fin n ↦ η z = 0) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzy : z = y
      · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
      · by_cases hzx : z = x
        · subst hzx; rw [stepConfig_apply_left hxy]; omega
        · rw [stepConfig_apply_of_ne hzx hzy]
    have hy2' : 2 ≤ stepConfig η x y y := by
      rw [stepConfig_apply_right_of_ne hxy]; omega
    have hI_eq : holeMomentInertia (stepConfig η x y) = holeMomentInertia η := by
      rw [holeMomentInertia_eq_of_ge_two hvalid' hy2', holeMomentInertia_eq_of_ge_two hvalid hx2]
      have hm_eq : holeMultisetAt y (stepConfig η x y) = holeMultisetAt y η := by
        rw [holeMultisetAt_def, holeMultisetAt_def, hset]
      rw [hm_eq]
      exact momentInertia_holeMultisetAt_eq_of_adj hadj (by omega) hy1
    rw [deltaZero_def]
    rw [hM_eq, hI_eq]
    linarith

private lemma one_lt_of_one_lt_holeCount {n : ℕ} {η : Fin n → ℕ} (hM : 1 < holeCount η) :
    1 < n := by
  have hc : holeCount η ≤ n := by
    rw [holeCount_def]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  omega

private lemma abs_deltaZero_le_of_height_one {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    (hM : 1 < holeCount η) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hx1 : η x = 1) :
    |deltaZero n η x y| ≤ 2 * (n : ℝ) + 1 := by
  have hvalid' := isValidPileState_step hvalid hx hy
  have hadj : (SimpleGraph.cycleGraph n).Adj x y := ((mem_minNeighbors _).mp hy).1
  have hlt : η y < η x := (lt_of_mem_minNeighbors _ hx hy).1
  have hxy : x ≠ y := (lt_of_mem_minNeighbors _ hx hy).2
  have hy0 : η y = 0 := by omega
  have hex_v : ∃ v₀ : Fin n, 2 ≤ η v₀ := by
    by_contra hall
    push Not at hall
    have h0 : holeCount η = 0 := by
      rw [holeCount_eq_sum_sub_one ((isValidPileState_def n η).mp hvalid).1]
      exact Finset.sum_eq_zero fun v _ ↦ by have := hall v; omega
    omega
  obtain ⟨v₀, hv₀⟩ := hex_v
  have hvx : v₀ ≠ x := fun heq ↦ by rw [heq] at hv₀; omega
  have hvy : v₀ ≠ y := fun heq ↦ by rw [heq] at hv₀; omega
  have hv₀' : 2 ≤ stepConfig η x y v₀ := by rwa [stepConfig_apply_of_ne hvx hvy]
  have hM_eq : holeCount (stepConfig η x y) = holeCount η := by
    have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
        insert x ((Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; rw [stepConfig_apply_left hxy]; omega
      · by_cases hzy : z = y
        · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
        · rw [stepConfig_apply_of_ne hzx hzy]; tauto
    have hymem : y ∈ Finset.univ.filter fun z : Fin n ↦ η z = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩
    have hxnot : x ∉ (Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y := by
      simp [hx1]
    rw [holeCount_def, holeCount_def]
    rw [hset, Finset.card_insert_of_notMem hxnot]
    exact Finset.card_erase_add_one hymem
  have hI_eta : holeMomentInertia η = momentInertia (holeMultisetAt v₀ η) :=
    holeMomentInertia_eq_of_ge_two hvalid hv₀
  have hI_eta' : holeMomentInertia (stepConfig η x y) =
      momentInertia (holeMultisetAt v₀ (stepConfig η x y)) :=
    holeMomentInertia_eq_of_ge_two hvalid' hv₀'
  let rest := ((Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y).val.map
    fun z ↦ (cutCoord n v₀ z : ℝ)
  have hmult_eta : holeMultisetAt v₀ η = (cutCoord n v₀ y : ℝ) ::ₘ rest := by
    have hymem : y ∈ Finset.univ.filter fun z : Fin n ↦ η z = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩
    rw [holeMultisetAt_def]; dsimp only [rest]
    conv_lhs =>
      rw [← Finset.insert_erase hymem, Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
        Multiset.map_cons]
  have hmult_eta' : holeMultisetAt v₀ (stepConfig η x y) = (cutCoord n v₀ x : ℝ) ::ₘ rest := by
    have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
        insert x ((Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; rw [stepConfig_apply_left hxy]; omega
      · by_cases hzy : z = y
        · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
        · rw [stepConfig_apply_of_ne hzx hzy]; tauto
    have hxnot : x ∉ (Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y := by
      simp [hx1]
    rw [holeMultisetAt_def]; dsimp only [rest]
    rw [hset, ← Finset.cons_eq_insert _ _ hxnot, Finset.cons_val, Multiset.map_cons]
  have hstep_coord : (cutCoord n v₀ x : ℝ) = (cutCoord n v₀ y : ℝ) + 1 ∨
      (cutCoord n v₀ x : ℝ) = (cutCoord n v₀ y : ℝ) + (-1) := by
    have hn_gt1 : 1 < n := one_lt_of_one_lt_holeCount hM
    have : NeZero n := ⟨by omega⟩
    have hx_ne0 : (x - v₀).val ≠ 0 := by
      intro h0
      have hv : x = v₀ := by
        have hs : x - v₀ = 0 := Fin.ext h0
        calc x = (x - v₀) + v₀ := (sub_add_cancel x v₀).symm
          _ = 0 + v₀ := by rw [hs]
          _ = v₀ := zero_add v₀
      rw [hv] at hx1; omega
    have hy_ne0 : (y - v₀).val ≠ 0 := by
      intro h0
      have hv : y = v₀ := by
        have hs : y - v₀ = 0 := Fin.ext h0
        calc y = (y - v₀) + v₀ := (sub_add_cancel y v₀).symm
          _ = 0 + v₀ := by rw [hs]
          _ = v₀ := zero_add v₀
      rw [hv] at hy0; omega
    rcases SimpleGraph.cycleGraph_adj'.mp hadj with h1 | h2
    · left
      have hd : x - y = ⟨1, hn_gt1⟩ := Fin.ext h1
      have hsub_eq : x - v₀ = (y - v₀) + ⟨1, hn_gt1⟩ := by
        calc x - v₀ = (x - y) + (y - v₀) := (sub_add_sub_cancel x y v₀).symm
          _ = ⟨1, hn_gt1⟩ + (y - v₀) := by rw [hd]
          _ = (y - v₀) + ⟨1, hn_gt1⟩ := add_comm _ _
      have hy_lt : (y - v₀).val < n := (y - v₀).isLt
      have hval : (x - v₀).val = ((y - v₀).val + 1) % n := by rw [hsub_eq, Fin.val_add]
      have hlt_n : (y - v₀).val + 1 < n := by
        by_contra hge
        have heq_n : (y - v₀).val + 1 = n := by omega
        rw [heq_n, Nat.mod_self] at hval
        exact hx_ne0 hval
      have hnat : cutCoord n v₀ x = cutCoord n v₀ y + 1 := by
        rw [cutCoord_def, cutCoord_def, hval, Nat.mod_eq_of_lt hlt_n]
      exact_mod_cast hnat
    · right
      have hd : y - x = ⟨1, hn_gt1⟩ := Fin.ext h2
      have hsub_eq : y - v₀ = (x - v₀) + ⟨1, hn_gt1⟩ := by
        calc y - v₀ = (y - x) + (x - v₀) := (sub_add_sub_cancel y x v₀).symm
          _ = ⟨1, hn_gt1⟩ + (x - v₀) := by rw [hd]
          _ = (x - v₀) + ⟨1, hn_gt1⟩ := add_comm _ _
      have hx_lt : (x - v₀).val < n := (x - v₀).isLt
      have hval : (y - v₀).val = ((x - v₀).val + 1) % n := by rw [hsub_eq, Fin.val_add]
      have hlt_n : (x - v₀).val + 1 < n := by
        by_contra hge
        have heq_n : (x - v₀).val + 1 = n := by omega
        rw [heq_n, Nat.mod_self] at hval
        exact hy_ne0 hval
      have hnat : cutCoord n v₀ y = cutCoord n v₀ x + 1 := by
        rw [cutCoord_def, cutCoord_def, hval, Nat.mod_eq_of_lt hlt_n]
      have hcast : ((cutCoord n v₀ y : ℕ) : ℝ) = ((cutCoord n v₀ x + 1 : ℕ) : ℝ) :=
        Nat.cast_inj.mpr hnat
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith
  rw [deltaZero_def]
  rw [hM_eq, sub_self, mul_zero, sub_zero, hI_eta, hI_eta', hmult_eta, hmult_eta']
  have hdiam : ∀ a ∈ (cutCoord n v₀ y : ℝ) ::ₘ rest,
      ∀ b ∈ (cutCoord n v₀ y : ℝ) ::ₘ rest, |a - b| ≤ (n : ℝ) := by
    rw [← hmult_eta]
    exact holeMultisetAt_diam_le_n v₀ η
  rcases hstep_coord with hpos | hneg
  · rw [hpos]
    exact abs_momentInertia_sub_le_of_move_one (Or.inl rfl) hdiam
  · rw [hneg]
    exact abs_momentInertia_sub_le_of_move_one (Or.inr rfl) hdiam

private lemma cluster_endpoint_telescoping (Hset : Finset ℕ) (hH_ge : ∀ p ∈ Hset, 2 ≤ p) :
    let L := Hset.filter fun p ↦ p - 1 ∉ Hset
    let R := Hset.filter fun p ↦ p + 1 ∉ Hset
    L.card = R.card ∧
      ∑ r ∈ R, ((r : ℝ) + 1) - ∑ ℓ ∈ L, (ℓ : ℝ) = (Hset.card : ℝ) := by
  intro L R
  let Hpred := Hset.filter fun p ↦ p - 1 ∈ Hset
  let Hsucc := Hset.filter fun p ↦ p + 1 ∈ Hset
  have hbij : Hpred.card = Hsucc.card := by
    refine Finset.card_bij (fun p _ ↦ p - 1) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp2 := hH_ge p hp'.1
      simp only [Hsucc, Finset.mem_filter]
      refine ⟨hp'.2, ?_⟩
      have heq : p - 1 + 1 = p := by omega
      rw [heq]; exact hp'.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hH_ge p₁ (Finset.mem_filter.mp hp₁).1
      have h2 := hH_ge p₂ (Finset.mem_filter.mp hp₂).1
      omega
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      refine ⟨q + 1, Finset.mem_filter.mpr ⟨hq'.2, ?_⟩, by omega⟩
      have heq : q + 1 - 1 = q := by omega
      rw [heq]; exact hq'.1
  have hL_add : L.card + Hpred.card = Hset.card := by
    have hsum := Finset.sum_filter_add_sum_filter_not Hset (fun p ↦ p - 1 ∉ Hset) (fun _ ↦ (1 : ℕ))
    have hpred_eq : Hset.filter (fun p ↦ ¬ p - 1 ∉ Hset) = Hpred := by ext p; simp [Hpred]
    rw [hpred_eq] at hsum
    simpa [L] using hsum
  have hR_add : R.card + Hsucc.card = Hset.card := by
    have hsum := Finset.sum_filter_add_sum_filter_not Hset (fun p ↦ p + 1 ∉ Hset) (fun _ ↦ (1 : ℕ))
    have hsucc_eq : Hset.filter (fun p ↦ ¬ p + 1 ∉ Hset) = Hsucc := by ext p; simp [Hsucc]
    rw [hsucc_eq] at hsum
    simpa [R] using hsum
  refine ⟨by omega, ?_⟩
  have hsum_R : ∑ r ∈ R, ((r : ℝ) + 1) =
      (∑ p ∈ Hset, ((p : ℝ) + 1)) - ∑ p ∈ Hsucc, ((p : ℝ) + 1) := by
    have hpart := Finset.sum_filter_add_sum_filter_not Hset (fun p ↦ p + 1 ∉ Hset)
      (fun p ↦ (p : ℝ) + 1)
    have hsucc_eq : Hset.filter (fun p ↦ ¬ p + 1 ∉ Hset) = Hsucc := by
      ext p; simp [Hsucc]
    rw [hsucc_eq] at hpart
    linarith
  have hsum_L : ∑ ℓ ∈ L, (ℓ : ℝ) =
      (∑ p ∈ Hset, (p : ℝ)) - ∑ p ∈ Hpred, (p : ℝ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not Hset (fun p ↦ p - 1 ∉ Hset)
      (fun p ↦ (p : ℝ))
    have hpred_eq : Hset.filter (fun p ↦ ¬ p - 1 ∉ Hset) = Hpred := by
      ext p; simp [Hpred]
    rw [hpred_eq] at hpart
    linarith
  have hsum_bij : ∑ p ∈ Hpred, (p : ℝ) = ∑ q ∈ Hsucc, ((q : ℝ) + 1) := by
    refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp2 := hH_ge p hp'.1
      simp only [Hsucc, Finset.mem_filter]
      refine ⟨hp'.2, ?_⟩
      have heq : p - 1 + 1 = p := by omega
      rw [heq]; exact hp'.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hH_ge p₁ (Finset.mem_filter.mp hp₁).1
      have h2 := hH_ge p₂ (Finset.mem_filter.mp hp₂).1
      omega
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      refine ⟨q + 1, Finset.mem_filter.mpr ⟨hq'.2, ?_⟩, by omega⟩
      have heq : q + 1 - 1 = q := by omega
      rw [heq]; exact hq'.1
    · intro p hp
      have hp2 := hH_ge p (Finset.mem_filter.mp hp).1
      have hnat : p = (p - 1) + 1 := by omega
      have hcast : (p : ℝ) = (((p - 1) + 1 : ℕ) : ℝ) := Nat.cast_inj.mpr hnat
      rw [Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
  rw [hsum_R, hsum_L, hsum_bij]
  have hdiff : (∑ p ∈ Hset, ((p : ℝ) + 1)) - ∑ p ∈ Hset, (p : ℝ) = (Hset.card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    simp
  linarith

private lemma filter_pair_mem_both {a b : ℕ} {S : Finset ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    ({a, b} : Finset ℕ).filter (· ∈ S) = {a, b} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl, ha⟩
  · exact ⟨Or.inr rfl, hb⟩

private lemma filter_pair_mem_left {a b : ℕ} {S : Finset ℕ} (ha : a ∈ S) (hb : b ∉ S) :
    ({a, b} : Finset ℕ).filter (· ∈ S) = {a} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl, hr⟩
    · rfl
    · exact False.elim (hb hr)
  · rintro rfl
    exact ⟨Or.inl rfl, ha⟩

private lemma filter_pair_mem_right {a b : ℕ} {S : Finset ℕ} (ha : a ∉ S) (hb : b ∈ S) :
    ({a, b} : Finset ℕ).filter (· ∈ S) = {b} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl, hr⟩
    · exact False.elim (ha hr)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, hb⟩

private lemma filter_pair_mem_neither {a b : ℕ} {S : Finset ℕ} (ha : a ∉ S) (hb : b ∉ S) :
    ({a, b} : Finset ℕ).filter (· ∈ S) = ∅ := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  rintro (rfl | rfl)
  · exact ha
  · exact hb

private lemma deltaZero_weighted_sum_ge_no_high_hole {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η)
    (hno : ∀ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
      ∀ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x, η y = 0 → η x = 1) :
    (1 / 2 : ℝ) *
        ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η with η x = 1, (η x : ℝ) ≤
      ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
        ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
          ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
            deltaZero n η x y := by
  let Gc := SimpleGraph.cycleGraph n
  have hex_v : ∃ v₀ : Fin n, 2 ≤ η v₀ := by
    by_contra hall
    push Not at hall
    have h0 : holeCount η = 0 := by
      rw [holeCount_eq_sum_sub_one ((isValidPileState_def n η).mp hvalid).1]
      exact Finset.sum_eq_zero fun v _ ↦ by have := hall v; omega
    omega
  obtain ⟨v₀, hv₀⟩ := hex_v
  have hn_gt1 : 1 < n := one_lt_of_one_lt_holeCount hM
  have : NeZero n := ⟨by omega⟩
  have hn_pos : 0 < n := by omega
  let c : Fin n → ℕ := cutCoord n v₀
  have hc_inj : Function.Injective c := by
    intro a b hab
    dsimp only [c] at hab
    rw [cutCoord_def, cutCoord_def] at hab
    exact sub_left_inj.mp (Fin.ext hab)
  let pt : ∀ k < n, Fin n := fun k hk ↦ v₀ + ⟨k, hk⟩
  have hc_pt : ∀ k (hk : k < n), c (pt k hk) = k := by
    intro k hk
    dsimp only [c, pt]
    rw [cutCoord_def, add_sub_cancel_left]
  have hpt_c : ∀ v : Fin n, pt (c v) (cutCoord_lt n v₀ v) = v := fun v ↦
    hc_inj (hc_pt (c v) (cutCoord_lt n v₀ v))
  have hadj_pt : ∀ k (hk1 : k + 1 < n), Gc.Adj (pt k (by omega)) (pt (k + 1) hk1) := by
    intro k hk1
    rw [SimpleGraph.cycleGraph_adj']
    right
    have hstep : pt k (by omega) + ⟨1, hn_gt1⟩ = pt (k + 1) hk1 := by
      dsimp only [pt]
      rw [add_assoc]
      congr 1
      ext
      rw [Fin.val_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← hstep, add_sub_cancel_left]
  have hno_adj_hole : ∀ u h : Fin n, Gc.Adj u h → η h = 0 → η u ≤ 1 := by
    intro u h hadj hh0
    by_contra hge2
    have hu2 : 2 ≤ η u := by omega
    have huf : u ∈ freeVertices Gc η := (mem_freeVertices Gc).mpr ⟨h, hadj, by omega⟩
    obtain ⟨y, hy⟩ := minNeighbors_nonempty_of_mem_freeVertices Gc huf
    have hy_le : η y ≤ η h := ((mem_minNeighbors Gc).mp hy).2 h hadj
    have hy0 : η y = 0 := by omega
    have hu1 := hno u huf y hy hy0
    omega
  let holesFin : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ η v = 0
  let Hset : Finset ℕ := holesFin.image c
  have hHset_card : Hset.card = holeCount η := by
    rw [Finset.card_image_of_injective _ hc_inj]
    rfl
  have hHset_bounds : ∀ p ∈ Hset, 2 ≤ p ∧ p ≤ n - 2 := by
    intro p hp
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
    have hh0 : η h = 0 := (Finset.mem_filter.mp hh).2
    have hlt := cutCoord_lt n v₀ h
    have hne0 : c h ≠ 0 := by
      intro h0
      have hv : h = v₀ := hc_inj (h0.trans (cutCoord_self n v₀).symm)
      rw [hv] at hh0; omega
    have hne1 : c h ≠ 1 := by
      intro h1
      have h_eq : h = pt 1 hn_gt1 := hc_inj (h1.trans (hc_pt 1 hn_gt1).symm)
      have hv0_eq : v₀ = pt 0 hn_pos := hc_inj ((cutCoord_self n v₀).trans (hc_pt 0 hn_pos).symm)
      have hadj : Gc.Adj v₀ h := by rw [hv0_eq, h_eq]; exact hadj_pt 0 hn_gt1
      have := hno_adj_hole v₀ h hadj hh0
      omega
    have hnen1 : c h ≠ n - 1 := by
      intro hn1
      have h_eq : h = pt (n - 1) (by omega) :=
        hc_inj (hn1.trans (hc_pt (n - 1) (by omega)).symm)
      have hv0_eq : v₀ = pt 0 hn_pos := hc_inj ((cutCoord_self n v₀).trans (hc_pt 0 hn_pos).symm)
      have hadj : Gc.Adj (pt (n - 1) (by omega)) (pt 0 hn_pos) := by
        rw [SimpleGraph.cycleGraph_adj']
        right
        have hstep : pt (n - 1) (by omega) + ⟨1, hn_gt1⟩ = pt 0 hn_pos := by
          dsimp only [pt]
          rw [add_assoc]
          congr 1
          ext
          rw [Fin.val_add]
          simp only
          have hsum : n - 1 + 1 = n := by omega
          rw [hsum, Nat.mod_self]
        rw [← hstep, add_sub_cancel_left]
      have hadj' : Gc.Adj v₀ h := by rw [hv0_eq, h_eq]; exact hadj.symm
      have := hno_adj_hole v₀ h hadj' hh0
      omega
    have hlt' : c h < n := hlt
    omega
  have hmult_Hset : holeMultisetAt v₀ η = Hset.val.map Nat.cast := by
    rw [holeMultisetAt_def]; dsimp only [Hset, holesFin, c]
    rw [Finset.image_val_of_injOn (fun a _ b _ hab ↦ hc_inj hab), Multiset.map_map]
    rfl
  let μ := multisetMean (holeMultisetAt v₀ η)
  let M : ℝ := (holeCount η : ℝ)
  have hM_pos : 0 < M := by
    have : 0 < holeCount η := by omega
    exact Nat.cast_pos.mpr this
  let deltaMinus : ℕ → ℝ := fun p ↦ -2 * ((p : ℝ) - μ) + 1 - 1 / M
  let deltaPlus : ℕ → ℝ := fun p ↦ 2 * ((p : ℝ) - μ) + 1 - 1 / M
  have hstep_formula : ∀ {x y : Fin n},
      x ∈ freeVertices Gc η → y ∈ minNeighbors Gc η x → η x = 1 →
      (c x + 1 = c y ∧ deltaZero n η x y = deltaMinus (c y)) ∨
        (c y + 1 = c x ∧ deltaZero n η x y = deltaPlus (c y)) := by
    intro x y hx hy hx1
    have hvalid' := isValidPileState_step hvalid hx hy
    have hadj : Gc.Adj x y := ((mem_minNeighbors Gc).mp hy).1
    have hlt := (lt_of_mem_minNeighbors Gc hx hy).1
    have hxy := (lt_of_mem_minNeighbors Gc hx hy).2
    have hy0 : η y = 0 := by omega
    have hyp_mem : c y ∈ Hset :=
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩, rfl⟩
    have hyp_b := hHset_bounds (c y) hyp_mem
    have hvx : v₀ ≠ x := fun heq ↦ by rw [heq] at hv₀; omega
    have hvy : v₀ ≠ y := fun heq ↦ by rw [heq] at hv₀; omega
    have hv₀' : 2 ≤ stepConfig η x y v₀ := by rwa [stepConfig_apply_of_ne hvx hvy]
    have hM_eq : holeCount (stepConfig η x y) = holeCount η := by
      have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
          insert x ((Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx; rw [stepConfig_apply_left hxy]; omega
        · by_cases hzy : z = y
          · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
          · rw [stepConfig_apply_of_ne hzx hzy]; tauto
      have hymem : y ∈ Finset.univ.filter fun z : Fin n ↦ η z = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩
      have hxnot : x ∉ (Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y := by simp [hx1]
      rw [holeCount_def, holeCount_def]
      rw [hset, Finset.card_insert_of_notMem hxnot]
      exact Finset.card_erase_add_one hymem
    have hI_eta : holeMomentInertia η = momentInertia (holeMultisetAt v₀ η) :=
      holeMomentInertia_eq_of_ge_two hvalid hv₀
    have hI_eta' : holeMomentInertia (stepConfig η x y) =
        momentInertia (holeMultisetAt v₀ (stepConfig η x y)) :=
      holeMomentInertia_eq_of_ge_two hvalid' hv₀'
    let rest := ((Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y).val.map
      fun z ↦ (cutCoord n v₀ z : ℝ)
    have hmult_eta : holeMultisetAt v₀ η = (c y : ℝ) ::ₘ rest := by
      have hymem : y ∈ Finset.univ.filter fun z : Fin n ↦ η z = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩
      rw [holeMultisetAt_def]; dsimp only [rest, c]
      conv_lhs =>
        rw [← Finset.insert_erase hymem, Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
          Multiset.map_cons]
    have hmult_eta' : holeMultisetAt v₀ (stepConfig η x y) = (c x : ℝ) ::ₘ rest := by
      have hset : (Finset.univ.filter fun z : Fin n ↦ stepConfig η x y z = 0) =
          insert x ((Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx; rw [stepConfig_apply_left hxy]; omega
        · by_cases hzy : z = y
          · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
          · rw [stepConfig_apply_of_ne hzx hzy]; tauto
      have hxnot : x ∉ (Finset.univ.filter fun z : Fin n ↦ η z = 0).erase y := by simp [hx1]
      rw [holeMultisetAt_def]; dsimp only [rest, c]
      rw [hset, ← Finset.cons_eq_insert _ _ hxnot, Finset.cons_val, Multiset.map_cons]
    have hcard_rest : (rest.card : ℝ) + 1 = M := by
      have hcard : ((c y : ℝ) ::ₘ rest).card = holeCount η := by
        rw [← hmult_eta, card_holeMultisetAt]
      simp only [Multiset.card_cons] at hcard
      have hcast : ((rest.card + 1 : ℕ) : ℝ) = (holeCount η : ℝ) := Nat.cast_inj.mpr hcard
      rw [Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hadj_cases : c x + 1 = c y ∨ c y + 1 = c x := by
      have hy_pt : y = pt (c y) (cutCoord_lt n v₀ y) := (hpt_c y).symm
      rcases SimpleGraph.cycleGraph_adj'.mp hadj with h1 | h2
      · right
        have hstep : x = pt (c y + 1) (by omega) := by
          have hd : x - y = ⟨1, hn_gt1⟩ := Fin.ext h1
          have hx_eq : x = y + ⟨1, hn_gt1⟩ := (eq_add_of_sub_eq hd).trans (add_comm _ _)
          calc x = y + ⟨1, hn_gt1⟩ := hx_eq
            _ = pt (c y) (cutCoord_lt n v₀ y) + ⟨1, hn_gt1⟩ := by conv_lhs => rw [hy_pt]
            _ = pt (c y + 1) (by omega) := by
              dsimp only [pt]
              rw [add_assoc]
              congr 1
              ext
              rw [Fin.val_add]
              exact Nat.mod_eq_of_lt (by dsimp only; omega)
        rw [hstep, hc_pt]
      · left
        have hstep : x = pt (c y - 1) (by omega) := by
          have hd : y - x = ⟨1, hn_gt1⟩ := Fin.ext h2
          have hy_eq : y = x + ⟨1, hn_gt1⟩ := (eq_add_of_sub_eq hd).trans (add_comm _ _)
          have hpt_add : pt (c y - 1) (by omega) + ⟨1, hn_gt1⟩ = y := by
            conv_rhs => rw [hy_pt]
            dsimp only [pt]
            rw [add_assoc]
            congr 1
            ext
            rw [Fin.val_add]
            simp only
            have hsum : c y - 1 + 1 = c y := by omega
            rw [hsum, Nat.mod_eq_of_lt (by omega)]
          exact add_right_cancel (hy_eq.symm.trans hpt_add.symm)
        rw [hstep, hc_pt]
        omega
    rw [deltaZero_def]
    rw [hM_eq, sub_self, mul_zero, sub_zero, hI_eta, hI_eta', hmult_eta, hmult_eta']
    rcases hadj_cases with hleft | hright
    · left
      refine ⟨hleft, ?_⟩
      have hx_cast : (c x : ℝ) = (c y : ℝ) + (-1) := by
        have hcast : ((c x + 1 : ℕ) : ℝ) = (c y : ℝ) := Nat.cast_inj.mpr hleft
        rw [Nat.cast_add, Nat.cast_one] at hcast
        linarith
      rw [hx_cast, momentInertia_cons_add_sub, ← hmult_eta, hcard_rest]
      dsimp only [deltaMinus, μ]
      ring
    · right
      refine ⟨hright, ?_⟩
      have hx_cast : (c x : ℝ) = (c y : ℝ) + 1 := by
        have hcast : ((c y + 1 : ℕ) : ℝ) = (c x : ℝ) := Nat.cast_inj.mpr hright
        rw [Nat.cast_add, Nat.cast_one] at hcast
        linarith
      rw [hx_cast, momentInertia_cons_add_sub, ← hmult_eta, hcard_rest]
      dsimp only [deltaPlus, μ]
      ring
  let F1 := (freeVertices Gc η).filter fun x ↦ η x = 1
  let Q : Finset ℕ := Hset.biUnion fun p ↦ ({p - 1, p + 1} : Finset ℕ).filter (· ∉ Hset)
  have hF1_bij : ∀ x ∈ F1, c x ∈ Q := by
    intro x hx_mem
    have hx_f := (Finset.mem_filter.mp hx_mem).1
    have hx1 := (Finset.mem_filter.mp hx_mem).2
    obtain ⟨y, hy⟩ := minNeighbors_nonempty_of_mem_freeVertices Gc hx_f
    have hlt := (lt_of_mem_minNeighbors Gc hx_f hy).1
    have hy0 : η y = 0 := by omega
    have hyp : c y ∈ Hset :=
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩, rfl⟩
    have hxq : c x ∉ Hset := by
      intro hmem
      obtain ⟨z, hz, hzc⟩ := Finset.mem_image.mp hmem
      have hz0 : η z = 0 := (Finset.mem_filter.mp hz).2
      have hzx := hc_inj hzc
      rw [hzx] at hz0; omega
    simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨c y, hyp, ?_, hxq⟩
    rcases hstep_formula hx_f hy hx1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · left; omega
    · right; omega
  have hQ_bij : ∀ q ∈ Q, ∃ x ∈ F1, c x = q := by
    intro q hq
    simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hq
    obtain ⟨p, hp, hq_eq, hq_not⟩ := hq
    have hpb := hHset_bounds p hp
    have hq_lt : q < n := by omega
    obtain ⟨h, hh, hhc⟩ := Finset.mem_image.mp hp
    have hh0 : η h = 0 := (Finset.mem_filter.mp hh).2
    have hh_eq : h = pt p (by omega) := hc_inj (hhc.trans (hc_pt p (by omega)).symm)
    let x := pt q hq_lt
    have hadj : Gc.Adj x h := by
      rw [hh_eq]
      rcases hq_eq with rfl | rfl
      · have heq : p - 1 + 1 = p := by omega
        have hstep := hadj_pt (p - 1) (by omega)
        have hpt_eq : pt (p - 1 + 1) (by omega) = pt p (by omega) := by
          dsimp only [pt]; congr 1; ext; exact heq
        rwa [hpt_eq] at hstep
      · exact (hadj_pt p (by omega)).symm
    have hx_ne0 : η x ≠ 0 := by
      intro hx0
      apply hq_not
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩, ?_⟩
      exact hc_pt q hq_lt
    have hx_le1 : η x ≤ 1 := hno_adj_hole x h hadj hh0
    have hx1 : η x = 1 := by omega
    have hxf : x ∈ freeVertices Gc η := (mem_freeVertices Gc).mpr ⟨h, hadj, by omega⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxf, hx1⟩, hc_pt q hq_lt⟩
  have hQ_card : Q.card = F1.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ c x) hF1_bij (fun _ _ _ _ h ↦ hc_inj h) ?_
    intro q hq
    obtain ⟨x, hx, hc⟩ := hQ_bij q hq
    exact ⟨x, hx, hc⟩
  have hQ_term : ∀ q ∈ Q,
      (if q + 1 ∈ Hset then deltaMinus (q + 1) else 0) +
        (if q - 1 ∈ Hset then deltaPlus (q - 1) else 0) ≤
      ∑ x ∈ F1 with c x = q,
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
    intro q hq
    obtain ⟨x, hx_mem, hcx⟩ := hQ_bij q hq
    have hx_f := (Finset.mem_filter.mp hx_mem).1
    have hx1 := (Finset.mem_filter.mp hx_mem).2
    have hfilt : (F1.filter fun z ↦ c z = q) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hcz⟩ ↦ hc_inj (hcz.trans hcx.symm), ?_⟩
      rintro rfl
      exact ⟨hx_mem, hcx⟩
    rw [hfilt, Finset.sum_singleton]
    have hq_bounds : 1 ≤ q ∧ q ≤ n - 1 := by
      simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hq
      obtain ⟨p, hp, hq_eq, _⟩ := hq
      have hpb := hHset_bounds p hp
      omega
    have hM_img : (minNeighbors Gc η x).image c =
        ({q + 1, q - 1} : Finset ℕ).filter (· ∈ Hset) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hlt := (lt_of_mem_minNeighbors Gc hx_f hy).1
        have hy0 : η y = 0 := by omega
        have hy_mem : c y ∈ Hset :=
          Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩, rfl⟩
        rcases hstep_formula hx_f hy hx1 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact ⟨Or.inl (by omega), hy_mem⟩
        · exact ⟨Or.inr (by omega), hy_mem⟩
      · rintro ⟨hr_eq, hr_mem⟩
        obtain ⟨h, hh, hhc⟩ := Finset.mem_image.mp hr_mem
        have hh0 : η h = 0 := (Finset.mem_filter.mp hh).2
        have h_eq : h = pt r (by have := hHset_bounds r hr_mem; omega) :=
          hc_inj (hhc.trans (hc_pt r _).symm)
        have hx_eq : x = pt q (by omega) := hc_inj (hcx.trans (hc_pt q (by omega)).symm)
        have hadj : Gc.Adj x h := by
          rw [hx_eq, h_eq]
          rcases hr_eq with rfl | rfl
          · exact hadj_pt q (by have := hHset_bounds (q + 1) hr_mem; omega)
          · have heq : q - 1 + 1 = q := by omega
            have hstep := hadj_pt (q - 1) (by omega)
            have hpt_eq : pt (q - 1 + 1) (by omega) = pt q (by omega) := by
              dsimp only [pt]; congr 1; ext; exact heq
            rw [hpt_eq] at hstep
            exact hstep.symm
        refine ⟨h, (mem_minNeighbors Gc).mpr ⟨hadj, fun z _ ↦ by omega⟩, hhc⟩
    have hM_card : (minNeighbors Gc η x).card =
        (({q + 1, q - 1} : Finset ℕ).filter (· ∈ Hset)).card := by
      rw [← hM_img, Finset.card_image_of_injective _ hc_inj]
    have hne_pair : q + 1 ≠ q - 1 := by omega
    have hM_sum :
        (∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) =
        (1 / ((({q + 1, q - 1} : Finset ℕ).filter (· ∈ Hset)).card : ℝ)) *
          ((if q + 1 ∈ Hset then deltaMinus (q + 1) else 0) +
            (if q - 1 ∈ Hset then deltaPlus (q - 1) else 0)) := by
      rw [← Finset.mul_sum, hx1, Nat.cast_one, hM_card]
      refine congrArg ((1 / ((({q + 1, q - 1} : Finset ℕ).filter (· ∈ Hset)).card : ℝ)) * ·) ?_
      have hreidx :
          (∑ y ∈ minNeighbors Gc η x, deltaZero n η x y) =
            ∑ r ∈ ({q + 1, q - 1} : Finset ℕ).filter (· ∈ Hset),
              if r = q + 1 then deltaMinus (q + 1) else deltaPlus (q - 1) := by
        rw [← hM_img, Finset.sum_image (fun _ _ _ _ h ↦ hc_inj h)]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rcases hstep_formula hx_f hy hx1 with ⟨h1, hval⟩ | ⟨h2, hval⟩
        · have hcy : c y = q + 1 := by omega
          rw [hval, hcy, (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl))]
        · have hcy : c y = q - 1 := by omega
          have hne : c y ≠ q + 1 := by omega
          rw [hval, (ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)), hcy]
      rw [hreidx]
      by_cases h1 : q + 1 ∈ Hset <;> by_cases h2 : q - 1 ∈ Hset
      · rw [filter_pair_mem_both h1 h2, Finset.sum_pair hne_pair,
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)),
          (ite_eq_right_iff.mpr fun h ↦ False.elim (hne_pair.symm h)),
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)),
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h h2))]
      · rw [filter_pair_mem_left h1 h2, Finset.sum_singleton,
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)),
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)),
          (ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)), add_zero]
      · rw [filter_pair_mem_right h1 h2, Finset.sum_singleton,
          (ite_eq_right_iff.mpr fun h ↦ False.elim (hne_pair.symm h)),
          (ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)),
          (ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)), zero_add]
      · rw [filter_pair_mem_neither h1 h2, Finset.sum_empty,
          (ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)),
          (ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h)), add_zero]
    rw [hM_sum]
    by_cases h1 : q + 1 ∈ Hset <;> by_cases h2 : q - 1 ∈ Hset
    · rw [filter_pair_mem_both h1 h2, Finset.card_pair hne_pair,
        (ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)),
        (ite_eq_left_iff.mpr fun h ↦ False.elim (h h2))]
      have hneg_sum : deltaMinus (q + 1) + deltaPlus (q - 1) ≤ 0 := by
        dsimp only [deltaMinus, deltaPlus]
        have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
        have hq2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub hq_bounds.1, Nat.cast_one]
        rw [hq1, hq2]
        have hinv : 0 ≤ 1 / M := by positivity
        linarith
      norm_num at *
      linarith
    · rw [filter_pair_mem_left h1 h2, Finset.card_singleton]; simp
    · rw [filter_pair_mem_right h1 h2, Finset.card_singleton]; simp
    · exfalso
      simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hq
      obtain ⟨p, hp, hq_eq, _⟩ := hq
      have hpb := hHset_bounds p hp
      rcases hq_eq with rfl | rfl
      · have heq : p - 1 + 1 = p := by omega
        rw [heq] at h1
        exact h1 hp
      · have heq : p + 1 - 1 = p := by omega
        rw [heq] at h2
        exact h2 hp
  let L := Hset.filter fun p ↦ p - 1 ∉ Hset
  let R := Hset.filter fun p ↦ p + 1 ∉ Hset
  have hQ_sum_ge :
      (∑ ℓ ∈ L, deltaMinus ℓ) + ∑ r ∈ R, deltaPlus r ≤
        ∑ q ∈ Q,
          ((if q + 1 ∈ Hset then deltaMinus (q + 1) else 0) +
            (if q - 1 ∈ Hset then deltaPlus (q - 1) else 0)) := by
    rw [Finset.sum_add_distrib]
    have hL_eq : ∑ ℓ ∈ L, deltaMinus ℓ =
        ∑ q ∈ Q, (if q + 1 ∈ Hset then deltaMinus (q + 1) else 0) := by
      have hfilter : Q.filter (fun q ↦ q + 1 ∈ Hset) = L.image (fun ℓ ↦ ℓ - 1) := by
        ext q
        simp only [Q, L, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, hq_eq, hq_not⟩, hq1⟩
          refine ⟨q + 1, ⟨hq1, ?_⟩, by omega⟩
          have heq : q + 1 - 1 = q := by omega
          rwa [heq]
        · rintro ⟨ℓ, ⟨hℓ, hℓ_not⟩, rfl⟩
          have hℓb := hHset_bounds ℓ hℓ
          have heq : ℓ - 1 + 1 = ℓ := by omega
          rw [heq]
          exact ⟨⟨ℓ, hℓ, Or.inl rfl, hℓ_not⟩, hℓ⟩
      rw [← Finset.sum_filter, hfilter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓb := hHset_bounds ℓ (Finset.mem_filter.mp hℓ).1
        have heq : ℓ - 1 + 1 = ℓ := by omega
        rw [heq]
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
        dsimp only at heq
        have h1 := hHset_bounds ℓ₁ (Finset.mem_filter.mp hℓ₁).1
        have h2 := hHset_bounds ℓ₂ (Finset.mem_filter.mp hℓ₂).1
        omega
    have hR_eq : ∑ r ∈ R, deltaPlus r =
        ∑ q ∈ Q, (if q - 1 ∈ Hset then deltaPlus (q - 1) else 0) := by
      have hfilter : Q.filter (fun q ↦ q - 1 ∈ Hset) = R.image (fun r ↦ r + 1) := by
        ext q
        simp only [Q, R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, hq_eq, hq_not⟩, hq1⟩
          have hpb := hHset_bounds p hp
          have hq1_eq : q - 1 + 1 = q := by omega
          refine ⟨q - 1, ⟨hq1, ?_⟩, hq1_eq⟩
          rwa [hq1_eq]
        · rintro ⟨r, ⟨hr, hr_not⟩, rfl⟩
          have heq : r + 1 - 1 = r := by omega
          rw [heq]
          exact ⟨⟨r, hr, Or.inr rfl, hr_not⟩, hr⟩
      rw [← Finset.sum_filter, hfilter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have heq : r + 1 - 1 = r := by omega
        rw [heq]
      · intro r₁ _ r₂ _ heq
        dsimp only at heq
        omega
    rw [hL_eq, hR_eq]
  obtain ⟨hLR_card, hLR_tele⟩ :=
    cluster_endpoint_telescoping Hset (fun p hp ↦ (hHset_bounds p hp).1)
  have hk_le_M : (L.card : ℝ) ≤ M := by
    have hk : L.card ≤ Hset.card := Finset.card_filter_le _ _
    rw [hHset_card] at hk
    exact Nat.cast_le.mpr hk
  have hQ_le_2M : (Q.card : ℝ) ≤ 2 * M := by
    have hsub : Q ⊆ L.image (fun ℓ ↦ ℓ - 1) ∪ R.image (fun r ↦ r + 1) := by
      intro q hq
      simp only [Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hq
      obtain ⟨p, hp, hq_eq, hq_not⟩ := hq
      simp only [Finset.mem_union, Finset.mem_image, L, R, Finset.mem_filter]
      rcases hq_eq with rfl | rfl
      · left; exact ⟨p, ⟨hp, hq_not⟩, rfl⟩
      · right; exact ⟨p, ⟨hp, hq_not⟩, rfl⟩
    have hcard_le : Q.card ≤ L.card + R.card := by
      calc Q.card ≤ (L.image (fun ℓ ↦ ℓ - 1) ∪ R.image (fun r ↦ r + 1)).card :=
            Finset.card_le_card hsub
        _ ≤ (L.image (fun ℓ ↦ ℓ - 1)).card + (R.image (fun r ↦ r + 1)).card :=
            Finset.card_union_le _ _
        _ ≤ L.card + R.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hcast : (Q.card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hcard_le
    have hLR_cast : (L.card : ℝ) = (R.card : ℝ) := Nat.cast_inj.mpr hLR_card
    linarith
  have hLR_eval : (∑ ℓ ∈ L, deltaMinus ℓ) + ∑ r ∈ R, deltaPlus r =
      2 * M - 2 * (L.card : ℝ) / M := by
    have hL_sum : ∑ ℓ ∈ L, deltaMinus ℓ =
        -2 * ∑ ℓ ∈ L, (ℓ : ℝ) + (L.card : ℝ) * (2 * μ + 1 - 1 / M) := by
      dsimp only [deltaMinus]
      have hpt : ∀ ℓ ∈ L, -2 * ((ℓ : ℝ) - μ) + 1 - 1 / M =
          (-2) * (ℓ : ℝ) + (2 * μ + 1 - 1 / M) := fun ℓ _ ↦ by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    have hR_sum : ∑ r ∈ R, deltaPlus r =
        2 * ∑ r ∈ R, ((r : ℝ) + 1) + (R.card : ℝ) * (-2 * μ - 1 - 1 / M) := by
      dsimp only [deltaPlus]
      have hpt : ∀ r ∈ R, 2 * ((r : ℝ) - μ) + 1 - 1 / M =
          2 * ((r : ℝ) + 1) + (-2 * μ - 1 - 1 / M) := fun r _ ↦ by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    have hLR_cast : (L.card : ℝ) = (R.card : ℝ) := Nat.cast_inj.mpr hLR_card
    have hH_cast : (Hset.card : ℝ) = M := Nat.cast_inj.mpr hHset_card
    rw [hL_sum, hR_sum, ← hLR_cast]
    have hdiff : ∑ r ∈ R, ((r : ℝ) + 1) - ∑ ℓ ∈ L, (ℓ : ℝ) = M := by
      rw [hLR_tele, hH_cast]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    calc -2 * ∑ ℓ ∈ L, (ℓ : ℝ) + (L.card : ℝ) * (2 * μ + 1 - 1 / M) +
          (2 * ∑ r ∈ R, ((r : ℝ) + 1) + (L.card : ℝ) * (-2 * μ - 1 - 1 / M))
        = 2 * (∑ r ∈ R, ((r : ℝ) + 1) - ∑ ℓ ∈ L, (ℓ : ℝ)) - 2 * (L.card : ℝ) * (1 / M) := by
          ring
      _ = 2 * M - 2 * (L.card : ℝ) / M := by rw [hdiff]; ring
  have hM_ge2 : (2 : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast (show 2 ≤ holeCount η from hM)
  have hdiv_le : 2 * (L.card : ℝ) / M ≤ 2 := by
    rw [div_le_iff₀ hM_pos]
    linarith
  have hF1_sum : (∑ x ∈ F1, (η x : ℝ)) = (Q.card : ℝ) := by
    have h1 : ∑ x ∈ F1, (η x : ℝ) = ∑ _x ∈ F1, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2, Nat.cast_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, ← hQ_card]
  have hpart_free :
      (∑ x ∈ freeVertices Gc η,
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) =
      (∑ x ∈ F1,
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) +
      ∑ x ∈ (freeVertices Gc η).filter (fun x ↦ ¬ η x = 1),
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y :=
    (Finset.sum_filter_add_sum_filter_not (freeVertices Gc η) (fun x ↦ η x = 1) _).symm
  have hF2_nn : 0 ≤ ∑ x ∈ (freeVertices Gc η).filter (fun x ↦ ¬ η x = 1),
      ∑ y ∈ minNeighbors Gc η x,
        ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
    refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦ ?_
    have hxf := (Finset.mem_filter.mp hx).1
    have hxne1 := (Finset.mem_filter.mp hx).2
    have hxpos := pos_of_mem_freeVertices Gc hxf
    have hx2 : 2 ≤ η x := by omega
    exact mul_nonneg (by positivity) (deltaZero_nonneg_of_two_le hvalid hxf hy hx2)
  have hF1_group :
      (∑ x ∈ F1,
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) =
      ∑ q ∈ Q, ∑ x ∈ F1 with c x = q,
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hF1_bij _
  have hQ_total : (∑ ℓ ∈ L, deltaMinus ℓ) + ∑ r ∈ R, deltaPlus r ≤
      ∑ x ∈ F1,
        ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
    rw [hF1_group]
    exact le_trans hQ_sum_ge (Finset.sum_le_sum hQ_term)
  have h_goal_lhs :
      (1 / 2 : ℝ) * ∑ x ∈ freeVertices Gc η with η x = 1, (η x : ℝ) =
        (1 / 2 : ℝ) * (Q.card : ℝ) := by
    dsimp only [F1] at hF1_sum
    rw [hF1_sum]
  rw [h_goal_lhs, hpart_free]
  linarith

/-- Hole-coordinate accounting (`\label{lem:drift}`, lines 394–438): for any valid configuration
`η` with `1 < holeCount η`, the weighted sum of `Δ_0(x, y)` over all transition atoms is at least
`(1 / 2)` times the total weight of height-one free vertices. -/
theorem deltaZero_weighted_sum_ge {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) :
    (1 / 2 : ℝ) *
        ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η with η x = 1, (η x : ℝ) ≤
      ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
        ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
          ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
            deltaZero n η x y := by
  classical
  let Gc := SimpleGraph.cycleGraph n
  by_cases hex_hh : ∃ x ∈ freeVertices Gc η, ∃ y ∈ minNeighbors Gc η x, 2 ≤ η x ∧ η y = 0
  · obtain ⟨x₀, hx₀, y₀, hy₀, hx₀2, hy₀0⟩ := hex_hh
    have hn_gt1 : 1 < n := one_lt_of_one_lt_holeCount hM
    have : NeZero n := ⟨by omega⟩
    have hcard_le2 : ((minNeighbors Gc η x₀).card : ℝ) ≤ 2 := by
      have hsub : minNeighbors Gc η x₀ ⊆ {x₀ + ⟨1, hn_gt1⟩, x₀ - ⟨1, hn_gt1⟩} := by
        intro y hy
        have hadj : Gc.Adj x₀ y := ((mem_minNeighbors Gc).mp hy).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases SimpleGraph.cycleGraph_adj'.mp hadj with h1 | h2
        · right
          have hd : x₀ - y = ⟨1, hn_gt1⟩ := Fin.ext h1
          calc y = x₀ - (x₀ - y) := (sub_sub_cancel x₀ y).symm
            _ = x₀ - ⟨1, hn_gt1⟩ := by rw [hd]
        · left
          exact (eq_add_of_sub_eq (Fin.ext h2)).trans (add_comm _ _)
      have hpair : ({x₀ + ⟨1, hn_gt1⟩, x₀ - ⟨1, hn_gt1⟩} : Finset (Fin n)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      exact Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub) hpair)
    have hcard_pos : (0 : ℝ) < ((minNeighbors Gc η x₀).card : ℝ) :=
      Nat.cast_pos.mpr (minNeighbors_nonempty_of_mem_freeVertices Gc hx₀).card_pos
    have hx₀_real : (2 : ℝ) ≤ (η x₀ : ℝ) := by exact_mod_cast hx₀2
    have hw_ge1 : (1 : ℝ) ≤ (η x₀ : ℝ) / ((minNeighbors Gc η x₀).card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]
      linarith
    have hdz0 : 127 * (n : ℝ) ^ 2 ≤ deltaZero n η x₀ y₀ :=
      deltaZero_ge_of_high_to_hole hvalid hx₀ hy₀ hx₀2 hy₀0
    have hnn_n2 : (0 : ℝ) ≤ 127 * (n : ℝ) ^ 2 := by positivity
    have hatom_ge : 127 * (n : ℝ) ^ 2 ≤
        ((η x₀ : ℝ) / ((minNeighbors Gc η x₀).card : ℝ)) * deltaZero n η x₀ y₀ := by
      calc 127 * (n : ℝ) ^ 2
          = 1 * (127 * (n : ℝ) ^ 2) := by ring
        _ ≤ ((η x₀ : ℝ) / ((minNeighbors Gc η x₀).card : ℝ)) * deltaZero n η x₀ y₀ := by
            nlinarith
    let F2 := (freeVertices Gc η).filter fun x ↦ 2 ≤ η x
    let F1 := (freeVertices Gc η).filter fun x ↦ ¬ 2 ≤ η x
    have hx₀_F2 : x₀ ∈ F2 := Finset.mem_filter.mpr ⟨hx₀, hx₀2⟩
    have hpart :
        (∑ x ∈ freeVertices Gc η,
          ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) =
        (∑ x ∈ F2,
          ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) +
        ∑ x ∈ F1,
          ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y :=
      (Finset.sum_filter_add_sum_filter_not (freeVertices Gc η) (fun x ↦ 2 ≤ η x) _).symm
    have hF2_ge : 127 * (n : ℝ) ^ 2 ≤
        ∑ x ∈ F2,
          ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
      have houter :
          (∑ y ∈ minNeighbors Gc η x₀,
            ((η x₀ : ℝ) / ((minNeighbors Gc η x₀).card : ℝ)) * deltaZero n η x₀ y) ≤
          ∑ x ∈ F2,
            ∑ y ∈ minNeighbors Gc η x,
              ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y :=
        Finset.single_le_sum
          (f := fun x ↦ ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y)
          (fun x hx ↦ Finset.sum_nonneg fun y hy ↦
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (deltaZero_nonneg_of_two_le hvalid (Finset.mem_filter.mp hx).1 hy
                (Finset.mem_filter.mp hx).2)) hx₀_F2
      have hinner :
          ((η x₀ : ℝ) / ((minNeighbors Gc η x₀).card : ℝ)) * deltaZero n η x₀ y₀ ≤
          ∑ y ∈ minNeighbors Gc η x₀,
            ((η x₀ : ℝ) / ((minNeighbors Gc η x₀).card : ℝ)) * deltaZero n η x₀ y :=
        Finset.single_le_sum (fun y hy ↦
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (deltaZero_nonneg_of_two_le hvalid hx₀ hy hx₀2)) hy₀
      linarith
    have hF1_ge : -(n : ℝ) * (2 * (n : ℝ) + 1) ≤
        ∑ x ∈ F1,
          ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
      have hpt : ∀ x ∈ F1,
          -(2 * (n : ℝ) + 1) ≤
            ∑ y ∈ minNeighbors Gc η x,
              ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
        intro x hx
        have hxf := (Finset.mem_filter.mp hx).1
        have hxnot2 := (Finset.mem_filter.mp hx).2
        have hxpos := pos_of_mem_freeVertices Gc hxf
        have hx1 : η x = 1 := by omega
        have hcard_ne : ((minNeighbors Gc η x).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (minNeighbors_nonempty_of_mem_freeVertices Gc hxf).card_pos.ne'
        have hsum_y :
            (∑ y ∈ minNeighbors Gc η x,
              ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y) ≥
            ∑ y ∈ minNeighbors Gc η x,
              ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * (-(2 * (n : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have habs := abs_deltaZero_le_of_height_one hvalid hM hxf hy hx1
          have hlo : -(2 * (n : ℝ) + 1) ≤ deltaZero n η x y := (abs_le.mp habs).1
          exact mul_le_mul_of_nonneg_left hlo (by positivity)
        have hconst :
            (∑ _y ∈ minNeighbors Gc η x,
              ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * (-(2 * (n : ℝ) + 1))) =
            -(2 * (n : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hx1, Nat.cast_one]
          field_simp [hcard_ne]
        linarith
      have hF1_card : (F1.card : ℝ) ≤ (n : ℝ) := by
        have hc : F1.card ≤ n := le_trans (Finset.card_le_univ F1) (by simp)
        exact Nat.cast_le.mpr hc
      calc -(n : ℝ) * (2 * (n : ℝ) + 1)
          ≤ -(F1.card : ℝ) * (2 * (n : ℝ) + 1) := by nlinarith
        _ = ∑ _x ∈ F1, -(2 * (n : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ x ∈ F1,
              ∑ y ∈ minNeighbors Gc η x,
                ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y :=
            Finset.sum_le_sum hpt
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
      have hc : holeCount η ≤ n := by
        rw [holeCount_def]
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      have hn2 : 2 ≤ n := by omega
      exact_mod_cast hn2
    have h_rhs_le_n :
        (1 / 2 : ℝ) * ∑ x ∈ freeVertices Gc η with η x = 1, (η x : ℝ) ≤ (n : ℝ) := by
      have hsub : (freeVertices Gc η).filter (fun x ↦ η x = 1) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le : ∑ x ∈ freeVertices Gc η with η x = 1, (η x : ℝ) ≤ ∑ x : Fin n, (η x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
      have htot : ∑ x : Fin n, (η x : ℝ) = (n : ℝ) := by
        have hnat : ∑ x : Fin n, η x = n := ((isValidPileState_def n η).mp hvalid).1
        exact_mod_cast hnat
      linarith
    rw [hpart]
    nlinarith
  · push Not at hex_hh
    refine deltaZero_weighted_sum_ge_no_high_hole hvalid hM fun x hx y hy hy0 ↦ ?_
    have hxpos := pos_of_mem_freeVertices Gc hx
    have hnot2 : ¬ 2 ≤ η x := fun hx2 ↦ hex_hh x hx y hy hx2 hy0
    omega

end HoleCoordinateAccounting

end Papers.arxiv_2606_08581
