module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_06029.TransportLemmas
public import PaperLib.Combinatorics.GraphCurvature.WeightedForman

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Hypergraph Idleness Structure and High-Idleness Linearity

Piecewise-affine `3`-piece structure and `[1 / 2, 1]` linearity of the idleness function
`α ↦ κ_α(x, y)` on locally finite loopless hypergraphs for arbitrary neighbor-supported lazy
random walks (including the equal-edges, equal-nodes, and weighted-edges walks), together with
the limit-free Lin--Lu--Yau formulas `κ_LLY(x, y) = κ_α(x, y) / (1 - α)` (`α ∈ [1 / 2, 1)`) and
`κ_LLY(x, y) = 2 * κ_{1 / 2}(x, y)`.

## Main declarations

- `Papers.arxiv_2608_06029.optimalPotential_sub_eq_one_of_half_lt`: for `1 / 2 < α < 1`, every
  optimal Kantorovich potential satisfies `f x - f y = 1`.
- `Papers.arxiv_2608_06029.isPiecewiseAffineOnIcc_three_wassersteinDist1_lazyWalkMeasure`,
  `Papers.arxiv_2608_06029.isPiecewiseAffineOnIcc_three_walkOllivierRicci`,
  `Papers.arxiv_2608_06029.isAffineOn_Icc_half_one_walkOllivierRicci`,
  `Papers.arxiv_2608_06029.walkLinLuYau_eq_div_one_sub`,
  `Papers.arxiv_2608_06029.walkLinLuYau_eq_two_mul_half`: idleness structure and limit-free
  formulas for general neighbor-supported lazy random walks.
- `Papers.arxiv_2608_06029.isPiecewiseAffineOnIcc_three_ollivierRicci`,
  `Papers.arxiv_2608_06029.isAffineOn_Icc_half_one_ollivierRicci`,
  `Papers.arxiv_2608_06029.linLuYauCurvature_eq_div_one_sub`,
  `Papers.arxiv_2608_06029.linLuYauCurvature_eq_two_mul_half`: idleness structure and
  limit-free formulas for the equal-edges walk `ollivierRicci` and `linLuYauCurvature`.

## Source correspondence

- `\\label{thm:idleness-main}`, `\\label{eq:limit-free-intro}`, `\\label{eq:half-to-lly}`:
  `isPiecewiseAffineOnIcc_three_ollivierRicci`, `isAffineOn_Icc_half_one_ollivierRicci`,
  `linLuYauCurvature_eq_div_one_sub`, `linLuYauCurvature_eq_two_mul_half`.
- `\\label{subsec:other-walks}` (idleness structure):
  `isPiecewiseAffineOnIcc_three_walkOllivierRicci`,
  `isAffineOn_Icc_half_one_walkOllivierRicci`, `walkLinLuYau_eq_div_one_sub`,
  `walkLinLuYau_eq_two_mul_half`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Hypergraph ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2608_06029

section PiecewiseLinearHelper

private lemma isAffineOn_max_two_ordered {m₁ c₁ m₂ c₂ : ℝ} (hslope : m₁ ≤ m₂)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ t ∈ Set.Icc a b,
      IsAffineOn (Set.Icc a t) (fun α ↦ max (m₁ * α + c₁) (m₂ * α + c₂)) ∧
      IsAffineOn (Set.Icc t b) (fun α ↦ max (m₁ * α + c₁) (m₂ * α + c₂)) := by
  by_cases heq : m₁ = m₂
  · subst heq
    refine ⟨a, ⟨le_rfl, hab⟩, ?_, ?_⟩
    · refine ⟨m₁, max c₁ c₂, fun α hα ↦ ?_⟩
      obtain rfl : α = a := le_antisymm hα.2 hα.1
      dsimp only
      rcases le_total c₁ c₂ with hc | hc
      · rw [max_eq_right (by linarith : m₁ * α + c₁ ≤ m₁ * α + c₂), max_eq_right hc]
      · rw [max_eq_left (by linarith : m₁ * α + c₂ ≤ m₁ * α + c₁), max_eq_left hc]
    · refine ⟨m₁, max c₁ c₂, fun α _ ↦ ?_⟩
      dsimp only
      rcases le_total c₁ c₂ with hc | hc
      · rw [max_eq_right (by linarith : m₁ * α + c₁ ≤ m₁ * α + c₂), max_eq_right hc]
      · rw [max_eq_left (by linarith : m₁ * α + c₂ ≤ m₁ * α + c₁), max_eq_left hc]
  · have hpos : 0 < m₂ - m₁ := sub_pos.mpr (lt_of_le_of_ne hslope heq)
    let x₀ : ℝ := (c₁ - c₂) / (m₂ - m₁)
    let t : ℝ := max a (min b x₀)
    have ht_mem : t ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hmul_le : ∀ α : ℝ, α ≤ x₀ → m₂ * α + c₂ ≤ m₁ * α + c₁ := fun α hα ↦ by
      have h1 : (m₂ - m₁) * α ≤ (m₂ - m₁) * x₀ := mul_le_mul_of_nonneg_left hα hpos.le
      have h2 : (m₂ - m₁) * x₀ = c₁ - c₂ := by dsimp only [x₀]; field_simp [hpos.ne']
      linarith
    have hle_mul : ∀ α : ℝ, x₀ ≤ α → m₁ * α + c₁ ≤ m₂ * α + c₂ := fun α hα ↦ by
      have h1 : (m₂ - m₁) * x₀ ≤ (m₂ - m₁) * α := mul_le_mul_of_nonneg_left hα hpos.le
      have h2 : (m₂ - m₁) * x₀ = c₁ - c₂ := by dsimp only [x₀]; field_simp [hpos.ne']
      linarith
    refine ⟨t, ht_mem, ?_, ?_⟩
    · rcases le_or_gt a x₀ with hax₀ | hx₀a
      · have htb : t ≤ x₀ := max_le hax₀ (min_le_right _ _)
        refine ⟨m₁, c₁, fun α hα ↦ ?_⟩
        exact max_eq_left (hmul_le α (hα.2.trans htb))
      · have hta : t = a := max_eq_left ((min_le_right _ _).trans hx₀a.le)
        refine ⟨m₂, c₂, fun α hα ↦ ?_⟩
        obtain rfl : α = a := le_antisymm (hα.2.trans_eq hta) hα.1
        exact max_eq_right (hle_mul α hx₀a.le)
    · rcases le_or_gt x₀ b with hx₀b | hbx₀
      · have hxt : x₀ ≤ t := le_max_of_le_right (le_min hx₀b le_rfl)
        refine ⟨m₂, c₂, fun α hα ↦ ?_⟩
        exact max_eq_right (hle_mul α (hxt.trans hα.1))
      · have htb : t = b := by
          dsimp only [t]; rw [min_eq_left hbx₀.le, max_eq_right hab]
        refine ⟨m₁, c₁, fun α hα ↦ ?_⟩
        obtain rfl : α = b := le_antisymm hα.2 (htb ▸ hα.1)
        exact max_eq_left (hmul_le α hbx₀.le)

private lemma isPiecewiseAffineOnIcc_three_of_max_three {m c : Fin 3 → ℝ} {W : ℝ → ℝ}
    (hW : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      W α = max (m 2 * α + c 2) (max (m 1 * α + c 1) (m 0 * α + c 0)))
    (hm21 : m 2 ≤ m 1) (hm10 : m 1 ≤ m 0) :
    IsPiecewiseAffineOnIcc 3 0 1 W := by
  let L : Fin 3 → ℝ → ℝ := fun i α ↦ m i * α + c i
  let g10 : ℝ → ℝ := fun α ↦ max (L 1 α) (L 0 α)
  obtain ⟨u, hu, huL, huR⟩ := isAffineOn_max_two_ordered hm10 (zero_le_one (α := ℝ))
  change IsAffineOn (Set.Icc 0 u) g10 at huL
  change IsAffineOn (Set.Icc u 1) g10 at huR
  obtain ⟨mL, cL, hmL⟩ := huL
  obtain ⟨mR, cR, hmR⟩ := huR
  have hg10_diff_L : ∀ x y : ℝ, x ∈ Set.Icc 0 u → y ∈ Set.Icc 0 u → x < y →
      g10 y - g10 x ≤ m 0 * (y - x) := fun x y hx hy hxy ↦ by
    have heq : (g10 y - g10 x) = mL * (y - x) := by rw [hmL y hy, hmL x hx]; ring
    have hupper : g10 y - g10 x ≤ m 0 * (y - x) := by
      dsimp only [g10]
      rcases le_total (L 1 y) (L 0 y) with h10y | h10y
      · rw [max_eq_right h10y]
        have hx0 : L 0 x ≤ g10 x := le_max_right _ _
        dsimp only [L] at hx0 ⊢; linarith
      · rw [max_eq_left h10y]
        have hx1 : L 1 x ≤ g10 x := le_max_left _ _
        have hstep : L 1 y - L 1 x = m 1 * (y - x) := by dsimp only [L]; ring
        have hmul : m 1 * (y - x) ≤ m 0 * (y - x) :=
          mul_le_mul_of_nonneg_right hm10 (sub_nonneg.mpr hxy.le)
        linarith
    exact hupper
  have hm2L_or_empty : u = 0 ∨ m 2 ≤ mL := by
    rcases eq_or_lt_of_le hu.1 with rfl | hupos
    · exact Or.inl rfl
    · refine Or.inr ?_
      have h0L : 0 ∈ Set.Icc 0 u := ⟨le_rfl, hupos.le⟩
      have huL' : u ∈ Set.Icc 0 u := ⟨hupos.le, le_rfl⟩
      have hge1 : m 1 * u ≤ mL * u := by
        have h1 : L 1 u ≤ g10 u := le_max_left _ _
        have h2 : L 1 0 ≤ g10 0 := le_max_left _ _
        have h10 : g10 u - g10 0 = mL * u := by rw [hmL u huL', hmL 0 h0L]; ring
        have h01 : L 0 0 ≤ g10 0 := le_max_right _ _
        rcases le_total (L 1 0) (L 0 0) with hc | hc
        · -- Actually wait: we only need m 2 ≤ mL, which holds if g10 has slope ≥ m 1 on [0,u]!
          -- Since g10 is max of L 1 and L 0, for any x < y in [0,u], g10 y - g10 x ≥ m 1 * (y - x)!
          have hlower : m 1 * u ≤ g10 u - g10 0 := by
            have hy1 : L 1 u ≤ g10 u := le_max_left _ _
            have hy0 : L 0 u ≤ g10 u := le_max_right _ _
            rcases le_total (L 1 0) (L 0 0) with h0 | h0
            · dsimp only [g10]; rw [max_eq_right h0]
              have hstep : L 0 u - L 0 0 = m 0 * u := by dsimp only [L]; ring
              nlinarith
            · dsimp only [g10]; rw [max_eq_left h0]
              have hstep : L 1 u - L 1 0 = m 1 * u := by dsimp only [L]; ring
              linarith
          linarith
        · dsimp only [g10] at h10; rw [max_eq_left hc] at h10
          have hstep : L 1 u - L 1 0 = m 1 * u := by dsimp only [L]; ring
          linarith
      have hm1L : m 1 ≤ mL := (mul_le_mul_iff_left₀ hupos).mp hge1
      exact hm21.trans hm1L
  have hm2R_or_empty : u = 1 ∨ m 2 ≤ mR := by
    rcases eq_or_lt_of_le hu.2 with rfl | hult
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hpos1 : 0 < 1 - u := sub_pos.mpr hult
      have huR' : u ∈ Set.Icc u 1 := ⟨le_rfl, hult.le⟩
      have h1R : 1 ∈ Set.Icc u 1 := ⟨hult.le, le_rfl⟩
      have hge1 : m 1 * (1 - u) ≤ mR * (1 - u) := by
        have h10 : g10 1 - g10 u = mR * (1 - u) := by rw [hmR 1 h1R, hmR u huR']; ring
        have hlower : m 1 * (1 - u) ≤ g10 1 - g10 u := by
          rcases le_total (L 1 u) (L 0 u) with h0 | h0
          · dsimp only [g10]; rw [max_eq_right h0]
            have hy0 : L 0 1 ≤ g10 1 := le_max_right _ _
            have hstep : L 0 1 - L 0 u = m 0 * (1 - u) := by dsimp only [L]; ring
            nlinarith
          · dsimp only [g10]; rw [max_eq_left h0]
            have hy1 : L 1 1 ≤ g10 1 := le_max_left _ _
            have hstep : L 1 1 - L 1 u = m 1 * (1 - u) := by dsimp only [L]; ring
            linarith
        linarith
      have hm1R : m 1 ≤ mR := (mul_le_mul_iff_left₀ hpos1).mp hge1
      exact hm21.trans hm1R
  -- Now compare L 2 against g10 on [0, u] and [u, 1]: since W is max (L 2) g10,
  -- if L 2(u) ≤ g10(u), then L 2 stays ≤ g10 on all of [u, 1] (since m 2 ≤ mR)!
  -- If g10(u) ≤ L 2(u), then g10 stays ≤ L 2 on all of [0, u] (since m 2 ≤ mL)!
  rcases le_total (L 2 u) (g10 u) with h2u | hu2
  · have hright_dom : ∀ α ∈ Set.Icc u 1, W α = g10 α := fun α hα ↦ by
      rw [hW α ⟨hu.1.trans hα.1, hα.2⟩]
      rcases hm2R_or_empty with rfl | hm2R
      · obtain rfl : α = 1 := le_antisymm hα.2 hα.1
        exact max_eq_right h2u
      · have hle : L 2 α ≤ g10 α := by
          rw [hmR α hα]
          have hgu : g10 u = mR * u + cR := hmR u ⟨le_rfl, hu.2⟩
          have hstep : L 2 α - L 2 u = m 2 * (α - u) := by dsimp only [L]; ring
          nlinarith [hα.1]
        exact max_eq_right hle
    have hleft_split : ∃ v ∈ Set.Icc 0 u,
        IsAffineOn (Set.Icc 0 v) W ∧ IsAffineOn (Set.Icc v u) W := by
      rcases hm2L_or_empty with rfl | hm2L
      · refine ⟨0, ⟨le_rfl, le_rfl⟩, ⟨0, W 0, fun α hα ↦ ?_⟩, ⟨0, W 0, fun α hα ↦ ?_⟩⟩ <;>
        · obtain rfl : α = 0 := le_antisymm hα.2 hα.1; ring
      · obtain ⟨v, hv, hvL, hvR⟩ := isAffineOn_max_two_ordered hm2L hu.1
        have hW_eq : ∀ α ∈ Set.Icc 0 u, W α = max (m 2 * α + c 2) (mL * α + cL) := fun α hα ↦ by
          rw [hW α ⟨hα.1, hα.2.trans hu.2⟩, ← hmL α hα]
        refine ⟨v, hv, ?_, ?_⟩
        · obtain ⟨m', c', hmc'⟩ := hvL
          exact ⟨m', c', fun α hα ↦ (hW_eq α ⟨hα.1, hα.2.trans hv.2⟩).trans
            (hmc' α hα)⟩
        · obtain ⟨m', c', hmc'⟩ := hvR
          exact ⟨m', c', fun α hα ↦ (hW_eq α ⟨hv.1.trans hα.1, hα.2⟩).trans
            (hmc' α hα)⟩
    obtain ⟨v, hv, hvL, hvR⟩ := hleft_split
    refine ⟨![0, v, u, 1], rfl, rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        linarith [hv.1, hv.2, hu.1, hu.2]
    · intro i; fin_cases i
      · exact hvL
      · exact hvR
      · refine ⟨mR, cR, fun α hα ↦ (hright_dom α hα).trans (hmR α hα)⟩
  · have hleft_dom : ∀ α ∈ Set.Icc 0 u, W α = L 2 α := fun α hα ↦ by
      rw [hW α ⟨hα.1, hα.2.trans hu.2⟩]
      rcases hm2L_or_empty with rfl | hm2L
      · obtain rfl : α = 0 := le_antisymm hα.2 hα.1
        exact max_eq_left hu2
      · have hle : g10 α ≤ L 2 α := by
          rw [hmL α hα]
          have hgu : g10 u = mL * u + cL := hmL u ⟨hu.1, le_rfl⟩
          have hstep : L 2 u - L 2 α = m 2 * (u - α) := by dsimp only [L]; ring
          nlinarith [hα.2]
        exact max_eq_left hle
    have hright_split : ∃ v ∈ Set.Icc u 1,
        IsAffineOn (Set.Icc u v) W ∧ IsAffineOn (Set.Icc v 1) W := by
      rcases hm2R_or_empty with rfl | hm2R
      · refine ⟨1, ⟨le_rfl, le_rfl⟩, ⟨0, W 1, fun α hα ↦ ?_⟩, ⟨0, W 1, fun α hα ↦ ?_⟩⟩ <;>
        · obtain rfl : α = 1 := le_antisymm hα.2 hα.1; ring
      · obtain ⟨v, hv, hvL, hvR⟩ := isAffineOn_max_two_ordered hm2R hu.2
        have hW_eq : ∀ α ∈ Set.Icc u 1, W α = max (m 2 * α + c 2) (mR * α + cR) := fun α hα ↦ by
          rw [hW α ⟨hu.1.trans hα.1, hα.2⟩, ← hmR α hα]
        refine ⟨v, hv, ?_, ?_⟩
        · obtain ⟨m', c', hmc'⟩ := hvL
          exact ⟨m', c', fun α hα ↦ (hW_eq α ⟨hα.1, hα.2.trans hv.2⟩).trans
            (hmc' α hα)⟩
        · obtain ⟨m', c', hmc'⟩ := hvR
          exact ⟨m', c', fun α hα ↦ (hW_eq α ⟨hv.1.trans hα.1, hα.2⟩).trans
            (hmc' α hα)⟩
    obtain ⟨v, hv, hvL, hvR⟩ := hright_split
    refine ⟨![0, u, v, 1], rfl, rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        linarith [hv.1, hv.2, hu.1, hu.2]
    · intro i; fin_cases i
      · exact ⟨m 2, c 2, fun α hα ↦ hleft_dom α hα⟩
      · exact hvL
      · exact hvR

end PiecewiseLinearHelper

section HypergraphIdlenessStructure

variable {V : Type*}

private lemma lazyWalkMeasure_one_wassersteinDist1 {H : Hypergraph V} (P : V → V → ℝ)
    {x y : V} (hxy : HAdj H x y) :
    wassersteinDist1 H (lazyWalkMeasure H P 1 x) (lazyWalkMeasure H P 1 y) = 1 := by
  rw [lazyWalkMeasure_one H P hxy.mem_left, lazyWalkMeasure_one H P hxy.mem_right,
    wassersteinDist1_def, wassersteinEDist1_def,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_toHypergraphMetric,
    hxy.edist_eq_one]
  simp

/-- For any neighbor-supported transition kernel `P` across strictly adjacent vertices `HAdj H x y`
and any idleness `α ∈ Set.Ioo (1 / 2) 1`, every optimal Kantorovich potential `f` between
`lazyWalkMeasure H P α x` and `lazyWalkMeasure H P α y` satisfies `f x - f y = 1`. -/
theorem optimalPotential_sub_eq_one_of_half_lt {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt : α < 1)
    {f : V(H) → ℝ}
    (hf : IsOptimalPotential H f (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)) :
    f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩ = 1 := by
  classical
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hα_lt.le⟩
  obtain ⟨π, hπ_opt, hπ_diag⟩ := exists_optimalCoupling_diag_eq_min_lazyWalkMeasure
    hLF hFL hP hP hα hα hxy.mem_left hxy.not_isIsolated_left hxy.mem_right
    hxy.symm.not_isIsolated_left
  let xV : V(H) := ⟨x, hxy.mem_left⟩
  let yV : V(H) := ⟨y, hxy.mem_right⟩
  let mx : HypergraphMetric H := toHypergraphMetric H xV
  let my : HypergraphMetric H := toHypergraphMetric H yV
  have hπ_xy_ne : π {(mx, my)} ≠ 0 := by
    intro h0
    have _ := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα hxy.mem_left
      hxy.not_isIsolated_left
    have _ := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα hxy.mem_right
      hxy.symm.not_isIsolated_left
    have hμy_x : lazyWalkMeasure H P α y {mx} ≤ ENNReal.ofReal (1 - α) := by
      rw [lazyWalkMeasure_singleton, lazyStepWeight_def]
      dsimp only [xV]
      rw [ite_eq_right hxy.ne]
      have hle1 : P y x ≤ 1 := by
        obtain ⟨hnn, hsupp, hsum1⟩ := (isNeighborStepKernel_def H P).mp hP y hxy.mem_right
          hxy.symm.not_isIsolated_left
        have hfinN := finite_neighborSet_of_isLocallyFinite hLF hFL y
        have hsupp_sub : Function.support (P y) ⊆ (hfinN.toFinset : Set V) := fun z hz ↦ by
          rw [Function.mem_support] at hz
          rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_neighborSet_iff_hAdj]
          exact hsupp z hz
        rw [finsum_eq_sum_of_support_subset _ hsupp_sub] at hsum1
        have hxN : x ∈ hfinN.toFinset :=
          (Set.Finite.mem_toFinset hfinN).mpr (mem_neighborSet_iff_hAdj.mpr hxy.symm)
        calc P y x ≤ ∑ z ∈ hfinN.toFinset, P y z :=
              Finset.single_le_sum (fun z _ ↦ hnn z) hxN
          _ = 1 := hsum1
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sub_nonneg.mpr hα_lt.le])
    have hμx_x : lazyWalkMeasure H P α x {mx} = ENNReal.ofReal α := by
      rw [lazyWalkMeasure_singleton, lazyStepWeight_def]
      dsimp only [xV]
      simp
    have hdiag_x : π {(mx, mx)} = lazyWalkMeasure H P α y {mx} := by
      rw [hπ_diag xV, min_eq_right]
      exact hμy_x.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans_eq hμx_x.symm)
    have hrow : π ({mx} ×ˢ Set.univ) = lazyWalkMeasure H P α x {mx} := by
      have hpre : ({mx} ×ˢ Set.univ : Set (HypergraphMetric H × HypergraphMetric H)) =
          Prod.fst ⁻¹' {mx} := by
        ext ⟨a, b⟩; simp
      rw [← ((isOptimalCoupling_def H π _ _).mp hπ_opt).1.fst_eq,
        Measure.fst_apply (MeasurableSet.singleton mx), hpre]
    have hcol_le : π (Set.univ ×ˢ ({mx, my} : Set (HypergraphMetric H))ᶜ) ≤
        lazyWalkMeasure H P α y ({mx, my} : Set (HypergraphMetric H))ᶜ := by
      rw [← ((isOptimalCoupling_def H π _ _).mp hπ_opt).1.snd_eq,
        Measure.snd_apply (MeasurableSet.of_discrete), Set.univ_prod]
    have hsub : {mx} ×ˢ Set.univ ⊆
        {(mx, mx)} ∪ {(mx, my)} ∪ (Set.univ ×ˢ ({mx, my} : Set (HypergraphMetric H))ᶜ) := by
      rintro ⟨a, b⟩ ⟨ha, _⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      by_cases hbx : b = mx
      · left; left; simp [hbx]
      · by_cases hby : b = my
        · left; right; simp [hby]
        · right; simp [hbx, hby]
    have hle_sum : π ({mx} ×ˢ Set.univ) ≤
        π {(mx, mx)} + π {(mx, my)} +
          π (Set.univ ×ˢ ({mx, my} : Set (HypergraphMetric H))ᶜ) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le ({(mx, mx)} ∪ {(mx, my)}) _).trans ?_
      exact add_le_add_left (measure_union_le _ _) _
    have hμy_compl : lazyWalkMeasure H P α y ({mx, my} : Set (HypergraphMetric H))ᶜ =
        1 - (lazyWalkMeasure H P α y {mx} + lazyWalkMeasure H P α y {my}) := by
      have hmxy_ne : mx ≠ my := (toHypergraphMetric H).injective.ne (Subtype.coe_ne_coe.mp hxy.ne)
      rw [measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), measure_univ,
        show ({mx, my} : Set (HypergraphMetric H)) = {mx} ∪ {my} from rfl,
        measure_union (Set.disjoint_singleton.mpr hmxy_ne) (MeasurableSet.singleton _)]
    have hμy_y : lazyWalkMeasure H P α y {my} = ENNReal.ofReal α := by
      rw [lazyWalkMeasure_singleton, lazyStepWeight_def]
      dsimp only [yV]
      simp
    have hle_enn : ENNReal.ofReal α ≤ ENNReal.ofReal (1 - α) := by
      have h1 : ENNReal.ofReal α ≤ lazyWalkMeasure H P α y {mx} +
          (1 - (lazyWalkMeasure H P α y {mx} + ENNReal.ofReal α)) := by
        calc ENNReal.ofReal α = π ({mx} ×ˢ Set.univ) := (hrow.trans hμx_x).symm
          _ ≤ π {(mx, mx)} + π {(mx, my)} +
              π (Set.univ ×ˢ ({mx, my} : Set (HypergraphMetric H))ᶜ) := hle_sum
          _ ≤ lazyWalkMeasure H P α y {mx} + 0 +
              (1 - (lazyWalkMeasure H P α y {mx} + ENNReal.ofReal α)) := by
            rw [hdiag_x, h0, add_zero, ← hμy_y, ← hμy_compl]
            exact add_le_add_right hcol_le _
          _ = lazyWalkMeasure H P α y {mx} +
              (1 - (lazyWalkMeasure H P α y {mx} + ENNReal.ofReal α)) := by rw [add_zero]
      have hle_sum1 : lazyWalkMeasure H P α y {mx} + ENNReal.ofReal α ≤ 1 := by
        have hmxy_ne : mx ≠ my := (toHypergraphMetric H).injective.ne (Subtype.coe_ne_coe.mp hxy.ne)
        have hdisj : Disjoint ({mx} : Set (HypergraphMetric H)) {my} :=
          Set.disjoint_singleton.mpr hmxy_ne
        calc lazyWalkMeasure H P α y {mx} + ENNReal.ofReal α
            = lazyWalkMeasure H P α y ({mx} ∪ {my}) := by
              rw [measure_union hdisj (MeasurableSet.singleton _), hμy_y]
          _ ≤ lazyWalkMeasure H P α y Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have h_eq : lazyWalkMeasure H P α y {mx} +
          (1 - (lazyWalkMeasure H P α y {mx} + ENNReal.ofReal α)) = 1 - ENNReal.ofReal α := by
        have hle_sub : lazyWalkMeasure H P α y {mx} ≤ 1 - ENNReal.ofReal α :=
          ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hle_sum1
        rw [add_comm (lazyWalkMeasure H P α y {mx}) (ENNReal.ofReal α), ← tsub_tsub]
        exact add_tsub_cancel_of_le hle_sub
      rw [h_eq, show (1 : ℝ≥0∞) - ENNReal.ofReal α = ENNReal.ofReal (1 - α) by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hα.1]] at h1
      exact h1
    have hle_real : α ≤ 1 - α := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hα_lt.le)).mp hle_enn
    linarith
  have hcs := complementary_slackness_lazyWalkMeasure hLF hFL hP hxy hα hπ_opt hf hπ_xy_ne
  rwa [hxy.dist_eq_one, Nat.cast_one] at hcs

/-- The `1`-Wasserstein cost `α ↦ W₁(μ_x^α, μ_y^α)` is affine on `Set.Icc (1 / 2) 1` for any
neighbor-supported transition kernel `P` across strictly adjacent vertices `HAdj H x y`. -/
theorem isAffineOn_Icc_half_one_wassersteinDist1_lazyWalkMeasure {H : Hypergraph V}
    {P : V → V → ℝ} (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {x y : V} (hxy : HAdj H x y) :
    IsAffineOn (Set.Icc (1 / 2 : ℝ) 1)
      (fun α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)) := by
  let W : ℝ → ℝ := fun α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)
  have haff_sub : ∀ α₀ : ℝ, 1 / 2 < α₀ → α₀ < 1 → IsAffineOn (Set.Icc α₀ 1) W :=
    fun α₀ h0 h1 ↦ by
      obtain ⟨f, hf⟩ := exists_isOptimalPotential_lazyWalkMeasure hLF hFL hP hxy
        ⟨by linarith, h1.le⟩
      have hdiff : f ⟨x, hxy.mem_left⟩ - f ⟨y, hxy.mem_right⟩ = 1 :=
        optimalPotential_sub_eq_one_of_half_lt hLF hFL hP hxy h0 h1 hf
      have hf1 : IsOptimalPotential H f (lazyWalkMeasure H P 1 x) (lazyWalkMeasure H P 1 y) := by
        rw [isOptimalPotential_def]
        refine ⟨(isOptimalPotential_def H f _ _).mp hf |>.1, ?_⟩
        rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy ⟨zero_le_one, le_rfl⟩ f,
          lazyWalkMeasure_one_wassersteinDist1 P hxy]
        simp [hdiff]
      exact isAffineOn_wassersteinDist1_lazyWalkMeasure_of_common_optimalPotential hLF hFL hP hxy
        (by linarith) h1.le le_rfl hf hf1
  obtain ⟨m, c, hmc⟩ := haff_sub (3 / 4) (by norm_num) (by norm_num)
  have hIoc : ∀ α : ℝ, 1 / 2 < α → α ≤ 1 → W α = m * α + c := fun α hα0 hα1 ↦ by
    let α₀ : ℝ := min (3 / 4) α
    have hα₀_gt : 1 / 2 < α₀ := lt_min (by norm_num) hα0
    have hα₀_lt : α₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨m', c', hmc'⟩ := haff_sub α₀ hα₀_gt hα₀_lt
    have h34 : 3 / 4 ∈ Set.Icc α₀ 1 := ⟨min_le_left _ _, by norm_num⟩
    have h1 : (1 : ℝ) ∈ Set.Icc α₀ 1 := ⟨hα₀_lt.le, le_rfl⟩
    have h34_0 : 3 / 4 ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1_0 : (1 : ℝ) ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have e34 : m' * (3 / 4) + c' = m * (3 / 4) + c := by
      rw [← hmc' (3 / 4) h34, hmc (3 / 4) h34_0]
    have e1 : m' * 1 + c' = m * 1 + c := by
      rw [← hmc' 1 h1, hmc 1 h1_0]
    have hm_eq : m' = m := by linarith
    have hc_eq : c' = c := by linarith
    rw [hmc' α ⟨min_le_right _ _, hα1⟩, hm_eq, hc_eq]
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) W :=
    convexOn_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy
  have hcont_int : ContinuousOn W (interior (Set.Icc (0 : ℝ) 1)) := hconv.continuousOn_interior
  have hhalf_int : (1 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]; norm_num
  have htend : Tendsto W (nhdsWithin (1 / 2) (Set.Ioo (1 / 2) 1)) (𝓝 (W (1 / 2))) :=
    (hcont_int.continuousAt (IsOpen.mem_nhds isOpen_interior hhalf_int)).tendsto.mono_left
      nhdsWithin_le_nhds
  have htend_aff : Tendsto (fun α : ℝ ↦ m * α + c)
      (nhdsWithin (1 / 2) (Set.Ioo (1 / 2) 1)) (𝓝 (m * (1 / 2) + c)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h_eq_on : Set.EqOn W (fun α : ℝ ↦ m * α + c) (Set.Ioo (1 / 2) 1) := fun α hα ↦
    hIoc α hα.1 hα.2.le
  have _ : (nhdsWithin (1 / 2 : ℝ) (Set.Ioo (1 / 2) 1)).NeBot :=
    left_nhdsWithin_Ioo_neBot (by norm_num : (1 / 2 : ℝ) < 1)
  have h_half : W (1 / 2) = m * (1 / 2) + c :=
    tendsto_nhds_unique (htend.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ h_eq_on hα))
      htend_aff
  refine ⟨m, c, fun α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · exact h_half
  · exact hIoc α hgt hα.2

/-- The `α`-lazy Ollivier--Ricci curvature `α ↦ walkOllivierRicci H P α x y` is affine on
`Set.Icc (1 / 2) 1` for any neighbor-supported step kernel `P` across `HAdj H x y`. -/
theorem isAffineOn_Icc_half_one_walkOllivierRicci {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) :
    IsAffineOn (Set.Icc (1 / 2 : ℝ) 1) (fun α ↦ walkOllivierRicci H P α x y) := by
  have haff := isAffineOn_Icc_half_one_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy
  simpa [walkOllivierRicci_def, hxy.dist_eq_one] using haff.const_sub 1

/-- Limit-free formula for `walkLinLuYau` on `Set.Ico (1 / 2) 1`: for every `α ∈ Set.Ico (1 / 2) 1`,
`walkLinLuYau H P x y = walkOllivierRicci H P α x y / (1 - α)`. -/
theorem walkLinLuYau_eq_div_one_sub {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    walkLinLuYau H P x y = walkOllivierRicci H P α x y / (1 - α) := by
  obtain ⟨m, c, hmc⟩ := isAffineOn_Icc_half_one_walkOllivierRicci hLF hFL hP hxy
  have hκ1 : walkOllivierRicci H P 1 x y = 0 := walkOllivierRicci_one_of_hAdj P hxy
  have hmc1 : m * 1 + c = 0 := by
    have h1 := hmc 1 ⟨by norm_num, le_rfl⟩
    dsimp only at h1
    rw [hκ1] at h1
    exact h1.symm
  have hlin : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, walkOllivierRicci H P t x y = (-m) * (1 - t) :=
    fun t ht ↦ by
      have h1 := hmc t ht
      dsimp only at h1
      linarith
  have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      walkOllivierRicci H P t x y / (1 - t) = -m := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    rw [hlin t ⟨ht.1.le, ht.2.le⟩, mul_div_cancel_right₀ _ h1t]
  have hlim : walkLinLuYau H P x y = -m := by
    rw [walkLinLuYau_def]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq
  rw [hlim, hlin α ⟨hα.1, hα.2.le⟩, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hα.2.ne')]

/-- Limit-free evaluation at `α = 1 / 2`:
`walkLinLuYau H P x y = 2 * walkOllivierRicci H P (1 / 2) x y`. -/
theorem walkLinLuYau_eq_two_mul_half {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) :
    walkLinLuYau H P x y = 2 * walkOllivierRicci H P (1 / 2) x y := by
  rw [walkLinLuYau_eq_div_one_sub hLF hFL hP hxy ⟨le_rfl, by norm_num⟩]
  ring

/-- For any neighbor-supported transition kernel `P` across `HAdj H x y`, the `1`-Wasserstein
transportation cost `α ↦ W₁(μ_x^α, μ_y^α)` is convex and piecewise affine on `[0, 1]` with at
most `3` affine pieces. -/
theorem isPiecewiseAffineOnIcc_three_wassersteinDist1_lazyWalkMeasure {H : Hypergraph V}
    {P : V → V → ℝ} (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H)
    (hP : IsNeighborStepKernel H P) {x y : V} (hxy : HAdj H x y) :
    IsPiecewiseAffineOnIcc 3 0 1
      (fun α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)) := by
  classical
  let W : ℝ → ℝ := fun α ↦ wassersteinDist1 H (lazyWalkMeasure H P α x) (lazyWalkMeasure H P α y)
  let xV : V(H) := ⟨x, hxy.mem_left⟩
  let yV : V(H) := ⟨y, hxy.mem_right⟩
  let S : Finset V(H) := closedBallFinset hLF hFL xV ∪ closedBallFinset hLF hFL yV
  have hxS : xV ∈ S := Finset.mem_union_left _
    ((mem_closedBallFinset_iff hLF hFL xV xV).mpr (Or.inl rfl))
  have hyS : yV ∈ S := Finset.mem_union_right _
    ((mem_closedBallFinset_iff hLF hFL yV yV).mpr (Or.inl rfl))
  have hS_ne : S.Nonempty := ⟨yV, hyS⟩
  have hreachS : ∀ z : S, (twoSection H).Reachable xV z.1 := fun z ↦ by
    rcases Finset.mem_union.mp z.2 with hz | hz
    · exact reachable_twoSection_of_mem_closedBallFinset hLF hFL hz
    · exact (twoSection_adj.mpr hxy).reachable.trans
        (reachable_twoSection_of_mem_closedBallFinset hLF hFL hz)
  let cVal : (V(H) → ℝ) → ℝ := fun f ↦
    (∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1) * f z) -
    (∑ w ∈ closedBallFinset hLF hFL yV, (if w = yV then 0 else P y w.1) * f w)
  have hcVal_eq : ∀ f : V(H) → ℝ,
      ((∑ᶠ w, P x w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) -
       (∑ᶠ w, P y w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0))) = cVal f := fun f ↦ by
    have hside : ∀ {u : V} (hu : u ∈ V(H)) (hniso : ¬ H.IsIsolated u),
        (∑ᶠ w, P u w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) =
          ∑ z ∈ closedBallFinset hLF hFL ⟨u, hu⟩,
            (if z = ⟨u, hu⟩ then 0 else P u z.1) * f z := fun {u} hu hniso ↦ by
      obtain ⟨_, hsupp, _⟩ := (isNeighborStepKernel_def H P).mp hP u hu hniso
      let T : Finset V := (closedBallFinset hLF hFL ⟨u, hu⟩).image Subtype.val
      have hsub : Function.support (fun w ↦ P u w * (if hw : w ∈ V(H) then f ⟨w, hw⟩ else 0)) ⊆
          (T : Set V) := fun w hw ↦ by
        have hadj : HAdj H u w := hsupp w (left_ne_zero_of_mul hw)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hadj.mem_right⟩,
          (mem_closedBallFinset_iff hLF hFL ⟨u, hu⟩ ⟨w, hadj.mem_right⟩).mpr (Or.inr hadj), rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hsub,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzu : z = ⟨u, hu⟩
      · subst hzu
        have hP0 : P u u = 0 := by
          by_contra hne; exact (hsupp u hne).ne rfl
        simp [hP0]
      · simp [hzu, z.2]
    rw [hside hxy.mem_left hxy.not_isIsolated_left,
      hside hxy.mem_right hxy.symm.not_isIsolated_left]
  let cand (j : ℤ) : Set (S → ℤ) :=
    {φ | φ ⟨yV, hyS⟩ = 0 ∧ φ ⟨xV, hxS⟩ = j ∧
      ∀ a b : S, |φ a - φ b| ≤ ((twoSection H).dist a.1 b.1 : ℤ)}
  have hcand_fin : ∀ j : ℤ, (cand j).Finite := fun j ↦ by
    have hsub : cand j ⊆ {φ : S → ℤ | ∀ a : S, φ a ∈ Set.Icc (-2 : ℤ) 2} := fun φ hφ a ↦ by
      rcases Finset.mem_union.mp a.2 with ha | ha
      · rcases (mem_closedBallFinset_iff hLF hFL xV a.1).mp ha with hax | hxa
        · have h1 := abs_le.mp (hφ.2.2 a ⟨yV, hyS⟩)
          rw [hax, twoSection_dist, hxy.dist_eq_one, hφ.1, sub_zero] at h1
          exact ⟨by omega, by omega⟩
        · have h1 := abs_le.mp (hφ.2.2 a ⟨xV, hxS⟩)
          have h2 := abs_le.mp (hφ.2.2 ⟨xV, hxS⟩ ⟨yV, hyS⟩)
          rw [twoSection_dist, (HAdj.symm hxa).dist_eq_one] at h1
          rw [twoSection_dist, hxy.dist_eq_one, hφ.1, sub_zero] at h2
          exact ⟨by omega, by omega⟩
      · rcases (mem_closedBallFinset_iff hLF hFL yV a.1).mp ha with hay | hya
        · have heq : a = ⟨yV, hyS⟩ := Subtype.ext hay
          rw [heq, hφ.1]; exact ⟨by decide, by decide⟩
        · have h1 := abs_le.mp (hφ.2.2 a ⟨yV, hyS⟩)
          rw [twoSection_dist, (HAdj.symm hya).dist_eq_one, hφ.1, sub_zero] at h1
          exact ⟨by omega, by omega⟩
    exact (Set.Finite.pi' fun _ : S ↦ Set.finite_Icc (-2 : ℤ) 2).subset hsub
  let liftCand : (S → ℤ) → (V(H) → ℝ) := fun φ ↦
    (twoSection H).graphInfPotential hS_ne xV (fun a : S ↦ -(φ a : ℝ))
  have h_lift_lip : ∀ φ : S → ℤ, IsOneLipschitz H (liftCand φ) := fun φ ↦ by
    rw [isOneLipschitz_def]
    exact (twoSection H).lipschitz_graphInfPotential hS_ne xV (fun a : S ↦ -(φ a : ℝ))
  have h_lift_eq : ∀ j : ℤ, ∀ φ ∈ cand j, ∀ a : S, liftCand φ a.1 = (φ a : ℝ) :=
    fun j φ hφ a ↦ by
      dsimp only [liftCand]
      rw [(twoSection H).graphInfPotential_of_reachable hS_ne xV _ (hreachS a)]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun b _ ↦ ?_)
      · have hle := Finset.inf'_le (fun b : S ↦ ((twoSection H).dist a.1 b.1 : ℝ) - -(φ b : ℝ))
          (Finset.mem_univ a)
        rw [SimpleGraph.dist_self, Nat.cast_zero, sub_neg_eq_add, zero_add] at hle
        exact hle
      · have h1 := hφ.2.2 a b
        have h1r : ((φ a - φ b : ℤ) : ℝ) ≤ ((twoSection H).dist a.1 b.1 : ℝ) :=
          by exact_mod_cast (abs_le.mp h1).2
        push_cast at h1r
        linarith
  have hcand_ne : ∀ j ∈ ({-1, 0, 1} : Finset ℤ), (cand j).Nonempty := fun j hj ↦ by
    refine ⟨fun a ↦ if a = ⟨xV, hxS⟩ then j else 0, ?_, ?_, fun a b ↦ ?_⟩
    · have hne : (⟨yV, hyS⟩ : S) ≠ ⟨xV, hxS⟩ := by
        intro h; exact hxy.ne (congrArg (fun u : S ↦ u.1.1) h).symm
      simp [hne]
    · simp
    · rcases eq_or_ne a b with rfl | hab
      · simp
      · have hdist1 : 1 ≤ ((twoSection H).dist a.1 b.1 : ℤ) := by
          have hr : (twoSection H).Reachable a.1 b.1 := (hreachS a).symm.trans (hreachS b)
          have hne1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
          have hpos : 0 < (twoSection H).dist a.1 b.1 := hr.pos_dist_of_ne hne1
          exact_mod_cast hpos
        have hvals : j = -1 ∨ j = 0 ∨ j = 1 := by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hj' with rfl | hj''
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp hj''))
        dsimp only
        by_cases ha : a = ⟨xV, hxS⟩ <;> by_cases hb : b = ⟨xV, hxS⟩
        · exact False.elim (hab (ha.trans hb.symm))
        · rw [ite_eq_left ha, ite_eq_right hb, sub_zero]; exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [ite_eq_right ha, ite_eq_left hb, zero_sub]; exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [ite_eq_right ha, ite_eq_right hb]; simp
  let cMax (j : ℤ) (hj : j ∈ ({-1, 0, 1} : Finset ℤ)) : ℝ :=
    (hcand_fin j).toFinset.sup' ((Set.Finite.toFinset_nonempty (hcand_fin j)).mpr (hcand_ne j hj))
      (fun φ ↦ cVal (liftCand φ))
  have hcMax_le : ∀ (j : ℤ) (hj : j ∈ ({-1, 0, 1} : Finset ℤ)) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 → α * (j : ℝ) + (1 - α) * cMax j hj ≤ W α := fun j hj α hα ↦ by
    obtain ⟨φ₀, hφ₀_mem, hφ₀_eq⟩ := Finset.exists_mem_eq_sup'
      ((Set.Finite.toFinset_nonempty (hcand_fin j)).mpr (hcand_ne j hj))
      (fun φ ↦ cVal (liftCand φ))
    have hφ₀_cand : φ₀ ∈ cand j := (Set.Finite.mem_toFinset (hcand_fin j)).mp hφ₀_mem
    have hfx : liftCand φ₀ xV = (j : ℝ) := by
      rw [h_lift_eq j φ₀ hφ₀_cand ⟨xV, hxS⟩, hφ₀_cand.2.1]
    have hfy : liftCand φ₀ yV = 0 := by
      rw [h_lift_eq j φ₀ hφ₀_cand ⟨yV, hyS⟩, hφ₀_cand.1]; simp
    have hle := integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy hα
      (h_lift_lip φ₀)
    rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα (liftCand φ₀)] at hle
    dsimp only at hle
    rw [hcVal_eq (liftCand φ₀), hfx, hfy, sub_zero, ← hφ₀_eq] at hle
    exact hle
  have hW_eq : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      W α = max ((-1 : ℝ) * α + (1 - α) * cMax (-1) (by decide))
        (max ((0 : ℝ) * α + (1 - α) * cMax 0 (by decide))
          ((1 : ℝ) * α + (1 - α) * cMax 1 (by decide))) := fun α hα ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg_opt, hg_int⟩ := exists_int_isOptimalPotential_lazyWalkMeasure hLF hFL hP hxy hα
      obtain ⟨kx, hkx⟩ := hg_int xV
      obtain ⟨ky, hky⟩ := hg_int yV
      let g₀ : V(H) → ℝ := fun z ↦ g z - (ky : ℝ)
      have hg₀_lip : IsOneLipschitz H g₀ := fun u v huv ↦ by
        simpa [g₀] using (isOneLipschitz_def H g).mp hg_opt.1 u v huv
      have hg₀_val : ∫ z, g₀ (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α x) -
          ∫ z, g₀ (ofHypergraphMetric H z) ∂(lazyWalkMeasure H P α y) = W α := by
        rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα g₀]
        dsimp only
        rw [hcVal_eq g₀]
        have hconst : α * (g₀ xV - g₀ yV) + (1 - α) * cVal g₀ =
            α * (g xV - g yV) + (1 - α) * cVal g := by
          have hPsum : ∀ {u : V} (hu : u ∈ V(H)) (hniso : ¬ H.IsIsolated u),
              ∑ z ∈ closedBallFinset hLF hFL ⟨u, hu⟩, (if z = ⟨u, hu⟩ then 0 else P u z.1) = 1 :=
            fun {u} hu hniso ↦ by
              obtain ⟨_, hsupp, hsum1⟩ := (isNeighborStepKernel_def H P).mp hP u hu hniso
              let T : Finset V := (closedBallFinset hLF hFL ⟨u, hu⟩).image Subtype.val
              have hsub : Function.support (P u) ⊆ (T : Set V) := fun w hw ↦ by
                have hadj : HAdj H u w := hsupp w hw
                exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hadj.mem_right⟩,
                  (mem_closedBallFinset_iff hLF hFL ⟨u, hu⟩ ⟨w, hadj.mem_right⟩).mpr (Or.inr hadj),
                  rfl⟩)
              rw [finsum_eq_sum_of_support_subset _ hsub,
                Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hsum1
              rw [← hsum1]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hzu : z = ⟨u, hu⟩
              · subst hzu
                have hP0 : P u u = 0 := by
                  by_contra hne; exact (hsupp u hne).ne rfl
                rw [ite_eq_left rfl, hP0]
              · rw [ite_eq_right hzu]
          have hcx : ∑ z ∈ closedBallFinset hLF hFL xV,
              (if z = xV then 0 else P x z.1) * g₀ z =
              (∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1) * g z) -
                (ky : ℝ) := by
            have h1 : ∑ z ∈ closedBallFinset hLF hFL xV,
                (if z = xV then 0 else P x z.1) * g₀ z =
                (∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1) * g z) -
                  (∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1)) *
                    (ky : ℝ) := by
              simp only [g₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [h1, hPsum hxy.mem_left hxy.not_isIsolated_left, one_mul]
          have hcy : ∑ w ∈ closedBallFinset hLF hFL yV,
              (if w = yV then 0 else P y w.1) * g₀ w =
              (∑ w ∈ closedBallFinset hLF hFL yV, (if w = yV then 0 else P y w.1) * g w) -
                (ky : ℝ) := by
            have h1 : ∑ w ∈ closedBallFinset hLF hFL yV,
                (if w = yV then 0 else P y w.1) * g₀ w =
                (∑ w ∈ closedBallFinset hLF hFL yV, (if w = yV then 0 else P y w.1) * g w) -
                  (∑ w ∈ closedBallFinset hLF hFL yV, (if w = yV then 0 else P y w.1)) *
                    (ky : ℝ) := by
              simp only [g₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [h1, hPsum hxy.mem_right hxy.symm.not_isIsolated_left, one_mul]
          have hdiff_c : cVal g₀ = cVal g := by dsimp only [cVal]; rw [hcx, hcy]; ring
          dsimp only [g₀]; rw [hdiff_c]; ring
        rw [hconst, ← hcVal_eq g]
        have heq_int := (integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα g).symm
        dsimp only at heq_int
        rw [heq_int]
        exact ((isOptimalPotential_def H g _ _).mp hg_opt).2
      let j₀ : ℤ := kx - ky
      have hj₀_bound : |j₀| ≤ 1 := by
        have hlip_xy := hg_opt.1 xV yV hxy
        rw [hkx, hky] at hlip_xy
        have hreal : |(j₀ : ℝ)| ≤ 1 := by dsimp only [j₀]; push_cast; exact hlip_xy
        exact_mod_cast hreal
      have hj₀_mem : j₀ ∈ ({-1, 0, 1} : Finset ℤ) := by
        rcases abs_le.mp hj₀_bound with ⟨h1, h2⟩
        have h3 : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 := by omega
        rcases h3 with h_neg | h_zero | h_one
        · rw [h_neg]; decide
        · rw [h_zero]; decide
        · rw [h_one]; decide
      choose kfun hkfun using hg_int
      let φ₀ : S → ℤ := fun a ↦ kfun a.1 - ky
      have hφ₀_cand : φ₀ ∈ cand j₀ := by
        refine ⟨?_, ?_, fun a b ↦ ?_⟩
        · dsimp only [φ₀]
          have h1 : (kfun yV : ℝ) = (ky : ℝ) := (hkfun yV).symm.trans hky
          have h2 : kfun yV = ky := Int.cast_injective h1
          omega
        · dsimp only [φ₀, j₀]
          have h1 : (kfun xV : ℝ) = (kx : ℝ) := (hkfun xV).symm.trans hkx
          have h2 : kfun xV = kx := Int.cast_injective h1
          omega
        · have hvr : H.VertReachable a.1.1 b.1.1 :=
            twoSection_reachable_iff.mp ((hreachS a).symm.trans (hreachS b))
          have hbound := (isOneLipschitz_iff_forall_vertReachable H g).mp hg_opt.1 a.1 b.1 hvr
          rw [hkfun a.1, hkfun b.1, ← twoSection_dist] at hbound
          have hreal : |(φ₀ a - φ₀ b : ℝ)| ≤ ((twoSection H).dist a.1 b.1 : ℝ) := by
            dsimp only [φ₀]; push_cast; convert hbound using 2; ring
          exact_mod_cast hreal
      have hc_eq : cVal g₀ = cVal (liftCand φ₀) := by
        have hag : ∀ a ∈ S, g₀ a = liftCand φ₀ a := fun a ha ↦ by
          rw [h_lift_eq j₀ φ₀ hφ₀_cand ⟨a, ha⟩]
          dsimp only [g₀, φ₀]
          rw [hkfun a]; push_cast; ring
        have hS_x : ∀ z ∈ closedBallFinset hLF hFL xV, z ∈ S := fun _ hz ↦
          Finset.mem_union_left _ hz
        have hS_y : ∀ w ∈ closedBallFinset hLF hFL yV, w ∈ S := fun _ hw ↦
          Finset.mem_union_right _ hw
        dsimp only [cVal]
        have hsum_x : ∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1) * g₀ z =
            ∑ z ∈ closedBallFinset hLF hFL xV,
              (if z = xV then 0 else P x z.1) * liftCand φ₀ z :=
          Finset.sum_congr rfl fun z hz ↦ by rw [hag z (hS_x z hz)]
        have hsum_y : ∑ w ∈ closedBallFinset hLF hFL yV, (if w = yV then 0 else P y w.1) * g₀ w =
            ∑ w ∈ closedBallFinset hLF hFL yV,
              (if w = yV then 0 else P y w.1) * liftCand φ₀ w :=
          Finset.sum_congr rfl fun w hw ↦ by rw [hag w (hS_y w hw)]
        rw [hsum_x, hsum_y]
      have hc_le : cVal (liftCand φ₀) ≤ cMax j₀ hj₀_mem :=
        Finset.le_sup' (fun φ ↦ cVal (liftCand φ)) ((Set.Finite.mem_toFinset (hcand_fin j₀)).mpr
          hφ₀_cand)
      have hW_le_j₀ : W α ≤ α * (j₀ : ℝ) + (1 - α) * cMax j₀ hj₀_mem := by
        have hstep := integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxy hα g₀
        dsimp only at hstep
        have hgx0 : g₀ xV = (j₀ : ℝ) := by dsimp only [g₀, j₀]; rw [hkx]; push_cast; rfl
        have hgy0 : g₀ yV = 0 := by dsimp only [g₀]; rw [hky]; ring
        change ∫ z, g₀ (ofHypergraphMetric H z) ∂lazyWalkMeasure H P α x -
          ∫ z, g₀ (ofHypergraphMetric H z) ∂lazyWalkMeasure H P α y =
          α * (g₀ xV - g₀ yV) + (1 - α) *
            ((∑ᶠ w, P x w * (if hw : w ∈ V(H) then g₀ ⟨w, hw⟩ else 0)) -
              (∑ᶠ w, P y w * (if hw : w ∈ V(H) then g₀ ⟨w, hw⟩ else 0))) at hstep
        rw [hcVal_eq g₀, hgx0, hgy0, sub_zero, hc_eq] at hstep
        rw [← hg₀_val, hstep]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hc_le (sub_nonneg.mpr hα.2)) _
      have h_cases : ∀ (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ)), j₀ = k →
          W α ≤ α * (k : ℝ) + (1 - α) * cMax k hk := fun k hk heq ↦ by
        subst heq; exact hW_le_j₀
      rcases Finset.mem_insert.mp hj₀_mem with h_neg | hj₀'
      · exact (h_cases (-1) (by decide) h_neg).trans (by
          simp [mul_comm α (-1 : ℝ)])
      · rcases Finset.mem_insert.mp hj₀' with h_zero | h_one
        · exact (h_cases 0 (by decide) h_zero).trans (by
            simp [mul_comm α (0 : ℝ)])
        · rw [Finset.mem_singleton] at h_one
          exact (h_cases 1 (by decide) h_one).trans (by
            simp [mul_comm α (1 : ℝ)])
    · exact max_le (by simpa [mul_comm α (-1 : ℝ)] using hcMax_le (-1) (by decide) α hα)
        (max_le (by simpa using hcMax_le 0 (by decide) α hα)
          (by simpa [mul_comm α (1 : ℝ)] using hcMax_le 1 (by decide) α hα))
  let c0 : ℝ := cMax 0 (by decide)
  let c1 : ℝ := cMax 1 (by decide)
  let cN1 : ℝ := cMax (-1) (by decide)
  let mVec : Fin 3 → ℝ := ![1 - c1, -c0, -1 - cN1]
  let cVec : Fin 3 → ℝ := ![c1, c0, cN1]
  have hW_max3 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      W α = max (mVec 2 * α + cVec 2) (max (mVec 1 * α + cVec 1) (mVec 0 * α + cVec 0)) :=
    fun α hα ↦ by
      rw [hW_eq α hα]
      simp only [mVec, cVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hN1 : (-1 : ℝ) * α + (1 - α) * cN1 = (-1 - cN1) * α + cN1 := by ring
      have h0 : (0 : ℝ) * α + (1 - α) * c0 = (-c0) * α + c0 := by ring
      have h1 : (1 : ℝ) * α + (1 - α) * c1 = (1 - c1) * α + c1 := by ring
      dsimp only [cN1, c0, c1] at hN1 h0 h1 ⊢
      rw [hN1, h0, h1]
  have hc_step_bound : ∀ {j₁ j₂ : ℤ} (hj₁ : j₁ ∈ ({-1, 0, 1} : Finset ℤ))
      (hj₂ : j₂ ∈ ({-1, 0, 1} : Finset ℤ))
      (φ : S → ℤ) (hφ : φ ∈ cand j₁) (ψ : S → ℤ) (hψ : ψ ∈ cand j₂)
      (hdiff : ∀ a : S, 0 ≤ φ a - ψ a ∧ φ a - ψ a ≤ 1),
      cVal (liftCand φ) ≤ cVal (liftCand ψ) + 1 := fun {j₁ j₂} _ _ φ hφ ψ hψ hdiff ↦ by
    have hx_sub : ∀ z ∈ closedBallFinset hLF hFL xV, z ∈ S := fun _ hz ↦
      Finset.mem_union_left _ hz
    have hy_sub : ∀ w ∈ closedBallFinset hLF hFL yV, w ∈ S := fun _ hw ↦
      Finset.mem_union_right _ hw
    have hPx_sum : ∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1) = 1 := by
      obtain ⟨_, hsupp, hsum1⟩ := (isNeighborStepKernel_def H P).mp hP x hxy.mem_left
        hxy.not_isIsolated_left
      let T : Finset V := (closedBallFinset hLF hFL xV).image Subtype.val
      have hsub : Function.support (P x) ⊆ (T : Set V) := fun w hw ↦ by
        have hadj : HAdj H x w := hsupp w hw
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hadj.mem_right⟩,
          (mem_closedBallFinset_iff hLF hFL xV ⟨w, hadj.mem_right⟩).mpr (Or.inr hadj), rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hsub,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hsum1
      rw [← hsum1]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzx : z = xV
      · subst hzx
        have hP0 : P x x = 0 := by by_contra hne; exact (hsupp x hne).ne rfl
        rw [ite_eq_left rfl, hP0]
      · simp [hzx]
    have hPx_nn : ∀ z : V(H), 0 ≤ (if z = xV then 0 else P x z.1) := fun z ↦ by
      split_ifs
      · exact le_rfl
      · exact ((isNeighborStepKernel_def H P).mp hP x hxy.mem_left hxy.not_isIsolated_left).1 z.1
    have hPy_nn : ∀ w : V(H), 0 ≤ (if w = yV then 0 else P y w.1) := fun w ↦ by
      split_ifs
      · exact le_rfl
      · exact ((isNeighborStepKernel_def H P).mp hP y hxy.mem_right
          hxy.symm.not_isIsolated_left).1 w.1
    have h1 : ∑ z ∈ closedBallFinset hLF hFL xV,
        (if z = xV then 0 else P x z.1) * liftCand φ z ≤
        (∑ z ∈ closedBallFinset hLF hFL xV,
          (if z = xV then 0 else P x z.1) * liftCand ψ z) + 1 := by
      have hle : ∑ z ∈ closedBallFinset hLF hFL xV,
          (if z = xV then 0 else P x z.1) * (liftCand φ z - liftCand ψ z) ≤
          ∑ z ∈ closedBallFinset hLF hFL xV, (if z = xV then 0 else P x z.1) * 1 := by
        refine Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left ?_ (hPx_nn z)
        rw [h_lift_eq j₁ φ hφ ⟨z, hx_sub z hz⟩, h_lift_eq j₂ ψ hψ ⟨z, hx_sub z hz⟩]
        exact_mod_cast (hdiff ⟨z, hx_sub z hz⟩).2
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hPx_sum] at hle
      linarith
    have h2 : ∑ w ∈ closedBallFinset hLF hFL yV,
        (if w = yV then 0 else P y w.1) * liftCand ψ w ≤
        ∑ w ∈ closedBallFinset hLF hFL yV,
          (if w = yV then 0 else P y w.1) * liftCand φ w := by
      refine Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left ?_ (hPy_nn w)
      rw [h_lift_eq j₂ ψ hψ ⟨w, hy_sub w hw⟩, h_lift_eq j₁ φ hφ ⟨w, hy_sub w hw⟩]
      have := (hdiff ⟨w, hy_sub w hw⟩).1
      exact_mod_cast (by omega : ψ ⟨w, hy_sub w hw⟩ ≤ φ ⟨w, hy_sub w hw⟩)
    dsimp only [cVal]
    linarith
  have hdist_tri : ∀ a b : S, ((twoSection H).dist a.1 xV : ℤ) ≤
      ((twoSection H).dist b.1 xV : ℤ) + ((twoSection H).dist a.1 b.1 : ℤ) := fun a b ↦ by
    have h1 := ((hreachS a).symm.trans (hreachS b)).dist_triangle_left xV
    omega
  have hc1_le_c0 : c1 ≤ c0 + 1 := by
    obtain ⟨φ₁, hφ₁_mem, hφ₁_eq⟩ := Finset.exists_mem_eq_sup'
      ((Set.Finite.toFinset_nonempty (hcand_fin 1)).mpr (hcand_ne 1 (by decide)))
      (fun φ ↦ cVal (liftCand φ))
    have hφ₁_cand : φ₁ ∈ cand 1 := (Set.Finite.mem_toFinset (hcand_fin 1)).mp hφ₁_mem
    let φ₀ : S → ℤ := fun a ↦ min (φ₁ a) ((twoSection H).dist a.1 xV : ℤ)
    have hφ₀_cand : φ₀ ∈ cand 0 := by
      refine ⟨?_, ?_, fun a b ↦ ?_⟩
      · dsimp only [φ₀]; rw [hφ₁_cand.1, twoSection_dist, (HAdj.symm hxy).dist_eq_one]; norm_num
      · dsimp only [φ₀]; rw [hφ₁_cand.2.1]; simp
      · have ha1 := hφ₁_cand.2.2 a b
        have hb1 := hφ₁_cand.2.2 b a
        have htri1 := hdist_tri a b
        have htri2 := hdist_tri b a
        have hcomm1 : (twoSection H).dist b.1 a.1 = (twoSection H).dist a.1 b.1 :=
          SimpleGraph.dist_comm
        have hsub1 : φ₀ a - φ₀ b ≤ ((twoSection H).dist a.1 b.1 : ℤ) := by
          dsimp only [φ₀]; rcases abs_le.mp ha1 with ⟨_, ha1r⟩; omega
        have hsub2 : φ₀ b - φ₀ a ≤ ((twoSection H).dist a.1 b.1 : ℤ) := by
          dsimp only [φ₀]; rcases abs_le.mp hb1 with ⟨_, hb1r⟩; omega
        exact abs_le.mpr ⟨by omega, hsub1⟩
    have hdiff_bound : ∀ a : S, 0 ≤ φ₁ a - φ₀ a ∧ φ₁ a - φ₀ a ≤ 1 := fun a ↦ by
      have ha1 := hφ₁_cand.2.2 a ⟨xV, hxS⟩
      rw [hφ₁_cand.2.1] at ha1
      change |φ₁ a - 1| ≤ ((twoSection H).dist a.1 xV : ℤ) at ha1
      rcases abs_le.mp ha1 with ⟨_, ha1r⟩
      dsimp only [φ₀]
      omega
    have hle1 := hc_step_bound (by decide) (by decide) φ₁ hφ₁_cand φ₀ hφ₀_cand hdiff_bound
    have hle2 : cVal (liftCand φ₀) ≤ c0 :=
      Finset.le_sup' (fun φ ↦ cVal (liftCand φ))
        ((Set.Finite.mem_toFinset (hcand_fin 0)).mpr hφ₀_cand)
    dsimp only [c1]
    linarith
  have hc0_le_cN1 : c0 ≤ cN1 + 1 := by
    obtain ⟨φ₀, hφ₀_mem, hφ₀_eq⟩ := Finset.exists_mem_eq_sup'
      ((Set.Finite.toFinset_nonempty (hcand_fin 0)).mpr (hcand_ne 0 (by decide)))
      (fun φ ↦ cVal (liftCand φ))
    have hφ₀_cand : φ₀ ∈ cand 0 := (Set.Finite.mem_toFinset (hcand_fin 0)).mp hφ₀_mem
    let φN1 : S → ℤ := fun a ↦ min (φ₀ a) (((twoSection H).dist a.1 xV : ℤ) - 1)
    have hφN1_cand : φN1 ∈ cand (-1) := by
      refine ⟨?_, ?_, fun a b ↦ ?_⟩
      · dsimp only [φN1]; rw [hφ₀_cand.1, twoSection_dist, (HAdj.symm hxy).dist_eq_one]; norm_num
      · dsimp only [φN1]; rw [hφ₀_cand.2.1]; simp
      · have ha1 := hφ₀_cand.2.2 a b
        have hb1 := hφ₀_cand.2.2 b a
        have htri1 := hdist_tri a b
        have htri2 := hdist_tri b a
        have hcomm1 : (twoSection H).dist b.1 a.1 = (twoSection H).dist a.1 b.1 :=
          SimpleGraph.dist_comm
        have hsub1 : φN1 a - φN1 b ≤ ((twoSection H).dist a.1 b.1 : ℤ) := by
          dsimp only [φN1]; rcases abs_le.mp ha1 with ⟨_, ha1r⟩; omega
        have hsub2 : φN1 b - φN1 a ≤ ((twoSection H).dist a.1 b.1 : ℤ) := by
          dsimp only [φN1]; rcases abs_le.mp hb1 with ⟨_, hb1r⟩; omega
        exact abs_le.mpr ⟨by omega, hsub1⟩
    have hdiff_bound : ∀ a : S, 0 ≤ φ₀ a - φN1 a ∧ φ₀ a - φN1 a ≤ 1 := fun a ↦ by
      have ha1 := hφ₀_cand.2.2 a ⟨xV, hxS⟩
      rw [hφ₀_cand.2.1] at ha1
      change |φ₀ a - 0| ≤ ((twoSection H).dist a.1 xV : ℤ) at ha1
      rcases abs_le.mp ha1 with ⟨_, ha1r⟩
      dsimp only [φN1]
      omega
    have hle1 := hc_step_bound (by decide) (by decide) φ₀ hφ₀_cand φN1 hφN1_cand hdiff_bound
    have hle2 : cVal (liftCand φN1) ≤ cN1 :=
      Finset.le_sup' (fun φ ↦ cVal (liftCand φ))
        ((Set.Finite.mem_toFinset (hcand_fin (-1))).mpr hφN1_cand)
    dsimp only [c0]
    linarith
  have hm21 : mVec 2 ≤ mVec 1 := by
    simp only [mVec, Matrix.cons_val]
    linarith
  have hm10 : mVec 1 ≤ mVec 0 := by
    simp only [mVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact isPiecewiseAffineOnIcc_three_of_max_three hW_max3 hm21 hm10

/-- For any neighbor-supported transition kernel `P` across `HAdj H x y`, the `α`-lazy
Ollivier--Ricci curvature `α ↦ walkOllivierRicci H P α x y` is piecewise affine on `[0, 1]` with
at most `3` affine pieces. -/
theorem isPiecewiseAffineOnIcc_three_walkOllivierRicci {H : Hypergraph V} {P : V → V → ℝ}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) (hP : IsNeighborStepKernel H P)
    {x y : V} (hxy : HAdj H x y) :
    IsPiecewiseAffineOnIcc 3 0 1 (fun α ↦ walkOllivierRicci H P α x y) := by
  have hpa := isPiecewiseAffineOnIcc_three_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxy
  simpa [walkOllivierRicci_def, hxy.dist_eq_one] using hpa.const_sub 1

/-- On a locally finite loopless hypergraph, `α ↦ ollivierRicci H α x y` is concave and piecewise
affine on `[0, 1]` with at most `3` affine pieces. -/
theorem isPiecewiseAffineOnIcc_three_ollivierRicci {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun α ↦ ollivierRicci H α x y) ∧
    IsPiecewiseAffineOnIcc 3 0 1 (fun α ↦ ollivierRicci H α x y) := by
  refine ⟨?_, ?_⟩
  · have hconv := convexOn_wassersteinDist1_lazyWalkMeasure hLF hFL
      (isNeighborStepKernel_eeStepProb hLF hFL) hxy
    have hconc : ConcaveOn ℝ (Set.Icc 0 1)
        (fun α ↦ 1 - wassersteinDist1 H (lazyWalkMeasure H (eeStepProb H) α x)
          (lazyWalkMeasure H (eeStepProb H) α y)) := by
      have hc := ConcaveOn.add_const hconv.neg (1 : ℝ)
      refine hc.congr fun α _ ↦ ?_
      simp [sub_eq_add_neg, add_comm]
    simpa [ollivierRicci_def, walkOllivierRicci_def, hxy.dist_eq_one] using hconc
  · rw [show (fun α ↦ ollivierRicci H α x y) =
      fun α ↦ walkOllivierRicci H (eeStepProb H) α x y from rfl]
    exact isPiecewiseAffineOnIcc_three_walkOllivierRicci hLF hFL
      (isNeighborStepKernel_eeStepProb hLF hFL) hxy

/-- On `[1 / 2, 1]`, the equal-edges `α`-lazy Ollivier--Ricci curvature `α ↦ ollivierRicci H α x y`
is affine. -/
theorem isAffineOn_Icc_half_one_ollivierRicci {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y) :
    IsAffineOn (Set.Icc (1 / 2 : ℝ) 1) (fun α ↦ ollivierRicci H α x y) :=
  isAffineOn_Icc_half_one_walkOllivierRicci hLF hFL (isNeighborStepKernel_eeStepProb hLF hFL) hxy

/-- Limit-free identity for Lin--Lu--Yau curvature: for every `α ∈ Set.Ico (1 / 2) 1`,
`linLuYauCurvature H x y = ollivierRicci H α x y / (1 - α)`. -/
theorem linLuYauCurvature_eq_div_one_sub {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y)
    {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    linLuYauCurvature H x y = ollivierRicci H α x y / (1 - α) :=
  walkLinLuYau_eq_div_one_sub hLF hFL (isNeighborStepKernel_eeStepProb hLF hFL) hxy hα

/-- Limit-free evaluation at `α = 1 / 2`:
`linLuYauCurvature H x y = 2 * ollivierRicci H (1 / 2) x y`. -/
theorem linLuYauCurvature_eq_two_mul_half {H : Hypergraph V}
    (hLF : IsLocallyFinite H) (hFL : IsFiniteLoopless H) {x y : V} (hxy : HAdj H x y) :
    linLuYauCurvature H x y = 2 * ollivierRicci H (1 / 2) x y :=
  walkLinLuYau_eq_two_mul_half hLF hFL (isNeighborStepKernel_eeStepProb hLF hFL) hxy

end HypergraphIdlenessStructure


end Papers.arxiv_2608_06029
