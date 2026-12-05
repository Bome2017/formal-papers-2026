module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierluigi San Pietro, Stefano Crespi
   Reghizzi, Antonio Restivo, "Guillotine and Tiling Cofiniteness in Unary Picture Languages",
   arXiv:2608.24260, https://arxiv.org/abs/2608.24260, DOI:
   https://doi.org/10.4204/EPTCS.451.19. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24260.Klarner
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Paper Examples, Separation Witnesses, and Non-Vacuity

This module formalizes the concrete examples and non-degenerate witnesses from San Pietro,
Crespi Reghizzi, and Restivo, *Guillotine and Tiling Cofiniteness in Unary Picture Languages*
(`arXiv:2608.24260`):

* `introCounterexampleTiles` (`main.tex:177-184`): `{(2, 3), (2, 5), (7, 3)}` has
  `gcd(H) = 1` and `gcd(W) = 1`, yet every tiled rectangle of odd height has width divisible
  by `3`, so `F^{++}` is not asymptotically cofinite.
* `windmillTiles` and `windmillTiling` (Figure 3, `main.tex:298-387, 940-943`): for
  `{(1, 5), (4, 2), (3, 3)}`, `(5, 7)` belongs to `F^{++} \ F^{⊖⦶+}` and to `Π(F^{++}) \ F`,
  establishing strict separation `F^{⊖⦶+} ⊂ F^{++}` even though both closures are
  asymptotically cofinite.
* `infinitePositiveTiles` and `infiniteObstructedTiles`: concrete non-degenerate infinite tile
  sets witnessing both positive and negative regimes of Theorem 9 (`thm:cofinite-arbitrary`).
-/

public section

namespace Papers.arxiv_2608_24260

/-! ### Example 1: Introduction counterexample (`main.tex:177-184`) -/

/-- The introductory counterexample tile set `{(2, 3), (2, 5), (7, 3)}` (`main.tex:179`). -/
def introCounterexampleTiles : Set (ℕ+ × ℕ+) :=
  {((2 : ℕ+), (3 : ℕ+)), ((2 : ℕ+), (5 : ℕ+)), ((7 : ℕ+), (3 : ℕ+))}

/-- In `{(2, 3), (2, 5), (7, 3)}`, both the heights and the widths have gcd `1`
(`main.tex:182`). -/
theorem introCounterexample_gcd_heights_and_widths :
    pnatSetGcd (tileHeights introCounterexampleTiles) = 1 ∧
    pnatSetGcd (tileWidths introCounterexampleTiles) = 1 := by
  constructor
  · have h2 : (2 : ℕ+) ∈ tileHeights introCounterexampleTiles :=
      mem_tileHeights.mpr ⟨3, Or.inl rfl⟩
    have h7 : (7 : ℕ+) ∈ tileHeights introCounterexampleTiles :=
      mem_tileHeights.mpr ⟨3, Or.inr (Or.inr rfl)⟩
    have hd2 : pnatSetGcd (tileHeights introCounterexampleTiles) ∣ 2 := pnatSetGcd_dvd_of_mem h2
    have hd7 : pnatSetGcd (tileHeights introCounterexampleTiles) ∣ 7 := pnatSetGcd_dvd_of_mem h7
    exact Nat.dvd_one.mp (Nat.dvd_gcd hd2 hd7)
  · have h3 : (3 : ℕ+) ∈ tileWidths introCounterexampleTiles :=
      mem_tileWidths.mpr ⟨2, Or.inl rfl⟩
    have h5 : (5 : ℕ+) ∈ tileWidths introCounterexampleTiles :=
      mem_tileWidths.mpr ⟨2, Or.inr (Or.inl rfl)⟩
    have hd3 : pnatSetGcd (tileWidths introCounterexampleTiles) ∣ 3 := pnatSetGcd_dvd_of_mem h3
    have hd5 : pnatSetGcd (tileWidths introCounterexampleTiles) ∣ 5 := pnatSetGcd_dvd_of_mem h5
    exact Nat.dvd_one.mp (Nat.dvd_gcd hd3 hd5)

/-- Every tiled rectangle of odd height over `{(2, 3), (2, 5), (7, 3)}` has width divisible by
`3` (`main.tex:182`). -/
theorem introCounterexample_odd_height_width_dvd_three {h w : ℕ+}
    (hm : (h, w) ∈ tilingClosure introCounterexampleTiles) (hodd : Odd (h : ℕ)) :
    3 ∣ (w : ℕ) := by
  have hH3_eq : tileHeightsAvoid introCounterexampleTiles 3 = {(2 : ℕ+)} := by
    ext x
    simp only [mem_tileHeightsAvoid, introCounterexampleTiles, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨w', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hndvd⟩
      · exact (hndvd (dvd_refl 3)).elim
      · rfl
      · exact (hndvd (dvd_refl 3)).elim
    · rintro rfl
      refine ⟨5, Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩
  have hne : (tileHeightsAvoid introCounterexampleTiles 3).Nonempty := by
    rw [hH3_eq]
    exact ⟨2, rfl⟩
  have hgcd2 : pnatSetGcd (tileHeightsAvoid introCounterexampleTiles 3) = 2 := by
    rw [hH3_eq]
    apply Nat.dvd_antisymm
    · exact pnatSetGcd_dvd_of_mem (Set.mem_singleton (2 : ℕ+))
    · rw [dvd_pnatSetGcd_iff]
      intro n hn
      rw [Set.mem_singleton_iff.mp hn]
      exact dvd_refl 2
  rcases tiling_root_obstruction (by decide : 2 ≤ 3) hne hm with h3w | h2h
  · exact h3w
  · rw [hgcd2] at h2h
    rcases hodd with ⟨k, hk⟩
    omega

/-- The tiling closure of `{(2, 3), (2, 5), (7, 3)}` is not asymptotically cofinite
(`main.tex:183`). -/
theorem introCounterexample_not_asymptoticallyCofinite :
    ¬ IsAsymptoticallyCofinite (tilingClosure introCounterexampleTiles) := by
  intro hcof
  rcases isAsymptoticallyCofinite_iff.mp hcof with ⟨h₀, w₀, hrect⟩
  let h : ℕ+ := ⟨2 * (h₀ : ℕ) + 1, Nat.succ_pos _⟩
  let w : ℕ+ := ⟨3 * (w₀ : ℕ) + 1, Nat.succ_pos _⟩
  have hh : h₀ ≤ h := by
    change (h₀ : ℕ) ≤ 2 * (h₀ : ℕ) + 1
    omega
  have hw : w₀ ≤ w := by
    change (w₀ : ℕ) ≤ 3 * (w₀ : ℕ) + 1
    omega
  have h3w := introCounterexample_odd_height_width_dvd_three (hrect h w hh hw) ⟨(h₀ : ℕ), rfl⟩
  have h1 : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_right 3 (w₀ : ℕ))).mp h3w
  omega

/-! ### Example 2: Windmill tiling and strict separation (`main.tex:298-387, 940-943`) -/

/-- The windmill tile set `{(1, 5), (4, 2), (3, 3)}` (Figure 3, `main.tex:376,387`). -/
def windmillTiles : Set (ℕ+ × ℕ+) :=
  {((1 : ℕ+), (5 : ℕ+)), ((4 : ℕ+), (2 : ℕ+)), ((3 : ℕ+), (3 : ℕ+))}

/-- Explicit 5-tile windmill tiling of the `(5, 7)` rectangle over `{(1, 5), (4, 2), (3, 3)}`
(Figure 3 left, `main.tex:301-336`). -/
def windmillTiling : Tiling windmillTiles 5 7 where
  tiles :=
    { ⟨0, 0, 4, 2⟩,
      ⟨0, 2, 1, 5⟩,
      ⟨1, 2, 3, 3⟩,
      ⟨1, 5, 4, 2⟩,
      ⟨4, 0, 1, 5⟩ }
  size_mem := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  pairwiseDisjoint := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht₁ ht₂
    change Disjoint t₁.cells t₂.cells
    refine Finset.disjoint_left.mpr fun ⟨r, c⟩ h₁ h₂ ↦ ?_
    rw [PlacedTile.mem_cells] at h₁ h₂
    rcases ht₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hne rfl
      | (simp only [PNat.val_ofNat] at h₁ h₂; omega)
  biUnion_cells := by
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, mem_rectCells,
      PNat.val_ofNat]
    constructor
    · rintro ⟨t, ht, hcell⟩
      rw [PlacedTile.mem_cells] at hcell
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [PNat.val_ofNat] at hcell; omega)
    · rintro ⟨hr, hc⟩
      by_cases hr4 : r < 4
      · by_cases hc2 : c < 2
        · refine ⟨⟨0, 0, 4, 2⟩, by simp, ?_⟩
          rw [PlacedTile.mem_cells]; simp only [PNat.val_ofNat]; omega
        · by_cases hr0 : r = 0
          · refine ⟨⟨0, 2, 1, 5⟩, by simp, ?_⟩
            rw [PlacedTile.mem_cells]; simp only [PNat.val_ofNat]; omega
          · by_cases hc5 : c < 5
            · refine ⟨⟨1, 2, 3, 3⟩, by simp, ?_⟩
              rw [PlacedTile.mem_cells]; simp only [PNat.val_ofNat]; omega
            · refine ⟨⟨1, 5, 4, 2⟩, by simp, ?_⟩
              rw [PlacedTile.mem_cells]; simp only [PNat.val_ofNat]; omega
      · by_cases hc5 : c < 5
        · refine ⟨⟨4, 0, 1, 5⟩, by simp, ?_⟩
          rw [PlacedTile.mem_cells]; simp only [PNat.val_ofNat]; omega
        · refine ⟨⟨1, 5, 4, 2⟩, by simp, ?_⟩
          rw [PlacedTile.mem_cells]; simp only [PNat.val_ofNat]; omega

/-- The windmill rectangle `(5, 7)` belongs to `windmillTiles^{++}`. -/
theorem windmill_five_seven_mem_tilingClosure :
    ((5 : ℕ+), (7 : ℕ+)) ∈ tilingClosure windmillTiles :=
  mem_tilingClosure_iff.mpr ⟨windmillTiling⟩

private lemma windmill_small_height_width_dvd_five {h w : ℕ+}
    (hm : (h, w) ∈ tilingClosure windmillTiles) (hh : (h : ℕ) ≤ 2) : 5 ∣ (w : ℕ) := by
  rcases mem_tilingClosure_iff.mp hm with ⟨T⟩
  rw [T.width_eq_sum_row_zero]
  refine Finset.dvd_sum fun t ht ↦ ?_
  split_ifs
  · have hsub := T.cells_subset ht
    have ht_hpos : 0 < (t.height : ℕ) := t.height.pos
    have hbot : (t.rowStart + (t.height : ℕ) - 1, t.colStart) ∈ t.cells := by
      rw [PlacedTile.mem_cells]
      exact ⟨by omega, by omega, le_rfl, Nat.lt_add_of_pos_right t.width.pos⟩
    have hlt : t.rowStart + (t.height : ℕ) - 1 < (h : ℕ) := (mem_rectCells.mp (hsub hbot)).1
    have hht : (t.height : ℕ) ≤ 2 := by omega
    rcases T.size_mem t ht with hEq | hEq | hEq
    · have hw : (t.width : ℕ) = 5 := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ)) hEq
      rw [hw]
    · have hh4 : (t.height : ℕ) = 4 := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) hEq
      omega
    · have hh3 : (t.height : ℕ) = 3 := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) hEq
      omega
  · exact dvd_zero 5

private lemma windmill_five_not_small_width {w : ℕ+}
    (hm : ((5 : ℕ+), w) ∈ tilingClosure windmillTiles) (hw : (w : ℕ) ≤ 3) : False := by
  rcases mem_tilingClosure_iff.mp hm with ⟨T⟩
  have htile_h : ∀ t ∈ T.tiles, (t.height : ℕ) = 3 ∨ (t.height : ℕ) = 4 := by
    intro t ht
    have hsub := T.cells_subset ht
    have ht_wpos : 0 < (t.width : ℕ) := t.width.pos
    have hright : (t.rowStart, t.colStart + (t.width : ℕ) - 1) ∈ t.cells := by
      rw [PlacedTile.mem_cells]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right t.height.pos, by omega, by omega⟩
    have hlt : t.colStart + (t.width : ℕ) - 1 < (w : ℕ) := (mem_rectCells.mp (hsub hright)).2
    have hwt : (t.width : ℕ) ≤ 3 := by omega
    rcases T.size_mem t ht with hEq | hEq | hEq
    · have hw5 : (t.width : ℕ) = 5 := congrArg (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ)) hEq
      omega
    · exact Or.inr (congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) hEq)
    · exact Or.inl (congrArg (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℕ)) hEq)
  have hsum : (5 : ℕ) = ∑ t ∈ T.tiles, if t.colStart = 0 then (t.height : ℕ) else 0 :=
    T.height_eq_sum_col_zero
  let S₀ : Finset PlacedTile := T.tiles.filter fun t ↦ t.colStart = 0
  have hS₀ : ∑ t ∈ S₀, (t.height : ℕ) = 5 := by
    rw [Finset.sum_filter]
    exact hsum.symm
  have hge3 : ∀ t ∈ S₀, 3 ≤ (t.height : ℕ) := by
    intro t ht
    rcases htile_h t (Finset.mem_filter.mp ht).1 with h3 | h4 <;> omega
  have hle4 : ∀ t ∈ S₀, (t.height : ℕ) ≤ 4 := by
    intro t ht
    rcases htile_h t (Finset.mem_filter.mp ht).1 with h3 | h4 <;> omega
  have hcard_le : 3 * S₀.card ≤ 5 := by
    calc 3 * S₀.card = ∑ _t ∈ S₀, 3 := by simp [mul_comm]
      _ ≤ ∑ t ∈ S₀, (t.height : ℕ) := Finset.sum_le_sum hge3
      _ = 5 := hS₀
  have hcard_ge : 5 ≤ 4 * S₀.card := by
    calc 5 = ∑ t ∈ S₀, (t.height : ℕ) := hS₀.symm
      _ ≤ ∑ _t ∈ S₀, 4 := Finset.sum_le_sum hle4
      _ = 4 * S₀.card := by simp [mul_comm]
  omega

/-- The windmill rectangle `(5, 7)` is a prime element of `windmillTiles^{++}` that does not
belong to `windmillTiles` (`main.tex:940-941`). -/
theorem windmill_five_seven_mem_klarnerPrimes_notMem :
    ((5 : ℕ+), (7 : ℕ+)) ∈ klarnerPrimes (tilingClosure windmillTiles) ∧
    ((5 : ℕ+), (7 : ℕ+)) ∉ windmillTiles := by
  constructor
  · rw [mem_klarnerPrimes_iff (isKlarnerSystem_tilingClosure windmillTiles)]
    refine ⟨windmill_five_seven_mem_tilingClosure, ?_, ?_⟩
    · intro w₁ w₂ hwsum hw₁ hw₂
      have hval : (w₁ : ℕ) + (w₂ : ℕ) = 7 := by
        simpa [PNat.add_coe] using congrArg (fun x : ℕ+ ↦ (x : ℕ)) hwsum
      by_cases hw1 : (w₁ : ℕ) ≤ 3
      · exact windmill_five_not_small_width hw₁ hw1
      · exact windmill_five_not_small_width hw₂ (by omega)
    · intro h₁ h₂ hhsum hh₁ hh₂
      have hval : (h₁ : ℕ) + (h₂ : ℕ) = 5 := by
        simpa [PNat.add_coe] using congrArg (fun x : ℕ+ ↦ (x : ℕ)) hhsum
      by_cases hh1 : (h₁ : ℕ) ≤ 2
      · have h5 : 5 ∣ 7 := windmill_small_height_width_dvd_five hh₁ hh1
        omega
      · have h5 : 5 ∣ 7 := windmill_small_height_width_dvd_five hh₂ (by omega)
        omega
  · simp only [windmillTiles, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    decide

/-- The windmill rectangle `(5, 7)` admits no guillotine decomposition over
`{(1, 5), (4, 2), (3, 3)}` (`main.tex:385-387`). -/
theorem windmill_five_seven_notMem_guillotineClosure :
    ((5 : ℕ+), (7 : ℕ+)) ∉ guillotineClosure windmillTiles := by
  intro hm
  rcases windmill_five_seven_mem_klarnerPrimes_notMem with ⟨hprime, hnotF⟩
  rcases (mem_klarnerPrimes_iff (isKlarnerSystem_tilingClosure windmillTiles)).mp hprime with
    ⟨_, hnoH, hnoV⟩
  have hm' : GuillotineMem windmillTiles ((5 : ℕ+), (7 : ℕ+)) := mem_guillotineClosure_iff.mp hm
  generalize hp : ((5 : ℕ+), (7 : ℕ+)) = p at hm'
  cases hm' with
  | base hF => exact hnotF (hp ▸ hF)
  | horiz hm₁ hm₂ =>
    rcases Prod.mk.inj hp with ⟨rfl, hwsum⟩
    exact hnoH _ _ hwsum.symm
      (guillotineClosure_subset_tilingClosure _ (mem_guillotineClosure_iff.mpr hm₁))
      (guillotineClosure_subset_tilingClosure _ (mem_guillotineClosure_iff.mpr hm₂))
  | vert hm₁ hm₂ =>
    rcases Prod.mk.inj hp with ⟨hhsum, rfl⟩
    exact hnoV _ _ hhsum.symm
      (guillotineClosure_subset_tilingClosure _ (mem_guillotineClosure_iff.mpr hm₁))
      (guillotineClosure_subset_tilingClosure _ (mem_guillotineClosure_iff.mpr hm₂))

/-- Strict inclusion `F^{⊖⦶+} ⊂ F^{++}` witnessed by the windmill tile set (`main.tex:384-387`). -/
theorem windmill_strict_inclusion :
    guillotineClosure windmillTiles ⊂ tilingClosure windmillTiles :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨guillotineClosure_subset_tilingClosure windmillTiles, fun hEq ↦
      windmill_five_seven_notMem_guillotineClosure (hEq ▸ windmill_five_seven_mem_tilingClosure)⟩

/-- Positive non-degenerate witness for Corollary 7 (`cor:unified`): although
`windmillTiles^{⊖⦶+} ⊂ windmillTiles^{++}` strictly, both closures are asymptotically
cofinite. -/
theorem windmill_asymptoticallyCofinite :
    IsAsymptoticallyCofinite (guillotineClosure windmillTiles) ∧
    IsAsymptoticallyCofinite (tilingClosure windmillTiles) := by
  have hfin : windmillTiles.Finite := (Set.finite_singleton _).insert _ |>.insert _
  have h1 : (1 : ℕ+) ∈ tileHeights windmillTiles := mem_tileHeights.mpr ⟨5, Or.inl rfl⟩
  have hH : pnatSetGcd (tileHeights windmillTiles) = 1 :=
    Nat.dvd_one.mp (pnatSetGcd_dvd_of_mem h1)
  have hP : ∀ p ∈ tileWidthPrimes windmillTiles,
      pnatSetGcd (tileHeightsAvoid windmillTiles p) = 1 := by
    intro p hp
    rcases mem_tileWidthPrimes.mp hp with ⟨hprime, h, w, hmem, hdvd⟩
    rcases hmem with hEq | hEq | hEq
    · have hw : (w : ℕ) = 5 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
      have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp (hw ▸ hdvd)
      subst hp5
      have h3 : (3 : ℕ+) ∈ tileHeightsAvoid windmillTiles 5 :=
        mem_tileHeightsAvoid.mpr ⟨3, Or.inr (Or.inr rfl), by decide⟩
      have h4 : (4 : ℕ+) ∈ tileHeightsAvoid windmillTiles 5 :=
        mem_tileHeightsAvoid.mpr ⟨2, Or.inr (Or.inl rfl), by decide⟩
      exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h3) (pnatSetGcd_dvd_of_mem h4))
    · have hw : (w : ℕ) = 2 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hw ▸ hdvd)
      subst hp2
      have h1 : (1 : ℕ+) ∈ tileHeightsAvoid windmillTiles 2 :=
        mem_tileHeightsAvoid.mpr ⟨5, Or.inl rfl, by decide⟩
      exact Nat.dvd_one.mp (pnatSetGcd_dvd_of_mem h1)
    · have hw : (w : ℕ) = 3 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp (hw ▸ hdvd)
      subst hp3
      have h1 : (1 : ℕ+) ∈ tileHeightsAvoid windmillTiles 3 :=
        mem_tileHeightsAvoid.mpr ⟨5, Or.inl rfl, by decide⟩
      exact Nat.dvd_one.mp (pnatSetGcd_dvd_of_mem h1)
  have hG : IsAsymptoticallyCofinite (guillotineClosure windmillTiles) :=
    ((unified_characterization_finite hfin).out 3 1).mp (And.intro hH hP)
  exact ⟨hG, hG.mono (guillotineClosure_subset_tilingClosure _)⟩

/-! ### Example 3: Infinite witnesses for Theorem 9 (`thm:cofinite-arbitrary`) -/

/-- A non-degenerate infinite tile set (`h ≥ 2, w ≥ 2` for every tile) whose guillotine and
tiling closures are asymptotically cofinite. -/
def infinitePositiveTiles : Set (ℕ+ × ℕ+) :=
  { p | ∃ k : ℕ+, p = (k + 1, 3) } ∪ {((2 : ℕ+), (2 : ℕ+)), ((3 : ℕ+), (2 : ℕ+))}

/-- `infinitePositiveTiles` is infinite. -/
theorem infinitePositiveTiles_infinite : infinitePositiveTiles.Infinite := by
  have hinj : Function.Injective (fun k : ℕ+ ↦ (k + 1, (3 : ℕ+))) := by
    intro k₁ k₂ h
    have h1 : k₁ + 1 = k₂ + 1 := (Prod.mk.inj h).1
    exact PNat.coe_inj.mp (by
      have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h1
      simp only [PNat.add_coe, PNat.one_coe] at this
      omega)
  have hsub : Set.range (fun k : ℕ+ ↦ (k + 1, (3 : ℕ+))) ⊆ infinitePositiveTiles := by
    rintro _ ⟨k, rfl⟩
    exact Or.inl ⟨k, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub

/-- Non-degenerate positive witness for Theorem 9 (`thm:cofinite-arbitrary`):
`infinitePositiveTiles` is infinite and both its guillotine and tiling closures are
asymptotically cofinite. -/
theorem infinitePositiveTiles_asymptoticallyCofinite :
    IsAsymptoticallyCofinite (guillotineClosure infinitePositiveTiles) ∧
    IsAsymptoticallyCofinite (tilingClosure infinitePositiveTiles) := by
  have hH : pnatSetGcd (tileHeights infinitePositiveTiles) = 1 := by
    have h2 : (2 : ℕ+) ∈ tileHeights infinitePositiveTiles :=
      mem_tileHeights.mpr ⟨2, Or.inr (Or.inl rfl)⟩
    have h3 : (3 : ℕ+) ∈ tileHeights infinitePositiveTiles :=
      mem_tileHeights.mpr ⟨2, Or.inr (Or.inr rfl)⟩
    exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h2) (pnatSetGcd_dvd_of_mem h3))
  have hP : ∀ p ∈ tileWidthPrimes infinitePositiveTiles,
      pnatSetGcd (tileHeightsAvoid infinitePositiveTiles p) = 1 := by
    intro p hp
    rcases mem_tileWidthPrimes.mp hp with ⟨hprime, h, w, hmem, hdvd⟩
    rcases hmem with ⟨k, hEq⟩ | hEq | hEq
    · have hw : (w : ℕ) = 3 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp (hw ▸ hdvd)
      subst hp3
      have h2 : (2 : ℕ+) ∈ tileHeightsAvoid infinitePositiveTiles 3 :=
        mem_tileHeightsAvoid.mpr ⟨2, Or.inr (Or.inl rfl), by decide⟩
      have h3 : (3 : ℕ+) ∈ tileHeightsAvoid infinitePositiveTiles 3 :=
        mem_tileHeightsAvoid.mpr ⟨2, Or.inr (Or.inr rfl), by decide⟩
      exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h2) (pnatSetGcd_dvd_of_mem h3))
    · have hw : (w : ℕ) = 2 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hw ▸ hdvd)
      subst hp2
      have h2 : (2 : ℕ+) ∈ tileHeightsAvoid infinitePositiveTiles 2 :=
        mem_tileHeightsAvoid.mpr ⟨3, Or.inl ⟨1, rfl⟩, by decide⟩
      have h3 : (3 : ℕ+) ∈ tileHeightsAvoid infinitePositiveTiles 2 :=
        mem_tileHeightsAvoid.mpr ⟨3, Or.inl ⟨2, rfl⟩, by decide⟩
      exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h2) (pnatSetGcd_dvd_of_mem h3))
    · have hw : (w : ℕ) = 2 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hw ▸ hdvd)
      subst hp2
      have h2 : (2 : ℕ+) ∈ tileHeightsAvoid infinitePositiveTiles 2 :=
        mem_tileHeightsAvoid.mpr ⟨3, Or.inl ⟨1, rfl⟩, by decide⟩
      have h3 : (3 : ℕ+) ∈ tileHeightsAvoid infinitePositiveTiles 2 :=
        mem_tileHeightsAvoid.mpr ⟨3, Or.inl ⟨2, rfl⟩, by decide⟩
      exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h2) (pnatSetGcd_dvd_of_mem h3))
  have hG : IsAsymptoticallyCofinite (guillotineClosure infinitePositiveTiles) :=
    ((cofinite_arbitrary_characterization infinitePositiveTiles).out 3 1).mp (And.intro hH hP)
  exact ⟨hG, hG.mono (guillotineClosure_subset_tilingClosure _)⟩

/-- A non-degenerate infinite tile set with `gcd(H) = 1` and `gcd(W) = 1`, yet obstructed at
`p = 3` (`H_3 = {2}`), so its tiling closure is not asymptotically cofinite. -/
def infiniteObstructedTiles : Set (ℕ+ × ℕ+) :=
  { p | ∃ k : ℕ+, p = (2 * k + 1, 3) } ∪ ({((2 : ℕ+), (5 : ℕ+))} : Set (ℕ+ × ℕ+))

/-- `infiniteObstructedTiles` is infinite. -/
theorem infiniteObstructedTiles_infinite : infiniteObstructedTiles.Infinite := by
  have hinj : Function.Injective (fun k : ℕ+ ↦ (2 * k + 1, (3 : ℕ+))) := by
    intro k₁ k₂ h
    have h1 : 2 * k₁ + 1 = 2 * k₂ + 1 := (Prod.mk.inj h).1
    exact PNat.coe_inj.mp (by
      have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h1
      simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat] at this
      omega)
  have hsub : Set.range (fun k : ℕ+ ↦ (2 * k + 1, (3 : ℕ+))) ⊆ infiniteObstructedTiles := by
    rintro _ ⟨k, rfl⟩
    exact Or.inl ⟨k, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub

/-- Non-degenerate negative witness for Theorem 9 (`thm:cofinite-arbitrary`):
`infiniteObstructedTiles` has `gcd(H) = 1` and `gcd(W) = 1` yet fails asymptotic cofiniteness. -/
theorem infiniteObstructedTiles_not_asymptoticallyCofinite :
    pnatSetGcd (tileHeights infiniteObstructedTiles) = 1 ∧
    pnatSetGcd (tileWidths infiniteObstructedTiles) = 1 ∧
    ¬ IsAsymptoticallyCofinite (tilingClosure infiniteObstructedTiles) := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : (2 : ℕ+) ∈ tileHeights infiniteObstructedTiles :=
      mem_tileHeights.mpr ⟨5, Or.inr rfl⟩
    have h3 : (3 : ℕ+) ∈ tileHeights infiniteObstructedTiles :=
      mem_tileHeights.mpr ⟨3, Or.inl ⟨1, rfl⟩⟩
    exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h2) (pnatSetGcd_dvd_of_mem h3))
  · have h3 : (3 : ℕ+) ∈ tileWidths infiniteObstructedTiles :=
      mem_tileWidths.mpr ⟨3, Or.inl ⟨1, rfl⟩⟩
    have h5 : (5 : ℕ+) ∈ tileWidths infiniteObstructedTiles :=
      mem_tileWidths.mpr ⟨2, Or.inr rfl⟩
    exact Nat.dvd_one.mp (Nat.dvd_gcd (pnatSetGcd_dvd_of_mem h3) (pnatSetGcd_dvd_of_mem h5))
  · intro hcof
    rcases ((cofinite_arbitrary_characterization infiniteObstructedTiles).out 2 3).mp hcof with
      ⟨_, hP⟩
    have h3P : 3 ∈ tileWidthPrimes infiniteObstructedTiles :=
      mem_tileWidthPrimes.mpr ⟨by decide, 3, 3, Or.inl ⟨1, rfl⟩, dvd_refl 3⟩
    have hgcd1 := hP 3 h3P
    have h2dvd : 2 ∣ pnatSetGcd (tileHeightsAvoid infiniteObstructedTiles 3) := by
      rw [dvd_pnatSetGcd_iff]
      intro h hh
      rcases mem_tileHeightsAvoid.mp hh with ⟨w, ⟨k, hEq⟩ | hEq, hndvd⟩
      · have hw : (w : ℕ) = 3 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hEq
        rw [hw] at hndvd
        exact (hndvd (dvd_refl 3)).elim
      · have hh2 : (h : ℕ) = 2 := congrArg (fun q : ℕ+ × ℕ+ ↦ (q.1 : ℕ)) hEq
        rw [hh2]
    rw [hgcd1] at h2dvd
    omega

end Papers.arxiv_2608_24260
