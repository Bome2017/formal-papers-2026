module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.TarskiHardInstances

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 13: Spectral Adversary Reduction from `NOS_{n+1, n}` to `TARSKI(n', 2)` (`§4.3`, Appendix D)

This module proves Lemma 13 (`tarski_nos_reduction`, `lem:tarski-nos-reduction`, `main.tex:585-591`,
`main.tex:1099-1260`) for every `2 ≤ n`:
`SA(NOS_{n+1, n}) / 7 ≤ tarskiSpectralAdversary (tarskiGridSize n) 2`,
via the `7`-query chunk-boundary distinguisher cover on `\mathcal{T}(n')`, together with
`not_tarski_nos_reduction_one` documenting the `n = 1` degenerate boundary (`n' = 1`).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function Matrix PaperLib.Matrix PaperLib.Quantum

/-- Query singleton `{⟨i, j_δ⟩}` (of size `≤ 1`) testing whether `base + (C i).val < δ`. -/
private def thresholdQuerySet {n : ℕ} (i : Fin (n + 1)) (base δ : ℕ) :
    Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
  if h : base < δ ∧ δ < base + n then
    {⟨i, ⟨δ - base - 1, by omega⟩⟩}
  else
    ∅

private theorem card_thresholdQuerySet_le_one {n : ℕ} (i : Fin (n + 1)) (base δ : ℕ) :
    (thresholdQuerySet i base δ).card ≤ 1 := by
  dsimp only [thresholdQuerySet]
  split_ifs <;> simp

private theorem card_union6_le {α : Type*} [DecidableEq α] (A B C D E F : Finset α) :
    (A ∪ B ∪ C ∪ D ∪ E ∪ F).card ≤ A.card + B.card + C.card + D.card + E.card + F.card := by
  have h1 := card_union_le (A ∪ B ∪ C ∪ D ∪ E) F
  have h2 := card_union_le (A ∪ B ∪ C ∪ D) E
  have h3 := card_union_le (A ∪ B ∪ C) D
  have h4 := card_union_le (A ∪ B) C
  have h5 := card_union_le A B
  omega

private def NosCoverAt {n : ℕ} (hn : 2 ≤ n) (w : GridLattice (tarskiGridSize n) 2) : Prop :=
  ∃ V : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n), V.card ≤ 7 ∧
    ∀ x y : Fin (n + 1) × (Fin (n + 1) → Fin n),
      tarskiHardFn hn x.1 x.2 w ≠ tarskiHardFn hn y.1 y.2 w →
        ∃ p ∈ V, nosParamVal (n + 1) n x p ≠ nosParamVal (n + 1) n y p

private theorem lt_threshold_iff_of_eq_on_thresholdQuerySet {n : ℕ}
    {ℓ₁ ℓ₂ : Fin (n + 1)} {C₁ C₂ : Fin (n + 1) → Fin n}
    (i : Fin (n + 1)) (base δ : ℕ)
    (heq : ∀ q ∈ thresholdQuerySet i base δ,
      nosParamVal (n + 1) n (ℓ₁, C₁) q = nosParamVal (n + 1) n (ℓ₂, C₂) q) :
    base + (C₁ i).val < δ ↔ base + (C₂ i).val < δ := by
  dsimp only [thresholdQuerySet] at heq
  by_cases h : base < δ ∧ δ < base + n
  · simp only [h, and_self, ↓reduceDIte, mem_singleton, forall_eq] at heq
    set j : Fin n := ⟨δ - base - 1, by omega⟩
    have hright (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n) :
        nosParamVal (n + 1) n (ℓ, C) ⟨i, j⟩ = HSOSSymbol.rightArrow ↔ j < C i := by
      rw [nosParamVal_apply]
      by_cases hlt : j < C i
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> simp
    have hj_iff : j < C₁ i ↔ j < C₂ i := by
      rw [← hright ℓ₁ C₁, ← hright ℓ₂ C₂, heq]
    have h1 : base + (C₁ i).val < δ ↔ ¬ j < C₁ i := by
      simp only [Fin.lt_def, j]; omega
    have h2 : base + (C₂ i).val < δ ↔ ¬ j < C₂ i := by
      simp only [Fin.lt_def, j]; omega
    rw [h1, h2, hj_iff]
  · have hcases : δ ≤ base ∨ base + n ≤ δ := by omega
    rcases hcases with hle | hge
    · exact ⟨fun h1 ↦ by omega, fun h2 ↦ by omega⟩
    · have hc1 := (C₁ i).isLt
      have hc2 := (C₂ i).isLt
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private structure NosOrderEq {n : ℕ} (ℓ₁ ℓ₂ : Fin (n + 1)) (C₁ C₂ : Fin (n + 1) → Fin n)
    (i : Fin (n + 1)) (j : Fin n) : Prop where
  lt_iff : j < C₁ i ↔ j < C₂ i
  gt_iff : C₁ i < j ↔ C₂ i < j
  eq_iff : C₁ i = j ↔ C₂ i = j
  orient : C₁ i = j → (i < ℓ₁ ↔ i < ℓ₂) ∧ (i = ℓ₁ ↔ i = ℓ₂) ∧ (ℓ₁ < i ↔ ℓ₂ < i)

private theorem nosParamVal_order_iff_raw {n : ℕ}
    {ℓ₁ ℓ₂ : Fin (n + 1)} {C₁ C₂ : Fin (n + 1) → Fin n}
    {i : Fin (n + 1)} {j : Fin n}
    (heq : nosParamVal (n + 1) n (ℓ₁, C₁) ⟨i, j⟩ =
      nosParamVal (n + 1) n (ℓ₂, C₂) ⟨i, j⟩) :
    (j < C₁ i ↔ j < C₂ i) ∧ (C₁ i < j ↔ C₂ i < j) ∧ (C₁ i = j ↔ C₂ i = j) ∧
      (C₁ i = j → (i < ℓ₁ ↔ i < ℓ₂) ∧ (i = ℓ₁ ↔ i = ℓ₂) ∧ (ℓ₁ < i ↔ ℓ₂ < i)) := by
  have hform := fun (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n) ↦
    nosParamVal_apply ℓ C i j
  rw [hform, hform] at heq
  by_cases h1lt : j < C₁ i
  · simp only [h1lt, ↓reduceIte] at heq
    have h2lt : j < C₂ i := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at heq
      split_ifs at heq
    exact ⟨by simp [h1lt, h2lt], by simp [not_lt.mpr h1lt.le, not_lt.mpr h2lt.le],
      by simp [h1lt.ne', h2lt.ne'], fun h ↦ absurd h.symm h1lt.ne⟩
  · simp only [h1lt, ↓reduceIte] at heq
    by_cases h1eq : j = C₁ i
    · rw [ite_eq_left h1eq] at heq
      have h2nl : ¬ j < C₂ i := by
        intro h2lt; rw [ite_eq_left h2lt] at heq; split_ifs at heq
      have h2eq : j = C₂ i := by
        by_contra h2ne; rw [ite_eq_right h2nl, ite_eq_right h2ne] at heq; split_ifs at heq
      rw [ite_eq_right h2nl, ite_eq_left h2eq] at heq
      refine ⟨by simp [h1lt, h2nl], by simp [← h1eq, ← h2eq],
        by simp [h1eq.symm, h2eq.symm], fun _ ↦ ?_⟩
      by_cases hi1 : i < ℓ₁
      · rw [ite_eq_left hi1] at heq
        have hi2 : i < ℓ₂ := by
          by_contra hnot; rw [ite_eq_right hnot] at heq; split_ifs at heq
        exact ⟨by simp [hi1, hi2], by simp [hi1.ne, hi2.ne],
          by simp [not_lt.mpr hi1.le, not_lt.mpr hi2.le]⟩
      · rw [ite_eq_right hi1] at heq
        by_cases he1 : i = ℓ₁
        · rw [ite_eq_left he1] at heq
          have he2 : i = ℓ₂ := by
            by_contra hne2
            by_cases hi2 : i < ℓ₂
            · rw [ite_eq_left hi2] at heq; cases heq
            · rw [ite_eq_right hi2, ite_eq_right hne2] at heq; cases heq
          exact ⟨by simp [← he1, ← he2], ⟨fun _ ↦ he2, fun _ ↦ he1⟩, by simp [← he1, ← he2]⟩
        · rw [ite_eq_right he1] at heq
          have hgt1 : ℓ₁ < i := lt_of_le_of_ne (not_lt.mp hi1) (Ne.symm he1)
          have hgt2 : ℓ₂ < i := by
            by_contra hnot
            by_cases hi2 : i < ℓ₂
            · rw [ite_eq_left hi2] at heq; cases heq
            · have he2 : i = ℓ₂ := Fin.ext (by have := not_lt.mp hnot; have := not_lt.mp hi2; omega)
              rw [ite_eq_right hi2, ite_eq_left he2] at heq; cases heq
          exact ⟨by simp [hi1, not_lt.mpr hgt2.le], by simp [he1, hgt2.ne'],
            by simp [hgt1, hgt2]⟩
    · rw [ite_eq_right h1eq] at heq
      have h1gt : C₁ i < j := lt_of_le_of_ne (not_lt.mp h1lt) (Ne.symm h1eq)
      have h2gt : C₂ i < j := by
        by_contra hnot
        by_cases h2lt : j < C₂ i
        · rw [ite_eq_left h2lt] at heq; cases heq
        · have h2eq : j = C₂ i := Fin.ext (by have := not_lt.mp hnot; have := not_lt.mp h2lt; omega)
          rw [ite_eq_right h2lt, ite_eq_left h2eq] at heq
          split_ifs at heq
      exact ⟨by simp [h1lt, not_lt.mpr h2gt.le], by simp [h1gt, h2gt],
        by simp [h1gt.ne, h2gt.ne], fun h ↦ absurd h h1gt.ne⟩

private theorem nosParamVal_order_iff {n : ℕ}
    {ℓ₁ ℓ₂ : Fin (n + 1)} {C₁ C₂ : Fin (n + 1) → Fin n} {i : Fin (n + 1)} {j : Fin n}
    (heq : nosParamVal (n + 1) n (ℓ₁, C₁) ⟨i, j⟩ =
      nosParamVal (n + 1) n (ℓ₂, C₂) ⟨i, j⟩) :
    NosOrderEq ℓ₁ ℓ₂ C₁ C₂ i j := by
  obtain ⟨h1, h2, h3, h4⟩ := nosParamVal_order_iff_raw heq
  exact ⟨h1, h2, h3, h4⟩

private theorem tarskiHardFn_eq_of_lt {n : ℕ} (hn : 2 ≤ n)
    (ℓ₁ ℓ₂ : Fin (n + 1)) (C₁ C₂ : Fin (n + 1) → Fin n)
    {w : GridLattice (tarskiGridSize n) 2}
    (h₁ : (w 0).val <
      (chunkedSpine hn C₁ ⟨grid2Sum w, grid2Sum_lt (pos_tarskiGridSize (by omega)) w⟩ 0).val)
    (h₂ : (w 0).val <
      (chunkedSpine hn C₂ ⟨grid2Sum w, grid2Sum_lt (pos_tarskiGridSize (by omega)) w⟩ 0).val) :
    tarskiHardFn hn ℓ₁ C₁ w = tarskiHardFn hn ℓ₂ C₂ w := by
  rw [tarskiHardFn_eq, tarskiHardFn_eq, herringbone_eq_of_lt _ _ h₁, herringbone_eq_of_lt _ _ h₂]

private theorem tarskiHardFn_eq_of_gt {n : ℕ} (hn : 2 ≤ n)
    (ℓ₁ ℓ₂ : Fin (n + 1)) (C₁ C₂ : Fin (n + 1) → Fin n)
    {w : GridLattice (tarskiGridSize n) 2}
    (h₁ : (chunkedSpine hn C₁ ⟨grid2Sum w, grid2Sum_lt (pos_tarskiGridSize (by omega)) w⟩ 0).val <
      (w 0).val)
    (h₂ : (chunkedSpine hn C₂ ⟨grid2Sum w, grid2Sum_lt (pos_tarskiGridSize (by omega)) w⟩ 0).val <
      (w 0).val) :
    tarskiHardFn hn ℓ₁ C₁ w = tarskiHardFn hn ℓ₂ C₂ w := by
  rw [tarskiHardFn_eq, tarskiHardFn_eq, herringbone_eq_of_gt _ _ h₁, herringbone_eq_of_gt _ _ h₂]

private theorem tarskiHardFn_of_x_eq_up {n : ℕ} (hn : 2 ≤ n)
    (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n)
    {w : GridLattice (tarskiGridSize n) 2}
    (hx : (chunkedSpine hn C
      ⟨grid2Sum w, grid2Sum_lt (pos_tarskiGridSize (by omega)) w⟩ 0).val = (w 0).val)
    (hup : grid2Sum w < tarskiChunkBound n ℓ) :
    tarskiHardFn hn ℓ C w =
      chunkedSpine hn C ⟨grid2Sum w + 1, by
        have := tarskiChunkBound_lt_max (Nat.one_le_of_lt hn) ℓ; omega⟩ := by
  rw [tarskiHardFn_eq]
  exact herringbone_eq_of_eq_lt _ _ hx hup

private theorem tarskiHardFn_of_x_eq_down {n : ℕ} (hn : 2 ≤ n)
    (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n)
    {w : GridLattice (tarskiGridSize n) 2}
    (hx : (chunkedSpine hn C
      ⟨grid2Sum w, grid2Sum_lt (pos_tarskiGridSize (by omega)) w⟩ 0).val = (w 0).val)
    (hdn : tarskiChunkBound n ℓ < grid2Sum w) :
    tarskiHardFn hn ℓ C w =
      chunkedSpine hn C ⟨grid2Sum w - 1, by
        have := grid2Sum_lt (pos_tarskiGridSize (Nat.one_le_of_lt hn)) w; omega⟩ := by
  rw [tarskiHardFn_eq]
  exact herringbone_eq_of_eq_gt _ _ hx hdn

private theorem nosCoverAt_outer {n : ℕ} (hn : 2 ≤ n) (w : GridLattice (tarskiGridSize n) 2)
    (hout : grid2Sum w < chunkSum n 0 ∨ chunkSum n (n * (n + 2)) < grid2Sum w ∨
      ∃ i : Fin (n + 1), grid2Sum w = tarskiChunkBound n i) :
    NosCoverAt hn w := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize hn1
  have hmain : NosCoverAt hn w := by
    set c := grid2Sum w
    have hc_lt : c < 2 * tarskiGridSize n - 1 := grid2Sum_lt hn' w
    -- Case 1 (`c < chunkSum n 0`): initial triangle `(0, 0) → B^{Bound(0)}` (`|V| ≤ 3`).
    by_cases h_init : c < chunkSum n 0
    · let u0 : GridLattice (tarskiGridSize n) 2 := mkGrid2 ⟨0, hn'⟩ ⟨0, hn'⟩
      let S₁ : Set (GridLattice (tarskiGridSize n) 2) := {u0}
      let S₂ := boundarySet n (chunkSum n 0)
      have hS₁ : ∀ u ∈ S₁, grid2Sum u = 0 := fun u hu ↦ by rw [hu]; rfl
      have hS₂ : ∀ v ∈ S₂, grid2Sum v = chunkSum n 0 := fun _ hv ↦ hv.1
      have huv : ∀ u ∈ S₁, ∀ v ∈ S₂, u ≤ v := fun u hu v _ ↦ by
        rw [hu, grid2_le_iff]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      obtain ⟨δ₁, δ₂, _, δ₄, h1, h2, h3, h4, h5, _, _⟩ :=
        point_sliding_contiguous_regions_right hS₁ hS₂ huv w (Nat.zero_le c) h_init.le
          (Set.mem_singleton u0)
      let i0 : Fin (n + 1) := ⟨0, by omega⟩
      have h0_lt_max : chunkSum n 0 < 2 * tarskiGridSize n - 1 := by
        simpa [tarskiChunkBound_eq, i0] using tarskiChunkBound_lt_max hn1 i0
      let V := thresholdQuerySet i0 0 δ₁.val ∪ thresholdQuerySet i0 0 δ₂.val ∪
        thresholdQuerySet i0 0 δ₄.val
      have hV_card : V.card ≤ 7 := by
        have hc1 := card_thresholdQuerySet_le_one i0 0 δ₁.val
        have hc2 := card_thresholdQuerySet_le_one i0 0 δ₂.val
        have hc4 := card_thresholdQuerySet_le_one i0 0 δ₄.val
        have hcup := (card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add hc1 hc2)) hc4)
        dsimp only [V]; omega
      refine ⟨V, hV_card, fun x y hneq ↦ ?_⟩
      by_contra hno
      push Not at hno
      have ht₁ := lt_threshold_iff_of_eq_on_thresholdQuerySet i0 0 δ₁.val
        (fun q hq ↦ hno q (mem_union_left _ (mem_union_left _ hq)))
      have ht₂ := lt_threshold_iff_of_eq_on_thresholdQuerySet i0 0 δ₂.val
        (fun q hq ↦ hno q (mem_union_left _ (mem_union_right _ hq)))
      have ht₄ := lt_threshold_iff_of_eq_on_thresholdQuerySet i0 0 δ₄.val
        (fun q hq ↦ hno q (mem_union_right _ hq))
      rw [Nat.zero_add, Nat.zero_add] at ht₁ ht₂ ht₄
      have hv_mem (C : Fin (n + 1) → Fin n) :
          boundaryPoint hn1 (Nat.zero_le _) (C i0) ∈ S₂ := by
        dsimp only [S₂]
        rw [(region_boundary_size_n hn1 (Nat.zero_le _)).1]
        exact ⟨C i0, rfl⟩
      have hsp_eq (C : Fin (n + 1) → Fin n) :
          chunkedSpine hn C ⟨c, hc_lt⟩ =
            gridLine (c := c) (huv u0 (Set.mem_singleton u0) _ (hv_mem C))
              (by simp [u0])
              (by rw [grid2Sum_boundaryPoint]; exact h_init.le) :=
        chunkedSpine_initial_segment hn C ⟨c, hc_lt⟩ h_init.le
      have hsp_eq1 (C : Fin (n + 1) → Fin n) :
          chunkedSpine hn C ⟨c + 1, by omega⟩ =
            gridLine (c := c + 1) (huv u0 (Set.mem_singleton u0) _ (hv_mem C))
              (by simp [u0])
              (by rw [grid2Sum_boundaryPoint]; exact h_init) :=
        chunkedSpine_initial_segment hn C ⟨c + 1, by omega⟩ (by dsimp only; omega)
      have hc_lt_b (ℓ : Fin (n + 1)) : c < tarskiChunkBound n ℓ := by
        have h0le : tarskiChunkBound n i0 ≤ tarskiChunkBound n ℓ :=
          (tarskiChunkBound_strictMono hn).monotone (Fin.zero_le ℓ)
        simp only [tarskiChunkBound_eq, i0, Nat.mul_zero] at h0le ⊢
        omega
      have heq_fn : tarskiHardFn hn x.1 x.2 w = tarskiHardFn hn y.1 y.2 w := by
        by_cases hcase1 : (x.2 i0).val < δ₁.val
        · have hy1 : (y.2 i0).val < δ₁.val := ht₁.mp hcase1
          refine tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2 ?_ ?_
          · rw [hsp_eq x.2]; exact h1 _ (hv_mem x.2) (by simpa [i0] using hcase1)
          · rw [hsp_eq y.2]; exact h1 _ (hv_mem y.2) (by simpa [i0] using hy1)
        · by_cases hcase4 : (x.2 i0).val < δ₄.val
          · have hy1 : δ₁.val ≤ (y.2 i0).val := by omega
            have hy4 : (y.2 i0).val < δ₄.val := ht₄.mp hcase4
            have hx_eq : chunkedSpine hn x.2 ⟨c, hc_lt⟩ = w := by
              rw [hsp_eq x.2]
              exact h2 _ (hv_mem x.2) (by simpa [i0] using not_lt.mp hcase1)
                (by simpa [i0] using hcase4)
            have hy_eq : chunkedSpine hn y.2 ⟨c, hc_lt⟩ = w := by
              rw [hsp_eq y.2]
              exact h2 _ (hv_mem y.2) (by simpa [i0] using hy1) (by simpa [i0] using hy4)
            rw [tarskiHardFn_of_x_eq_up hn x.1 x.2 (congrArg (fun u ↦ (u 0).val) hx_eq)
                (hc_lt_b x.1),
              tarskiHardFn_of_x_eq_up hn y.1 y.2 (congrArg (fun u ↦ (u 0).val) hy_eq)
                (hc_lt_b y.1),
              hsp_eq1 x.2, hsp_eq1 y.2]
            by_cases hcase2 : (x.2 i0).val < δ₂.val
            · have hy2 : (y.2 i0).val < δ₂.val := ht₂.mp hcase2
              have hstep_x := h4 h_init _ (hv_mem x.2) (by simpa [i0] using not_lt.mp hcase1)
                (by simpa [i0] using hcase2)
              have hstep_y := h4 h_init _ (hv_mem y.2) (by simpa [i0] using hy1)
                (by simpa [i0] using hy2)
              have hwx := h2 _ (hv_mem x.2) (by simpa [i0] using not_lt.mp hcase1)
                (by simpa [i0] using hcase4)
              have hwy := h2 _ (hv_mem y.2) (by simpa [i0] using hy1) (by simpa [i0] using hy4)
              dsimp only at hstep_x hstep_y
              rw [hwx] at hstep_x; rw [hwy] at hstep_y
              exact grid2_ext (hstep_x.1.trans hstep_y.1.symm) (hstep_x.2.trans hstep_y.2.symm)
            · have hy2 : δ₂.val ≤ (y.2 i0).val := by omega
              have hstep_x := h5 h_init _ (hv_mem x.2) (by simpa [i0] using not_lt.mp hcase2)
                (by simpa [i0] using hcase4)
              have hstep_y := h5 h_init _ (hv_mem y.2) (by simpa [i0] using hy2)
                (by simpa [i0] using hy4)
              have hwx := h2 _ (hv_mem x.2) (by simpa [i0] using not_lt.mp hcase1)
                (by simpa [i0] using hcase4)
              have hwy := h2 _ (hv_mem y.2) (by simpa [i0] using hy1) (by simpa [i0] using hy4)
              dsimp only at hstep_x hstep_y
              rw [hwx] at hstep_x; rw [hwy] at hstep_y
              exact grid2_ext (hstep_x.1.trans hstep_y.1.symm) (hstep_x.2.trans hstep_y.2.symm)
          · have hy4 : δ₄.val ≤ (y.2 i0).val := by omega
            refine tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2 ?_ ?_
            · rw [hsp_eq x.2]; exact h3 _ (hv_mem x.2) (by simpa [i0] using not_lt.mp hcase4)
            · rw [hsp_eq y.2]; exact h3 _ (hv_mem y.2) (by simpa [i0] using hy4)
      exact hneq heq_fn
    -- Case 2 (`chunkSum n (n * (n + 2)) < c`): final triangle `B^{Bound(n)} → (n'-1, n'-1)`.
    · by_cases h_final : chunkSum n (n * (n + 2)) < c
      · let vTop : GridLattice (tarskiGridSize n) 2 :=
          mkGrid2 ⟨tarskiGridSize n - 1, by omega⟩ ⟨tarskiGridSize n - 1, by omega⟩
        let S₁ := boundarySet n (chunkSum n (n * (n + 2)))
        let S₂ : Set (GridLattice (tarskiGridSize n) 2) := {vTop}
        have hS₁ : ∀ u ∈ S₁, grid2Sum u = chunkSum n (n * (n + 2)) := fun _ hu ↦ hu.1
        have hS₂ : ∀ v ∈ S₂, grid2Sum v = 2 * tarskiGridSize n - 2 := fun v hv ↦ by
          rw [hv]; simp only [vTop, grid2Sum_mkGrid2]; omega
        have huv : ∀ u ∈ S₁, ∀ v ∈ S₂, u ≤ v := fun u _ v hv ↦ by
          rw [hv, grid2_le_iff]
          exact ⟨by have := (u 0).isLt; simp only [vTop, mkGrid2_zero]; omega,
            by have := (u 1).isLt; simp only [vTop, mkGrid2_one]; omega⟩
        obtain ⟨δ₁, _, δ₃, δ₄, h1, h2, h3, _, _, h6, h7⟩ :=
          point_sliding_contiguous_regions_left hS₁ hS₂ huv w h_final.le (by omega)
            (Set.mem_singleton vTop)
        let iN : Fin (n + 1) := ⟨n, by omega⟩
        let base := (n - 1) * (n * (n + 2))
        let V := thresholdQuerySet iN base δ₁.val ∪ thresholdQuerySet iN base δ₃.val ∪
          thresholdQuerySet iN base δ₄.val
        have hV_card : V.card ≤ 7 := by
          have hc1 := card_thresholdQuerySet_le_one iN base δ₁.val
          have hc3 := card_thresholdQuerySet_le_one iN base δ₃.val
          have hc4 := card_thresholdQuerySet_le_one iN base δ₄.val
          have hcup := (card_union_le _ _).trans (Nat.add_le_add
            ((card_union_le _ _).trans (Nat.add_le_add hc1 hc3)) hc4)
          dsimp only [V]; omega
        refine ⟨V, hV_card, fun x y hneq ↦ ?_⟩
        by_contra hno
        push Not at hno
        have ht₁ := lt_threshold_iff_of_eq_on_thresholdQuerySet iN base δ₁.val
          (fun q hq ↦ hno q (mem_union_left _ (mem_union_left _ hq)))
        have ht₃ := lt_threshold_iff_of_eq_on_thresholdQuerySet iN base δ₃.val
          (fun q hq ↦ hno q (mem_union_left _ (mem_union_right _ hq)))
        have ht₄ := lt_threshold_iff_of_eq_on_thresholdQuerySet iN base δ₄.val
          (fun q hq ↦ hno q (mem_union_right _ hq))
        have hu_mem (C : Fin (n + 1) → Fin n) :
            boundaryPoint hn1 le_rfl (C iN) ∈ S₁ := by
          dsimp only [S₁]; rw [(region_boundary_size_n hn1 le_rfl).1]; exact ⟨C iN, rfl⟩
        have hsp_eq (C : Fin (n + 1) → Fin n) :
            chunkedSpine hn C ⟨c, hc_lt⟩ =
              gridLine (c := c) (huv _ (hu_mem C) vTop (Set.mem_singleton vTop))
                (by rw [grid2Sum_boundaryPoint]; exact h_final.le)
                (by simp only [vTop, grid2Sum_mkGrid2]; omega) :=
          chunkedSpine_final_segment hn C ⟨c, hc_lt⟩ h_final.le
        have hsp_eqm1 (C : Fin (n + 1) → Fin n) :
            chunkedSpine hn C ⟨c - 1, by omega⟩ =
              gridLine (c := c - 1) (huv _ (hu_mem C) vTop (Set.mem_singleton vTop))
                (by rw [grid2Sum_boundaryPoint]; omega)
                (by simp only [vTop, grid2Sum_mkGrid2]; omega) :=
          chunkedSpine_final_segment hn C ⟨c - 1, by omega⟩ (by dsimp only; omega)
        have hc_gt_b (ℓ : Fin (n + 1)) : tarskiChunkBound n ℓ < c := by
          have hleN : tarskiChunkBound n ℓ ≤ tarskiChunkBound n iN :=
            (tarskiChunkBound_strictMono hn).monotone
              (Fin.mk_le_mk.mpr (by have := ℓ.isLt; omega))
          simp only [tarskiChunkBound_eq, iN] at hleN ⊢
          rw [show (n + 2) * n = n * (n + 2) by ring] at hleN
          omega
        have heq_fn : tarskiHardFn hn x.1 x.2 w = tarskiHardFn hn y.1 y.2 w := by
          by_cases hcase1 : base + (x.2 iN).val < δ₁.val
          · have hy1 : base + (y.2 iN).val < δ₁.val := ht₁.mp hcase1
            refine tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2 ?_ ?_
            · rw [hsp_eq x.2]; exact h1 _ (hu_mem x.2) hcase1
            · rw [hsp_eq y.2]; exact h1 _ (hu_mem y.2) hy1
          · by_cases hcase4 : base + (x.2 iN).val < δ₄.val
            · have hy1 : δ₁.val ≤ base + (y.2 iN).val := by omega
              have hy4 : base + (y.2 iN).val < δ₄.val := ht₄.mp hcase4
              have hx_eq : chunkedSpine hn x.2 ⟨c, hc_lt⟩ = w := by
                rw [hsp_eq x.2]; exact h2 _ (hu_mem x.2) (not_lt.mp hcase1) hcase4
              have hy_eq : chunkedSpine hn y.2 ⟨c, hc_lt⟩ = w := by
                rw [hsp_eq y.2]; exact h2 _ (hu_mem y.2) hy1 hy4
              rw [tarskiHardFn_of_x_eq_down hn x.1 x.2 (congrArg (fun u ↦ (u 0).val) hx_eq)
                  (hc_gt_b x.1),
                tarskiHardFn_of_x_eq_down hn y.1 y.2 (congrArg (fun u ↦ (u 0).val) hy_eq)
                  (hc_gt_b y.1),
                hsp_eqm1 x.2, hsp_eqm1 y.2]
              by_cases hcase3 : base + (x.2 iN).val < δ₃.val
              · have hy3 : base + (y.2 iN).val < δ₃.val := ht₃.mp hcase3
                have hstep_x := h6 h_final _ (hu_mem x.2) (not_lt.mp hcase1) hcase3
                have hstep_y := h6 h_final _ (hu_mem y.2) hy1 hy3
                have hwx := h2 _ (hu_mem x.2) (not_lt.mp hcase1) hcase4
                have hwy := h2 _ (hu_mem y.2) hy1 hy4
                dsimp only at hstep_x hstep_y
                rw [hwx] at hstep_x; rw [hwy] at hstep_y
                exact grid2_ext (by omega) (by omega)
              · have hy3 : δ₃.val ≤ base + (y.2 iN).val := by omega
                have hstep_x := h7 h_final _ (hu_mem x.2) (not_lt.mp hcase3) hcase4
                have hstep_y := h7 h_final _ (hu_mem y.2) hy3 hy4
                have hwx := h2 _ (hu_mem x.2) (not_lt.mp hcase1) hcase4
                have hwy := h2 _ (hu_mem y.2) hy1 hy4
                dsimp only at hstep_x hstep_y
                rw [hwx] at hstep_x; rw [hwy] at hstep_y
                exact grid2_ext (by omega) (by omega)
            · have hy4 : δ₄.val ≤ base + (y.2 iN).val := by omega
              refine tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2 ?_ ?_
              · rw [hsp_eq x.2]; exact h3 _ (hu_mem x.2) (not_lt.mp hcase4)
              · rw [hsp_eq y.2]; exact h3 _ (hu_mem y.2) hy4
        exact hneq heq_fn
      -- Case 3 (`∃ i, c = tarskiChunkBound n i`): on a chunk boundary sum (`|V| ≤ 1`).
      · by_cases h_on_bound : ∃ i : Fin (n + 1), c = tarskiChunkBound n i
        · obtain ⟨i, hc_bi⟩ := h_on_bound
          have hp_i : (n + 2) * i.val ≤ n * (n + 2) := chunkBoundIdx_le i
          by_cases hw_in_B : w ∈ boundarySet n c
          · rw [hc_bi, tarskiChunkBound_eq] at hw_in_B
            rw [(region_boundary_size_n hn1 hp_i).1] at hw_in_B
            obtain ⟨j, rfl⟩ := hw_in_B
            refine ⟨{⟨i, j⟩}, by simp, fun x y hneq ↦ ⟨⟨i, j⟩, mem_singleton_self _, ?_⟩⟩
            intro heq
            exact hneq ((tarskiHardFn_eq_at_chunkBound_iff hn x.1 y.1 x.2 y.2 i j).mpr heq)
          · refine ⟨∅, Nat.zero_le _, fun x y hneq ↦ ?_⟩
            exfalso
            have hw_out : (n : ℤ) - 1 < |((w 0).val : ℤ) - ((w 1).val : ℤ)| := by
              by_contra hle; push Not at hle; exact hw_in_B ⟨rfl, hle⟩
            have hsum_eq : (w 0).val + (w 1).val = 2 * (n - 1) * ((n + 2) * i.val) + (n - 1) := by
              simpa [c, grid2Sum_apply, tarskiChunkBound_eq, chunkSum_eq] using hc_bi
            have hsp_x (C : Fin (n + 1) → Fin n) :
                (chunkedSpine hn C ⟨c, hc_lt⟩ 0).val =
                  (n - 1) * ((n + 2) * i.val) + (C i).val := by
              have hfin : (⟨c, hc_lt⟩ : Fin (2 * tarskiGridSize n - 1)) =
                  ⟨chunkSum n ((n + 2) * i.val), by
                    rw [← tarskiChunkBound_eq]; exact tarskiChunkBound_lt_max hn1 i⟩ :=
                Fin.ext (hc_bi.trans (tarskiChunkBound_eq n i))
              rw [hfin, chunkedSpine_at_boundary hn C hp_i, chunkedWaypointIdx_mul_n_add_two]
              exact boundaryPoint_zero_val _ hp_i (C i)
            have hcases : (w 0).val < (n - 1) * ((n + 2) * i.val) ∨
                (n - 1) * ((n + 2) * i.val) + n ≤ (w 0).val := by
              have h2 := mul_assoc 2 (n - 1) ((n + 2) * i.val)
              rw [lt_abs] at hw_out; omega
            rcases hcases with hlow | hhigh
            · exact hneq (tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2
                (by rw [hsp_x]; omega) (by rw [hsp_x]; omega))
            · exact hneq (tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2
                (by rw [hsp_x]; have := (x.2 i).isLt; omega)
                (by rw [hsp_x]; have := (y.2 i).isLt; omega))
        · rcases hout with h | h | h
          · exact absurd h h_init
          · exact absurd h h_final
          · exact absurd h h_on_bound
  exact hmain

private theorem chunkedWaypointIdx_pred_eval {n : ℕ} (C : Fin (n + 1) → Fin n)
    {p₀ : ℕ} {α₀ : Fin n} {β₀ : Fin (n + 2)} {iα₀ iα1₀ : Fin (n + 1)}
    (hp_lt : p₀ < n * (n + 2)) (hp_decomp : (n + 2) * α₀.val + β₀.val = p₀)
    (hβ_pos : 1 ≤ β₀.val) (hiα_val : iα₀.val = α₀.val) (hiα1_val : iα1₀.val = α₀.val + 1) :
    chunkedWaypointIdx C (p₀ - 1) =
      if β₀.val - 1 ≤ (C iα₀).val + 1 then C iα₀ else C iα1₀ := by
  have hpm1_decomp : (n + 2) * α₀.val + (β₀.val - 1) = p₀ - 1 := by omega
  have hα_eq : (⟨α₀.val, by have := α₀.isLt; omega⟩ : Fin (n + 1)) = iα₀ := Fin.ext hiα_val.symm
  have hα1_eq : (⟨α₀.val + 1, by have := α₀.isLt; omega⟩ : Fin (n + 1)) = iα1₀ :=
    Fin.ext hiα1_val.symm
  have hlt_pm1 : p₀ - 1 < n * (n + 2) := by omega
  rw [chunkedWaypointIdx_of_lt C hlt_pm1]
  have hdiv : (p₀ - 1) / (n + 2) = α₀.val := by
    rw [← hpm1_decomp, Nat.add_comm ((n + 2) * α₀.val), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by have := β₀.isLt; omega), Nat.zero_add]
  have hmod : (p₀ - 1) % (n + 2) = β₀.val - 1 := by
    rw [← hpm1_decomp, Nat.add_comm ((n + 2) * α₀.val), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := β₀.isLt; omega)]
  simp only [hdiv, hmod]
  by_cases h : β₀.val - 1 ≤ (C iα₀).val + 1
  · have h' : β₀.val - 1 ≤ (C ⟨α₀.val, by have := α₀.isLt; omega⟩).val + 1 := by rwa [hα_eq]
    rw [ite_eq_left h', ite_eq_left h, hα_eq]
  · have h' : ¬ β₀.val - 1 ≤ (C ⟨α₀.val, by have := α₀.isLt; omega⟩).val + 1 := by rwa [hα_eq]
    rw [ite_eq_right h', ite_eq_right h, hα1_eq]

private theorem nosCoverAt_case5a {n : ℕ} (hn : 2 ≤ n) (w : GridLattice (tarskiGridSize n) 2)
    (h_on_bound : ∀ i : Fin (n + 1), grid2Sum w ≠ tarskiChunkBound n i)
    (p₀ : ℕ) (α₀ : Fin n) (β₀ : Fin (n + 2)) (iα₀ iα1₀ : Fin (n + 1))
    (hp_lt : p₀ < n * (n + 2)) (hp_lo : chunkSum n p₀ ≤ grid2Sum w)
    (hp_hi : grid2Sum w < chunkSum n (p₀ + 1)) (hp_decomp : (n + 2) * α₀.val + β₀.val = p₀)
    (hlow_αβ : chunkLow n α₀ β₀ = chunkSum n p₀)
    (hhigh_αβ : chunkHigh n α₀ β₀ = chunkSum n (p₀ + 1))
    (hdir_iff : ∀ ℓ : Fin (n + 1),
      (grid2Sum w < tarskiChunkBound n ℓ ↔
        (⟨α₀.val, by have := α₀.isLt; omega⟩ : Fin (n + 1)) < ℓ) ∧
      (tarskiChunkBound n ℓ < grid2Sum w ↔
        ℓ ≤ (⟨α₀.val, by have := α₀.isLt; omega⟩ : Fin (n + 1))))
    (hidx_p_eval : ∀ C : Fin (n + 1) → Fin n, chunkedWaypointIdx C p₀ =
      if β₀.val ≤ (C iα₀).val + 1 then C iα₀ else C iα1₀)
    (hidx_p1_eval : ∀ C : Fin (n + 1) → Fin n, chunkedWaypointIdx C (p₀ + 1) =
      if β₀.val + 1 ≤ (C iα₀).val + 1 then C iα₀ else C iα1₀)
    (hiα_val : iα₀.val = α₀.val) (hiα1_val : iα1₀.val = α₀.val + 1)
    (hw_in_R : w ∈ gridRegion n (chunkLow n α₀ β₀) (chunkHigh n α₀ β₀))
    (hc_eq_low : grid2Sum w = chunkLow n α₀ β₀) : NosCoverAt hn w := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize hn1
  have hp_le : p₀ ≤ n * (n + 2) := hp_lt.le
  have hp1_le : p₀ + 1 ≤ n * (n + 2) := hp_lt
  set c := grid2Sum w
  have hc_p0 : c = chunkSum n p₀ := hc_eq_low.trans hlow_αβ
  have hc_lt : c < 2 * tarskiGridSize n - 1 := grid2Sum_lt hn' w
  obtain ⟨_, γ, hγ⟩ := region_shape_rectangular α₀ β₀ hw_in_R
  obtain ⟨huv_γ, hcw_γ, hwd_γ, hw_eq_γ⟩ := hγ α₀ β₀ α₀ β₀ le_rfl le_rfl
  have hβ_pos : 1 ≤ β₀.val := by
    by_contra h0
    have hβ0 : β₀.val = 0 := by omega
    have : chunkLow n α₀ β₀ = tarskiChunkBound n iα₀ := by
      simp [chunkLow_eq, tarskiChunkBound_eq, hiα_val, hβ0]
    exact h_on_bound iα₀ (hc_eq_low.trans this)
  have hw_bp : w = boundaryPoint hn1 hp_le γ := by
    have hleft := (straight_line_valid_spine huv_γ).1
    have h1 : w = boundaryPoint hn1 (chunkIdx_le α₀ β₀) γ := by
      rw [hw_eq_γ]; convert hleft using 2
      rw [grid2Sum_boundaryPoint, hp_decomp, ← hlow_αβ]; exact hc_eq_low
    exact h1.trans (by apply grid2_ext <;> simp [hp_decomp])
  let uFixed := boundaryPoint hn1 hp_le γ
  have hS₁_u : ∀ u ∈ ({uFixed} : Set _), grid2Sum u = chunkSum n p₀ := fun u hu ↦ by
    rw [hu, grid2Sum_boundaryPoint]
  have hS₂_p1 : ∀ v ∈ boundarySet n (chunkSum n (p₀ + 1)),
      grid2Sum v = chunkSum n (p₀ + 1) := fun _ hv ↦ hv.1
  have huv_p1 : ∀ u ∈ ({uFixed} : Set _),
      ∀ v ∈ boundarySet n (chunkSum n (p₀ + 1)), u ≤ v := by
    intro u hu v hv; rw [hu]; rw [(region_boundary_size_n hn1 hp1_le).1] at hv
    obtain ⟨b, rfl⟩ := hv
    exact boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le γ b
  obtain ⟨δ₁_r, δ₂_r, _, δ₄_r, h1_r, _, h3_r, h4_r, h5_r, _, _⟩ :=
    point_sliding_contiguous_regions_right hS₁_u hS₂_p1 huv_p1 w hp_lo hp_hi.le
      (Set.mem_singleton uFixed)
  have hp_pos : 1 ≤ p₀ := by omega
  have hpm1_le : p₀ - 1 ≤ n * (n + 2) := by omega
  have hS₁_pm1 : ∀ u ∈ boundarySet n (chunkSum n (p₀ - 1)),
      grid2Sum u = chunkSum n (p₀ - 1) := fun _ hu ↦ hu.1
  have hS₂_u : ∀ v ∈ ({uFixed} : Set _), grid2Sum v = chunkSum n p₀ := fun v hv ↦ by
    rw [hv, grid2Sum_boundaryPoint]
  have huv_pm1 : ∀ u ∈ boundarySet n (chunkSum n (p₀ - 1)),
      ∀ v ∈ ({uFixed} : Set _), u ≤ v := by
    intro u hu v hv; rw [hv]; rw [(region_boundary_size_n hn1 hpm1_le).1] at hu
    obtain ⟨a, rfl⟩ := hu
    exact boundaryPoint_le_of_lt_step hn1 (by omega : p₀ - 1 < p₀) hp_le a γ
  have hpm1_lt_c : chunkSum n (p₀ - 1) < c := by
    rw [hc_p0]; have h1 := chunkSum_succ n (p₀ - 1); rw [Nat.sub_add_cancel hp_pos] at h1; omega
  obtain ⟨δ₁_l, _, δ₃_l, δ₄_l, h1_l, _, h3_l, _, _, h6_l, h7_l⟩ :=
    point_sliding_contiguous_regions_left hS₁_pm1 hS₂_u huv_pm1 w hpm1_lt_c.le
      hc_p0.le (Set.mem_singleton uFixed)
  let q_bm2 : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
    if hb : 2 ≤ β₀.val ∧ β₀.val - 2 < n then {⟨iα₀, ⟨β₀.val - 2, hb.2⟩⟩} else ∅
  let q_bm1 : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
    if hb : β₀.val - 1 < n then {⟨iα₀, ⟨β₀.val - 1, hb⟩⟩} else ∅
  let q_b : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
    if hb : β₀.val < n then {⟨iα₀, ⟨β₀.val, hb⟩⟩} else ∅
  let pairSet : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) := {⟨iα₀, γ⟩, ⟨iα1₀, γ⟩}
  let V : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
    pairSet ∪ q_bm2 ∪ q_bm1 ∪ q_b ∪
      thresholdQuerySet iα1₀ ((n - 1) * (p₀ + 1)) δ₂_r.val ∪
      thresholdQuerySet iα₀ ((n - 1) * (p₀ - 1)) δ₃_l.val
  refine ⟨V, by
    have hc_pair : pairSet.card ≤ 2 := card_le_two
    have hc_bm2 : q_bm2.card ≤ 1 := by dsimp only [q_bm2]; split_ifs <;> simp
    have hc_bm1 : q_bm1.card ≤ 1 := by dsimp only [q_bm1]; split_ifs <;> simp
    have hc_b : q_b.card ≤ 1 := by dsimp only [q_b]; split_ifs <;> simp
    have hc_d2 := card_thresholdQuerySet_le_one iα1₀ ((n - 1) * (p₀ + 1)) δ₂_r.val
    have hc_d3 := card_thresholdQuerySet_le_one iα₀ ((n - 1) * (p₀ - 1)) δ₃_l.val
    have hcup := card_union6_le pairSet q_bm2 q_bm1 q_b
      (thresholdQuerySet iα1₀ ((n - 1) * (p₀ + 1)) δ₂_r.val)
      (thresholdQuerySet iα₀ ((n - 1) * (p₀ - 1)) δ₃_l.val)
    dsimp only [V]; omega, fun x y hneq ↦ ?_⟩
  by_contra hno; push Not at hno
  have hmem_pair {q} (hq : q ∈ pairSet) : q ∈ V :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hq))))
  have hq_α := nosParamVal_order_iff (hno ⟨iα₀, γ⟩ (hmem_pair (mem_insert_self _ _)))
  have hq_α1 := nosParamVal_order_iff (hno ⟨iα1₀, γ⟩
    (hmem_pair (mem_insert_of_mem (mem_singleton_self _))))
  have hidx_p_iff : (β₀.val ≤ (x.2 iα₀).val + 1 ↔ β₀.val ≤ (y.2 iα₀).val + 1) := by
    by_cases hb : β₀.val - 1 < n
    · have hmem : ⟨iα₀, ⟨β₀.val - 1, hb⟩⟩ ∈ q_bm1 := by
        dsimp only [q_bm1]; rw [dite_eq_left hb]; exact mem_singleton_self _
      have hq := nosParamVal_order_iff (hno ⟨iα₀, ⟨β₀.val - 1, hb⟩⟩
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem)))))
      have h1 : β₀.val ≤ (x.2 iα₀).val + 1 ↔ ¬ (x.2 iα₀ < ⟨β₀.val - 1, hb⟩) := by
        simp only [Fin.lt_def]; omega
      have h2 : β₀.val ≤ (y.2 iα₀).val + 1 ↔ ¬ (y.2 iα₀ < ⟨β₀.val - 1, hb⟩) := by
        simp only [Fin.lt_def]; omega
      rw [h1, h2, hq.gt_iff]
    · have := (x.2 iα₀).isLt; have := (y.2 iα₀).isLt; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hsp_c (C : Fin (n + 1) → Fin n) :
      chunkedSpine hn C ⟨c, hc_lt⟩ = boundaryPoint hn1 hp_le (chunkedWaypointIdx C p₀) := by
    have hfin : (⟨c, hc_lt⟩ : Fin (2 * tarskiGridSize n - 1)) =
        ⟨chunkSum n p₀, hc_p0 ▸ hc_lt⟩ := Fin.ext hc_p0
    rw [hfin, chunkedSpine_at_boundary hn C hp_le]
  have hw_x_val : (w 0).val = (n - 1) * p₀ + γ.val := by rw [hw_bp, boundaryPoint_zero_val]
  have hcmp_x : ((w 0).val < (chunkedSpine hn x.2 ⟨c, hc_lt⟩ 0).val ↔
        (w 0).val < (chunkedSpine hn y.2 ⟨c, hc_lt⟩ 0).val) ∧
      ((chunkedSpine hn x.2 ⟨c, hc_lt⟩ 0).val < (w 0).val ↔
        (chunkedSpine hn y.2 ⟨c, hc_lt⟩ 0).val < (w 0).val) := by
    rw [hsp_c x.2, hsp_c y.2, hidx_p_eval x.2, hidx_p_eval y.2]
    by_cases hb1 : β₀.val ≤ (x.2 iα₀).val + 1
    · have hb2 := hidx_p_iff.mp hb1
      simp only [hb1, hb2, ↓reduceIte, boundaryPoint_zero_val, hw_x_val]
      exact ⟨by simpa using hq_α.lt_iff, by simpa using hq_α.gt_iff⟩
    · have hb2 : ¬ β₀.val ≤ (y.2 iα₀).val + 1 := fun h ↦ hb1 (hidx_p_iff.mpr h)
      simp only [hb1, hb2, ↓reduceIte, boundaryPoint_zero_val, hw_x_val]
      exact ⟨by simpa using hq_α1.lt_iff, by simpa using hq_α1.gt_iff⟩
  have heq_fn : tarskiHardFn hn x.1 x.2 w = tarskiHardFn hn y.1 y.2 w := by
    by_cases hlt1 : (w 0).val < (chunkedSpine hn x.2 ⟨c, hc_lt⟩ 0).val
    · exact tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2 hlt1 (hcmp_x.1.mp hlt1)
    · by_cases hgt1 : (chunkedSpine hn x.2 ⟨c, hc_lt⟩ 0).val < (w 0).val
      · exact tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2 hgt1 (hcmp_x.2.mp hgt1)
      · have hnl2 : ¬ (w 0).val < (chunkedSpine hn y.2 ⟨c, hc_lt⟩ 0).val :=
          fun h ↦ hlt1 (hcmp_x.1.mpr h)
        have hng2 : ¬ (chunkedSpine hn y.2 ⟨c, hc_lt⟩ 0).val < (w 0).val :=
          fun h ↦ hgt1 (hcmp_x.2.mpr h)
        have hx0_eq : (chunkedSpine hn x.2 ⟨c, hc_lt⟩ 0).val = (w 0).val := by omega
        have hy0_eq : (chunkedSpine hn y.2 ⟨c, hc_lt⟩ 0).val = (w 0).val := by omega
        have hidx_x_eq : chunkedWaypointIdx x.2 p₀ = γ := by
          have h0 := hx0_eq; rw [hsp_c x.2, boundaryPoint_zero_val, hw_x_val] at h0
          exact Fin.ext (by omega)
        have hidx_y_eq : chunkedWaypointIdx y.2 p₀ = γ := by
          have h0 := hy0_eq; rw [hsp_c y.2, boundaryPoint_zero_val, hw_x_val] at h0
          exact Fin.ext (by omega)
        have horient : iα₀ < x.1 ↔ iα₀ < y.1 := by
          by_cases hb1 : β₀.val ≤ (x.2 iα₀).val + 1
          · rw [hidx_p_eval x.2, ite_eq_left hb1] at hidx_x_eq; exact (hq_α.orient hidx_x_eq).1
          · rw [hidx_p_eval x.2, ite_eq_right hb1] at hidx_x_eq
            have h1 := (hq_α1.orient hidx_x_eq).2.2
            have hlt_iff (ℓ : Fin (n + 1)) : iα₀ < ℓ ↔ ¬ ℓ < iα1₀ := by
              simp only [Fin.lt_def, hiα_val, hiα1_val]; omega
            rw [hlt_iff, hlt_iff, h1]
        have hα_fin : (⟨α₀.val, by omega⟩ : Fin (n + 1)) = iα₀ := Fin.ext hiα_val.symm
        by_cases hup1 : c < tarskiChunkBound n x.1
        · have hup2 : c < tarskiChunkBound n y.1 := by
            rw [(hdir_iff y.1).1, hα_fin, ← horient, ← hα_fin]; exact (hdir_iff x.1).1.mp hup1
          have hc1_lt_max : c + 1 < 2 * tarskiGridSize n - 1 := by
            have := tarskiChunkBound_lt_max hn1 x.1; omega
          rw [tarskiHardFn_of_x_eq_up hn x.1 x.2 hx0_eq hup1,
            tarskiHardFn_of_x_eq_up hn y.1 y.2 hy0_eq hup2]
          have hidx_p1_iff : (β₀.val + 1 ≤ (x.2 iα₀).val + 1 ↔ β₀.val + 1 ≤ (y.2 iα₀).val + 1) := by
            by_cases hb : β₀.val < n
            · have hmem : ⟨iα₀, ⟨β₀.val, hb⟩⟩ ∈ q_b := by
                dsimp only [q_b]; rw [dite_eq_left hb]; exact mem_singleton_self _
              have hq := nosParamVal_order_iff (hno ⟨iα₀, ⟨β₀.val, hb⟩⟩
                (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem))))
              have h1 : β₀.val + 1 ≤ (x.2 iα₀).val + 1 ↔ ¬ (x.2 iα₀ < ⟨β₀.val, hb⟩) := by
                simp only [Fin.lt_def]; omega
              have h2 : β₀.val + 1 ≤ (y.2 iα₀).val + 1 ↔ ¬ (y.2 iα₀ < ⟨β₀.val, hb⟩) := by
                simp only [Fin.lt_def]; omega
              rw [h1, h2, hq.gt_iff]
            · have := (x.2 iα₀).isLt; have := (y.2 iα₀).isLt
              exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
          have hreg_c1 (C : Fin (n + 1) → Fin n) (hidx : chunkedWaypointIdx C p₀ = γ) :
              chunkedSpine hn C ⟨c + 1, hc1_lt_max⟩ =
                gridLine (c := c + 1) (boundaryPoint_le_of_lt_step hn1 (by omega : p₀ < p₀ + 1)
                  hp1_le γ (chunkedWaypointIdx C (p₀ + 1)))
                  (by rw [grid2Sum_boundaryPoint]; omega)
                  (by rw [grid2Sum_boundaryPoint]; omega) := by
            have hseg := chunkedSpine_region_segment hn C α₀ β₀ ⟨c + 1, hc1_lt_max⟩
              (by dsimp only; rw [hlow_αβ]; omega) (by dsimp only; rw [hhigh_αβ]; omega)
            rw [hseg]
            exact gridLine_congr (by apply grid2_ext <;> simp [hp_decomp, hidx])
              (by apply grid2_ext <;> simp [hp_decomp]) rfl _ _ _ _ _ _
          rw [hreg_c1 x.2 hidx_x_eq, hreg_c1 y.2 hidx_y_eq]
          by_cases hb_next : β₀.val + 1 ≤ (x.2 iα₀).val + 1
          · have hb_next_y := hidx_p1_iff.mp hb_next
            have hb_cur_x : β₀.val ≤ (x.2 iα₀).val + 1 := by omega
            have hb_cur_y := hidx_p_iff.mp hb_cur_x
            rw [hidx_p_eval x.2, ite_eq_left hb_cur_x] at hidx_x_eq
            rw [hidx_p_eval y.2, ite_eq_left hb_cur_y] at hidx_y_eq
            rw [hidx_p1_eval x.2, ite_eq_left hb_next, hidx_x_eq,
              hidx_p1_eval y.2, ite_eq_left hb_next_y, hidx_y_eq]
          · have hb_next_y : ¬ β₀.val + 1 ≤ (y.2 iα₀).val + 1 := fun h ↦ hb_next (hidx_p1_iff.mpr h)
            rw [hidx_p1_eval x.2, ite_eq_right hb_next, hidx_p1_eval y.2, ite_eq_right hb_next_y]
            have ht₂ := lt_threshold_iff_of_eq_on_thresholdQuerySet iα1₀ ((n - 1) * (p₀ + 1))
              δ₂_r.val (fun q hq ↦ hno q (mem_union_left _ (mem_union_right _ hq)))
            have hv_mem (b : Fin n) :
                boundaryPoint hn1 hp1_le b ∈ boundarySet n (chunkSum n (p₀ + 1)) := by
              rw [(region_boundary_size_n hn1 hp1_le).1]; exact ⟨b, rfl⟩
            have hw_at_c (b : Fin n) :
                gridLine (c := c) (huv_p1 uFixed (Set.mem_singleton uFixed) _ (hv_mem b))
                  (by rw [hS₁_u uFixed (Set.mem_singleton uFixed)]; exact hp_lo)
                  (by rw [hS₂_p1 _ (hv_mem b)]; exact hp_hi.le) = w := by
              have hleft := (straight_line_valid_spine
                (huv_p1 uFixed (Set.mem_singleton uFixed) _ (hv_mem b))).1
              rw [hw_bp]; convert hleft using 2; rw [grid2Sum_boundaryPoint]; exact hc_p0
            have hd1_le (b : Fin n) : δ₁_r.val ≤ (boundaryPoint hn1 hp1_le b 0).val := by
              by_contra hlt_d1; have hlt_w := h1_r _ (hv_mem b) (not_le.mp hlt_d1)
              rw [hw_at_c b] at hlt_w; omega
            have hlt_d4 (b : Fin n) : (boundaryPoint hn1 hp1_le b 0).val < δ₄_r.val := by
              by_contra hge_d4; have hgt_w := h3_r _ (hv_mem b) (not_lt.mp hge_d4)
              rw [hw_at_c b] at hgt_w; omega
            by_cases hc2 : (n - 1) * (p₀ + 1) + (x.2 iα1₀).val < δ₂_r.val
            · have hy2 := ht₂.mp hc2
              have hsx := h4_r hp_hi _ (hv_mem (x.2 iα1₀)) (hd1_le _) hc2
              have hsy := h4_r hp_hi _ (hv_mem (y.2 iα1₀)) (hd1_le _) hy2
              dsimp only at hsx hsy; rw [hw_at_c (x.2 iα1₀)] at hsx; rw [hw_at_c (y.2 iα1₀)] at hsy
              exact grid2_ext (hsx.1.trans hsy.1.symm) (hsx.2.trans hsy.2.symm)
            · have hy2 : δ₂_r.val ≤ (n - 1) * (p₀ + 1) + (y.2 iα1₀).val := by omega
              have hsx := h5_r hp_hi _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc2) (hlt_d4 _)
              have hsy := h5_r hp_hi _ (hv_mem (y.2 iα1₀)) hy2 (hlt_d4 _)
              dsimp only at hsx hsy; rw [hw_at_c (x.2 iα1₀)] at hsx; rw [hw_at_c (y.2 iα1₀)] at hsy
              exact grid2_ext (hsx.1.trans hsy.1.symm) (hsx.2.trans hsy.2.symm)
        · have hdn1 : tarskiChunkBound n x.1 < c :=
            lt_of_le_of_ne (not_lt.mp hup1) (h_on_bound x.1).symm
          have hdn2 : tarskiChunkBound n y.1 < c := (hdir_iff y.1).2.mpr (by
            have h1 := (hdir_iff x.1).2.mp hdn1; rw [hα_fin] at h1 ⊢
            by_contra hnot; exact not_lt_of_ge h1 (horient.mpr (not_le.mp hnot)))
          rw [tarskiHardFn_of_x_eq_down hn x.1 x.2 hx0_eq hdn1,
            tarskiHardFn_of_x_eq_down hn y.1 y.2 hy0_eq hdn2]
          have hpm1_decomp : (n + 2) * α₀.val + (β₀.val - 1) = p₀ - 1 := by omega
          have hidx_pm1_eval (C : Fin (n + 1) → Fin n) :
              chunkedWaypointIdx C (p₀ - 1) =
                if β₀.val - 1 ≤ (C iα₀).val + 1 then C iα₀ else C iα1₀ :=
            chunkedWaypointIdx_pred_eval C hp_lt hp_decomp hβ_pos hiα_val hiα1_val
          have hidx_pm1_iff : (β₀.val - 1 ≤ (x.2 iα₀).val + 1 ↔
            β₀.val - 1 ≤ (y.2 iα₀).val + 1) := by
            by_cases hb2 : 2 ≤ β₀.val ∧ β₀.val - 2 < n
            · have hmem : ⟨iα₀, ⟨β₀.val - 2, hb2.2⟩⟩ ∈ q_bm2 := by
                dsimp only [q_bm2]; rw [dite_eq_left hb2]; exact mem_singleton_self _
              have hq := nosParamVal_order_iff (hno ⟨iα₀, ⟨β₀.val - 2, hb2.2⟩⟩
                (mem_union_left _ (mem_union_left _ (mem_union_left _
                  (mem_union_left _ (mem_union_right _ hmem))))))
              have h1 : β₀.val - 1 ≤ (x.2 iα₀).val + 1 ↔ ¬ (x.2 iα₀ < ⟨β₀.val - 2, hb2.2⟩) := by
                simp only [Fin.lt_def]; omega
              have h2 : β₀.val - 1 ≤ (y.2 iα₀).val + 1 ↔ ¬ (y.2 iα₀ < ⟨β₀.val - 2, hb2.2⟩) := by
                simp only [Fin.lt_def]; omega
              rw [h1, h2, hq.gt_iff]
            · by_cases hb_eq1 : β₀.val = 1
              · simp [hb_eq1]
              · have := (x.2 iα₀).isLt; have := (y.2 iα₀).isLt
                exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
          have hreg_cm1 (C : Fin (n + 1) → Fin n) (hidx : chunkedWaypointIdx C p₀ = γ) :
              chunkedSpine hn C ⟨c - 1, by omega⟩ =
                gridLine (c := c - 1) (boundaryPoint_le_of_lt_step hn1 (by omega : p₀ - 1 < p₀)
                  hp_le (chunkedWaypointIdx C (p₀ - 1)) γ)
                  (by rw [grid2Sum_boundaryPoint]; omega)
                  (by rw [grid2Sum_boundaryPoint]; omega) := by
            have hseg := chunkedSpine_region_segment hn C α₀
              ⟨β₀.val - 1, by have := β₀.isLt; omega⟩ ⟨c - 1, by omega⟩
              (by rw [chunkLow_eq]; dsimp only; rw [hpm1_decomp]; omega)
              (by
                rw [chunkHigh_eq]; dsimp only
                have h1 : (n + 2) * α₀.val + (β₀.val - 1) + 1 = p₀ := by omega
                rw [h1]; omega)
            rw [hseg]
            have h1 : (n + 2) * α₀.val + (β₀.val - 1) + 1 = p₀ := by omega
            exact gridLine_congr (by apply grid2_ext <;> simp [hpm1_decomp])
              (by apply grid2_ext <;> simp [h1, hidx]) rfl _ _ _ _ _ _
          rw [hreg_cm1 x.2 hidx_x_eq, hreg_cm1 y.2 hidx_y_eq]
          by_cases hb_prev : β₀.val - 1 ≤ (x.2 iα₀).val + 1
          · have hb_prev_y := hidx_pm1_iff.mp hb_prev
            rw [hidx_pm1_eval x.2, ite_eq_left hb_prev, hidx_pm1_eval y.2, ite_eq_left hb_prev_y]
            have ht₃ := lt_threshold_iff_of_eq_on_thresholdQuerySet iα₀ ((n - 1) * (p₀ - 1))
              δ₃_l.val (fun q hq ↦ hno q (mem_union_right _ hq))
            have hu_mem (a : Fin n) :
                boundaryPoint hn1 hpm1_le a ∈ boundarySet n (chunkSum n (p₀ - 1)) := by
              rw [(region_boundary_size_n hn1 hpm1_le).1]; exact ⟨a, rfl⟩
            have hw_at_c (a : Fin n) :
                gridLine (c := c) (huv_pm1 _ (hu_mem a) uFixed (Set.mem_singleton uFixed))
                  (by rw [hS₁_pm1 _ (hu_mem a)]; exact hpm1_lt_c.le)
                  (by rw [hS₂_u uFixed (Set.mem_singleton uFixed)]; exact hc_p0.le) = w := by
              have hright := (straight_line_valid_spine
                (huv_pm1 _ (hu_mem a) uFixed (Set.mem_singleton uFixed))).2.1
              rw [hw_bp]; convert hright using 2; rw [grid2Sum_boundaryPoint]; exact hc_p0
            have hd1_le (a : Fin n) : δ₁_l.val ≤ (boundaryPoint hn1 hpm1_le a 0).val := by
              by_contra hlt_d1; have hlt_w := h1_l _ (hu_mem a) (not_le.mp hlt_d1)
              rw [hw_at_c a] at hlt_w; omega
            have hlt_d4 (a : Fin n) : (boundaryPoint hn1 hpm1_le a 0).val < δ₄_l.val := by
              by_contra hge_d4; have hgt_w := h3_l _ (hu_mem a) (not_lt.mp hge_d4)
              rw [hw_at_c a] at hgt_w; omega
            by_cases hc3 : (n - 1) * (p₀ - 1) + (x.2 iα₀).val < δ₃_l.val
            · have hy3 := ht₃.mp hc3
              have hsx := h6_l hpm1_lt_c _ (hu_mem (x.2 iα₀)) (hd1_le _) hc3
              have hsy := h6_l hpm1_lt_c _ (hu_mem (y.2 iα₀)) (hd1_le _) hy3
              dsimp only at hsx hsy; rw [hw_at_c (x.2 iα₀)] at hsx; rw [hw_at_c (y.2 iα₀)] at hsy
              exact grid2_ext (by omega) (by omega)
            · have hy3 : δ₃_l.val ≤ (n - 1) * (p₀ - 1) + (y.2 iα₀).val := by omega
              have hsx := h7_l hpm1_lt_c _ (hu_mem (x.2 iα₀)) (not_lt.mp hc3) (hlt_d4 _)
              have hsy := h7_l hpm1_lt_c _ (hu_mem (y.2 iα₀)) hy3 (hlt_d4 _)
              dsimp only at hsx hsy; rw [hw_at_c (x.2 iα₀)] at hsx; rw [hw_at_c (y.2 iα₀)] at hsy
              exact grid2_ext (by omega) (by omega)
          · have hb_prev_y : ¬ β₀.val - 1 ≤ (y.2 iα₀).val + 1 :=
            fun h ↦ hb_prev (hidx_pm1_iff.mpr h)
            have hb_cur_x : ¬ β₀.val ≤ (x.2 iα₀).val + 1 := by omega
            have hb_cur_y : ¬ β₀.val ≤ (y.2 iα₀).val + 1 := by omega
            rw [hidx_p_eval x.2, ite_eq_right hb_cur_x] at hidx_x_eq
            rw [hidx_p_eval y.2, ite_eq_right hb_cur_y] at hidx_y_eq
            rw [hidx_pm1_eval x.2, ite_eq_right hb_prev, hidx_x_eq,
              hidx_pm1_eval y.2, ite_eq_right hb_prev_y, hidx_y_eq]
  exact hneq heq_fn

private theorem nosCoverAt_case5b {n : ℕ} (hn : 2 ≤ n) (w : GridLattice (tarskiGridSize n) 2)
    (h_on_bound : ∀ i : Fin (n + 1), grid2Sum w ≠ tarskiChunkBound n i)
    (p₀ : ℕ) (α₀ : Fin n) (β₀ : Fin (n + 2)) (iα₀ iα1₀ : Fin (n + 1))
    (hp_lt : p₀ < n * (n + 2)) (hp_lo : chunkSum n p₀ ≤ grid2Sum w)
    (hp_hi : grid2Sum w < chunkSum n (p₀ + 1)) (hp_decomp : (n + 2) * α₀.val + β₀.val = p₀)
    (hlow_αβ : chunkLow n α₀ β₀ = chunkSum n p₀)
    (hhigh_αβ : chunkHigh n α₀ β₀ = chunkSum n (p₀ + 1))
    (hdir_iff : ∀ ℓ : Fin (n + 1),
      (grid2Sum w < tarskiChunkBound n ℓ ↔
        (⟨α₀.val, by have := α₀.isLt; omega⟩ : Fin (n + 1)) < ℓ) ∧
      (tarskiChunkBound n ℓ < grid2Sum w ↔
        ℓ ≤ (⟨α₀.val, by have := α₀.isLt; omega⟩ : Fin (n + 1))))
    (hidx_p_eval : ∀ C : Fin (n + 1) → Fin n, chunkedWaypointIdx C p₀ =
      if β₀.val ≤ (C iα₀).val + 1 then C iα₀ else C iα1₀)
    (hidx_p1_eval : ∀ C : Fin (n + 1) → Fin n, chunkedWaypointIdx C (p₀ + 1) =
      if β₀.val + 1 ≤ (C iα₀).val + 1 then C iα₀ else C iα1₀)
    (hiα_val : iα₀.val = α₀.val) (hiα1_val : iα1₀.val = α₀.val + 1)
    (hw_in_R : w ∈ gridRegion n (chunkLow n α₀ β₀) (chunkHigh n α₀ β₀))
    (hc_eq_low : grid2Sum w ≠ chunkLow n α₀ β₀) : NosCoverAt hn w := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize hn1
  have hp_le : p₀ ≤ n * (n + 2) := hp_lt.le
  have hp1_le : p₀ + 1 ≤ n * (n + 2) := hp_lt
  let X := Fin (n + 1) × (Fin (n + 1) → Fin n)
  set c := grid2Sum w
  have hc_lt : c < 2 * tarskiGridSize n - 1 := grid2Sum_lt hn' w
  obtain ⟨_, γ, hγ⟩ := region_shape_rectangular α₀ β₀ hw_in_R
  obtain ⟨huv_γ, hcw_γ, hwd_γ, hw_eq_γ⟩ := hγ α₀ β₀ α₀ β₀ le_rfl le_rfl
  have hc_gt_low : chunkSum n p₀ < c :=
    lt_of_le_of_ne hp_lo (fun h ↦ hc_eq_low (h.symm.trans hlow_αβ.symm))
  have hc'_lt_of_le (c' : ℕ) (hc'_hi : c' ≤ chunkSum n (p₀ + 1)) :
      c' < 2 * tarskiGridSize n - 1 := by
    have h1 : p₀ + 1 ≤ (n + 2) * (α₀.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← hp_decomp]; have := β₀.isLt; omega
    have h2 := tarskiChunkBound_lt_max hn1 iα1₀
    rw [tarskiChunkBound_eq, chunkSum_eq, hiα1_val] at h2
    rw [chunkSum_eq] at hc'_hi
    nlinarith
  have hreg_all (C : Fin (n + 1) → Fin n) (c' : ℕ)
      (hc'_lo : chunkSum n p₀ ≤ c') (hc'_hi : c' ≤ chunkSum n (p₀ + 1)) :
      chunkedSpine hn C ⟨c', hc'_lt_of_le c' hc'_hi⟩ =
        gridLine (c := c') (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le
          (chunkedWaypointIdx C p₀) (chunkedWaypointIdx C (p₀ + 1)))
          (by rw [grid2Sum_boundaryPoint]; exact hc'_lo)
          (by rw [grid2Sum_boundaryPoint]; exact hc'_hi) := by
    have hseg := chunkedSpine_region_segment hn C α₀ β₀ ⟨c', hc'_lt_of_le c' hc'_hi⟩
      (by dsimp only; rw [hlow_αβ]; exact hc'_lo) (by dsimp only; rw [hhigh_αβ]; exact hc'_hi)
    rw [hseg]
    exact gridLine_congr (by apply grid2_ext <;> simp [hp_decomp])
      (by apply grid2_ext <;> simp [hp_decomp]) rfl _ _ _ _ _ _
  have hα_fin : (⟨α₀.val, by omega⟩ : Fin (n + 1)) = iα₀ := Fin.ext hiα_val.symm
  have haligned_eq (x y : X) (a₁ a₂ : Fin n)
      (ha_lt : γ < a₁ ↔ γ < a₂) (ha_gt : a₁ < γ ↔ a₂ < γ) (ha_eq : a₁ = γ ↔ a₂ = γ)
      (hor : a₁ = γ → (iα₀ < x.1 ↔ iα₀ < y.1))
      (hx_p : chunkedWaypointIdx x.2 p₀ = a₁) (hx_p1 : chunkedWaypointIdx x.2 (p₀ + 1) = a₁)
      (hy_p : chunkedWaypointIdx y.2 p₀ = a₂) (hy_p1 : chunkedWaypointIdx y.2 (p₀ + 1) = a₂) :
      tarskiHardFn hn x.1 x.2 w = tarskiHardFn hn y.1 y.2 w := by
    set r := roundHalfUp ((((c : ℤ) : ℝ) - ((n : ℝ) - 1)) / 2)
    have hwx_r : ((w 0).val : ℤ) = (γ.val : ℤ) + r := by
      have hx0 := gridLine_zero_int huv_γ hcw_γ hwd_γ
      rw [← hw_eq_γ] at hx0
      have hsame := gridLineIntX_boundaryPoint_same hn (Nat.lt_succ_self p₀) hp1_le γ c
      have heq1 : boundaryPoint hn1 (chunkIdx_le α₀ β₀) γ = boundaryPoint hn1 hp_le γ := by
        apply grid2_ext <;> simp [hp_decomp]
      have heq2 : boundaryPoint hn1 (chunkIdx_succ_le α₀ β₀) γ = boundaryPoint hn1 hp1_le γ := by
        apply grid2_ext <;> simp [hp_decomp]
      rw [heq1, heq2] at hx0
      change ((w 0).val : ℤ) =
        gridLineIntX (boundaryPoint hn1 hp_le γ) (boundaryPoint hn1 hp1_le γ) c at hx0
      rwa [hsame] at hx0
    have hsx_r : ((chunkedSpine hn x.2 ⟨grid2Sum w, hc_lt⟩ 0).val : ℤ) = (a₁.val : ℤ) + r := by
      change ((chunkedSpine hn x.2 ⟨c, hc'_lt_of_le c hp_hi.le⟩ 0).val : ℤ) = (a₁.val : ℤ) + r
      rw [hreg_all x.2 c hp_lo hp_hi.le, hx_p, hx_p1, gridLine_zero_int]
      exact gridLineIntX_boundaryPoint_same hn (Nat.lt_succ_self p₀) hp1_le a₁ c
    have hsy_r : ((chunkedSpine hn y.2 ⟨grid2Sum w, hc_lt⟩ 0).val : ℤ) = (a₂.val : ℤ) + r := by
      change ((chunkedSpine hn y.2 ⟨c, hc'_lt_of_le c hp_hi.le⟩ 0).val : ℤ) = (a₂.val : ℤ) + r
      rw [hreg_all y.2 c hp_lo hp_hi.le, hy_p, hy_p1, gridLine_zero_int]
      exact gridLineIntX_boundaryPoint_same hn (Nat.lt_succ_self p₀) hp1_le a₂ c
    by_cases h1 : γ < a₁
    · have h2 := ha_lt.mp h1
      exact tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2
        (by have : γ.val < a₁.val := h1; omega) (by have : γ.val < a₂.val := h2; omega)
    · by_cases h2 : a₁ < γ
      · have h2' := ha_gt.mp h2
        exact tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2
          (by have : a₁.val < γ.val := h2; omega) (by have : a₂.val < γ.val := h2'; omega)
      · have ha1_γ : a₁ = γ := Fin.ext (by have := not_lt.mp h1; have := not_lt.mp h2; omega)
        have ha2_γ : a₂ = γ := ha_eq.mp ha1_γ
        have hx0_eq : (chunkedSpine hn x.2 ⟨grid2Sum w, hc_lt⟩ 0).val = (w 0).val := by
          rw [ha1_γ] at hsx_r; omega
        have hy0_eq : (chunkedSpine hn y.2 ⟨grid2Sum w, hc_lt⟩ 0).val = (w 0).val := by
          rw [ha2_γ] at hsy_r; omega
        have hor' := hor ha1_γ
        by_cases hup1 : c < tarskiChunkBound n x.1
        · have hup2 : c < tarskiChunkBound n y.1 := by
            rw [(hdir_iff y.1).1, hα_fin, ← hor', ← hα_fin]; exact (hdir_iff x.1).1.mp hup1
          rw [tarskiHardFn_of_x_eq_up hn x.1 x.2 hx0_eq hup1,
            tarskiHardFn_of_x_eq_up hn y.1 y.2 hy0_eq hup2,
            hreg_all x.2 (c + 1) (by omega) hp_hi, hx_p, hx_p1, ha1_γ,
            hreg_all y.2 (c + 1) (by omega) hp_hi, hy_p, hy_p1, ha2_γ]
        · have hdn1 : tarskiChunkBound n x.1 < c :=
            lt_of_le_of_ne (not_lt.mp hup1) (h_on_bound x.1).symm
          have hdn2 : tarskiChunkBound n y.1 < c := (hdir_iff y.1).2.mpr (by
            have h1' := (hdir_iff x.1).2.mp hdn1; rw [hα_fin] at h1' ⊢
            by_contra hnot; exact not_lt_of_ge h1' (hor'.mpr (not_le.mp hnot)))
          rw [tarskiHardFn_of_x_eq_down hn x.1 x.2 hx0_eq hdn1,
            tarskiHardFn_of_x_eq_down hn y.1 y.2 hy0_eq hdn2,
            hreg_all x.2 (c - 1) (by omega) (by omega), hx_p, hx_p1, ha1_γ,
            hreg_all y.2 (c - 1) (by omega) (by omega), hy_p, hy_p1, ha2_γ]
  let pairSet : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) := {⟨iα₀, γ⟩, ⟨iα1₀, γ⟩}
  let q_bm1 : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
    if hb : 1 ≤ β₀.val ∧ β₀.val - 1 < n then {⟨iα₀, ⟨β₀.val - 1, hb.2⟩⟩} else ∅
  by_cases hb_mid : 1 ≤ β₀.val ∧ β₀.val - 1 < n
  · let j_bm1 : Fin n := ⟨β₀.val - 1, hb_mid.2⟩
    let u_bm1 := boundaryPoint hn1 hp_le j_bm1
    have hS₁_m : ∀ u ∈ ({u_bm1} : Set _), grid2Sum u = chunkSum n p₀ := fun u hu ↦ by
      rw [hu, grid2Sum_boundaryPoint]
    have hS₂_m : ∀ v ∈ boundarySet n (chunkSum n (p₀ + 1)),
        grid2Sum v = chunkSum n (p₀ + 1) := fun _ hv ↦ hv.1
    have huv_m : ∀ u ∈ ({u_bm1} : Set _),
        ∀ v ∈ boundarySet n (chunkSum n (p₀ + 1)), u ≤ v := by
      intro u hu v hv; rw [hu]; rw [(region_boundary_size_n hn1 hp1_le).1] at hv
      obtain ⟨b, rfl⟩ := hv
      exact boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le j_bm1 b
    obtain ⟨δ₁, δ₂, δ₃, δ₄, h1, h2, h3, h4, h5, h6, h7⟩ :=
      point_sliding_contiguous_regions_right hS₁_m hS₂_m huv_m w hp_lo hp_hi.le
        (Set.mem_singleton u_bm1)
    let base1 := (n - 1) * (p₀ + 1)
    let V : Finset (Sigma fun _ : Fin (n + 1) ↦ Fin n) :=
      pairSet ∪ q_bm1 ∪ thresholdQuerySet iα1₀ base1 δ₁.val ∪
        thresholdQuerySet iα1₀ base1 δ₂.val ∪ thresholdQuerySet iα1₀ base1 δ₃.val ∪
        thresholdQuerySet iα1₀ base1 δ₄.val
    refine ⟨V, by
      have hc_pair : pairSet.card ≤ 2 := card_le_two
      have hc_bm1 : q_bm1.card ≤ 1 := by dsimp only [q_bm1]; rw [dite_eq_left hb_mid]; simp
      have hd1 := card_thresholdQuerySet_le_one iα1₀ base1 δ₁.val
      have hd2 := card_thresholdQuerySet_le_one iα1₀ base1 δ₂.val
      have hd3 := card_thresholdQuerySet_le_one iα1₀ base1 δ₃.val
      have hd4 := card_thresholdQuerySet_le_one iα1₀ base1 δ₄.val
      have hcup := card_union6_le pairSet q_bm1
        (thresholdQuerySet iα1₀ base1 δ₁.val) (thresholdQuerySet iα1₀ base1 δ₂.val)
        (thresholdQuerySet iα1₀ base1 δ₃.val) (thresholdQuerySet iα1₀ base1 δ₄.val)
      dsimp only [V]; omega, fun x y hneq ↦ ?_⟩
    by_contra hno; push Not at hno
    have hmem_pair {q} (hq : q ∈ pairSet) : q ∈ V :=
      mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ hq))))
    have hq_α := nosParamVal_order_iff (hno ⟨iα₀, γ⟩ (hmem_pair (mem_insert_self _ _)))
    have hq_α1 := nosParamVal_order_iff (hno ⟨iα1₀, γ⟩
      (hmem_pair (mem_insert_of_mem (mem_singleton_self _))))
    have hmem_m : ⟨iα₀, j_bm1⟩ ∈ q_bm1 := by
      dsimp only [q_bm1]; rw [dite_eq_left hb_mid]; exact mem_singleton_self _
    have hq_m := nosParamVal_order_iff (hno ⟨iα₀, j_bm1⟩
      (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_right _ hmem_m))))))
    by_cases hpre : j_bm1 < x.2 iα₀
    · have hpre_y := hq_m.lt_iff.mp hpre
      have hxp : chunkedWaypointIdx x.2 p₀ = x.2 iα₀ := by
        rw [hidx_p_eval]; exact ite_eq_left (by have : β₀.val - 1 < (x.2 iα₀).val := hpre; omega)
      have hxp1 : chunkedWaypointIdx x.2 (p₀ + 1) = x.2 iα₀ := by
        rw [hidx_p1_eval]; exact ite_eq_left (by have : β₀.val - 1 < (x.2 iα₀).val := hpre; omega)
      have hyp : chunkedWaypointIdx y.2 p₀ = y.2 iα₀ := by
        rw [hidx_p_eval]; exact ite_eq_left (by have : β₀.val - 1 < (y.2 iα₀).val := hpre_y; omega)
      have hyp1 : chunkedWaypointIdx y.2 (p₀ + 1) = y.2 iα₀ := by
        rw [hidx_p1_eval]; exact ite_eq_left (by have : β₀.val - 1 < (y.2 iα₀).val := hpre_y; omega)
      exact hneq (haligned_eq x y (x.2 iα₀) (y.2 iα₀) hq_α.lt_iff hq_α.gt_iff hq_α.eq_iff
        (fun h ↦ (hq_α.orient h).1) hxp hxp1 hyp hyp1)
    · by_cases hpost : x.2 iα₀ < j_bm1
      · have hpost_y := hq_m.gt_iff.mp hpost
        have hxp : chunkedWaypointIdx x.2 p₀ = x.2 iα1₀ := by
          rw [hidx_p_eval]
          exact ite_eq_right (by have : (x.2 iα₀).val < β₀.val - 1 := hpost; omega)
        have hxp1 : chunkedWaypointIdx x.2 (p₀ + 1) = x.2 iα1₀ := by
          rw [hidx_p1_eval]
          exact ite_eq_right (by have : (x.2 iα₀).val < β₀.val - 1 := hpost; omega)
        have hyp : chunkedWaypointIdx y.2 p₀ = y.2 iα1₀ := by
          rw [hidx_p_eval]
          exact ite_eq_right (by have : (y.2 iα₀).val < β₀.val - 1 := hpost_y; omega)
        have hyp1 : chunkedWaypointIdx y.2 (p₀ + 1) = y.2 iα1₀ := by
          rw [hidx_p1_eval]
          exact ite_eq_right (by have : (y.2 iα₀).val < β₀.val - 1 := hpost_y; omega)
        exact hneq (haligned_eq x y (x.2 iα1₀) (y.2 iα1₀) hq_α1.lt_iff hq_α1.gt_iff hq_α1.eq_iff
          (fun h ↦ by
            have h1 := (hq_α1.orient h).2.2
            have hlt_iff (ℓ : Fin (n + 1)) : iα₀ < ℓ ↔ ¬ ℓ < iα1₀ := by
              simp only [Fin.lt_def, hiα_val, hiα1_val]; omega
            rw [hlt_iff, hlt_iff, h1]) hxp hxp1 hyp hyp1)
      · have hxeq_m : x.2 iα₀ = j_bm1 := Fin.ext (by
          have := not_lt.mp hpre; have := not_lt.mp hpost; omega)
        have hyeq_m : y.2 iα₀ = j_bm1 := hq_m.eq_iff.mp hxeq_m
        have hor_m := (hq_m.orient hxeq_m).1
        have hxp : chunkedWaypointIdx x.2 p₀ = j_bm1 := by
          rw [hidx_p_eval, hxeq_m]; exact ite_eq_left (by dsimp only [j_bm1]; omega)
        have hxp1 : chunkedWaypointIdx x.2 (p₀ + 1) = x.2 iα1₀ := by
          rw [hidx_p1_eval, hxeq_m]; exact ite_eq_right (by dsimp only [j_bm1]; omega)
        have hyp : chunkedWaypointIdx y.2 p₀ = j_bm1 := by
          rw [hidx_p_eval, hyeq_m]; exact ite_eq_left (by dsimp only [j_bm1]; omega)
        have hyp1 : chunkedWaypointIdx y.2 (p₀ + 1) = y.2 iα1₀ := by
          rw [hidx_p1_eval, hyeq_m]; exact ite_eq_right (by dsimp only [j_bm1]; omega)
        have ht₁ := lt_threshold_iff_of_eq_on_thresholdQuerySet iα1₀ base1 δ₁.val
          (fun q hq ↦ hno q (mem_union_left _ (mem_union_left _
            (mem_union_left _ (mem_union_right _ hq)))))
        have ht₂ := lt_threshold_iff_of_eq_on_thresholdQuerySet iα1₀ base1 δ₂.val
          (fun q hq ↦ hno q (mem_union_left _ (mem_union_left _ (mem_union_right _ hq))))
        have ht₃ := lt_threshold_iff_of_eq_on_thresholdQuerySet iα1₀ base1 δ₃.val
          (fun q hq ↦ hno q (mem_union_left _ (mem_union_right _ hq)))
        have ht₄ := lt_threshold_iff_of_eq_on_thresholdQuerySet iα1₀ base1 δ₄.val
          (fun q hq ↦ hno q (mem_union_right _ hq))
        have hv_mem (b : Fin n) :
            boundaryPoint hn1 hp1_le b ∈ boundarySet n (chunkSum n (p₀ + 1)) := by
          rw [(region_boundary_size_n hn1 hp1_le).1]; exact ⟨b, rfl⟩
        have hsp_c_eq (C : Fin (n + 1) → Fin n) (hpC : chunkedWaypointIdx C p₀ = j_bm1)
            (hp1C : chunkedWaypointIdx C (p₀ + 1) = C iα1₀) :
            chunkedSpine hn C ⟨c, hc_lt⟩ =
              gridLine (c := c) (huv_m u_bm1 (Set.mem_singleton u_bm1) _ (hv_mem (C iα1₀)))
                (by rw [hS₁_m u_bm1 (Set.mem_singleton u_bm1)]; exact hp_lo)
                (by rw [hS₂_m _ (hv_mem (C iα1₀))]; exact hp_hi.le) := by
          rw [hreg_all C c hp_lo hp_hi.le]
          exact gridLine_congr (by simp [hpC, u_bm1]) (by simp [hp1C]) rfl _ _ _ _ _ _
        have heq_fn : tarskiHardFn hn x.1 x.2 w = tarskiHardFn hn y.1 y.2 w := by
          by_cases hc1 : base1 + (x.2 iα1₀).val < δ₁.val
          · have hy1 := ht₁.mp hc1
            refine tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2 ?_ ?_
            · rw [hsp_c_eq x.2 hxp hxp1]; exact h1 _ (hv_mem _) hc1
            · rw [hsp_c_eq y.2 hyp hyp1]; exact h1 _ (hv_mem _) hy1
          · by_cases hc4 : base1 + (x.2 iα1₀).val < δ₄.val
            · have hy1 : δ₁.val ≤ base1 + (y.2 iα1₀).val := by omega
              have hy4 := ht₄.mp hc4
              have hx_eq : chunkedSpine hn x.2 ⟨c, hc_lt⟩ = w := by
                rw [hsp_c_eq x.2 hxp hxp1]; exact h2 _ (hv_mem _) (not_lt.mp hc1) hc4
              have hy_eq : chunkedSpine hn y.2 ⟨c, hc_lt⟩ = w := by
                rw [hsp_c_eq y.2 hyp hyp1]; exact h2 _ (hv_mem _) hy1 hy4
              by_cases hup1 : c < tarskiChunkBound n x.1
              · have hup2 : c < tarskiChunkBound n y.1 := by
                  rw [(hdir_iff y.1).1, hα_fin, ← hor_m, ← hα_fin]; exact (hdir_iff x.1).1.mp hup1
                rw [tarskiHardFn_of_x_eq_up hn x.1 x.2 (congrArg (fun u ↦ (u 0).val) hx_eq) hup1,
                  tarskiHardFn_of_x_eq_up hn y.1 y.2 (congrArg (fun u ↦ (u 0).val) hy_eq) hup2,
                  hreg_all x.2 (c + 1) (by omega) hp_hi, hxp, hxp1,
                  hreg_all y.2 (c + 1) (by omega) hp_hi, hyp, hyp1]
                by_cases hc2 : base1 + (x.2 iα1₀).val < δ₂.val
                · have hy2 := ht₂.mp hc2
                  have hsx := h4 hp_hi _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc1) hc2
                  have hsy := h4 hp_hi _ (hv_mem (y.2 iα1₀)) hy1 hy2
                  have hwx := h2 _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc1) hc4
                  have hwy := h2 _ (hv_mem (y.2 iα1₀)) hy1 hy4
                  dsimp only at hsx hsy; rw [hwx] at hsx; rw [hwy] at hsy
                  exact grid2_ext (hsx.1.trans hsy.1.symm) (hsx.2.trans hsy.2.symm)
                · have hy2 : δ₂.val ≤ base1 + (y.2 iα1₀).val := by omega
                  have hsx := h5 hp_hi _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc2) hc4
                  have hsy := h5 hp_hi _ (hv_mem (y.2 iα1₀)) hy2 hy4
                  have hwx := h2 _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc1) hc4
                  have hwy := h2 _ (hv_mem (y.2 iα1₀)) hy1 hy4
                  dsimp only at hsx hsy; rw [hwx] at hsx; rw [hwy] at hsy
                  exact grid2_ext (hsx.1.trans hsy.1.symm) (hsx.2.trans hsy.2.symm)
              · have hdn1 : tarskiChunkBound n x.1 < c :=
                  lt_of_le_of_ne (not_lt.mp hup1) (h_on_bound x.1).symm
                have hdn2 : tarskiChunkBound n y.1 < c := (hdir_iff y.1).2.mpr (by
                  have h1' := (hdir_iff x.1).2.mp hdn1; rw [hα_fin] at h1' ⊢
                  by_contra hnot; exact not_lt_of_ge h1' (hor_m.mpr (not_le.mp hnot)))
                rw [tarskiHardFn_of_x_eq_down hn x.1 x.2 (congrArg (fun u ↦ (u 0).val) hx_eq) hdn1,
                  tarskiHardFn_of_x_eq_down hn y.1 y.2 (congrArg (fun u ↦ (u 0).val) hy_eq) hdn2,
                  hreg_all x.2 (c - 1) (by omega) (by omega), hxp, hxp1,
                  hreg_all y.2 (c - 1) (by omega) (by omega), hyp, hyp1]
                by_cases hc3 : base1 + (x.2 iα1₀).val < δ₃.val
                · have hy3 := ht₃.mp hc3
                  have hsx := h6 hc_gt_low _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc1) hc3
                  have hsy := h6 hc_gt_low _ (hv_mem (y.2 iα1₀)) hy1 hy3
                  have hwx := h2 _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc1) hc4
                  have hwy := h2 _ (hv_mem (y.2 iα1₀)) hy1 hy4
                  dsimp only at hsx hsy; rw [hwx] at hsx; rw [hwy] at hsy
                  exact grid2_ext (by omega) (by omega)
                · have hy3 : δ₃.val ≤ base1 + (y.2 iα1₀).val := by omega
                  have hsx := h7 hc_gt_low _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc3) hc4
                  have hsy := h7 hc_gt_low _ (hv_mem (y.2 iα1₀)) hy3 hy4
                  have hwx := h2 _ (hv_mem (x.2 iα1₀)) (not_lt.mp hc1) hc4
                  have hwy := h2 _ (hv_mem (y.2 iα1₀)) hy1 hy4
                  dsimp only at hsx hsy; rw [hwx] at hsx; rw [hwy] at hsy
                  exact grid2_ext (by omega) (by omega)
            · have hy4 : δ₄.val ≤ base1 + (y.2 iα1₀).val := by omega
              refine tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2 ?_ ?_
              · rw [hsp_c_eq x.2 hxp hxp1]; exact h3 _ (hv_mem _) (not_lt.mp hc4)
              · rw [hsp_c_eq y.2 hyp hyp1]; exact h3 _ (hv_mem _) hy4
        exact hneq heq_fn
  · refine ⟨pairSet, card_le_two.trans (by decide), fun x y hneq ↦ ?_⟩
    by_contra hno; push Not at hno
    have hq_α := nosParamVal_order_iff (hno ⟨iα₀, γ⟩ (mem_insert_self _ _))
    have hq_α1 := nosParamVal_order_iff (hno ⟨iα1₀, γ⟩ (mem_insert_of_mem (mem_singleton_self _)))
    have hbuf : β₀.val = 0 ∨ β₀.val = n + 1 := by have := β₀.isLt; omega
    rcases hbuf with hβ0 | hβn1
    · have hxp : chunkedWaypointIdx x.2 p₀ = x.2 iα₀ := by
        rw [hidx_p_eval, hβ0]; exact ite_eq_left (Nat.zero_le _)
      have hxp1 : chunkedWaypointIdx x.2 (p₀ + 1) = x.2 iα₀ := by
        rw [hidx_p1_eval, hβ0]; exact ite_eq_left (by omega)
      have hyp : chunkedWaypointIdx y.2 p₀ = y.2 iα₀ := by
        rw [hidx_p_eval, hβ0]; exact ite_eq_left (Nat.zero_le _)
      have hyp1 : chunkedWaypointIdx y.2 (p₀ + 1) = y.2 iα₀ := by
        rw [hidx_p1_eval, hβ0]; exact ite_eq_left (by omega)
      exact hneq (haligned_eq x y (x.2 iα₀) (y.2 iα₀) hq_α.lt_iff hq_α.gt_iff hq_α.eq_iff
        (fun h ↦ (hq_α.orient h).1) hxp hxp1 hyp hyp1)
    · have hxp : chunkedWaypointIdx x.2 p₀ = x.2 iα1₀ := by
        rw [hidx_p_eval, hβn1]; exact ite_eq_right (by have := (x.2 iα₀).isLt; omega)
      have hxp1 : chunkedWaypointIdx x.2 (p₀ + 1) = x.2 iα1₀ := by
        rw [hidx_p1_eval, hβn1]; exact ite_eq_right (by have := (x.2 iα₀).isLt; omega)
      have hyp : chunkedWaypointIdx y.2 p₀ = y.2 iα1₀ := by
        rw [hidx_p_eval, hβn1]; exact ite_eq_right (by have := (y.2 iα₀).isLt; omega)
      have hyp1 : chunkedWaypointIdx y.2 (p₀ + 1) = y.2 iα1₀ := by
        rw [hidx_p1_eval, hβn1]; exact ite_eq_right (by have := (y.2 iα₀).isLt; omega)
      exact hneq (haligned_eq x y (x.2 iα1₀) (y.2 iα1₀) hq_α1.lt_iff hq_α1.gt_iff hq_α1.eq_iff
        (fun h ↦ by
          have h1 := (hq_α1.orient h).2.2
          have hlt_iff (ℓ : Fin (n + 1)) : iα₀ < ℓ ↔ ¬ ℓ < iα1₀ := by
            simp only [Fin.lt_def, hiα_val, hiα1_val]; omega
          rw [hlt_iff, hlt_iff, h1]) hxp hxp1 hyp hyp1)

private theorem nosCoverAt_case4 {n : ℕ} (hn : 2 ≤ n) (w : GridLattice (tarskiGridSize n) 2)
    (p₀ : ℕ) (α₀ : Fin n) (β₀ : Fin (n + 2))
    (hp_lt : p₀ < n * (n + 2)) (hp_lo : chunkSum n p₀ ≤ grid2Sum w)
    (hp_hi : grid2Sum w < chunkSum n (p₀ + 1)) (hp_decomp : (n + 2) * α₀.val + β₀.val = p₀)
    (hlow_αβ : chunkLow n α₀ β₀ = chunkSum n p₀) (hhigh_αβ : chunkHigh n α₀ β₀ =
      chunkSum n (p₀ + 1))
    (hw_in_R : w ∉ gridRegion n (chunkLow n α₀ β₀) (chunkHigh n α₀ β₀)) : NosCoverAt hn w := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ tarskiGridSize n := pos_tarskiGridSize hn1
  have hp_le : p₀ ≤ n * (n + 2) := hp_lt.le
  have hp1_le : p₀ + 1 ≤ n * (n + 2) := hp_lt
  set c := grid2Sum w
  have hc_lt : c < 2 * tarskiGridSize n - 1 := grid2Sum_lt hn' w
  refine ⟨∅, Nat.zero_le _, fun x y hneq ↦ ?_⟩
  exfalso
  let j0 : Fin n := ⟨0, hn1⟩
  let jMax : Fin n := ⟨n - 1, by omega⟩
  set r := roundHalfUp ((((c : ℤ) : ℝ) - ((n : ℝ) - 1)) / 2)
  have hnot_mid : ¬ (r ≤ ((w 0).val : ℤ) ∧ ((w 0).val : ℤ) ≤ (n - 1 : ℤ) + r) := by
    rintro ⟨hr_lo, hr_hi⟩
    let ℓ : Fin n := ⟨(((w 0).val : ℤ) - r).toNat, by omega⟩
    have hℓ_val : (ℓ.val : ℤ) = ((w 0).val : ℤ) - r := Int.toNat_of_nonneg (by omega)
    have huv_ℓ := boundaryPoint_le_of_eq_idx hn1 (Nat.le_succ p₀) hp1_le ℓ
    have hcw_ℓ : grid2Sum (boundaryPoint hn1 hp_le ℓ) ≤ grid2Sum w := by
      rw [grid2Sum_boundaryPoint]; exact hp_lo
    have hwd_ℓ : grid2Sum w ≤ grid2Sum (boundaryPoint hn1 hp1_le ℓ) := by
      rw [grid2Sum_boundaryPoint]; exact hp_hi.le
    have hw_eq_ℓ : w = gridLine huv_ℓ hcw_ℓ hwd_ℓ := by
      have hx := gridLine_zero_int huv_ℓ hcw_ℓ hwd_ℓ
      change ((gridLine huv_ℓ hcw_ℓ hwd_ℓ 0).val : ℤ) =
        gridLineIntX (boundaryPoint hn1 hp_le ℓ) (boundaryPoint hn1 hp1_le ℓ) c at hx
      rw [gridLineIntX_boundaryPoint_same hn (Nat.lt_succ_self p₀) hp1_le ℓ c] at hx
      have hx0 : (w 0).val = (gridLine huv_ℓ hcw_ℓ hwd_ℓ 0).val := by omega
      have hs : (gridLine huv_ℓ hcw_ℓ hwd_ℓ 0).val + (gridLine huv_ℓ hcw_ℓ hwd_ℓ 1).val =
          (w 0).val + (w 1).val := grid2Sum_gridLine huv_ℓ hcw_ℓ hwd_ℓ
      exact grid2_ext hx0 (by omega)
    refine hw_in_R ⟨boundaryPoint hn1 hp_le ℓ, ?_, boundaryPoint hn1 hp1_le ℓ, ?_,
      huv_ℓ, hcw_ℓ, hwd_ℓ, hw_eq_ℓ⟩
    · rw [hlow_αβ, (region_boundary_size_n hn1 hp_le).1]; exact ⟨ℓ, rfl⟩
    · rw [hhigh_αβ, (region_boundary_size_n hn1 hp1_le).1]; exact ⟨ℓ, rfl⟩
  have hsp_bounds (C : Fin (n + 1) → Fin n) :
      r ≤ ((chunkedSpine hn C ⟨grid2Sum w, hc_lt⟩ 0).val : ℤ) ∧
        ((chunkedSpine hn C ⟨grid2Sum w, hc_lt⟩ 0).val : ℤ) ≤ (n - 1 : ℤ) + r := by
    have hseg := chunkedSpine_region_segment hn C α₀ β₀ ⟨c, hc_lt⟩
      (by rw [hlow_αβ]; exact hp_lo) (by rw [hhigh_αβ]; exact hp_hi.le)
    have hx : ((chunkedSpine hn C ⟨grid2Sum w, hc_lt⟩ 0).val : ℤ) =
        gridLineIntX (boundaryPoint hn1 (chunkIdx_le α₀ β₀)
          (chunkedWaypointIdx C ((n + 2) * α₀.val + β₀.val)))
          (boundaryPoint hn1 (chunkIdx_succ_le α₀ β₀)
            (chunkedWaypointIdx C ((n + 2) * α₀.val + β₀.val + 1))) c := by
      change ((chunkedSpine hn C ⟨c, hc_lt⟩ 0).val : ℤ) = _; rw [hseg, gridLine_zero_int]
    rw [hx]
    set a := chunkedWaypointIdx C ((n + 2) * α₀.val + β₀.val)
    set b := chunkedWaypointIdx C ((n + 2) * α₀.val + β₀.val + 1)
    have hp_eq1 : boundaryPoint hn1 (chunkIdx_le α₀ β₀) a = boundaryPoint hn1 hp_le a := by
      apply grid2_ext <;> simp [hp_decomp]
    have hp_eq2 : boundaryPoint hn1 (chunkIdx_succ_le α₀ β₀) b = boundaryPoint hn1 hp1_le b := by
      apply grid2_ext <;> simp [hp_decomp]
    rw [hp_eq1, hp_eq2]
    have hlo1 := straight_line_monotone_left (c := (c : ℤ))
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le j0 j0)
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le a j0)
      (grid2Sum_boundaryPoint hn1 hp_le j0) (grid2Sum_boundaryPoint hn1 hp_le a)
      (grid2Sum_boundaryPoint hn1 hp1_le j0) (Nat.cast_le.mpr hp_hi.le) (by simp [j0])
    have hlo2 := straight_line_monotone_right (c := (c : ℤ))
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le a j0)
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le a b)
      (grid2Sum_boundaryPoint hn1 hp_le a) (grid2Sum_boundaryPoint hn1 hp1_le j0)
      (grid2Sum_boundaryPoint hn1 hp1_le b) (Nat.cast_le.mpr hp_lo) (by simp [j0])
    have hhi1 := straight_line_monotone_left (c := (c : ℤ))
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le a b)
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le jMax b)
      (grid2Sum_boundaryPoint hn1 hp_le a) (grid2Sum_boundaryPoint hn1 hp_le jMax)
      (grid2Sum_boundaryPoint hn1 hp1_le b) (Nat.cast_le.mpr hp_hi.le)
      (by simp only [jMax, boundaryPoint_zero_val]; have := a.isLt; omega)
    have hhi2 := straight_line_monotone_right (c := (c : ℤ))
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le jMax b)
      (boundaryPoint_le_of_lt_step hn1 (Nat.lt_succ_self p₀) hp1_le jMax jMax)
      (grid2Sum_boundaryPoint hn1 hp_le jMax) (grid2Sum_boundaryPoint hn1 hp1_le b)
      (grid2Sum_boundaryPoint hn1 hp1_le jMax) (Nat.cast_le.mpr hp_lo)
      (by simp only [jMax, boundaryPoint_zero_val]; have := b.isLt; omega)
    have h00 := gridLineIntX_boundaryPoint_same hn (Nat.lt_succ_self p₀) hp1_le j0 c
    have hmm := gridLineIntX_boundaryPoint_same hn (Nat.lt_succ_self p₀) hp1_le jMax c
    have hj0_val : (j0.val : ℤ) = 0 := rfl
    have hjMax_val : (jMax.val : ℤ) = (n : ℤ) - 1 := by dsimp only [jMax]; omega
    rw [h00, hj0_val, zero_add] at hlo1
    rw [hmm, hjMax_val] at hhi2
    exact ⟨hlo1.trans hlo2, hhi1.trans hhi2⟩
  have hbx := hsp_bounds x.2
  have hby := hsp_bounds y.2
  by_cases hw_lo : ((w 0).val : ℤ) < r
  · exact hneq (tarskiHardFn_eq_of_lt hn x.1 y.1 x.2 y.2 (by omega) (by omega))
  · have hw_hi : (n - 1 : ℤ) + r < ((w 0).val : ℤ) := by omega
    exact hneq (tarskiHardFn_eq_of_gt hn x.1 y.1 x.2 y.2 (by omega) (by omega))

/-- **Lemma 13** (`lem:tarski-nos-reduction`, `main.tex:585-591`, `main.tex:1099-1260`):
for every `2 ≤ n`, `SA(NOS_{n+1, n}) / 7 ≤ tarskiSpectralAdversary (tarskiGridSize n) 2`. -/
theorem tarski_nos_reduction {n : ℕ} (hn : 2 ≤ n) :
    spectralAdversary (NOSDomain (n + 1) n) (nestedOrderedSearch (n + 1) n) / 7 ≤
      tarskiSpectralAdversary (tarskiGridSize n) 2 := by
  classical
  rw [spectralAdversary_nos_eq_param]
  let X := Fin (n + 1) × (Fin (n + 1) → Fin n)
  let e : X ↪ UniqueTarskiDomain (tarskiGridSize n) 2 :=
    { toFun := fun p ↦ ⟨tarskiHardFn hn p.1 p.2, tarskiHardFn_mem_uniqueTarskiDomain hn p.1 p.2⟩
      inj' := fun p₁ p₂ h ↦ tarskiHardFn_injective hn (congrArg Subtype.val h) }
  have hle_emb : indexedSpectralAdversary (fun x : X ↦ (e x).1)
      (fun x : X ↦ uniqueTarskiFn (tarskiGridSize n) 2 (e x)) ≤
      tarskiSpectralAdversary (tarskiGridSize n) 2 :=
    indexedSpectralAdversary_le_valueSpectralAdversary e
  refine (indexedSpectralAdversary_div_le_of_cover (c := 7) ?_ (by decide) ?_).trans hle_emb
  · intro x y _ hfx
    refine ⟨fun h ↦ hfx (congrArg Prod.fst (tarskiHardFn_injective hn h)), fun hfp ↦ hfx ?_⟩
    change uniqueTarskiFn (tarskiGridSize n) 2
        ⟨tarskiHardFn hn x.1 x.2, tarskiHardFn_mem_uniqueTarskiDomain hn x.1 x.2⟩ =
      uniqueTarskiFn (tarskiGridSize n) 2
        ⟨tarskiHardFn hn y.1 y.2, tarskiHardFn_mem_uniqueTarskiDomain hn y.1 y.2⟩ at hfp
    rw [uniqueTarskiFn_tarskiHardFn, uniqueTarskiFn_tarskiHardFn] at hfp
    have hsum := congrArg grid2Sum hfp
    rw [grid2Sum_boundaryPoint, grid2Sum_boundaryPoint] at hsum
    exact (tarskiChunkBound_strictMono hn).injective hsum
  · intro w
    suffices hcov : NosCoverAt hn w by
      obtain ⟨V, hV, h⟩ := hcov
      exact ⟨V, hV, fun x y _ hneq ↦ h x y hneq⟩
    set c := grid2Sum w
    by_cases h_init : c < chunkSum n 0
    · exact nosCoverAt_outer hn w (Or.inl h_init)
    · by_cases h_final : chunkSum n (n * (n + 2)) < c
      · exact nosCoverAt_outer hn w (Or.inr (Or.inl h_final))
      · by_cases h_on_bound : ∃ i : Fin (n + 1), c = tarskiChunkBound n i
        · exact nosCoverAt_outer hn w (Or.inr (Or.inr h_on_bound))
        · push Not at h_on_bound
          have hc_lo : chunkSum n 0 < c :=
            lt_of_le_of_ne (not_lt.mp h_init) (Ne.symm (h_on_bound ⟨0, by omega⟩))
          have hc_hi : c < chunkSum n (n * (n + 2)) := by
            refine lt_of_le_of_ne (not_lt.mp h_final) ?_
            have hN := h_on_bound ⟨n, by omega⟩
            rw [tarskiChunkBound_eq] at hN
            dsimp only at hN
            rwa [show (n + 2) * n = n * (n + 2) by ring] at hN
          let p := (c - (n - 1)) / (2 * (n - 1))
          have hp_lt : p < n * (n + 2) := by
            have hlo0 := hc_lo
            rw [chunkSum_eq] at hlo0 hc_hi
            dsimp only [p]
            rw [mul_comm (2 * (n - 1))] at hc_hi
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          have hp_lo : chunkSum n p ≤ c := by
            rw [chunkSum_eq]
            dsimp only [p]
            have h1 := Nat.mul_div_le (c - (n - 1)) (2 * (n - 1))
            have h2 : n - 1 ≤ c := by rw [chunkSum_eq] at hc_lo; omega
            omega
          have hp_hi : c < chunkSum n (p + 1) := by
            rw [chunkSum_eq]
            dsimp only [p]
            have hlt := Nat.lt_mul_div_succ (c - (n - 1)) (by omega : 0 < 2 * (n - 1))
            have h2 : n - 1 ≤ c := by rw [chunkSum_eq] at hc_lo; omega
            omega
          let α : Fin n := ⟨p / (n + 2), Nat.div_lt_of_lt_mul (by linarith)⟩
          let β : Fin (n + 2) := ⟨p % (n + 2), Nat.mod_lt p (by omega)⟩
          have hp_decomp : (n + 2) * α.val + β.val = p := Nat.div_add_mod p (n + 2)
          have hlow_αβ : chunkLow n α β = chunkSum n p := by simp [chunkLow_eq, hp_decomp]
          have hhigh_αβ : chunkHigh n α β = chunkSum n (p + 1) := by simp [chunkHigh_eq, hp_decomp]
          have hc_in_chunk : tarskiChunkBound n ⟨α.val, by have := α.isLt; omega⟩ < c ∧
              c < tarskiChunkBound n ⟨α.val + 1, by have := α.isLt; omega⟩ := by
            have h1 : tarskiChunkBound n ⟨α.val, by have := α.isLt; omega⟩ ≤ chunkSum n p := by
              rw [tarskiChunkBound_eq, chunkSum_eq, chunkSum_eq]
              dsimp only
              have : (n + 2) * α.val ≤ p := by omega
              nlinarith
            have h2 : chunkSum n (p + 1) ≤
                tarskiChunkBound n ⟨α.val + 1, by have := α.isLt; omega⟩ := by
              rw [tarskiChunkBound_eq, chunkSum_eq, chunkSum_eq]
              dsimp only
              have : p + 1 ≤ (n + 2) * (α.val + 1) := by
                rw [Nat.mul_add, Nat.mul_one, ← hp_decomp]; have := β.isLt; omega
              nlinarith
            exact ⟨lt_of_le_of_ne (h1.trans hp_lo)
              (Ne.symm (h_on_bound ⟨α.val, by have := α.isLt; omega⟩)), hp_hi.trans_le h2⟩
          have hdir_iff (ℓ : Fin (n + 1)) :
              (c < tarskiChunkBound n ℓ ↔
                (⟨α.val, by have := α.isLt; omega⟩ : Fin (n + 1)) < ℓ) ∧
              (tarskiChunkBound n ℓ < c ↔
                ℓ ≤ (⟨α.val, by have := α.isLt; omega⟩ : Fin (n + 1))) := by
            constructor
            · refine ⟨fun h ↦ ?_, fun h ↦ hc_in_chunk.2.trans_le ?_⟩
              · by_contra hle
                have hm := (tarskiChunkBound_strictMono hn).monotone (not_lt.mp hle)
                exact not_lt_of_ge hm (hc_in_chunk.1.trans h)
              · exact (tarskiChunkBound_strictMono hn).monotone (Fin.mk_le_mk.mpr (by
                  have : α.val < ℓ.val := h; omega))
            · refine ⟨fun h ↦ ?_, fun h ↦ ((tarskiChunkBound_strictMono hn).monotone h).trans_lt
                hc_in_chunk.1⟩
              · by_contra hgt
                have hlt' : (⟨α.val, by have := α.isLt; omega⟩ : Fin (n + 1)) < ℓ := not_le.mp hgt
                have hle_fin : (⟨α.val + 1, by have := α.isLt; omega⟩ : Fin (n + 1)) ≤ ℓ := by
                  simp only [Fin.le_def]; have : α.val < ℓ.val := hlt'; omega
                have hm := (tarskiChunkBound_strictMono hn).monotone hle_fin
                exact not_lt_of_ge hm (h.trans hc_in_chunk.2)
          let iα : Fin (n + 1) := ⟨α.val, by have := α.isLt; omega⟩
          let iα1 : Fin (n + 1) := ⟨α.val + 1, by have := α.isLt; omega⟩
          have hidx_p_eval (C : Fin (n + 1) → Fin n) :
              chunkedWaypointIdx C p = if β.val ≤ (C iα).val + 1 then C iα else C iα1 := by
            rw [chunkedWaypointIdx_of_lt C hp_lt]
          have hidx_p1_eval (C : Fin (n + 1) → Fin n) :
              chunkedWaypointIdx C (p + 1) =
                if β.val + 1 ≤ (C iα).val + 1 then C iα else C iα1 := by
            by_cases hb_top : β.val + 1 < n + 2
            · have hlt_p1 : p + 1 < n * (n + 2) := by have := α.isLt; nlinarith
              rw [chunkedWaypointIdx_of_lt C hlt_p1]
              have hdiv : (p + 1) / (n + 2) = α.val := by
                rw [← hp_decomp, Nat.add_assoc, Nat.add_comm ((n + 2) * α.val),
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb_top, Nat.zero_add]
              have hmod : (p + 1) % (n + 2) = β.val + 1 := by
                rw [← hp_decomp, Nat.add_assoc, Nat.add_comm ((n + 2) * α.val),
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_top]
              simp only [hdiv, hmod]; rfl
            · have hβ_eq : β.val = n + 1 := by have := β.isLt; omega
              have hnot : ¬ β.val + 1 ≤ (C iα).val + 1 := by have := (C iα).isLt; omega
              by_cases hlt_p1 : p + 1 < n * (n + 2)
              · rw [chunkedWaypointIdx_of_lt C hlt_p1]
                have hp1_eq : p + 1 = (n + 2) * (α.val + 1) := by rw [← hp_decomp, hβ_eq]; ring
                have hdiv : (p + 1) / (n + 2) = α.val + 1 := by
                  rw [hp1_eq, Nat.mul_div_right _ (by omega)]
                have hmod : (p + 1) % (n + 2) = 0 := by rw [hp1_eq, Nat.mul_mod_right]
                simp only [hdiv, hmod, Nat.zero_le, ↓reduceIte, hnot]; rfl
              · rw [chunkedWaypointIdx_of_ge C (not_lt.mp hlt_p1), ite_eq_right hnot]
                have hα_eq : α.val + 1 = n := by have := α.isLt; nlinarith
                exact congrArg C (Fin.ext hα_eq.symm)
          by_cases hw_in_R : w ∈ gridRegion n (chunkLow n α β) (chunkHigh n α β)
          · by_cases hc_eq_low : c = chunkLow n α β
            · exact nosCoverAt_case5a hn w h_on_bound p α β iα iα1 hp_lt hp_lo hp_hi hp_decomp
                hlow_αβ hhigh_αβ hdir_iff hidx_p_eval hidx_p1_eval rfl rfl hw_in_R hc_eq_low
            · exact nosCoverAt_case5b hn w h_on_bound p α β iα iα1 hp_lt hp_lo hp_hi hp_decomp
                hlow_αβ hhigh_αβ hdir_iff hidx_p_eval hidx_p1_eval rfl rfl hw_in_R hc_eq_low
          · exact nosCoverAt_case4 hn w p α β hp_lt hp_lo hp_hi hp_decomp hlow_αβ hhigh_αβ hw_in_R

/-- **Source-note counterexample for Lemma 13 at `n = 1`** (`lem:tarski-nos-reduction`,
`main.tex:585-591`): at `n = 1`, `n' = n(n^2 + n - 1) = 1` makes `\mathcal{L}_1^2` a singleton, so
`tarskiSpectralAdversary (tarskiGridSize 1) 2 = 0`, whereas `SA(NOS_{2, 1}) ≥ 1 > 0`. Thus the
reduction requires `2 ≤ n`. -/
theorem not_tarski_nos_reduction_one :
    tarskiSpectralAdversary (tarskiGridSize 1) 2 = 0 ∧
      1 ≤ spectralAdversary (NOSDomain 2 1) (nestedOrderedSearch 2 1) ∧
      ¬ (spectralAdversary (NOSDomain (1 + 1) 1) (nestedOrderedSearch (1 + 1) 1) / 7 ≤
        tarskiSpectralAdversary (tarskiGridSize 1) 2) := by
  classical
  have htarski0 : tarskiSpectralAdversary (tarskiGridSize 1) 2 = 0 := by
    change valueSpectralAdversary (UniqueTarskiDomain 1 2) (uniqueTarskiFn 1 2) = 0
    let _ : Fintype (UniqueTarskiDomain 1 2) := Fintype.ofFinite _
    have hcongr : valueSpectralAdversary (UniqueTarskiDomain 1 2) (uniqueTarskiFn 1 2) =
        indexedSpectralAdversary Subtype.val (uniqueTarskiFn 1 2) := by
      rw [← indexedSpectralAdversary_eq_valueSpectralAdversary
        (Equiv.refl (UniqueTarskiDomain 1 2))]
      rfl
    rw [hcongr]
    refine le_antisymm ?_ (indexedSpectralAdversary_nonneg _ _)
    rw [indexedSpectralAdversary_le_iff le_rfl]
    intro Γ _ _ hΓ
    have hΓ0 : Γ = 0 := by
      ext f g
      by_contra hne
      apply (hΓ f g hne).2
      exact grid2_ext
        (by have := (uniqueTarskiFn 1 2 f 0).isLt; have := (uniqueTarskiFn 1 2 g 0).isLt; omega)
        (by have := (uniqueTarskiFn 1 2 f 1).isLt; have := (uniqueTarskiFn 1 2 g 1).isLt; omega)
    simp [hΓ0]
  have hnos1 : 1 ≤ spectralAdversary (NOSDomain 2 1) (nestedOrderedSearch 2 1) := by
    rw [spectralAdversary_nos_eq_param]
    let e2 : Fin 2 ↪ Fin 2 × (Fin 2 → Fin 1) :=
      { toFun := fun ℓ ↦ (ℓ, fun _ ↦ 0)
        inj' := fun _ _ h ↦ congrArg Prod.fst h }
    have hemb := indexedSpectralAdversary_le_of_embedding e2
      (valX := fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) (fX := id)
      (valY := nosParamVal 2 1) (fY := nosParamFun 2 1)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine (?_ : (1 : ℝ) ≤ indexedSpectralAdversary (fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) id).trans hemb
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := offDiagOne (Fin 2)
    have hadv : IsIndexedAdversary (fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) id Γ := by
      intro x y hne
      have hxy : x ≠ y := by
        by_contra heq; subst heq; simp [Γ] at hne
      refine ⟨fun hval ↦ ?_, hxy⟩
      have hq := congrFun hval ⟨0, 0⟩
      fin_cases x <;> fin_cases y
      · exact hxy rfl
      · change nosParamVal 2 1 (0, fun _ ↦ 0) ⟨0, 0⟩ =
          nosParamVal 2 1 (1, fun _ ↦ 0) ⟨0, 0⟩ at hq
        rw [nosParamVal_apply, nosParamVal_apply] at hq
        simp at hq
      · change nosParamVal 2 1 (1, fun _ ↦ 0) ⟨0, 0⟩ =
          nosParamVal 2 1 (0, fun _ ↦ 0) ⟨0, 0⟩ at hq
        rw [nosParamVal_apply, nosParamVal_apply] at hq
        simp at hq
      · exact hxy rfl
    have hnorm : ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ = 1 := by
      rw [show Γ = offDiagOne (Fin 2) from rfl, opNorm_offDiagOne]
      norm_num
    have hmax : maxDistinguisherNorm (fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) Γ ≤ 1 := by
      rw [maxDistinguisherNorm_le_iff zero_le_one]
      intro q
      refine (opNorm_toEuclideanCLM_mono_of_nonneg ?_ ?_).trans_eq hnorm
      · intro a b
        rw [hadamard_apply, distinguisherMatrix_apply]
        split_ifs <;> simp [Γ, offDiagOne_nonneg]
      · intro a b
        rw [hadamard_apply, distinguisherMatrix_apply]
        split_ifs <;> simp [Γ, offDiagOne_nonneg]
    have hpos : 0 < maxDistinguisherNorm (fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) Γ := by
      by_contra hle
      have h0 : maxDistinguisherNorm (fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) Γ = 0 :=
        le_antisymm (not_lt.mp hle) (maxDistinguisherNorm_nonneg _ _)
      have hΓz := eq_zero_of_maxDistinguisherNorm_eq_zero hadv h0
      rw [hΓz, map_zero, norm_zero] at hnorm
      norm_num at hnorm
    have hle_sa := le_indexedSpectralAdversary (isSymm_offDiagOne (Fin 2))
      offDiagOne_nonneg hadv
    refine (?_ : (1 : ℝ) ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ /
        maxDistinguisherNorm (fun ℓ ↦ nosParamVal 2 1 (e2 ℓ)) Γ).trans hle_sa
    rw [hnorm, one_le_div hpos]
    exact hmax
  exact ⟨htarski0, hnos1, by norm_num [htarski0]; linarith⟩

end Papers.arxiv_2604_08223
