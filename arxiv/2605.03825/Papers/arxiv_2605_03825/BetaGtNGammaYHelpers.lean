module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.BetaGtNDegreeD
public import Papers.arxiv_2605_03825.BetaGtNPathHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (`β > n`): Claim 3.4 Helpers (`c`, `y₁₂`, and `Z₂` Bounds)

This module formalizes the first part of Claim 3.4 from `main.tex` L383–487:
`c ≤ C n^{0.5}`, `y₁₂ ≥ γ - C n^{0.5}`, and the `Z₂` / `γ ≤ √n` helpers used to finish Claim 3.4
in `BetaGtNGammaY.lean`.

## Main declarations

* `Papers.arxiv_2605_03825.gamma_rpow_facts`: threshold power identities for `r = n ^ (1 / 20)`.
* `Papers.arxiv_2605_03825.claim_c_ub`: `c ≤ C n^{0.5}`.
* `Papers.arxiv_2605_03825.claim_y12_lb`: `γ - C n^{0.5} ≤ y₁₂`.
* `Papers.arxiv_2605_03825.gamma_le_sqrt_of_gamma_lt`: `γ < d - 2 C n^{0.5}` implies `γ ≤ √n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 3:
* L383–440 (`claim: lower bound of gamma y`, `fig: Z2`): `claim_c_ub`, `claim_y12_lb`,
  `gamma_le_sqrt_of_gamma_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Claim 3.4 Helpers: `c` Upper Bound, `y₁₂` Lower Bound, and `Z₁ / Z₂` Dichotomy -/

section ClaimGammaYHelpers

variable {V : Type*} [Fintype V]

/-- Common threshold `rpow` bounds from `3 ≤ ℓ` and `thresholdPoly ℓ ≤ n`. -/
theorem gamma_rpow_facts {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) :
    let r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
    500 * (ℓ : ℝ) ≤ r ∧ (3 : ℝ) ≤ (ℓ : ℝ) ∧ 1500 ≤ r ∧ (n : ℝ) = r ^ 20 ∧
      Real.sqrt (n : ℝ) = r ^ 10 ∧ (0 : ℝ) < (n : ℝ) ∧ (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := by
  intro r
  have hr : (500 * ℓ : ℝ) ≤ r := by
    have hpow : (500 * ℓ) ^ 20 ≤ n := by simpa [thresholdPoly_eq] using hn
    simpa [r] using nat_le_rpow_inv_twenty hpow
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hr1500 : (1500 : ℝ) ≤ r := by linarith
  have hn_eq : (n : ℝ) = r ^ 20 := by
    rw [show (n : ℝ) = (n : ℝ) ^ (((20 : ℕ) : ℝ) / 20) by norm_num, rpow_div_twenty_eq 20]
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := by
    rw [sqrt_eq_rpow_ten_div_twenty, show (10 : ℝ) / 20 = ((10 : ℕ) : ℝ) / 20 by norm_num,
      rpow_div_twenty_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; positivity
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  exact ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hn_pos, hsq_sq⟩

/-- Helper for Claim 3.4: a subset `W ⊆ D \ Y` of size at least `ℓ - 1` whose vertices each have
more than `|Y|/2 + 2ℓ` neighbors in `Y` must be edge-free whenever `v₁ ≠ v₂ ∈ B12` satisfy
`d_D(v₁) = d_D(v₂) = γ`. -/
private theorem edge_free_of_high_Y_deg [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {W : Finset V} {ℓ γ : ℕ}
    (hℓ : 3 ≤ ℓ) (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = γ) (hd₂ : degOn G (D G u₁ u₂) v₂ = γ)
    (hW_sub : W ⊆ D G u₁ u₂ \ Y G u₁ u₂ v₁ v₂)
    (hW_deg : ∀ w ∈ W, #(Y G u₁ u₂ v₁ v₂) + 4 * ℓ < 2 * degOn G (Y G u₁ u₂ v₁ v₂) w)
    (hW_card : ℓ - 1 ≤ #W) :
    ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
  intro w₁ hw₁ w₂ hw₂ hadj12
  have hw12 : w₁ ≠ w₂ := hadj12.ne
  set W' := (W.erase w₁).erase w₂
  have hW'_card : ℓ - 3 ≤ #W' := by
    have h2 : w₂ ∈ W.erase w₁ := Finset.mem_erase.mpr ⟨hw12.symm, hw₂⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hw₁]
    omega
  have : Nonempty V := ⟨w₁⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hW'_card
  let w : ℕ → V := fun i ↦ if i = 0 then w₂ else g (i - 1)
  have hw_mem : ∀ i ≤ ℓ - 3, w i ∈ W := fun i hi ↦ by
    cases i with
    | zero => simp [w, hw₂]
    | succ k =>
      have hm := hg_mem k (by omega)
      simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
  have hw_inj : ∀ a ≤ ℓ - 3, ∀ b ≤ ℓ - 3, w a = w b → a = b := fun a ha b hb hab ↦ by
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ k =>
        simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
        have hm := hg_mem k (by omega)
        exact absurd hab.symm (Finset.mem_erase.mp hm).1
    | succ j =>
      cases b with
      | zero =>
        simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
        have hm := hg_mem j (by omega)
        exact absurd hab (Finset.mem_erase.mp hm).1
      | succ k =>
        simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hab
        congr 1
        exact hg_inj j (by omega) k (by omega) hab
  have hdisjWY : Disjoint W (Y G u₁ u₂ v₁ v₂) := by
    rw [Finset.disjoint_left]
    intro z hzW hzY
    exact (Finset.mem_sdiff.mp (hW_sub hzW)).2 hzY
  have hdeg_w : ∀ i ≤ ℓ - 3, #(Y G u₁ u₂ v₁ v₂) + 4 * ℓ ≤ 2 * degOn G (Y G u₁ u₂ v₁ v₂) (w i) :=
    fun i hi ↦ Nat.le_of_lt (hW_deg (w i) (hw_mem i hi))
  obtain ⟨p, usedT, hp, hplen, _, hused_spec, hpsupp⟩ :=
    exists_alternating_path_of_common_nbrs hdisjWY w ∅ (ℓ - 3) hw_mem hw_inj
      (common_nbr_of_half_plus_two_ell hdeg_w (by simp; omega))
  have hw₁_not_p : w₁ ∉ p.support := fun hm ↦ by
    rcases hpsupp w₁ hm with hmU | ⟨i, hi, hwi⟩
    · exact Finset.disjoint_left.mp hdisjWY hw₁ (hused_spec w₁ hmU).1
    · cases i with
      | zero => exact hw12 hwi
      | succ k =>
        have hmk := hg_mem k (by omega)
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmk)).1 hwi.symm
  let p0 : G.Walk w₁ (w (ℓ - 3)) := SimpleGraph.Walk.cons hadj12 p
  have hp0 : p0.IsPath := SimpleGraph.Walk.IsPath.cons hp hw₁_not_p
  have hp0_len : p0.length = 2 * ℓ - 5 := by simp [p0, hplen]; omega
  obtain ⟨_, _, _, hcY1, hcY2, _, hYsub⟩ := Y_card_eq hd₁ hd₂
  have hsub_u1 : Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂ ⊆ Y G u₁ u₂ v₁ v₂ := by
    intro z hz
    rw [mem_Y_iff]
    rcases Finset.mem_union.mp hz with h1 | h12
    · exact ⟨(mem_Y1_iff.mp h1).2.1, Or.inl (mem_Y1_iff.mp h1).1⟩
    · exact ⟨(mem_Y12_iff.mp h12).2.2, Or.inl (mem_Y12_iff.mp h12).1⟩
  have hsub_u2 : Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂ ⊆ Y G u₁ u₂ v₁ v₂ := by
    intro z hz
    rw [mem_Y_iff]
    rcases Finset.mem_union.mp hz with h2 | h12
    · exact ⟨(mem_Y2_iff.mp h2).2.1, Or.inr (mem_Y2_iff.mp h2).1⟩
    · exact ⟨(mem_Y12_iff.mp h12).2.2, Or.inr (mem_Y12_iff.mp h12).2.1⟩
  have hsdiff1 : Y G u₁ u₂ v₁ v₂ \ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) = Y2 G u₁ u₂ v₁ v₂ := by
    ext z
    simp only [Finset.mem_sdiff, mem_Y_iff, Finset.mem_union, mem_Y1_iff, mem_Y12_iff, mem_Y2_iff]
    tauto
  have hsdiff2 : Y G u₁ u₂ v₁ v₂ \ (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) = Y1 G u₁ u₂ v₁ v₂ := by
    ext z
    simp only [Finset.mem_sdiff, mem_Y_iff, Finset.mem_union, mem_Y1_iff, mem_Y12_iff, mem_Y2_iff]
    tauto
  have hdeg_split1 : ∀ z : V, degOn G (Y G u₁ u₂ v₁ v₂) z ≤
      degOn G (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) z + #(Y2 G u₁ u₂ v₁ v₂) := by
    intro z
    have hcov : G.neighborFinset z ∩ Y G u₁ u₂ v₁ v₂ ⊆
        (G.neighborFinset z ∩ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) ∪ Y2 G u₁ u₂ v₁ v₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases h : x ∈ Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h⟩)
      · have : x ∈ Y G u₁ u₂ v₁ v₂ \ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) :=
          Finset.mem_sdiff.mpr ⟨hx.2, h⟩
        rw [hsdiff1] at this
        exact Finset.mem_union_right _ this
    simpa [degOn_def] using le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hdeg_split2 : ∀ z : V, degOn G (Y G u₁ u₂ v₁ v₂) z ≤
      degOn G (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) z + #(Y1 G u₁ u₂ v₁ v₂) := by
    intro z
    have hcov : G.neighborFinset z ∩ Y G u₁ u₂ v₁ v₂ ⊆
        (G.neighborFinset z ∩ (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) ∪ Y1 G u₁ u₂ v₁ v₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases h : x ∈ Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h⟩)
      · have : x ∈ Y G u₁ u₂ v₁ v₂ \ (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) :=
          Finset.mem_sdiff.mpr ⟨hx.2, h⟩
        rw [hsdiff2] at this
        exact Finset.mem_union_right _ this
    simpa [degOn_def] using le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hA1_pos : ℓ ≤ degOn G (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) w₁ := by
    have hd := hW_deg w₁ hw₁
    have hs := hdeg_split1 w₁
    omega
  have hA2_pos : ℓ ≤ degOn G (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂) (w (ℓ - 3)) := by
    have hd := hW_deg (w (ℓ - 3)) (hw_mem (ℓ - 3) (le_refl _))
    have hs := hdeg_split2 (w (ℓ - 3))
    omega
  have ht1_ex : ∃ t₁ ∈ (G.neighborFinset w₁ ∩ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) \ usedT,
      True := by
    have hpos : 0 < #((G.neighborFinset w₁ ∩ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) \ usedT) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset w₁ ∩ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) usedT
      have h2 :
          #((G.neighborFinset w₁ ∩ (Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) ∩ usedT) ≤ #usedT :=
        Finset.card_le_card Finset.inter_subset_right
      rw [← degOn_def] at h1
      omega
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp hpos
    exact ⟨t₁, ht₁, trivial⟩
  obtain ⟨t₁, ht₁_mem, _⟩ := ht1_ex
  have ht₁_not : t₁ ∉ usedT := (Finset.mem_sdiff.mp ht₁_mem).2
  have ht₁_N : G.Adj w₁ t₁ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_mem).1).1
  have ht₁_Y1 : t₁ ∈ Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂ :=
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_mem).1).2
  have hv₁t₁ : G.Adj v₁ t₁ := by
    rcases Finset.mem_union.mp ht₁_Y1 with h1 | h12
    · exact (mem_Y1_iff.mp h1).1
    · exact (mem_Y12_iff.mp h12).1
  have ht₁Y : t₁ ∈ Y G u₁ u₂ v₁ v₂ := hsub_u1 ht₁_Y1
  have ht2_ex : ∃ t₂ ∈ (G.neighborFinset (w (ℓ - 3)) ∩
      (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) \ insert t₁ usedT, True := by
    have hpos : 0 < #((G.neighborFinset (w (ℓ - 3)) ∩
        (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) \ insert t₁ usedT) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset (w (ℓ - 3)) ∩ (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) (insert t₁ usedT)
      have h2 : #((G.neighborFinset (w (ℓ - 3)) ∩
          (Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂)) ∩ insert t₁ usedT) ≤ #(insert t₁ usedT) :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : #(insert t₁ usedT) ≤ #usedT + 1 := Finset.card_insert_le _ _
      rw [← degOn_def] at h1
      omega
    obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp hpos
    exact ⟨t₂, ht₂, trivial⟩
  obtain ⟨t₂, ht₂_mem, _⟩ := ht2_ex
  have ht₂_not_ins : t₂ ∉ insert t₁ usedT := (Finset.mem_sdiff.mp ht₂_mem).2
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ht₂_not_ins (h ▸ Finset.mem_insert_self _ _)
  have ht₂_not : t₂ ∉ usedT := fun h ↦ ht₂_not_ins (Finset.mem_insert_of_mem h)
  have ht₂_N : G.Adj (w (ℓ - 3)) t₂ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_mem).1).1
  have ht₂_Y2 : t₂ ∈ Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂ :=
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_mem).1).2
  have hv₂t₂ : G.Adj v₂ t₂ := by
    rcases Finset.mem_union.mp ht₂_Y2 with h2 | h12
    · exact (mem_Y2_iff.mp h2).1
    · exact (mem_Y12_iff.mp h12).2.1
  have ht₂Y : t₂ ∈ Y G u₁ u₂ v₁ v₂ := hsub_u2 ht₂_Y2
  have ht₁_not_p0 : t₁ ∉ p0.support := by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨fun h ↦ Finset.disjoint_left.mp hdisjWY hw₁ (h ▸ ht₁Y), fun hm ↦ ?_⟩
    rcases hpsupp t₁ hm with hmU | ⟨i, hi, hti⟩
    · exact ht₁_not hmU
    · exact Finset.disjoint_left.mp hdisjWY (hw_mem i hi) (hti ▸ ht₁Y)
  have ht₂_not_p0 : t₂ ∉ p0.support := by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨fun h ↦ Finset.disjoint_left.mp hdisjWY hw₁ (h ▸ ht₂Y), fun hm ↦ ?_⟩
    rcases hpsupp t₂ hm with hmU | ⟨i, hi, hti⟩
    · exact ht₂_not hmU
    · exact Finset.disjoint_left.mp hdisjWY (hw_mem i hi) (hti ▸ ht₂Y)
  obtain ⟨q1, hq1, hq1len, hq1s⟩ :=
    extend_path_both_ends p0 hp0 ht₁_N.symm ht₂_N ht₁₂ ht₁_not_p0 ht₂_not_p0
  have hB12_not_p0 : ∀ v ∈ B12 G u₁ u₂, v ∉ p0.support := fun v hv hm ↦ by
    have hvB : v ∈ B G u₁ u₂ :=
      mem_B_iff.mpr ⟨(mem_B12_iff.mp hv).1.ne.symm, (mem_B12_iff.mp hv).2.ne.symm,
        Or.inl (mem_B12_iff.mp hv).1⟩
    have hv_notD := Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) hvB
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hv_notD (Finset.mem_sdiff.mp (hW_sub hw₁)).1
    · rcases hpsupp v hm' with hmU | ⟨i, hi, hvi⟩
      · exact hv_notD (hYsub (hused_spec v hmU).1)
      · exact hv_notD (Finset.mem_sdiff.mp (hW_sub (hvi ▸ hw_mem i hi))).1
  have hv_not_q1 : ∀ v ∈ B12 G u₁ u₂, v ∉ q1.support := fun v hv hm ↦ by
    have hvB : v ∈ B G u₁ u₂ :=
      mem_B_iff.mpr ⟨(mem_B12_iff.mp hv).1.ne.symm, (mem_B12_iff.mp hv).2.ne.symm,
        Or.inl (mem_B12_iff.mp hv).1⟩
    have hv_notD := Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) hvB
    rcases hq1s v hm with rfl | rfl | hp'
    · exact hv_notD (hYsub ht₁Y)
    · exact hv_notD (hYsub ht₂Y)
    · exact hB12_not_p0 v hv hp'
  have hu_not_q1 : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ q1.support := fun u hu hm ↦ by
    have hu_notD : u ∉ D G u₁ u₂ := fun huD ↦ by
      have hmD := mem_D_iff.mp huD
      rcases hu with rfl | rfl
      · exact hmD.1 rfl
      · exact hmD.2.1 rfl
    rcases hq1s u hm with rfl | rfl | hp'
    · exact hu_notD (hYsub ht₁Y)
    · exact hu_notD (hYsub ht₂Y)
    · simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp''
      · exact hu_notD (Finset.mem_sdiff.mp (hW_sub hw₁)).1
      · rcases hpsupp u hp'' with hmU | ⟨i, hi, hui⟩
        · exact hu_notD (hYsub (hused_spec u hmU).1)
        · exact hu_notD (Finset.mem_sdiff.mp (hW_sub (hui ▸ hw_mem i hi))).1
  have hu₁v₁ : u₁ ≠ v₁ := (mem_B12_iff.mp hv₁).1.ne
  have hu₁v₂ : u₁ ≠ v₂ := (mem_B12_iff.mp hv₂).1.ne
  have hu₂v₁ : u₂ ≠ v₁ := (mem_B12_iff.mp hv₁).2.ne
  have hu₂v₂ : u₂ ≠ v₂ := (mem_B12_iff.mp hv₂).2.ne
  obtain ⟨q2, hq2, hq2len⟩ := extend_path_two_steps_each_end q1 hq1
    (mem_B12_iff.mp hv₁).1 hv₁t₁ hv₂t₂.symm (mem_B12_iff.mp hv₂).2.symm
    hu_ne hv12 hu₁v₂ hu₂v₁ (hu_not_q1 u₁ (Or.inl rfl)) (hu_not_q1 u₂ (Or.inr rfl))
    (hv_not_q1 v₁ hv₁) (hv_not_q1 v₂ hv₂)
  rw [isEqualDegreePathFree_def] at hfree
  exact hfree hu_ne hdeg q2 hq2 (by omega)

/-- Part 1 of Claim 3.4: `c ≤ C * √n`. -/
theorem claim_c_ub {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    ((G.degree u₁ - n - adjInd G u₁ u₂ : ℕ) : ℝ) ≤ betaGtNConst ℓ * Real.sqrt (n : ℝ) := by
  classical
  set c := G.degree u₁ - n - adjInd G u₁ u₂
  set C := betaGtNConst ℓ
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlin := (eq_original_extra_linear_term hV hE hℓ hn hu_ne hdeg hβ hfree).1
  have hMle : (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_compl_edgeFinset_le_sq hV hE
  have h1 : (c : ℝ) ^ 2 ≤ 29 * (ℓ : ℝ) * (n : ℝ) := by linarith
  have h2 : (c : ℝ) ^ 2 ≤ (C * Real.sqrt (n : ℝ)) ^ 2 := by
    have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hC2 : 29 * (ℓ : ℝ) ≤ C ^ 2 := by rw [hC_eq]; nlinarith
    calc (c : ℝ) ^ 2 ≤ 29 * (ℓ : ℝ) * (n : ℝ) := h1
      _ ≤ C ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg n)
      _ = (C * Real.sqrt (n : ℝ)) ^ 2 := by rw [mul_pow, hsq_sq]
  nlinarith [mul_nonneg hC_pos.le (Real.sqrt_nonneg n)]

/-- Part 2 of Claim 3.4: `γ - C * √n ≤ y₁₂`. -/
theorem claim_y12_lb [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂) :
    (maxDupDegD G u₁ u₂ : ℝ) - betaGtNConst ℓ * Real.sqrt (n : ℝ) ≤
      (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  set c := G.degree u₁ - n - adjInd G u₁ u₂
  set γ := maxDupDegD G u₁ u₂
  set C := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓ3, hr1500, _, hsqrt_eq, hn_pos, hsq_sq⟩ := gamma_rpow_facts hℓ hn
  have hr : (500 * ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := hn_pos
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := hsq_sq
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have href := eq_missing_Y_refined hV hℓ hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂
  have hB := eq_missing_B_tight hV (by omega) hu_ne hdeg hβ hfree
  have hBD := eq_missing_B12_D hV hE hℓ hn hu_ne hdeg hβ hfree
  have hMle : (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_compl_edgeFinset_le_sq hV hE
  have hγ_pos : C * Real.sqrt (n : ℝ) < (γ : ℝ) := by
    have : (0 : ℝ) ≤ (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) := Nat.cast_nonneg _
    linarith
  have hy12_sq : (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) ^ 2 + (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) ≤
      ((γ : ℝ) - C * Real.sqrt (n : ℝ)) ^ 2 + ((γ : ℝ) - C * Real.sqrt (n : ℝ)) := by
    have hy0 : (0 : ℝ) ≤ (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hchγ : (2 * (γ.choose 2 : ℕ) : ℝ) = (γ : ℝ) * ((γ : ℝ) - 1) := by
    have hnat : 2 * γ.choose 2 = γ * (γ - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    have h1 : 1 ≤ γ := by
      have : (1 : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
        rw [hC_eq, hsqrt_eq]
        have : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith)
        nlinarith
      exact_mod_cast le_of_lt (by linarith : (1 : ℝ) < (γ : ℝ))
    have hc : ((2 * γ.choose 2 : ℕ) : ℝ) = ((γ * (γ - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h1] at hc
    exact hc
  have hY_ref : ((γ.choose 2 : ℕ) : ℝ) + C ^ 2 / 2 * (n : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤
      (#(missingOn G (Y G u₁ u₂ v₁ v₂)) : ℝ) := by
    have hs_nn : 0 ≤ C * Real.sqrt (n : ℝ) := mul_nonneg hC_pos.le (Real.sqrt_nonneg n)
    have hkey : 2 * (γ : ℝ) ^ 2 - (((γ : ℝ) - C * Real.sqrt (n : ℝ)) ^ 2 +
        ((γ : ℝ) - C * Real.sqrt (n : ℝ))) ≥ (γ : ℝ) * ((γ : ℝ) - 1) + C ^ 2 * (n : ℝ) := by
      have hsub : C ^ 2 * (n : ℝ) = (C * Real.sqrt (n : ℝ)) ^ 2 := by rw [mul_pow, hsq_sq]
      have hid : 2 * (γ : ℝ) ^ 2 - (((γ : ℝ) - C * Real.sqrt (n : ℝ)) ^ 2 +
          ((γ : ℝ) - C * Real.sqrt (n : ℝ))) - ((γ : ℝ) * ((γ : ℝ) - 1) + C ^ 2 * (n : ℝ)) =
          2 * ((γ : ℝ) - C * Real.sqrt (n : ℝ)) * (C * Real.sqrt (n : ℝ)) +
          C * Real.sqrt (n : ℝ) := by
        rw [hsub]; ring
      have hpos1 : 0 ≤ 2 * ((γ : ℝ) - C * Real.sqrt (n : ℝ)) * (C * Real.sqrt (n : ℝ)) := by
        nlinarith only [hγ_pos, hs_nn]
      linarith only [hid, hpos1, hs_nn]
    linarith
  set M_B := missingOn G (B G u₁ u₂ ∪ {u₁, u₂})
  set M_BD := missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)
  set M_Y := missingOn G (Y G u₁ u₂ v₁ v₂)
  have hY_D : Y G u₁ u₂ v₁ v₂ ⊆ D G u₁ u₂ := (Y_card_eq hd₁ hd₂).2.2.2.2.2.2
  have hB12_Bu : B12 G u₁ u₂ ⊆ B G u₁ u₂ ∪ {u₁, u₂} := fun x hx ↦
    Finset.mem_union_left _ (mem_B_iff.mpr ⟨(mem_B12_iff.mp hx).1.ne.symm,
      (mem_B12_iff.mp hx).2.ne.symm, Or.inl (mem_B12_iff.mp hx).1⟩)
  have hd_B_BD : Disjoint M_B M_BD :=
    disjoint_missingOn_missingBetween (Or.inr (B_pair_disjoint_D G u₁ u₂))
  have hd_B_Y : Disjoint M_B M_Y := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
        ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
        (hY_D ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b)))
  have hd_BD_Y : Disjoint M_BD M_Y :=
    (disjoint_missingOn_missingBetween
      (Or.inl (Finset.disjoint_of_subset_right hB12_Bu
        (Finset.disjoint_of_subset_left hY_D (B_pair_disjoint_D G u₁ u₂).symm)))).symm
  have hsub_all : M_B ∪ M_BD ∪ M_Y ⊆ Gᶜ.edgeFinset :=
    Finset.union_subset (Finset.union_subset
      (missingOn_subset_compl_edgeFinset G _)
      (missingBetween_subset_compl_edgeFinset G _ _))
      (missingOn_subset_compl_edgeFinset G _)
  have hcard_all : #M_B + #M_BD + #M_Y ≤ #Gᶜ.edgeFinset := by
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_B_Y, hd_BD_Y⟩),
      Finset.card_union_of_disjoint hd_B_BD] at hle
    exact hle
  have hcard_r : (#M_B : ℝ) + (#M_BD : ℝ) + (#M_Y : ℝ) ≤ (#Gᶜ.edgeFinset : ℝ) := by
    exact_mod_cast hcard_all
  have hB' : (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 -
      (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_B : ℝ) := by
    have hcn' : ((c + n : ℕ) : ℝ) = (c : ℝ) + (n : ℝ) := by push_cast; rfl
    dsimp only at hB
    rw [hcn'] at hB
    linarith [show ((c : ℝ) + (n : ℝ)) ^ 2 =
      (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 by ring]
  have hC2_big : 33 * (ℓ : ℝ) < C ^ 2 / 2 := by rw [hC_eq]; nlinarith
  have hC2_n : 33 * (ℓ : ℝ) * (n : ℝ) < C ^ 2 / 2 * (n : ℝ) :=
    mul_lt_mul_of_pos_right hC2_big hn_pos
  have hc0 : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have hBD' : (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - ((γ.choose 2 : ℕ) : ℝ) -
      2 * (n : ℝ) * (c : ℝ) - 2 * (n : ℝ) ≤ (#M_BD : ℝ) := hBD
  have h2n_le : 2 * (n : ℝ) ≤ 17 * (ℓ : ℝ) * (n : ℝ) := by
    have h17 : (2 : ℝ) ≤ 17 * (ℓ : ℝ) := by linarith only [hℓ3]
    have := mul_le_mul_of_nonneg_right h17 (Nat.cast_nonneg (α := ℝ) n)
    linarith only [this]
  have hMle_nsq : (n : ℝ) ^ 2 < (#Gᶜ.edgeFinset : ℝ) := by
    linarith only [hB', hBD', hY_ref, hcard_r, hC2_n, hc0, h2n_le]
  linarith only [hMle, hMle_nsq]

/-- Helper for Part 3 of Claim 3.4: bounding `|Z₂| ≤ C / 2 * √n`
for `Z₂ = {w ∈ D \ Y : |Y| + 4ℓ < 2 d_Y(w)}`. -/
private theorem card_Z2_le_of_gamma_lt [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂) :
    let Z := D G u₁ u₂ \ Y G u₁ u₂ v₁ v₂
    let Z₁ := Z.filter fun w ↦ 2 * degOn G (Y G u₁ u₂ v₁ v₂) w ≤ #(Y G u₁ u₂ v₁ v₂) + 4 * ℓ
    (#(Z \ Z₁) : ℝ) ≤ betaGtNConst ℓ / 2 * Real.sqrt (n : ℝ) := by
  classical
  intro Z Z₁
  set Z₂ := Z \ Z₁
  set C := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, _, hsqrt_eq, hn_pos, hsq_sq⟩ := gamma_rpow_facts hℓ hn
  have hr : (500 * ℓ : ℝ) ≤ r := hr
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := hℓr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := hn_pos
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := hsq_sq
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  by_contra hz2_big
  push Not at hz2_big
  have hZ2_sub : Z₂ ⊆ D G u₁ u₂ \ Y G u₁ u₂ v₁ v₂ := Finset.sdiff_subset
  have hZ2_deg : ∀ w ∈ Z₂, #(Y G u₁ u₂ v₁ v₂) + 4 * ℓ < 2 * degOn G (Y G u₁ u₂ v₁ v₂) w := by
    intro w hw
    have hw1 := Finset.mem_sdiff.mp hw
    simp only [Z₁, Finset.mem_filter, not_and, not_le] at hw1
    exact hw1.2 hw1.1
  have hZ2_len : ℓ - 1 ≤ #Z₂ := by
    have h1 : (ℓ : ℝ) - 1 ≤ C / 2 * Real.sqrt (n : ℝ) := by
      rw [hC_eq, hsqrt_eq]
      have : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith)
      nlinarith
    have hcast_sub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlt2 : ℓ - 1 < #Z₂ := by
      exact_mod_cast (by linarith only [h1, hz2_big, hcast_sub] : ((ℓ - 1 : ℕ) : ℝ) < (#Z₂ : ℝ))
    exact le_of_lt hlt2
  have hZ2_ef := edge_free_of_high_Y_deg hℓ hu_ne hdeg hfree hv₁ hv₂ hv12 hd₁ hd₂
    hZ2_sub hZ2_deg hZ2_len
  have hMZ2_eq : #(missingOn G Z₂) = (#Z₂).choose 2 := by
    have hsum := card_inducedEdgeFinset_add_card_missingOn G Z₂
    have hind0 : #(inducedEdgeFinset G Z₂) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hm := mem_inducedEdgeFinset_iff.mp he
        exact hZ2_ef a (hm.2 a (Sym2.mem_mk_left a b)) b (hm.2 b (Sym2.mem_mk_right a b))
          (SimpleGraph.mem_edgeFinset.mp hm.1)
    omega
  have hZ2_D : Z₂ ⊆ D G u₁ u₂ := fun z hz ↦ (Finset.mem_sdiff.mp (hZ2_sub hz)).1
  have hdisj_Z2_Y : Disjoint Z₂ (Y G u₁ u₂ v₁ v₂) :=
    Finset.disjoint_of_subset_left hZ2_sub Finset.sdiff_disjoint
  have hextra := (card_extra_missing_le (E_extra := missingOn G Z₂) hV hE hℓ hn hu_ne hdeg hβ
    hfree hv₁ hv₂ hv12 hd₁ hd₂ (missingOn_subset_compl_edgeFinset G Z₂) ?_ ?_ ?_).2
  · have hchZ2 : (2 * (#Z₂).choose 2 : ℝ) = (#Z₂ : ℝ) * ((#Z₂ : ℝ) - 1) := by
      have hnat : 2 * (#Z₂).choose 2 = #Z₂ * (#Z₂ - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      have h1 : 1 ≤ #Z₂ := by omega
      have hc : ((2 * (#Z₂).choose 2 : ℕ) : ℝ) = ((#Z₂ * (#Z₂ - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub h1] at hc
      exact hc
    rw [hMZ2_eq] at hextra
    have hMZ2_lb : C ^ 2 / 9 * (n : ℝ) ≤ ((#Z₂).choose 2 : ℝ) := by
      have hr10_ge1 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith)
      have hC_sq : (450 : ℝ) ≤ C / 2 * Real.sqrt (n : ℝ) := by
        rw [hC_eq, hsqrt_eq]
        have h150 : 150 * (ℓ : ℝ) ≤ 150 * (ℓ : ℝ) * r ^ 10 :=
          le_mul_of_one_le_right (by linarith only [hℓr]) hr10_ge1
        have h300 : 300 * (ℓ : ℝ) / 2 * r ^ 10 = 150 * (ℓ : ℝ) * r ^ 10 := by ring
        linarith only [hℓr, h150, h300]
      have hsq1 : (C / 2 * Real.sqrt (n : ℝ)) ^ 2 = C ^ 2 / 4 * (n : ℝ) := by
        rw [mul_pow, hsq_sq]; ring
      have hz2_sq : C ^ 2 / 4 * (n : ℝ) ≤ (#Z₂ : ℝ) ^ 2 := by
        have := mul_le_mul hz2_big.le hz2_big.le (by positivity) (Nat.cast_nonneg _)
        linarith only [this, hsq1, show (#Z₂ : ℝ) ^ 2 = (#Z₂ : ℝ) * (#Z₂ : ℝ) from sq _]
      have hz2_le_sq : 9 * (#Z₂ : ℝ) ≤ (#Z₂ : ℝ) ^ 2 := by
        have h9 : (9 : ℝ) ≤ (#Z₂ : ℝ) := by linarith only [hC_sq, hz2_big]
        have := mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg (α := ℝ) #Z₂)
        simpa [sq] using this
      have hsq_Z2 : (#Z₂ : ℝ) * ((#Z₂ : ℝ) - 1) = (#Z₂ : ℝ) ^ 2 - (#Z₂ : ℝ) := by ring
      have hc2_pos : (0 : ℝ) ≤ C ^ 2 / 9 * (n : ℝ) := by positivity
      linarith only [hchZ2, hsq_Z2, hz2_sq, hz2_le_sq, hc2_pos]
    have hC2_big : 29 * (ℓ : ℝ) < C ^ 2 / 9 := by rw [hC_eq]; nlinarith
    have hC2_n : 29 * (ℓ : ℝ) * (n : ℝ) < C ^ 2 / 9 * (n : ℝ) :=
      mul_lt_mul_of_pos_right hC2_big hn_pos
    linarith only [hextra, hMZ2_lb, hC2_n]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
        ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))
        (hZ2_D ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b)))
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he2 with ⟨_, b, hbB12, d, hdD, rfl⟩
    have hbD := hZ2_D ((mem_missingOn_iff.mp he1).2 b (Sym2.mem_mk_left b d))
    exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
      (mem_B_iff.mpr ⟨(mem_B12_iff.mp hbB12).1.ne.symm, (mem_B12_iff.mp hbB12).2.ne.symm,
        Or.inl (mem_B12_iff.mp hbB12).1⟩) hbD
  · rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp hdisj_Z2_Y
        ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
        ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))

/-- Helper for Part 3 of Claim 3.4: assuming `γ < d - 2 C √n` and `γ - C √n ≤ y₁₂`,
we must have `γ ≤ √n`. -/
theorem gamma_le_sqrt_of_gamma_lt [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂)
    (hy12_lb : (maxDupDegD G u₁ u₂ : ℝ) - betaGtNConst ℓ * Real.sqrt (n : ℝ) ≤
      (#(Y12 G u₁ u₂ v₁ v₂) : ℝ))
    (hlt : (maxDupDegD G u₁ u₂ : ℝ) < (#(D G u₁ u₂) : ℝ) - 2 * betaGtNConst ℓ * Real.sqrt (n : ℝ)) :
    (maxDupDegD G u₁ u₂ : ℝ) ≤ Real.sqrt (n : ℝ) := by
  classical
  set γ := maxDupDegD G u₁ u₂
  set C := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, _, _, _, hsqrt_eq, hn_pos, hsq_sq⟩ := gamma_rpow_facts hℓ hn
  have hr : (500 * ℓ : ℝ) ≤ r := hr
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := hn_pos
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := hsq_sq
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  obtain ⟨_, _, _, _, _, hcY, hYsub⟩ := Y_card_eq hd₁ hd₂
  set Z : Finset V := D G u₁ u₂ \ Y G u₁ u₂ v₁ v₂
  set Z₁ : Finset V :=
    Z.filter fun w ↦ 2 * degOn G (Y G u₁ u₂ v₁ v₂) w ≤ #(Y G u₁ u₂ v₁ v₂) + 4 * ℓ
  set Z₂ : Finset V := Z \ Z₁
  have hZ_card : #Z + #(Y G u₁ u₂ v₁ v₂) = #(D G u₁ u₂) :=
    Finset.card_sdiff_add_card_eq_card hYsub
  have hZ_lb : C * Real.sqrt (n : ℝ) < (#Z : ℝ) := by
    have h1 : (#Z : ℝ) + (#(Y G u₁ u₂ v₁ v₂) : ℝ) = (#(D G u₁ u₂) : ℝ) := by
      exact_mod_cast hZ_card
    have h2 : (#(Y G u₁ u₂ v₁ v₂) : ℝ) + (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) = 2 * (γ : ℝ) := by
      exact_mod_cast hcY
    linarith
  have hz2_ub : (#Z₂ : ℝ) ≤ C / 2 * Real.sqrt (n : ℝ) :=
    card_Z2_le_of_gamma_lt hV hE hℓ hn hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂
  have hz1_lb : C / 2 * Real.sqrt (n : ℝ) ≤ (#Z₁ : ℝ) := by
    have hnat : #Z₁ + #Z₂ = #Z := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcast : (#Z₁ : ℝ) + (#Z₂ : ℝ) = (#Z : ℝ) := by exact_mod_cast hnat
    linarith
  by_contra hγ_big
  push Not at hγ_big
  have hZ1_sub_D : Z₁ ⊆ D G u₁ u₂ :=
    fun z hz ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hdisj_Z1_Y : Disjoint Z₁ (Y G u₁ u₂ v₁ v₂) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _) Finset.sdiff_disjoint
  have hextra := (card_extra_missing_le (E_extra := missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂))
    hV hE hℓ hn hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂
    (missingBetween_subset_compl_edgeFinset G Z₁ _) ?_ ?_ ?_).2
  · have hsum_ZY := card_missingBetween_eq_sum G hdisj_Z1_Y
    have hterm : ∀ w ∈ Z₁,
        #(Y G u₁ u₂ v₁ v₂) - (4 * ℓ) ≤
          2 * (#(Y G u₁ u₂ v₁ v₂) - degOn G (Y G u₁ u₂ v₁ v₂) w) := by
      intro w hw
      have hdeg_le := (Finset.mem_filter.mp hw).2
      have hleY := degOn_le_card G (Y G u₁ u₂ v₁ v₂) w
      omega
    have hM_ZY_lb : (#Z₁ : ℝ) * ((#(Y G u₁ u₂ v₁ v₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) ≤
        (#(missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂)) : ℝ) := by
      have hnat : #Z₁ * (#(Y G u₁ u₂ v₁ v₂) - 4 * ℓ) ≤
          2 * #(missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂)) := by
        rw [hsum_ZY, Finset.mul_sum]
        calc #Z₁ * (#(Y G u₁ u₂ v₁ v₂) - 4 * ℓ)
            = ∑ _ ∈ Z₁, (#(Y G u₁ u₂ v₁ v₂) - 4 * ℓ) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ w ∈ Z₁, 2 * (#(Y G u₁ u₂ v₁ v₂) - degOn G (Y G u₁ u₂ v₁ v₂) w) :=
              Finset.sum_le_sum hterm
      have hcast : ((#Z₁ * (#(Y G u₁ u₂ v₁ v₂) - 4 * ℓ) : ℕ) : ℝ) ≤
          2 * (#(missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂)) : ℝ) := by exact_mod_cast hnat
      by_cases h4 : 4 * ℓ ≤ #(Y G u₁ u₂ v₁ v₂)
      · push_cast [Nat.cast_sub h4] at hcast; linarith
      · have hneg : (#(Y G u₁ u₂ v₁ v₂) : ℝ) / 2 - 2 * (ℓ : ℝ) ≤ 0 := by
          have : (#(Y G u₁ u₂ v₁ v₂) : ℝ) < 4 * (ℓ : ℝ) := by exact_mod_cast (not_le.mp h4)
          linarith
        have h0 : 0 ≤ (#(missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂)) : ℝ) := Nat.cast_nonneg _
        have hz1_nn : (0 : ℝ) ≤ (#Z₁ : ℝ) := Nat.cast_nonneg _
        have hmul_le : (#Z₁ : ℝ) * ((#(Y G u₁ u₂ v₁ v₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hz1_nn hneg
        linarith only [hmul_le, h0]
    have hY_ge_γ : (γ : ℝ) ≤ (#(Y G u₁ u₂ v₁ v₂) : ℝ) := by
      have : γ ≤ #(Y G u₁ u₂ v₁ v₂) := by omega
      exact_mod_cast this
    have h4l_le : 2 * (ℓ : ℝ) ≤ Real.sqrt (n : ℝ) / 4 := by
      rw [hsqrt_eq]
      have h1 : 8 * (ℓ : ℝ) ≤ r := by linarith
      have h2 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ (by linarith)
      have hle : r ≤ r ^ 10 := by
        calc r = r * 1 := by ring
          _ ≤ r * r ^ 9 := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = r ^ 10 := by ring
      linarith only [h1, hle]
    have hZY_big : C / 8 * (n : ℝ) ≤ (#(missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂)) : ℝ) := by
      have h1 : Real.sqrt (n : ℝ) / 4 ≤ (#(Y G u₁ u₂ v₁ v₂) : ℝ) / 2 - 2 * (ℓ : ℝ) := by linarith
      calc C / 8 * (n : ℝ)
          = (C / 2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 4) := by
              calc _ = C / 8 * (Real.sqrt (n : ℝ)) ^ 2 := by rw [hsq_sq]
                _ = _ := by ring
        _ ≤ (#Z₁ : ℝ) * ((#(Y G u₁ u₂ v₁ v₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) :=
            mul_le_mul hz1_lb h1 (by positivity) (Nat.cast_nonneg _)
        _ ≤ (#(missingBetween G Z₁ (Y G u₁ u₂ v₁ v₂)) : ℝ) := hM_ZY_lb
    have hC_big : 29 * (ℓ : ℝ) < C / 8 := by rw [hC_eq]; nlinarith
    have hC_n : 29 * (ℓ : ℝ) * (n : ℝ) < C / 8 * (n : ℝ) := mul_lt_mul_of_pos_right hC_big hn_pos
    linarith only [hextra, hZY_big, hC_n]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, a, haZ1, _, _, rfl⟩
    exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
      ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a _)) (hZ1_sub_D haZ1)
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, a, haZ1, b, hbY, rfl⟩
    rcases mem_missingBetween_iff.mp he2 with ⟨_, x, hxB12, _, _, heq⟩
    have hB12_not_D : ∀ z ∈ B12 G u₁ u₂, z ∉ D G u₁ u₂ := fun z hz ↦
      Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (mem_B_iff.mpr ⟨(mem_B12_iff.mp hz).1.ne.symm, (mem_B12_iff.mp hz).2.ne.symm,
          Or.inl (mem_B12_iff.mp hz).1⟩)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hB12_not_D a hxB12 (hZ1_sub_D haZ1)
    · exact hB12_not_D b hxB12 (hYsub hbY)
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, a, haZ1, _, _, rfl⟩
    exact Finset.disjoint_left.mp hdisj_Z1_Y haZ1
      ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a _))

end ClaimGammaYHelpers

end Papers.arxiv_2605_03825
