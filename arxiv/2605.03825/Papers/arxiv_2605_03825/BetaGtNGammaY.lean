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

public import Papers.arxiv_2605_03825.BetaGtNGammaYHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (`β > n`): Claim 3.4 (`c`, `y₁₂`, and `γ` Bounds)

This module finishes Claim 3.4 (`claim_lower_bound_gamma_y`) from `main.tex` L383–487 by ruling
out `γ < d - 2 C n^{0.5}` in both the `2 * b₁₂ ≤ β` and `2 * b₁₂ > β` cases, and re-exporting
`claim_c_ub` and `claim_y12_lb` via `BetaGtNGammaYHelpers`.

## Main declarations

* `Papers.arxiv_2605_03825.claim_lower_bound_gamma_y`: Claim 3.4 (`c ≤ C n^{0.5}`,
  `y₁₂ ≥ γ - C n^{0.5}`, `γ ≥ d - 2 C n^{0.5}` with `C = betaGtNConst ℓ = 300 * ℓ`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 3:
* L383–487 (`claim: lower bound of gamma y`, `fig: Z2`): `claim_lower_bound_gamma_y`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Claim 3.4: Bounds on `c`, `y₁₂`, and `γ` -/

section ClaimGammaY

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper for Part 3 of Claim 3.4: `Z₁'` (`2 * d_B(w) ≥ b + 4ℓ`) is edge-free when `#Z₁' ≥ ℓ`
and `2 * b₁₂ ≤ β`. -/
private theorem edge_free_Z1'_of_small_b12 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {Z₁' : Finset V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1)
    (hℓ : 3 ≤ ℓ) (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hcase : 2 * #(B12 G u₁ u₂) ≤ G.degree u₁)
    (hZ1'_sub : Z₁' ⊆ D G u₁ u₂)
    (hZ1'_deg : ∀ w ∈ Z₁', #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) w)
    (hlen : ℓ ≤ #Z₁') :
    ∀ x ∈ Z₁', ∀ y ∈ Z₁', ¬ G.Adj x y := by
  intro w₁ hw₁ w₂ hw₂ hadj12
  have hw12 : w₁ ≠ w₂ := hadj12.ne
  set W' := (Z₁'.erase w₁).erase w₂
  have hW'_card : ℓ - 2 ≤ #W' := by
    have h2 : w₂ ∈ Z₁'.erase w₁ := Finset.mem_erase.mpr ⟨hw12.symm, hw₂⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hw₁]
    omega
  have : Nonempty V := ⟨w₁⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hW'_card
  let w : ℕ → V := fun i ↦ if i = 0 then w₂ else g (i - 1)
  have hw_mem : ∀ i ≤ ℓ - 2, w i ∈ Z₁' := fun i hi ↦ by
    cases i with
    | zero => simp [w, hw₂]
    | succ k =>
      have hm := hg_mem k (by omega)
      simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
  have hw_inj : ∀ a ≤ ℓ - 2, ∀ b ≤ ℓ - 2, w a = w b → a = b := fun a ha b hb hab ↦ by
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
        congr 1; exact hg_inj j (by omega) k (by omega) hab
  have hdisj_Z1'_B : Disjoint Z₁' (B G u₁ u₂) :=
    Finset.disjoint_of_subset_left hZ1'_sub (B_disjoint_D G u₁ u₂).symm
  have hdeg_w : ∀ i ≤ ℓ - 2, #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) (w i) :=
    fun i hi ↦ hZ1'_deg (w i) (hw_mem i hi)
  obtain ⟨p, usedT, hp, hplen, _, hused_spec, hpsupp⟩ :=
    exists_alternating_path_of_common_nbrs hdisj_Z1'_B w ∅ (ℓ - 2) hw_mem hw_inj
      (common_nbr_of_half_plus_two_ell hdeg_w (by simp; omega))
  have hw₁_not_p : w₁ ∉ p.support := fun hm ↦ by
    rcases hpsupp w₁ hm with hmU | ⟨i, hi, hwi⟩
    · exact Finset.disjoint_left.mp hdisj_Z1'_B hw₁ (hused_spec w₁ hmU).1
    · cases i with
      | zero => exact hw12 hwi
      | succ k =>
        have hmk := hg_mem k (by omega)
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmk)).1 hwi.symm
  let p0 : G.Walk w₁ (w (ℓ - 2)) := SimpleGraph.Walk.cons hadj12 p
  have hp0 : p0.IsPath := SimpleGraph.Walk.IsPath.cons hp hw₁_not_p
  have hb_B2 : 2 * #(B2 G u₁ u₂) ≤ #(B G u₁ u₂) := by
    have := (eq_using_c hV hu_ne hdeg hβ).1
    have := (eq_using_c hV hu_ne hdeg hβ).2.1
    have := (eq_using_c hV hu_ne hdeg hβ).2.2.1
    have := (eq_using_c hV hu_ne hdeg hβ).2.2.2.2.2.2
    omega
  have hb_B1 : 2 * #(B1 G u₁ u₂) ≤ #(B G u₁ u₂) := by
    have := (eq_using_c hV hu_ne hdeg hβ).1
    have := (eq_using_c hV hu_ne hdeg hβ).2.1
    have := (eq_using_c hV hu_ne hdeg hβ).2.2.1
    have := (eq_using_c hV hu_ne hdeg hβ).2.2.2.2.2.2
    omega
  have hB_sdiff1 : B G u₁ u₂ \ (B1 G u₁ u₂ ∪ B12 G u₁ u₂) = B2 G u₁ u₂ := by
    ext z
    simp only [Finset.mem_sdiff, mem_B_iff, Finset.mem_union, mem_B1_iff, mem_B12_iff,
      mem_B2_iff]
    constructor
    · rintro ⟨⟨h1, h2, ha1 | ha2⟩, hnot⟩
      · exact absurd (Or.inl ⟨h2, ha1, fun ha2 ↦ hnot (Or.inr ⟨ha1, ha2⟩)⟩) hnot
      · by_cases ha1 : G.Adj u₁ z
        · exact absurd (Or.inr ⟨ha1, ha2⟩) hnot
        · exact ⟨h1, ha2, ha1⟩
    · rintro ⟨h1, h2, hn1⟩
      refine ⟨⟨h1, h2.ne', Or.inr h2⟩, ?_⟩
      rintro (⟨_, ha1, _⟩ | ⟨ha1, _⟩) <;> exact hn1 ha1
  have hB_sdiff2 : B G u₁ u₂ \ (B2 G u₁ u₂ ∪ B12 G u₁ u₂) = B1 G u₁ u₂ := by
    ext z
    simp only [Finset.mem_sdiff, mem_B_iff, Finset.mem_union, mem_B1_iff, mem_B12_iff,
      mem_B2_iff]
    constructor
    · rintro ⟨⟨h1, h2, ha1 | ha2⟩, hnot⟩
      · by_cases ha2 : G.Adj u₂ z
        · exact absurd (Or.inr ⟨ha1, ha2⟩) hnot
        · exact ⟨h2, ha1, ha2⟩
      · exact absurd (Or.inl ⟨h1, ha2, fun ha1 ↦ hnot (Or.inr ⟨ha1, ha2⟩)⟩) hnot
    · rintro ⟨h2, h1, hn2⟩
      refine ⟨⟨h1.ne', h2, Or.inl h1⟩, ?_⟩
      rintro (⟨_, ha2, _⟩ | ⟨_, ha2⟩) <;> exact hn2 ha2
  have hdeg_split1 : degOn G (B G u₁ u₂) w₁ ≤
      degOn G (B1 G u₁ u₂ ∪ B12 G u₁ u₂) w₁ + #(B2 G u₁ u₂) := by
    have hcov : G.neighborFinset w₁ ∩ B G u₁ u₂ ⊆
        (G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) ∪ B2 G u₁ u₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases h : x ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h⟩)
      · have : x ∈ B G u₁ u₂ \ (B1 G u₁ u₂ ∪ B12 G u₁ u₂) := Finset.mem_sdiff.mpr ⟨hx.2, h⟩
        rw [hB_sdiff1] at this
        exact Finset.mem_union_right _ this
    simpa [degOn_def] using le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hdeg_split2 : degOn G (B G u₁ u₂) (w (ℓ - 2)) ≤
      degOn G (B2 G u₁ u₂ ∪ B12 G u₁ u₂) (w (ℓ - 2)) + #(B1 G u₁ u₂) := by
    have hcov : G.neighborFinset (w (ℓ - 2)) ∩ B G u₁ u₂ ⊆
        (G.neighborFinset (w (ℓ - 2)) ∩ (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) ∪ B1 G u₁ u₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases h : x ∈ B2 G u₁ u₂ ∪ B12 G u₁ u₂
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h⟩)
      · have : x ∈ B G u₁ u₂ \ (B2 G u₁ u₂ ∪ B12 G u₁ u₂) := Finset.mem_sdiff.mpr ⟨hx.2, h⟩
        rw [hB_sdiff2] at this
        exact Finset.mem_union_right _ this
    simpa [degOn_def] using le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hd1_B : 2 * ℓ ≤ degOn G (B1 G u₁ u₂ ∪ B12 G u₁ u₂) w₁ := by
    have := hZ1'_deg w₁ hw₁; omega
  have hd2_B : 2 * ℓ ≤ degOn G (B2 G u₁ u₂ ∪ B12 G u₁ u₂) (w (ℓ - 2)) := by
    have := hZ1'_deg (w (ℓ - 2)) (hw_mem (ℓ - 2) (le_refl _)); omega
  have ht1_ex : ∃ t₁ ∈ (G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) \ usedT, True := by
    have hpos : 0 < #((G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) \ usedT) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) usedT
      have h2 : #((G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ usedT) ≤ #usedT :=
        Finset.card_le_card Finset.inter_subset_right
      rw [← degOn_def] at h1; omega
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp hpos
    exact ⟨t₁, ht₁, trivial⟩
  obtain ⟨t₁, ht₁_mem, _⟩ := ht1_ex
  have ht₁_not : t₁ ∉ usedT := (Finset.mem_sdiff.mp ht₁_mem).2
  have ht₁_N : G.Adj w₁ t₁ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_mem).1).1
  have ht₁_B1 : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂ :=
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_mem).1).2
  have ht₁_B : t₁ ∈ B G u₁ u₂ := by
    rcases Finset.mem_union.mp ht₁_B1 with h1 | h12
    · exact mem_B_iff.mpr ⟨(mem_B1_iff.mp h1).2.1.ne.symm, (mem_B1_iff.mp h1).1,
        Or.inl (mem_B1_iff.mp h1).2.1⟩
    · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
        Or.inl (mem_B12_iff.mp h12).1⟩
  have hu₁t₁ : G.Adj u₁ t₁ := by
    rcases Finset.mem_union.mp ht₁_B1 with h1 | h12
    · exact (mem_B1_iff.mp h1).2.1
    · exact (mem_B12_iff.mp h12).1
  have ht2_ex : ∃ t₂ ∈ (G.neighborFinset (w (ℓ - 2)) ∩
      (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) \ insert t₁ usedT, True := by
    have hpos : 0 < #((G.neighborFinset (w (ℓ - 2)) ∩
        (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) \ insert t₁ usedT) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset (w (ℓ - 2)) ∩ (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) (insert t₁ usedT)
      have h2 : #((G.neighborFinset (w (ℓ - 2)) ∩
          (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ insert t₁ usedT) ≤ #(insert t₁ usedT) :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : #(insert t₁ usedT) ≤ #usedT + 1 := Finset.card_insert_le _ _
      rw [← degOn_def] at h1; omega
    obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp hpos
    exact ⟨t₂, ht₂, trivial⟩
  obtain ⟨t₂, ht₂_mem, _⟩ := ht2_ex
  have ht₂_not_ins : t₂ ∉ insert t₁ usedT := (Finset.mem_sdiff.mp ht₂_mem).2
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ht₂_not_ins (h ▸ Finset.mem_insert_self _ _)
  have ht₂_not : t₂ ∉ usedT := fun h ↦ ht₂_not_ins (Finset.mem_insert_of_mem h)
  have ht₂_N : G.Adj (w (ℓ - 2)) t₂ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_mem).1).1
  have ht₂_B2 : t₂ ∈ B2 G u₁ u₂ ∪ B12 G u₁ u₂ :=
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_mem).1).2
  have ht₂_B : t₂ ∈ B G u₁ u₂ := by
    rcases Finset.mem_union.mp ht₂_B2 with h2 | h12
    · exact mem_B_iff.mpr ⟨(mem_B2_iff.mp h2).1, (mem_B2_iff.mp h2).2.1.ne.symm,
        Or.inr (mem_B2_iff.mp h2).2.1⟩
    · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
        Or.inl (mem_B12_iff.mp h12).1⟩
  have hu₂t₂ : G.Adj u₂ t₂ := by
    rcases Finset.mem_union.mp ht₂_B2 with h2 | h12
    · exact (mem_B2_iff.mp h2).2.1
    · exact (mem_B12_iff.mp h12).2
  have hp0_mem : ∀ z ∈ p0.support, z ∈ B G u₁ u₂ ∨ z ∈ D G u₁ u₂ := fun z hz ↦ by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hm'
    · exact Or.inr (hZ1'_sub hw₁)
    · rcases hpsupp z hm' with hmU | ⟨i, hi, hzi⟩
      · exact Or.inl (hused_spec z hmU).1
      · exact Or.inr (hZ1'_sub (hzi ▸ hw_mem i hi))
  have ht₁_not_p0 : t₁ ∉ p0.support := by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨fun h ↦ Finset.disjoint_left.mp hdisj_Z1'_B hw₁ (h ▸ ht₁_B), fun hm ↦ ?_⟩
    rcases hpsupp t₁ hm with hmU | ⟨i, hi, hti⟩
    · exact ht₁_not hmU
    · exact Finset.disjoint_left.mp hdisj_Z1'_B (hw_mem i hi) (hti ▸ ht₁_B)
  have ht₂_not_p0 : t₂ ∉ p0.support := by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨fun h ↦ Finset.disjoint_left.mp hdisj_Z1'_B hw₁ (h ▸ ht₂_B), fun hm ↦ ?_⟩
    rcases hpsupp t₂ hm with hmU | ⟨i, hi, hti⟩
    · exact ht₂_not hmU
    · exact Finset.disjoint_left.mp hdisj_Z1'_B (hw_mem i hi) (hti ▸ ht₂_B)
  have hu_not_p0 : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ p0.support := fun u hu hm ↦ by
    rcases hp0_mem u hm with huB | huD
    · rcases hu with rfl | rfl
      · exact (mem_B_iff.mp huB).1 rfl
      · exact (mem_B_iff.mp huB).2.1 rfl
    · rcases hu with rfl | rfl
      · exact (mem_D_iff.mp huD).1 rfl
      · exact (mem_D_iff.mp huD).2.1 rfl
  obtain ⟨q, hq, hqlen⟩ := extend_path_two_steps_each_end p0 hp0
    hu₁t₁ ht₁_N.symm ht₂_N hu₂t₂.symm hu_ne ht₁₂
    (mem_B_iff.mp ht₂_B).1.symm (mem_B_iff.mp ht₁_B).2.1.symm
    (hu_not_p0 u₁ (Or.inl rfl)) (hu_not_p0 u₂ (Or.inr rfl)) ht₁_not_p0 ht₂_not_p0
  have hp0_len : p0.length = 2 * ℓ - 3 := by simp [p0, hplen]; omega
  rw [isEqualDegreePathFree_def] at hfree
  exact hfree hu_ne hdeg q hq (by omega)

/-- Helper for Part 3 of Claim 3.4: contradiction in the `2 * |B12| ≤ β` branch
when `γ ≤ √n`. -/
private theorem gamma_lt_small_b12_false {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂)
    (hγ_le_sqrt : (maxDupDegD G u₁ u₂ : ℝ) ≤ Real.sqrt (n : ℝ))
    (hcase : 2 * #(B12 G u₁ u₂) ≤ G.degree u₁) : False := by
  classical
  set γ := maxDupDegD G u₁ u₂
  set c := G.degree u₁ - n - adjInd G u₁ u₂
  set C := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hn_pos, hsq_sq⟩ := gamma_rpow_facts hℓ hn
  have hr : (500 * ℓ : ℝ) ≤ r := hr
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := hℓr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := hn_pos
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := hsq_sq
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  obtain ⟨_, _, _, _, _, _, hYsub⟩ := Y_card_eq hd₁ hd₂
  have hd_lb := claim_lower_bound_D hV hE hℓ hn hu_ne hdeg hβ hfree
  have hd_r : r ^ 18 < (#(D G u₁ u₂) : ℝ) := by
    rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_lb
    exact hd_lb
  set Z : Finset V := D G u₁ u₂ \ Y G u₁ u₂ v₁ v₂
  set Z₁' : Finset V := Z.filter fun w ↦ #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) w
  set Z₂' : Finset V := Z \ Z₁'
  have hZ_card : #Z + #(Y G u₁ u₂ v₁ v₂) = #(D G u₁ u₂) :=
    Finset.card_sdiff_add_card_eq_card hYsub
  have hZ1'_D : Z₁' ⊆ D G u₁ u₂ :=
    fun z hz ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hz1'_ub : (#Z₁' : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
    by_contra hz1'_big
    push Not at hz1'_big
    have hr10_ge1 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr1500])
    have hC_sq : (900 : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
      rw [hC_eq, hsqrt_eq]
      have h300 : 300 * (ℓ : ℝ) ≤ 300 * (ℓ : ℝ) * r ^ 10 :=
        le_mul_of_one_le_right (by linarith only [hℓr]) hr10_ge1
      linarith only [hℓr, h300]
    have hlen : ℓ ≤ #Z₁' := by
      have h1 : (ℓ : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
        have h300 : 300 * (ℓ : ℝ) ≤ 300 * (ℓ : ℝ) * r ^ 10 :=
          le_mul_of_one_le_right (by linarith only [hℓr]) hr10_ge1
        have h1_300 : (ℓ : ℝ) ≤ 300 * (ℓ : ℝ) := by linarith only [hℓr]
        rw [hC_eq, hsqrt_eq]
        linarith only [h1_300, h300]
      exact_mod_cast le_of_lt (lt_of_le_of_lt h1 hz1'_big)
    have hZ1'_ef' := edge_free_Z1'_of_small_b12 hV hℓ hu_ne hdeg hβ hfree hcase hZ1'_D
      (fun w hw ↦ (Finset.mem_filter.mp hw).2) hlen
    have hMZ1'_eq : #(missingOn G Z₁') = (#Z₁').choose 2 := by
      have hsum := card_inducedEdgeFinset_add_card_missingOn G Z₁'
      have hind0 : #(inducedEdgeFinset G Z₁') = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hm := mem_inducedEdgeFinset_iff.mp he
          exact hZ1'_ef' a (hm.2 a (Sym2.mem_mk_left a b)) b (hm.2 b (Sym2.mem_mk_right a b))
            (SimpleGraph.mem_edgeFinset.mp hm.1)
      omega
    have hdisj_Z1'_Y : Disjoint Z₁' (Y G u₁ u₂ v₁ v₂) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _) Finset.sdiff_disjoint
    have hextra := (card_extra_missing_le (E_extra := missingOn G Z₁') hV hE hℓ hn hu_ne hdeg
      hβ hfree hv₁ hv₂ hv12 hd₁ hd₂ (missingOn_subset_compl_edgeFinset G Z₁') ?_ ?_ ?_).2
    · have hchZ1' : (2 * (#Z₁').choose 2 : ℝ) = (#Z₁' : ℝ) * ((#Z₁' : ℝ) - 1) := by
        have hnat : 2 * (#Z₁').choose 2 = #Z₁' * (#Z₁' - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        have h1 : 1 ≤ #Z₁' := by omega
        have hc : ((2 * (#Z₁').choose 2 : ℕ) : ℝ) = ((#Z₁' * (#Z₁' - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub h1] at hc
        exact hc
      rw [hMZ1'_eq] at hextra
      have h1 : C ^ 2 / 3 * (n : ℝ) ≤ ((#Z₁').choose 2 : ℝ) := by
        have hsq1 : (C * Real.sqrt (n : ℝ)) ^ 2 = C ^ 2 * (n : ℝ) := by
          rw [mul_pow, hsq_sq]
        have hz_sq : C ^ 2 * (n : ℝ) ≤ (#Z₁' : ℝ) ^ 2 := by
          have := mul_le_mul hz1'_big.le hz1'_big.le (by positivity) (Nat.cast_nonneg _)
          linarith only [this, hsq1, show (#Z₁' : ℝ) ^ 2 = (#Z₁' : ℝ) * (#Z₁' : ℝ) from sq _]
        have hz_le : 3 * (#Z₁' : ℝ) ≤ (#Z₁' : ℝ) ^ 2 := by
          have h3 : (3 : ℝ) ≤ (#Z₁' : ℝ) := by linarith only [hC_sq, hz1'_big]
          have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) #Z₁')
          simpa [sq] using this
        have hsq_Z1' : (#Z₁' : ℝ) * ((#Z₁' : ℝ) - 1) = (#Z₁' : ℝ) ^ 2 - (#Z₁' : ℝ) := by ring
        have hc2_pos : (0 : ℝ) ≤ C ^ 2 / 3 * (n : ℝ) := by positivity
        linarith only [hchZ1', hsq_Z1', hz_sq, hz_le, hc2_pos]
      have hC_big : 29 * (ℓ : ℝ) < C ^ 2 / 3 := by rw [hC_eq]; nlinarith
      have hC_n : 29 * (ℓ : ℝ) * (n : ℝ) < C ^ 2 / 3 * (n : ℝ) :=
        mul_lt_mul_of_pos_right hC_big hn_pos
      linarith only [hextra, h1, hC_n]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
          ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))
          (hZ1'_D ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b)))
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_missingBetween_iff.mp he2 with ⟨_, b, hbB12, d, hdD, rfl⟩
      exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (mem_B_iff.mpr ⟨(mem_B12_iff.mp hbB12).1.ne.symm, (mem_B12_iff.mp hbB12).2.ne.symm,
          Or.inl (mem_B12_iff.mp hbB12).1⟩)
        (hZ1'_D ((mem_missingOn_iff.mp he1).2 b (Sym2.mem_mk_left b d)))
    · rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp hdisj_Z1'_Y
          ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
          ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))
  set B_12c : Finset V := B1 G u₁ u₂ ∪ B2 G u₁ u₂
  have hB_12c_sub : B_12c ⊆ B G u₁ u₂ := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact mem_B_iff.mpr ⟨(mem_B1_iff.mp h1).2.1.ne.symm, (mem_B1_iff.mp h1).1,
        Or.inl (mem_B1_iff.mp h1).2.1⟩
    · exact mem_B_iff.mpr ⟨(mem_B2_iff.mp h2).1, (mem_B2_iff.mp h2).2.1.ne.symm,
        Or.inr (mem_B2_iff.mp h2).2.1⟩
  have hB_12c_disj : Disjoint B_12c (B12 G u₁ u₂) :=
    Finset.disjoint_union_left.mpr ⟨B1_disjoint_B12 G u₁ u₂, B2_disjoint_B12 G u₁ u₂⟩
  have hB_eq_union : B_12c ∪ B12 G u₁ u₂ = B G u₁ u₂ := by
    ext z
    simp only [B_12c, Finset.mem_union, mem_B_iff, mem_B1_iff, mem_B2_iff, mem_B12_iff]
    constructor
    · rintro ((⟨h2, h1, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2⟩)
      · exact ⟨h1.ne', h2, Or.inl h1⟩
      · exact ⟨h1, h2.ne', Or.inr h2⟩
      · exact ⟨h1.ne', h2.ne', Or.inl h1⟩
    · rintro ⟨h1, h2, ha1 | ha2⟩
      · by_cases ha2 : G.Adj u₂ z
        · exact Or.inr ⟨ha1, ha2⟩
        · exact Or.inl (Or.inl ⟨h2, ha1, ha2⟩)
      · by_cases ha1 : G.Adj u₁ z
        · exact Or.inr ⟨ha1, ha2⟩
        · exact Or.inl (Or.inr ⟨h1, ha2, ha1⟩)
  have hZ2'_sub_D : Z₂' ⊆ D G u₁ u₂ :=
    fun z hz ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
  have hdisj_Z2'_Y : Disjoint Z₂' (Y G u₁ u₂ v₁ v₂) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
  have hdisj_B12c_Z2' : Disjoint B_12c Z₂' :=
    Finset.disjoint_of_subset_left hB_12c_sub
      (Finset.disjoint_of_subset_right hZ2'_sub_D (B_disjoint_D G u₁ u₂))
  have hextra := (card_extra_missing_le (E_extra := missingBetween G Z₂' B_12c) hV hE hℓ hn
    hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂
    (missingBetween_subset_compl_edgeFinset G _ _) ?_ ?_ ?_).2
  · have hsum_Z2' := card_missingBetween_eq_sum G hdisj_B12c_Z2'.symm
    have hterm : ∀ w ∈ Z₂', n / 8 ≤ #B_12c - degOn G B_12c w := by
      intro w hw
      have hw' := Finset.mem_sdiff.mp hw
      have hlt : 2 * degOn G (B G u₁ u₂) w < #(B G u₁ u₂) + 4 * ℓ := by
        simp only [Z₁', Finset.mem_filter, not_and, not_le] at hw'
        exact hw'.2 hw'.1
      have hdeg_mono : degOn G B_12c w ≤ degOn G (B G u₁ u₂) w := by
        rw [degOn_def, degOn_def]
        exact Finset.card_le_card (Finset.inter_subset_inter (Subset.refl _) hB_12c_sub)
      have hB12c_card : #B_12c + #(B12 G u₁ u₂) = #(B G u₁ u₂) := by
        rw [← Finset.card_union_of_disjoint hB_12c_disj, hB_eq_union]
      have hB_eq : #(B G u₁ u₂) = 2 * (n + c) - #(B12 G u₁ u₂) := by
        have := (eq_using_c hV hu_ne hdeg hβ).1
        have := (eq_using_c hV hu_ne hdeg hβ).2.1
        have := (eq_using_c hV hu_ne hdeg hβ).2.2.1
        omega
      have hℓ_n : 32 * ℓ + 16 ≤ n := by
        have h2 : (32 * ℓ + 16 : ℝ) ≤ r ^ 20 := by
          have hr0 : (0 : ℝ) ≤ r := by linarith
          have hr1 : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ (by linarith)
          have h32 : 32 * (ℓ : ℝ) + 16 ≤ r := by linarith
          calc 32 * (ℓ : ℝ) + 16 ≤ r := h32
            _ = r * 1 := by ring
            _ ≤ r * r ^ 19 := mul_le_mul_of_nonneg_left hr1 hr0
            _ = r ^ 20 := by ring
        rw [← hn_eq] at h2
        exact_mod_cast h2
      have hα1 : adjInd G u₁ u₂ ≤ 1 := adjInd_le_one G u₁ u₂
      have hβ1 : G.degree u₁ = n + c + adjInd G u₁ u₂ :=
        (eq_using_c hV hu_ne hdeg hβ).2.2.2.2.2.2
      omega
    have hM_lb_nat : #Z₂' * (n / 8) ≤ #(missingBetween G Z₂' B_12c) := by
      rw [hsum_Z2']
      calc #Z₂' * (n / 8) = ∑ _ ∈ Z₂', (n / 8) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ Z₂', (#B_12c - degOn G B_12c w) := Finset.sum_le_sum hterm
    have hz2'_lb : (#(D G u₁ u₂) : ℝ) - 2 * (γ : ℝ) - C * Real.sqrt (n : ℝ) ≤ (#Z₂' : ℝ) := by
      have h1 : #Z₂' + #Z₁' = #Z :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have h2 : (#Z₂' : ℝ) + (#Z₁' : ℝ) = (#Z : ℝ) := by exact_mod_cast h1
      have h3 : (#Z : ℝ) + (#(Y G u₁ u₂ v₁ v₂) : ℝ) = (#(D G u₁ u₂) : ℝ) := by
        exact_mod_cast hZ_card
      have h4 : (#(Y G u₁ u₂ v₁ v₂) : ℝ) ≤ 2 * (γ : ℝ) := by
        have := (Y_card_eq hd₁ hd₂).2.2.2.2.2.1
        have : #(Y G u₁ u₂ v₁ v₂) ≤ 2 * γ := by omega
        exact_mod_cast this
      linarith
    have hZ2'_ge : r ^ 17 ≤ (#Z₂' : ℝ) := by
      have hr17 : r ^ 17 ≤ r ^ 18 - (2 + C) * r ^ 10 := by
        have hr0 : (0 : ℝ) ≤ r := by linarith
        have hr17_nn : 0 ≤ r ^ 17 := pow_nonneg hr0 17
        have hC_le_r : 2 + C ≤ r := by rw [hC_eq]; linarith
        have hr10_17 : r ^ 11 ≤ r ^ 17 := by
          have : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith)
          calc r ^ 11 = r ^ 11 * 1 := by ring
            _ ≤ r ^ 11 * r ^ 6 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = r ^ 17 := by ring
        have hr17_18 : r ^ 17 * 1500 ≤ r ^ 18 := by
          calc r ^ 17 * 1500 ≤ r ^ 17 * r := mul_le_mul_of_nonneg_left hr1500 (by positivity)
            _ = r ^ 18 := by ring
        have h10_11 : (2 + C) * r ^ 10 ≤ r ^ 11 := by
          have := mul_le_mul_of_nonneg_right hC_le_r (pow_nonneg hr0 10)
          linarith only [this, show r * r ^ 10 = r ^ 11 by ring]
        linarith only [hr17_18, hr10_17, h10_11, hr17_nn]
      rw [hsqrt_eq] at hγ_le_sqrt hz2'_lb
      linarith
    have hn_div : (n : ℝ) / 9 ≤ ((n / 8 : ℕ) : ℝ) := by
      have h1 : n < 8 * (n / 8 + 1) := Nat.lt_mul_div_succ n (by decide)
      have h2 : (n : ℝ) < 8 * ((n / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast h1
      have h3 : (72 : ℝ) ≤ (n : ℝ) := by
        rw [hn_eq]
        have : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ (by linarith)
        calc (72 : ℝ) ≤ 1500 := by norm_num
          _ ≤ r := hr1500
          _ = r * 1 := by ring
          _ ≤ r * r ^ 19 := mul_le_mul_of_nonneg_left this (by linarith)
          _ = r ^ 20 := by ring
      linarith
    have hM_lb : r ^ 17 * ((n : ℝ) / 9) ≤ (#(missingBetween G Z₂' B_12c) : ℝ) := by
      have h1 : (#Z₂' : ℝ) * ((n / 8 : ℕ) : ℝ) ≤ (#(missingBetween G Z₂' B_12c) : ℝ) := by
        exact_mod_cast hM_lb_nat
      calc r ^ 17 * ((n : ℝ) / 9)
          ≤ (#Z₂' : ℝ) * ((n / 8 : ℕ) : ℝ) :=
              mul_le_mul hZ2'_ge hn_div (by positivity) (Nat.cast_nonneg _)
        _ ≤ (#(missingBetween G Z₂' B_12c) : ℝ) := h1
    have hr17_big : 29 * (ℓ : ℝ) * 9 < r ^ 17 := by
      have h1 : 29 * (ℓ : ℝ) * 9 < r := by linarith
      have h2 : (1 : ℝ) ≤ r ^ 16 := one_le_pow₀ (by linarith)
      calc 29 * (ℓ : ℝ) * 9 < r := h1
        _ = r * 1 := by ring
        _ ≤ r * r ^ 16 := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = r ^ 17 := by ring
    have hmul_big : 29 * (ℓ : ℝ) * (n : ℝ) < r ^ 17 * ((n : ℝ) / 9) := by
      have hlt9 : 29 * (ℓ : ℝ) < r ^ 17 / 9 := by linarith only [hr17_big]
      have hmul := mul_lt_mul_of_pos_right hlt9 hn_pos
      linarith only [hmul, show (r ^ 17 / 9) * (n : ℝ) = r ^ 17 * ((n : ℝ) / 9) by ring]
    linarith only [hextra, hM_lb, hmul_big]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, a, haZ2', _, _, rfl⟩
    exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
      ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a _)) (hZ2'_sub_D haZ2')
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, a, haZ2', b, hbB, rfl⟩
    rcases mem_missingBetween_iff.mp he2 with ⟨_, x, hxB12, _, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (mem_B_iff.mpr ⟨(mem_B12_iff.mp hxB12).1.ne.symm, (mem_B12_iff.mp hxB12).2.ne.symm,
          Or.inl (mem_B12_iff.mp hxB12).1⟩) (hZ2'_sub_D haZ2')
    · exact Finset.disjoint_left.mp hB_12c_disj hbB hxB12
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, a, haZ2', _, _, rfl⟩
    exact Finset.disjoint_left.mp hdisj_Z2'_Y haZ2'
      ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a _))

/-- Helper for Part 3 of Claim 3.4: contradiction in the `β < 2 * |B12|` branch
when `γ ≤ √n`. -/
private theorem gamma_lt_large_b12_false {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂)
    (hc_ub : ((G.degree u₁ - n - adjInd G u₁ u₂ : ℕ) : ℝ) ≤ betaGtNConst ℓ * Real.sqrt (n : ℝ))
    (hγ_le_sqrt : (maxDupDegD G u₁ u₂ : ℝ) ≤ Real.sqrt (n : ℝ))
    (hcase : G.degree u₁ < 2 * #(B12 G u₁ u₂)) : False := by
  classical
  set c := G.degree u₁ - n - adjInd G u₁ u₂
  set γ := maxDupDegD G u₁ u₂
  set C := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hn_pos, hsq_sq⟩ := gamma_rpow_facts hℓ hn
  have hr : (500 * ℓ : ℝ) ≤ r := hr
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := hℓr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := hn_pos
  have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := hsq_sq
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  obtain ⟨_, hb1_sum, _, _, hB12_eq, _, hβeq⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨_, _, _, _, _, hcY, hYsub⟩ := Y_card_eq hd₁ hd₂
  set Z : Finset V := D G u₁ u₂ \ Y G u₁ u₂ v₁ v₂
  have hZ_card : #Z + #(Y G u₁ u₂ v₁ v₂) = #(D G u₁ u₂) :=
    Finset.card_sdiff_add_card_eq_card hYsub
  set Z₁'' : Finset V := Z.filter fun w ↦ 2 * ℓ ≤ degOn G (B12 G u₁ u₂) w
  set Z₂'' : Finset V := Z \ Z₁''
  have hZ1''_D : Z₁'' ⊆ D G u₁ u₂ :=
    fun z hz ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hZ1''_free : (G.induce (Z₁'' : Set V)).IsPathGraphFree (2 * ℓ - 3) := by
    rw [isEqualDegreePathFree_def] at hfree
    rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
    rintro ⟨a, b, p, hp, hlen⟩
    obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_walk_in_graph_of_induce_walk p hp
    have hab : a.1 ≠ b.1 := by
      intro heq
      have hsub : a = b := Subtype.ext heq
      subst hsub
      cases p with
      | nil => simp at hlen; omega
      | cons _ p' =>
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 p'.end_mem_support
    have ha_deg : 2 * ℓ ≤ #(G.neighborFinset a.1 ∩ B12 G u₁ u₂) := by
      rw [← degOn_def]; exact (Finset.mem_filter.mp a.2).2
    have hb_deg : 2 * ℓ ≤ #(G.neighborFinset b.1 ∩ B12 G u₁ u₂) := by
      rw [← degOn_def]; exact (Finset.mem_filter.mp b.2).2
    have ha_pos : 0 < #(G.neighborFinset a.1 ∩ B12 G u₁ u₂) := by omega
    obtain ⟨w_a, hw_a⟩ := Finset.card_pos.mp ha_pos
    have hwa_N : G.Adj w_a a.1 :=
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw_a).1).symm
    have hwa_B12 : w_a ∈ B12 G u₁ u₂ := (Finset.mem_inter.mp hw_a).2
    have hb_er : 0 < #((G.neighborFinset b.1 ∩ B12 G u₁ u₂).erase w_a) := by
      have := Finset.pred_card_le_card_erase
        (s := G.neighborFinset b.1 ∩ B12 G u₁ u₂) (a := w_a)
      omega
    obtain ⟨w_b, hw_b⟩ := Finset.card_pos.mp hb_er
    have hwab : w_a ≠ w_b := (Finset.mem_erase.mp hw_b).1.symm
    have hwb_N : G.Adj b.1 w_b :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase hw_b)).1
    have hwb_B12 : w_b ∈ B12 G u₁ u₂ := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hw_b)).2
    have hnotin_q : ∀ v ∈ B12 G u₁ u₂, v ∉ q.support := fun v hv hm ↦
      Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (mem_B_iff.mpr ⟨(mem_B12_iff.mp hv).1.ne.symm, (mem_B12_iff.mp hv).2.ne.symm,
          Or.inl (mem_B12_iff.mp hv).1⟩)
        (hZ1''_D (hqsupp v hm))
    have hu_notin_q : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ q.support := fun u hu hm ↦ by
      have huD := mem_D_iff.mp (hZ1''_D (hqsupp u hm))
      rcases hu with rfl | rfl
      · exact huD.1 rfl
      · exact huD.2.1 rfl
    exact absurd (extend_path_two_steps_each_end q hq (mem_B12_iff.mp hwa_B12).1 hwa_N hwb_N
      (mem_B12_iff.mp hwb_B12).2.symm hu_ne hwab
      (mem_B12_iff.mp hwb_B12).1.ne (mem_B12_iff.mp hwa_B12).2.ne
      (hu_notin_q u₁ (Or.inl rfl)) (hu_notin_q u₂ (Or.inr rfl))
      (hnotin_q w_a hwa_B12) (hnotin_q w_b hwb_B12)) (by
      rintro ⟨q2, hq2, hq2len⟩
      exact hfree hu_ne hdeg q2 hq2 (by omega))
  have hz1''_ub : (#Z₁'' : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
    by_contra hz1''_big
    push Not at hz1''_big
    have hEG := two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree G (by omega) hZ1''_free
    have hsum := card_inducedEdgeFinset_add_card_missingOn G Z₁''
    have hdisj_Z1''_Y : Disjoint Z₁'' (Y G u₁ u₂ v₁ v₂) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _) Finset.sdiff_disjoint
    have hextra := (card_extra_missing_le (E_extra := missingOn G Z₁'') hV hE hℓ hn hu_ne
      hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂ (missingOn_subset_compl_edgeFinset G Z₁'') ?_ ?_ ?_).2
    · have hr10_ge1 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith)
      have hC_sq : (900 : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
        rw [hC_eq, hsqrt_eq]
        have h300 : 300 * (ℓ : ℝ) ≤ 300 * (ℓ : ℝ) * r ^ 10 :=
          le_mul_of_one_le_right (by linarith only [hℓr]) hr10_ge1
        linarith only [hℓr, h300]
      have hZ1''_ge1 : 1 ≤ #Z₁'' := by
        exact_mod_cast le_of_lt (by linarith only [hC_sq, hz1''_big] : (1 : ℝ) < (#Z₁'' : ℝ))
      have hch : (2 * (#Z₁'').choose 2 : ℝ) = (#Z₁'' : ℝ) * ((#Z₁'' : ℝ) - 1) := by
        have hnat : 2 * (#Z₁'').choose 2 = #Z₁'' * (#Z₁'' - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        have hc : ((2 * (#Z₁'').choose 2 : ℕ) : ℝ) = ((#Z₁'' * (#Z₁'' - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub hZ1''_ge1] at hc
        exact hc
      have hEG' : (2 * #(inducedEdgeFinset G Z₁'') : ℝ) ≤ 2 * (ℓ : ℝ) * (#Z₁'' : ℝ) := by
        have h1 : (2 * ℓ - 3 - 1) * #Z₁'' ≤ (2 * ℓ) * #Z₁'' := Nat.mul_le_mul_right _ (by omega)
        have h2 : 2 * #(inducedEdgeFinset G Z₁'') ≤ 2 * ℓ * #Z₁'' := le_trans hEG h1
        exact_mod_cast h2
      have hsum' : (#(inducedEdgeFinset G Z₁'') : ℝ) + (#(missingOn G Z₁'') : ℝ) =
          ((#Z₁'').choose 2 : ℝ) := by exact_mod_cast hsum
      have hring : (#Z₁'' : ℝ) * ((#Z₁'' : ℝ) - 1) - 2 * (ℓ : ℝ) * (#Z₁'' : ℝ) =
          (#Z₁'' : ℝ) * ((#Z₁'' : ℝ) - 1 - 2 * (ℓ : ℝ)) := by ring
      have hM_lb : ((#Z₁'' : ℝ) * ((#Z₁'' : ℝ) - 1 - 2 * (ℓ : ℝ))) / 2 ≤
          (#(missingOn G Z₁'') : ℝ) := by
        linarith only [hch, hEG', hsum', hring]
      have h1 : (C * Real.sqrt (n : ℝ) - 1 - 2 * (ℓ : ℝ)) ≥ C / 2 * Real.sqrt (n : ℝ) := by
        have h2l : 2 * (ℓ : ℝ) + 1 ≤ C / 2 * Real.sqrt (n : ℝ) := by
          have hC_half : 150 * (ℓ : ℝ) ≤ C / 2 * Real.sqrt (n : ℝ) := by
            rw [hC_eq, hsqrt_eq]
            have h150 : 150 * (ℓ : ℝ) ≤ 150 * (ℓ : ℝ) * r ^ 10 :=
              le_mul_of_one_le_right (by linarith only [hℓr]) hr10_ge1
            linarith only [h150, show 300 * (ℓ : ℝ) / 2 * r ^ 10 = 150 * (ℓ : ℝ) * r ^ 10 by ring]
          linarith only [hC_half, hℓr]
        linarith only [h2l]
      have hsq1 :
          (C * Real.sqrt (n : ℝ)) * (C / 2 * Real.sqrt (n : ℝ)) = C ^ 2 / 2 * (n : ℝ) := by
        calc _ = C ^ 2 / 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
          _ = _ := by rw [hsq_sq]
      have hz_sq : C ^ 2 / 2 * (n : ℝ) ≤ (#Z₁'' : ℝ) * ((#Z₁'' : ℝ) - 1 - 2 * (ℓ : ℝ)) := by
        have hsub_lb : C / 2 * Real.sqrt (n : ℝ) ≤ (#Z₁'' : ℝ) - 1 - 2 * (ℓ : ℝ) := by
          linarith only [h1, hz1''_big]
        have hmul := mul_le_mul hz1''_big.le hsub_lb (by positivity) (Nat.cast_nonneg _)
        linarith only [hmul, hsq1]
      have hC_big : 29 * (ℓ : ℝ) < C ^ 2 / 4 := by rw [hC_eq]; nlinarith
      have hC_n : 29 * (ℓ : ℝ) * (n : ℝ) < C ^ 2 / 4 * (n : ℝ) :=
        mul_lt_mul_of_pos_right hC_big hn_pos
      linarith only [hextra, hM_lb, hz_sq, hC_n]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
          ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))
          (hZ1''_D ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b)))
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_missingBetween_iff.mp he2 with ⟨_, b, hbB12, d, hdD, rfl⟩
      exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (mem_B_iff.mpr ⟨(mem_B12_iff.mp hbB12).1.ne.symm, (mem_B12_iff.mp hbB12).2.ne.symm,
          Or.inl (mem_B12_iff.mp hbB12).1⟩)
        (hZ1''_D ((mem_missingOn_iff.mp he1).2 b (Sym2.mem_mk_left b d)))
    · rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp hdisj_Z1''_Y
          ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
          ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b))
  have hZ2''_D : Z₂'' ⊆ D G u₁ u₂ :=
    fun z hz ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
  have hdisj_B12_Z2'' : Disjoint (B12 G u₁ u₂) Z₂'' :=
    Finset.disjoint_of_subset_left
      (fun z hz ↦ mem_B_iff.mpr ⟨(mem_B12_iff.mp hz).1.ne.symm, (mem_B12_iff.mp hz).2.ne.symm,
        Or.inl (mem_B12_iff.mp hz).1⟩)
      (Finset.disjoint_of_subset_right hZ2''_D (B_disjoint_D G u₁ u₂))
  have hMB12_Z2'' : #(missingBetween G Z₂'' (B12 G u₁ u₂)) ≤
      #(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) := by
    rw [missingBetween_comm]
    exact Finset.card_le_card (missingBetween_subset_missingBetween G (Subset.refl _) hZ2''_D)
  have hsum_Z2'' := card_missingBetween_eq_sum G hdisj_B12_Z2''.symm
  have h2l_b12 : 2 * ℓ ≤ #(B12 G u₁ u₂) := by
    have : n / 2 < #(B12 G u₁ u₂) := by omega
    have hn_big : 4 * ℓ ≤ n := by
      have h2 : (4 * ℓ : ℝ) ≤ r ^ 20 := by
        have hr1 : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ (by linarith)
        calc 4 * (ℓ : ℝ) ≤ r := by linarith
          _ = r * 1 := by ring
          _ ≤ r * r ^ 19 := mul_le_mul_of_nonneg_left hr1 (by linarith)
          _ = r ^ 20 := by ring
      rw [← hn_eq] at h2
      exact_mod_cast h2
    omega
  have hM_Z2''_nat :
      #Z₂'' * (#(B12 G u₁ u₂) - 2 * ℓ) ≤ #(missingBetween G Z₂'' (B12 G u₁ u₂)) := by
    rw [hsum_Z2'']
    calc #Z₂'' * (#(B12 G u₁ u₂) - 2 * ℓ)
        = ∑ _ ∈ Z₂'', (#(B12 G u₁ u₂) - 2 * ℓ) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ Z₂'', (#(B12 G u₁ u₂) - degOn G (B12 G u₁ u₂) w) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw' := Finset.mem_sdiff.mp hw
          have hlt : degOn G (B12 G u₁ u₂) w < 2 * ℓ := by
            simp only [Z₁'', Finset.mem_filter, not_and, not_le] at hw'
            exact hw'.2 hw'.1
          omega
  have hM_Z2'' : (#Z₂'' : ℝ) * ((#(B12 G u₁ u₂) : ℝ) - 2 * (ℓ : ℝ)) ≤
      (#(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
    have h1 : (#Z₂'' * (#(B12 G u₁ u₂) - 2 * ℓ) : ℕ) ≤
        #(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) := le_trans hM_Z2''_nat hMB12_Z2''
    have h2 : ((#Z₂'' * (#(B12 G u₁ u₂) - 2 * ℓ) : ℕ) : ℝ) ≤
        (#(missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub h2l_b12] at h2
    exact h2
  have hZ2''_lb : (#(B12 G u₁ u₂) : ℝ) - 2 * (c : ℝ) - 1 - 2 * (γ : ℝ) - C * Real.sqrt (n : ℝ) ≤
      (#Z₂'' : ℝ) := by
    have h1 : #Z₂'' + #Z₁'' = #Z :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h2 : (#Z₂'' : ℝ) + (#Z₁'' : ℝ) = (#Z : ℝ) := by exact_mod_cast h1
    have h3 : (#Z : ℝ) + (#(Y G u₁ u₂ v₁ v₂) : ℝ) = (#(D G u₁ u₂) : ℝ) := by
      exact_mod_cast hZ_card
    have h4 : (#(Y G u₁ u₂ v₁ v₂) : ℝ) ≤ 2 * (γ : ℝ) := by
      have : #(Y G u₁ u₂ v₁ v₂) ≤ 2 * γ := by omega
      exact_mod_cast this
    have h5 : (#(B12 G u₁ u₂) : ℝ) = (#(D G u₁ u₂) : ℝ) + 2 * (c : ℝ) + 1 := by
      exact_mod_cast hB12_eq
    linarith
  have hB_t := eq_missing_B_tight hV (by omega) hu_ne hdeg hβ hfree
  have hY_t := (eq_missing_Y hV hℓ hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂).1
  have hMle : (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_compl_edgeFinset_le_sq hV hE
  set M_B := missingOn G (B G u₁ u₂ ∪ {u₁, u₂})
  set M_BD := missingBetween G (B12 G u₁ u₂) (D G u₁ u₂)
  set M_Y := missingOn G (Y G u₁ u₂ v₁ v₂)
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
        (hYsub ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b)))
  have hd_BD_Y : Disjoint M_BD M_Y :=
    (disjoint_missingOn_missingBetween
      (Or.inl (Finset.disjoint_of_subset_right hB12_Bu
        (Finset.disjoint_of_subset_left hYsub (B_pair_disjoint_D G u₁ u₂).symm)))).symm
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
  have hch_b12 : (2 * ((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) =
      (#(B12 G u₁ u₂) : ℝ) * ((#(B12 G u₁ u₂) : ℝ) + 1) := by
    have hnat : 2 * (#(B12 G u₁ u₂) + 1).choose 2 = (#(B12 G u₁ u₂) + 1) * #(B12 G u₁ u₂) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (#(B12 G u₁ u₂) + 1),
        Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd, mul_comm]
    have hc : ((2 * (#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) =
        (((#(B12 G u₁ u₂) + 1) * #(B12 G u₁ u₂) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hc; linarith
  have hb12_lb : (n : ℝ) / 2 ≤ (#(B12 G u₁ u₂) : ℝ) := by
    have h1 : (n : ℝ) < 2 * (#(B12 G u₁ u₂) : ℝ) := by
      have : n < 2 * #(B12 G u₁ u₂) := by omega
      exact_mod_cast this
    linarith
  have hb12_ub : (#(B12 G u₁ u₂) : ℝ) ≤ (n : ℝ) + (c : ℝ) := by
    exact_mod_cast (show #(B12 G u₁ u₂) ≤ n + c by omega)
  have hB_t' : (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 -
      (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_B : ℝ) := by
    have hcn' : ((c + n : ℕ) : ℝ) = (c : ℝ) + (n : ℝ) := by push_cast; rfl
    dsimp only at hB_t
    rw [hcn'] at hB_t
    linarith [show ((c : ℝ) + (n : ℝ)) ^ 2 =
      (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 by ring]
  have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
  have hr10_nn : 0 ≤ r ^ 10 := pow_nonneg hr0 10
  have hr10_ge1 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr1500])
  have hgap_ub : (2 * (c : ℝ) + 1 + 2 * (γ : ℝ) + C * Real.sqrt (n : ℝ)) ≤ 6 * C * r ^ 10 := by
    rw [hsqrt_eq] at hc_ub hγ_le_sqrt ⊢
    have hC1 : (1 : ℝ) ≤ C := by rw [hC_eq]; linarith only [hℓr]
    have hCr10 : 1 ≤ C * r ^ 10 :=
      le_trans (by norm_num) (mul_le_mul hC1 hr10_ge1 (by norm_num) (by linarith only [hC1]))
    have hr10_C : r ^ 10 ≤ C * r ^ 10 := le_mul_of_one_le_left hr10_nn hC1
    linarith only [hc_ub, hγ_le_sqrt, hCr10, hr10_C]
  have hprod_lb :
      (#(B12 G u₁ u₂) : ℝ) ^ 2 - (6 * C * r ^ 10 + 2 * (ℓ : ℝ)) * (#(B12 G u₁ u₂) : ℝ) ≤
        (#M_BD : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (#(B12 G u₁ u₂) : ℝ) - 2 * (ℓ : ℝ) := by
      exact_mod_cast (by omega : 0 ≤ #(B12 G u₁ u₂) - 2 * ℓ)
    have hmul1 : ((#(B12 G u₁ u₂) : ℝ) - 6 * C * r ^ 10) *
        ((#(B12 G u₁ u₂) : ℝ) - 2 * (ℓ : ℝ)) ≤ (#M_BD : ℝ) := by
      have hle : (#(B12 G u₁ u₂) : ℝ) - 6 * C * r ^ 10 ≤ (#Z₂'' : ℝ) := by
        linarith only [hZ2''_lb, hgap_ub]
      exact le_trans (mul_le_mul_of_nonneg_right hle hnonneg) hM_Z2''
    have hnn_c : (0 : ℝ) ≤ 12 * C * r ^ 10 * (ℓ : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) hr10_nn) (Nat.cast_nonneg ℓ)
    linarith only [hmul1, hnn_c, show ((#(B12 G u₁ u₂) : ℝ) - 6 * C * r ^ 10) *
        ((#(B12 G u₁ u₂) : ℝ) - 2 * (ℓ : ℝ)) =
        (#(B12 G u₁ u₂) : ℝ) ^ 2 - (6 * C * r ^ 10 + 2 * (ℓ : ℝ)) * (#(B12 G u₁ u₂) : ℝ) +
        12 * C * r ^ 10 * (ℓ : ℝ) by ring]
  have hlow_err :
      (6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1) * ((n : ℝ) + C * r ^ 10) + 16 * (ℓ : ℝ) * (n : ℝ) ≤
        (n : ℝ) ^ 2 / 10 := by
    have hC_r : C ≤ r := by rw [hC_eq]; linarith only [hr]
    have hr9_ge1 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ (by linarith only [hr1500])
    have hbig : 6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1 ≤ 7 * r ^ 11 := by
      have h1 : 2 * (ℓ : ℝ) + 1 ≤ r ^ 11 := by
        have h2l : 2 * (ℓ : ℝ) + 1 ≤ r := by linarith only [hr, hℓr]
        calc 2 * (ℓ : ℝ) + 1 ≤ r := h2l
          _ = r * 1 := by ring
          _ ≤ r * r ^ 10 := mul_le_mul_of_nonneg_left hr10_ge1 hr0
          _ = r ^ 11 := by ring
      have h6Cr : 6 * C * r ^ 10 ≤ 6 * r ^ 11 := by
        have := mul_le_mul_of_nonneg_right hC_r (pow_nonneg hr0 10)
        linarith only [this, show r * r ^ 10 = r ^ 11 by ring]
      linarith only [h1, h6Cr]
    have hbig2 : (n : ℝ) + C * r ^ 10 ≤ 2 * r ^ 20 := by
      rw [hn_eq]
      have hCr : C * r ^ 10 ≤ r ^ 11 := by
        have := mul_le_mul_of_nonneg_right hC_r (pow_nonneg hr0 10)
        linarith only [this, show r * r ^ 10 = r ^ 11 by ring]
      have hr11_20 : r ^ 11 ≤ r ^ 20 := by
        calc r ^ 11 = r ^ 11 * 1 := by ring
          _ ≤ r ^ 11 * r ^ 9 := mul_le_mul_of_nonneg_left hr9_ge1 (pow_nonneg hr0 11)
          _ = r ^ 20 := by ring
      linarith only [hCr, hr11_20]
    have h2 : 14 * r ^ 31 ≤ (r ^ 20 * r ^ 20) / 20 := by
      have hr8_ge1 : (1 : ℝ) ≤ r ^ 8 := one_le_pow₀ (by linarith only [hr1500])
      have h280 : (280 : ℝ) ≤ r ^ 9 := by
        calc (280 : ℝ) ≤ 1500 := by norm_num
          _ ≤ r := hr1500
          _ = r * 1 := by ring
          _ ≤ r * r ^ 8 := mul_le_mul_of_nonneg_left hr8_ge1 hr0
          _ = r ^ 9 := by ring
      have hmul := mul_le_mul_of_nonneg_left h280 (pow_nonneg hr0 31)
      have hpow : r ^ 31 * r ^ 9 = r ^ 20 * r ^ 20 := by ring
      linarith only [hmul, hpow]
    have h3 : 16 * (ℓ : ℝ) * r ^ 20 ≤ (r ^ 20 * r ^ 20) / 20 := by
      have hr19_ge1 : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ (by linarith only [hr1500])
      have h320 : 320 * (ℓ : ℝ) ≤ r ^ 20 := by
        have h320r : 320 * (ℓ : ℝ) ≤ r := by linarith only [hr]
        calc 320 * (ℓ : ℝ) ≤ r := h320r
          _ = r * 1 := by ring
          _ ≤ r * r ^ 19 := mul_le_mul_of_nonneg_left hr19_ge1 hr0
          _ = r ^ 20 := by ring
      have hmul := mul_le_mul_of_nonneg_right h320 (pow_nonneg hr0 20)
      linarith only [hmul]
    have h4 : (6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1) * ((n : ℝ) + C * r ^ 10) ≤ 14 * r ^ 31 := by
      have h1nn : 0 ≤ 6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1 := by
        have : 0 ≤ 6 * C * r ^ 10 := mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) hr10_nn
        have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        linarith
      have h2nn : 0 ≤ (n : ℝ) + C * r ^ 10 := by
        have : 0 ≤ C * r ^ 10 := mul_nonneg hC_pos.le hr10_nn
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmul := mul_le_mul hbig hbig2 h2nn (mul_nonneg (by norm_num) (pow_nonneg hr0 11))
      linarith only [hmul, show (7 * r ^ 11) * (2 * r ^ 20) = 14 * r ^ 31 by ring]
    rw [hn_eq] at h4 ⊢
    linarith only [h2, h3, h4, show (r ^ 20) ^ 2 = r ^ 20 * r ^ 20 by ring]
  rw [hsqrt_eq] at hc_ub
  have hγ_nn : (0 : ℝ) ≤ ((γ.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb12_sq : (n : ℝ) ^ 2 / 4 ≤ (#(B12 G u₁ u₂) : ℝ) ^ 2 := by
    have := mul_le_mul hb12_lb hb12_lb (by positivity) (Nat.cast_nonneg _)
    linarith only [this, show (#(B12 G u₁ u₂) : ℝ) ^ 2 =
      (#(B12 G u₁ u₂) : ℝ) * (#(B12 G u₁ u₂) : ℝ) from sq _,
      show (n : ℝ) / 2 * ((n : ℝ) / 2) = (n : ℝ) ^ 2 / 4 by ring]
  have hlin_b12 : (6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1) * (#(B12 G u₁ u₂) : ℝ) ≤
      (6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1) * ((n : ℝ) + C * r ^ 10) := by
    have hnn : 0 ≤ 6 * C * r ^ 10 + 2 * (ℓ : ℝ) + 1 := by
      have : 0 ≤ 6 * C * r ^ 10 := mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) hr10_nn
      have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hnn
    linarith only [hb12_ub, hc_ub]
  have hsq_b12 : (#(B12 G u₁ u₂) : ℝ) * ((#(B12 G u₁ u₂) : ℝ) + 1) =
      (#(B12 G u₁ u₂) : ℝ) ^ 2 + (#(B12 G u₁ u₂) : ℝ) := by ring
  have hb12_nn : (0 : ℝ) ≤ (#(B12 G u₁ u₂) : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have hnc0 : (0 : ℝ) ≤ 2 * (n : ℝ) * (c : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  linarith only [hB_t', hY_t, hMle, hcard_r, hch_b12, hsq_b12, hprod_lb, hlow_err, hγ_nn,
    hb12_sq, hb12_nn, hlin_b12, hc0, hnc0, hn2_pos]

/-- Claim 3.4 (`claim: lower bound of gamma y`, L383–487): with `C = betaGtNConst ℓ = 300 * ℓ`:
`c ≤ C n^{0.5}`, `y₁₂ ≥ γ - C n^{0.5}`, and `γ ≥ d - 2 C n^{0.5}`. -/
theorem claim_lower_bound_gamma_y {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = maxDupDegD G u₁ u₂)
    (hd₂ : degOn G (D G u₁ u₂) v₂ = maxDupDegD G u₁ u₂) :
    let c := G.degree u₁ - n - adjInd G u₁ u₂
    let γ := maxDupDegD G u₁ u₂
    let C := betaGtNConst ℓ
    (c : ℝ) ≤ C * Real.sqrt (n : ℝ) ∧
      (γ : ℝ) - C * Real.sqrt (n : ℝ) ≤ (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) ∧
      (#(D G u₁ u₂) : ℝ) - 2 * C * Real.sqrt (n : ℝ) ≤ (γ : ℝ) := by
  intro c γ C
  have hc_ub := claim_c_ub hV hE hℓ hn hu_ne hdeg hβ hfree
  have hy12_lb := claim_y12_lb hV hE hℓ hn hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂
  have hγ_lb : (#(D G u₁ u₂) : ℝ) - 2 * C * Real.sqrt (n : ℝ) ≤ (γ : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hγ_le_sqrt := gamma_le_sqrt_of_gamma_lt hV hE hℓ hn hu_ne hdeg hβ hfree
      hv₁ hv₂ hv12 hd₁ hd₂ hy12_lb hlt
    by_cases hcase : 2 * #(B12 G u₁ u₂) ≤ G.degree u₁
    · exact gamma_lt_small_b12_false hV hE hℓ hn hu_ne hdeg hβ hfree
        hv₁ hv₂ hv12 hd₁ hd₂ hγ_le_sqrt hcase
    · push Not at hcase
      exact gamma_lt_large_b12_false hV hE hℓ hn hu_ne hdeg hβ hfree
        hv₁ hv₂ hv12 hd₁ hd₂ hc_ub hγ_le_sqrt hcase
  exact ⟨hc_ub, hy12_lb, hγ_lb⟩

end ClaimGammaY

end Papers.arxiv_2605_03825
