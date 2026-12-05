module

/- Source paper attribution (adapted work):
   Adapted from: Shi-Qiang Chen, "On a problem of Nathanson related to minimal asymptotic bases and
   maximal asymptotic nonbases", arXiv:2609.07361 (v1, 2026-09-07),
   https://arxiv.org/abs/2609.07361. Copyright © 2026 Shi-Qiang Chen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2609_07361.StageOne

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Stage Extension Lemmas (Lemmas 2.3 and 2.5)

This module formalizes the second-stage extension step from Section 2 (Lemmas 2.3 and 2.5, and
equations `(2.5)`–`(2.6)` and `(2.8)`–`(2.9)`) of Shi-Qiang Chen's preprint *"On a problem of
Nathanson related to minimal asymptotic bases and maximal asymptotic nonbases"*
(`arXiv:2609.07361v1`), building on `Papers.«arxiv-2609.07361».StageOne`.

## Main declarations

* `Papers.arxiv_2609_07361.stepThreeY`, `Papers.arxiv_2609_07361.stepThreeH`,
  `Papers.arxiv_2609_07361.stepThreeE`, `Papers.arxiv_2609_07361.stepThreeF`: second-stage
  partition constructions on `[0, W]` excluding `W` when removing `c`.
* `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepThreeE_inter_stepThreeF`,
  `Papers.arxiv_2609_07361.stepQ_notMem_nsmul_stepThreeE_sdiff`: Lemma 2.3 interval covering and
  `W ∉ h • (E \ {c})`.
* `Papers.arxiv_2609_07361.stepFiveR`, `Papers.arxiv_2609_07361.stepFiveX`,
  `Papers.arxiv_2609_07361.stepFiveY`,
  `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepFiveX_inter_stepFiveY`,
  `Papers.arxiv_2609_07361.Icc_add_two_subset_nsmul_stepFiveX`: Lemma 2.5 doubling step on
  `[W + 1, 2R + 1]` and seed interval `[2R + 2, 2R + h]`.

## Source correspondence

Corresponds to Lemmas 2.3 and 2.5 of Section 2 in `Chen20260907.tex`
(`arXiv:2609.07361v1`):

* Lemma 2.3, `(2.5)`–`(2.6)`:
  `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepThreeE_inter_stepThreeF`,
  `Papers.arxiv_2609_07361.stepQ_notMem_nsmul_stepThreeE_sdiff` (generalizing away redundant
  `0 < T`, `0 < U`).
* Lemma 2.5, `(2.8)`–`(2.9)`:
  `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepFiveX_inter_stepFiveY`,
  `Papers.arxiv_2609_07361.Icc_add_two_subset_nsmul_stepFiveX`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_07361

/-! ### 1. Second-stage extension constructions and partition API -/

/-- Pivot integer `stepQ h T - (h - 2) * (2 * T) - c` for the second-stage extension. -/
def stepThreeY (h T c : ℕ) : ℕ := stepQ h T - (h - 2) * (2 * T) - c

/-- Definitional unfolding of `Set.stepThreeY`. -/
theorem stepThreeY_def (h T c : ℕ) :
    stepThreeY h T c = stepQ h T - (h - 2) * (2 * T) - c := rfl

/-- Separating subset inserted into the basis part in the second-stage extension. -/
def stepThreeH (h T c : ℕ) : Set ℕ :=
  {2 * T} ∪ Set.Icc (stepM h T) (2 * stepM h T) ∪ {stepThreeY h T c} ∪
    Set.Icc (stepQ h T - h + 2) (stepQ h T)

/-- Definitional unfolding of `Set.stepThreeH`. -/
theorem stepThreeH_def (h T c : ℕ) :
    stepThreeH h T c = {2 * T} ∪ Set.Icc (stepM h T) (2 * stepM h T) ∪ {stepThreeY h T c} ∪
      Set.Icc (stepQ h T - h + 2) (stepQ h T) := rfl

/-- Second-stage extended basis part `C ∪ stepThreeH h T c`. -/
def stepThreeE (h T c : ℕ) (C : Set ℕ) : Set ℕ := C ∪ stepThreeH h T c

/-- Definitional unfolding of `Set.stepThreeE`. -/
theorem stepThreeE_def (h T c : ℕ) (C : Set ℕ) :
    stepThreeE h T c C = C ∪ stepThreeH h T c := rfl

/-- Second-stage extended nonbasis part `D ∪ ([T + 1, stepQ h T] \ stepThreeH h T c)`. -/
def stepThreeF (h T c : ℕ) (D : Set ℕ) : Set ℕ :=
  D ∪ (Set.Icc (T + 1) (stepQ h T) \ stepThreeH h T c)

/-- Definitional unfolding of `Set.stepThreeF`. -/
theorem stepThreeF_def (h T c : ℕ) (D : Set ℕ) :
    stepThreeF h T c D = D ∪ (Set.Icc (T + 1) (stepQ h T) \ stepThreeH h T c) := rfl

private lemma stepThreeY_bounds {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hc1 : 1 ≤ c) (hcT : c ≤ T) :
    2 * stepM h T < stepThreeY h T c ∧ stepThreeY h T c + 1 ≤ stepQ h T - h + 2 ∧
      stepQ h T - h + 2 ≤ stepQ h T ∧
      2 * stepM h T + 12 * h < stepThreeY h T c ∧
      (2 * h - 1) * stepM h T + 1 ≤ stepThreeY h T c - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hm3 : m + 3 - 2 = m + 1 := by omega
  have hm1 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
  have ⟨hT900, hlt, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have ⟨hsub_le, hadd, h1, h2, _⟩ := step_xc_bounds hh hT hcT
  have hQ_eq : stepQ (m + 3) T = 2 * (m + 3) * stepM (m + 3) T + 1 := stepQ_def _ _
  let y := stepThreeY (m + 3) T c
  have hy_def : y = stepQ (m + 3) T - (m + 3 - 2) * (2 * T) - c := rfl
  have hy_add : y + (m + 1) * (2 * T) + c = 2 * (m + 3) * stepM (m + 3) T + 1 := by
    rw [hy_def, ← hQ_eq, ← hm3]; omega
  have hlt_h : (m + 3) - 2 < (m + 3 - 2) * (2 * T) + c := by rw [hm3]; nlinarith
  have h_top1 : y + 1 ≤ stepQ (m + 3) T - (m + 3) + 2 := by rw [hy_def]; omega
  have h_top2 : stepQ (m + 3) T - (m + 3) + 2 ≤ stepQ (m + 3) T := by omega
  have hgap : 2 * stepM (m + 3) T + 12 * (m + 3) < y := by nlinarith
  have hsub2' : (2 * m + 5) * stepM (m + 3) T + 2 ≤ y := by nlinarith
  have hsub2 : (2 * (m + 3) - 1) * stepM (m + 3) T + 1 ≤ y - 1 := by rw [hm1]; omega
  exact ⟨by rw [stepThreeY_def]; exact h1, h_top1, h_top2, hgap, hsub2⟩

private lemma stepThreeH_subset_Icc {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hc1 : 1 ≤ c) (hcT : c ≤ T) :
    stepThreeH h T c ⊆ Set.Icc (T + 1) (stepQ h T) := by
  have ⟨hT900, hlt, hM1, _, hQ⟩ := stepM_bounds hh hT
  have hy := stepThreeY_bounds hh hT hc1 hcT
  intro x hx
  rw [stepThreeH_def] at hx
  rcases hx with (((rfl | ⟨_, _⟩) | rfl) | ⟨_, _⟩) <;> exact ⟨by omega, by omega⟩

/-- `C ⊆ stepThreeE h T c C`. -/
theorem C_subset_stepThreeE (h T c : ℕ) (C : Set ℕ) : C ⊆ stepThreeE h T c C :=
  fun _ hx ↦ Or.inl hx

/-- `D ⊆ stepThreeF h T c D`. -/
theorem D_subset_stepThreeF (h T c : ℕ) (D : Set ℕ) : D ⊆ stepThreeF h T c D :=
  fun _ hx ↦ Or.inl hx

/-- `[stepQ h T - h + 2, stepQ h T] ⊆ stepThreeE h T c C`. -/
theorem Icc_tail_subset_stepThreeE (h T c : ℕ) (C : Set ℕ) :
    Set.Icc (stepQ h T - h + 2) (stepQ h T) ⊆ stepThreeE h T c C :=
  fun _ hx ↦ Or.inr (Or.inr hx)

/-- `[2 * stepM h T + 1, stepThreeY h T c - 1] ⊆ stepThreeF h T c D`. -/
theorem Icc_mid_subset_stepThreeF {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hc1 : 1 ≤ c) (hcT : c ≤ T) (D : Set ℕ) :
    Set.Icc (2 * stepM h T + 1) (stepThreeY h T c - 1) ⊆ stepThreeF h T c D := by
  have ⟨hT900, hlt, hM1, _, hQ⟩ := stepM_bounds hh hT
  have hy := stepThreeY_bounds hh hT hc1 hcT
  intro x ⟨hx1, hx2⟩
  refine Or.inr ⟨⟨by omega, by omega⟩, fun hxH ↦ ?_⟩
  rw [stepThreeH_def] at hxH
  rcases hxH with (((rfl | ⟨_, _⟩) | rfl) | ⟨_, _⟩) <;> omega

/-- `stepThreeE` and `stepThreeF` partition `[0, W]`. -/
theorem stepThreeE_union_stepThreeF {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepThreeE h T c C ∪ stepThreeF h T c D = Set.Icc 0 (stepQ h T) := by
  have hQ := stepQ_gt hh hT
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  have hc1T := hC1T hcC
  have hH := stepThreeH_subset_Icc hh hT hc1T.1 hc1T.2
  ext x
  simp only [stepThreeE_def, stepThreeF_def, Set.mem_union, Set.mem_sdiff, Set.mem_Icc]
  constructor
  · rintro ((hxC | hxH) | (hxD | ⟨⟨_, _⟩, _⟩))
    · have ⟨_, _⟩ := hC1T hxC; omega
    · have ⟨_, _⟩ := hH hxH; omega
    · have ⟨_, _⟩ := hD0T hxD; omega
    · omega
  · rintro ⟨_, hxW⟩
    by_cases hxT : x ≤ T
    · have hCD : x ∈ C ∪ D := by rw [hCD_part]; exact ⟨by omega, hxT⟩
      rcases hCD with hxC | hxD
      · exact Or.inl (Or.inl hxC)
      · exact Or.inr (Or.inl hxD)
    · by_cases hxH : x ∈ stepThreeH h T c
      · exact Or.inl (Or.inr hxH)
      · exact Or.inr (Or.inr ⟨⟨by omega, hxW⟩, hxH⟩)

/-- `stepThreeE` and `stepThreeF` are disjoint. -/
theorem disjoint_stepThreeE_stepThreeF {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    Disjoint (stepThreeE h T c C) (stepThreeF h T c D) := by
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  have hc1T := hC1T hcC
  have hH := stepThreeH_subset_Icc hh hT hc1T.1 hc1T.2
  rw [Set.disjoint_left]
  intro x hxE hxF
  rw [stepThreeE_def] at hxE
  rw [stepThreeF_def] at hxF
  rcases hxE with hxC | hxH
  · rcases hxF with hxD | ⟨⟨hx1, _⟩, _⟩
    · exact Set.disjoint_left.mp hCD_disj hxC hxD
    · have ⟨_, _⟩ := hC1T hxC; omega
  · rcases hxF with hxD | ⟨_, hxnH⟩
    · have ⟨_, _⟩ := hD0T hxD; have ⟨_, _⟩ := hH hxH; omega
    · exact hxnH hxH

/-- `stepThreeE h T c C ⊆ Set.Icc 1 (stepQ h T)`. -/
theorem stepThreeE_subset_Icc {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepThreeE h T c C ⊆ Set.Icc 1 (stepQ h T) := by
  have hQ := stepQ_gt hh hT
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hc1T := hC1T hcC
  have hH := stepThreeH_subset_Icc hh hT hc1T.1 hc1T.2
  intro x hx
  rw [stepThreeE_def] at hx
  rcases hx with hxC | hxH
  · have ⟨_, _⟩ := hC1T hxC; exact ⟨by omega, by omega⟩
  · have ⟨_, _⟩ := hH hxH; exact ⟨by omega, by omega⟩

/-- `stepThreeF h T c D ⊆ Set.Icc 0 (stepQ h T)`. -/
theorem stepThreeF_subset_Icc {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (hCD_part : C ∪ D = Set.Icc 0 T) :
    stepThreeF h T c D ⊆ Set.Icc 0 (stepQ h T) := by
  have hQ := stepQ_gt hh hT
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  intro x hx
  rw [stepThreeF_def] at hx
  rcases hx with hxD | ⟨⟨hx1, hx2⟩, _⟩
  · have ⟨_, _⟩ := hD0T hxD; exact ⟨by omega, by omega⟩
  · exact ⟨by omega, hx2⟩

/-- Prefix preservation `stepThreeE h T c C ∩ Set.Iic T = C`. -/
theorem stepThreeE_inter_Iic {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepThreeE h T c C ∩ Set.Iic T = C := by
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hc1T := hC1T hcC
  have hH := stepThreeH_subset_Icc hh hT hc1T.1 hc1T.2
  ext x
  simp only [stepThreeE_def, Set.mem_inter_iff, Set.mem_union, Set.mem_Iic]
  exact ⟨fun ⟨hx, hxT⟩ ↦ hx.elim id fun hxH ↦ by have ⟨_, _⟩ := hH hxH; omega,
    fun hxC ↦ ⟨Or.inl hxC, (hC1T hxC).2⟩⟩

/-- Prefix preservation `stepThreeF h T c D ∩ Set.Iic T = D`. -/
theorem stepThreeF_inter_Iic {h T c : ℕ} {C D : Set ℕ} (hCD_part : C ∪ D = Set.Icc 0 T) :
    stepThreeF h T c D ∩ Set.Iic T = D := by
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  ext x
  simp only [stepThreeF_def, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_Icc,
    Set.mem_Iic]
  exact ⟨fun ⟨hx, hxT⟩ ↦ hx.elim id fun h ↦ by omega, fun hxD ↦ ⟨Or.inl hxD, (hD0T hxD).2⟩⟩

/-! ### 2. Second-stage covering and minimality theorems -/

/-- Second-stage minimality exclusion: removing `c ∈ C` excludes `stepQ h T` from
`h • (stepThreeE h T c C \ {c})`. -/
theorem stepQ_notMem_nsmul_stepThreeE_sdiff {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepQ h T ∉ h • (stepThreeE h T c C \ {c}) := by
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hc1T := hC1T hcC
  have hE_sub := stepThreeE_subset_Icc hh hT h0D hCD_part hCD_disj hcC
  have hy := stepThreeY_bounds hh hT hc1T.1 hc1T.2
  have hxc := step_xc_bounds hh hT hc1T.2
  have ⟨_, _, hM1, _, hQ18⟩ := stepM_bounds hh hT
  rw [Set.mem_nsmul_iff_fin]
  rintro ⟨f, hf, hsum⟩
  have hno_top : ∀ i, f i < stepQ h T - h + 2 := by
    intro i
    by_contra hge
    have hge' : stepQ h T - h + 2 ≤ f i := by omega
    have hsum_ge : f i + (h - 1) ≤ ∑ j : Fin h, f j := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
      have hcard : (Finset.univ.erase i).card = h - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hrest : h - 1 ≤ ∑ j ∈ Finset.univ.erase i, f j := by
        calc h - 1 = ∑ _ ∈ Finset.univ.erase i, 1 := by
              rw [Finset.sum_const, hcard, smul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ Finset.univ.erase i, f j :=
              Finset.sum_le_sum fun j _ ↦ (hE_sub (hf j).1).1
      omega
    omega
  by_cases hall : ∀ i, f i ≤ 2 * stepM h T
  · have hle : ∑ i : Fin h, f i ≤ ∑ _ : Fin h, (2 * stepM h T) :=
      Finset.sum_le_sum fun i _ ↦ hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    rw [hsum, stepQ_def] at hle
    nlinarith
  · push Not at hall
    obtain ⟨i₀, hi₀gt⟩ := hall
    have hi₀_top := hno_top i₀
    have hi₀E := (hf i₀).1
    rw [stepThreeE_def, stepThreeH_def] at hi₀E
    have hfi₀ : f i₀ = stepQ h T - (h - 2) * (2 * T) - c := by
      rcases hi₀E with hC | (((h2T | ⟨_, _⟩) | hy_eq) | ⟨_, _⟩)
      · have ⟨_, _⟩ := hC1T hC; omega
      · rw [Set.mem_singleton_iff] at h2T; omega
      · omega
      · exact hy_eq
      · omega
    have hrest : ∀ j ≠ i₀, f j ∈ C ∪ {2 * T} := by
      intro j hjne
      have hle_sum : f i₀ + f j ≤ ∑ i : Fin h, f i := by
        have hmem := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
        have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hmem
        have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
        omega
      have hfj_lt : f j ≤ stepM h T - 1 := by omega
      have hfjE := (hf j).1
      rw [stepThreeE_def, stepThreeH_def] at hfjE
      rcases hfjE with hC | (((h2T | ⟨_, _⟩) | hy_eq) | ⟨_, _⟩)
      · exact Or.inl hC
      · exact Or.inr h2T
      · omega
      · rw [hy_eq] at hfj_lt; omega
      · omega
    obtain ⟨j, _, hfjc, _⟩ :=
      pivot_sum_eq_elim hh hT hc1T.1 hc1T.2 (fun x hx ↦ ⟨(hC1T hx).1.trans' (Nat.zero_le _),
        (hC1T hx).2⟩) f i₀ hfi₀ hrest hsum
    exact (hf j).2 (Set.mem_singleton_iff.mpr hfjc)

private lemma stepThree_mid_bounds {h T U : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hTU : T + 2 = 2 * U) :
    (h - 2) * (2 * T) + 2 * U = stepM h T + 1 ∧
      stepM h T + h - 2 ≤ (h - 2) * (2 * T) + 2 * T ∧
      stepM h T - 1 ≤ (h + (h - 2)) * T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hm3 : m + 3 - 2 = m + 1 := by omega
  have hm23 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
  have ⟨hT900, hlt, _, _, _⟩ := stepM_bounds hh hT
  have hM_eq : stepM (m + 3) T = (2 * m + 3) * T + 1 := by rw [stepM_def, hm23]
  have hL : (m + 3 - 2) * (2 * T) + 2 * U = stepM (m + 3) T + 1 := by
    rw [hm3, hM_eq]; linarith
  have hR : stepM (m + 3) T + (m + 3) - 2 ≤ (m + 3 - 2) * (2 * T) + 2 * T := by
    rw [hm3, hM_eq]
    have h1 : (2 * m + 3) * T + 1 + (m + 3) - 2 = (2 * m + 3) * T + m + 2 := by omega
    have h2 : (m + 1) * (2 * T) + 2 * T = (2 * m + 3) * T + T := by ring
    omega
  have htop : stepM (m + 3) T - 1 ≤ (m + 3 + (m + 3 - 2)) * T := by
    rw [hm3, hM_eq]
    have h1 : (2 * m + 3) * T + 1 - 1 = (2 * m + 3) * T := by omega
    have h2 : (m + 3 + (m + 1)) * T = (2 * m + 3) * T + T := by ring
    omega
  exact ⟨hL, hR, htop⟩

private lemma stepThree_E_cover {h T U c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hTU : T + 2 = 2 * U) {C D : Set ℕ} (h0D : 0 ∈ D) (h1C : 1 ∈ C)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) (hUC : Set.Icc U T ⊆ C)
    (hcC : c ∈ C) :
    Set.Icc (T + 1) (stepQ h T) ⊆ h • stepThreeE h T c C := by
  have ⟨hT900, hlt, hM1, hM2, hQ18⟩ := stepM_bounds hh hT
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hc1T := hC1T hcC
  have hxc := step_xc_bounds hh hT hc1T.2
  have ⟨hmidL, hmidR, htop_le⟩ := stepThree_mid_bounds hh hT hTU
  have hCE := C_subset_stepThreeE h T c C
  set E := stepThreeE h T c C
  have h1E : 1 ∈ E := hCE h1C
  have hTE : T ∈ E := hCE (hUC ⟨by omega, le_rfl⟩)
  have hLE : 2 * T ∈ E := Or.inr (Or.inl (Or.inl (Or.inl rfl)))
  have hyE : stepThreeY h T c ∈ E := Or.inr (Or.inl (Or.inr rfl))
  have hcE : c ∈ E := hCE hcC
  have hUE : Set.Icc U T ⊆ E := hUC.trans hCE
  have hME : Set.Icc (stepM h T) (2 * stepM h T) ⊆ E :=
    fun _ hx ↦ Or.inr (Or.inl (Or.inl (Or.inr hx)))
  have hlow_r : ∀ r, r ≤ h - 2 →
      Set.Icc (2 * r * T + U + (h - r) - 1) ((h + r) * T) ⊆ h • E := by
    intro r hr
    have hcov := Set.Icc_add_mul_subset_nsmul (S := E) (p := 1) (u := U) (v := T) (m := h - r)
      (by omega) h1E hUE (by omega) (by omega)
    have hsh := const_mul_add_Icc_subset_nsmul (S := E) (h := h) (r := r) (m := h - r)
      (p := 2 * T) (by omega) hLE hcov
    have hrT : r * (2 * T) = 2 * r * T := by ring
    have hL_eq : r * (2 * T) + (U + (h - r - 1) * 1) = 2 * r * T + U + (h - r) - 1 := by
      rw [hrT]; omega
    have hR_eq : r * (2 * T) + (h - r) * T = (h + r) * T := by
      zify [show r ≤ h by omega]; ring
    rwa [hL_eq, hR_eq] at hsh
  have hlow_union : ∀ r, r ≤ h - 2 → Set.Icc (U + h - 1) ((h + r) * T) ⊆ h • E := by
    intro r
    induction r with
    | zero => intro hr; simpa using hlow_r 0 hr
    | succ r ih =>
      intro hr z hz
      by_cases hz_prev : z ≤ (h + r) * T
      · exact ih (by omega) ⟨hz.1, hz_prev⟩
      · refine hlow_r (r + 1) hr ⟨?_, hz.2⟩
        have hr3 : r + 3 ≤ h := by omega
        have hgap1 : 2 * (r + 1) * T + U + (h - (r + 1)) - 1 ≤ 2 * (r + 1) * T + U + h := by
          omega
        have hgap2 : 2 * (r + 1) * T + U + h ≤ (h + r) * T + 1 := by
          zify [hr3]; nlinarith
        omega
  have hlow : Set.Icc (T + 1) (stepM h T - 1) ⊆ h • E := by
    have htop := hlow_union (h - 2) le_rfl
    have hlo_le : U + h - 1 ≤ T + 1 := by omega
    intro z ⟨hz1, hz2⟩
    exact htop ⟨hz1.trans' hlo_le, hz2.trans htop_le⟩
  have hM_mem : stepM h T ∈ h • E := by
    have hsum : T + 1 + (h - 2) * (2 * T) = stepM h T := by
      rw [stepM_def]; zify [show 2 ≤ h by omega, show 3 ≤ 2 * h by omega]; ring
    exact hsum ▸ mem_nsmul_pivot_plus_const hh hTE h1E hLE
  have hM_mid : Set.Icc (stepM h T + 1) (stepM h T + h - 2) ⊆ h • E := by
    have h2U : Set.Icc (2 * U) (2 * T) ⊆ 2 • E := by
      rw [← Set.nsmul_Icc_nat (by omega) 2]
      exact Set.nsmul_subset_nsmul_left hUE
    have hsh := const_mul_add_Icc_subset_nsmul (S := E) (h := h) (r := h - 2) (m := 2)
      (p := 2 * T) (by omega) hLE h2U
    intro z ⟨hz1, hz2⟩
    exact hsh ⟨hz1.trans' hmidL.le, hz2.trans hmidR⟩
  have h_hi : Set.Icc (stepM h T + h - 1) (stepQ h T - 1) ⊆ h • E := by
    have hcov := Set.Icc_add_mul_subset_nsmul (S := E) (p := 1) (u := stepM h T)
      (v := 2 * stepM h T) (m := h) (by omega) h1E hME (by omega) (by omega)
    intro z ⟨hz1, hz2⟩
    refine hcov ⟨by omega, ?_⟩
    have htop_eq : h * (2 * stepM h T) = stepQ h T - 1 := by
      rw [stepQ_def]
      have hmul : h * (2 * stepM h T) = 2 * h * stepM h T := by ring
      omega
    exact hz2.trans htop_eq.symm.le
  have hW_mem : stepQ h T ∈ h • E := by
    have hsum : stepThreeY h T c + c + (h - 2) * (2 * T) = stepQ h T := by
      rw [stepThreeY_def]; omega
    exact hsum ▸ mem_nsmul_pivot_plus_const hh hyE hcE hLE
  intro z ⟨hz1, hz2⟩
  by_cases c1 : z ≤ stepM h T - 1
  · exact hlow ⟨hz1, c1⟩
  · by_cases c2 : z = stepM h T
    · exact c2 ▸ hM_mem
    · by_cases c3 : z ≤ stepM h T + h - 2
      · exact hM_mid ⟨by omega, c3⟩
      · by_cases c4 : z ≤ stepQ h T - 1
        · exact h_hi ⟨by omega, c4⟩
        · have hzW : z = stepQ h T := by omega
          exact hzW ▸ hW_mem

private lemma stepThree_F_notMem_H {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hc1 : 1 ≤ c) (hcT : c ≤ T) {D : Set ℕ} :
    Set.Icc (T + 1) (2 * T - 1) ⊆ stepThreeF h T c D ∧
      Set.Icc (2 * T + 1) (stepM h T - 1) ⊆ stepThreeF h T c D ∧
      Set.Icc (2 * stepM h T + 1) (stepQ h T - h + 1) \ {stepThreeY h T c} ⊆
        stepThreeF h T c D := by
  have ⟨hT900, hlt, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have hy := stepThreeY_bounds hh hT hc1 hcT
  have hnot12 : ∀ x, (T + 1 ≤ x ∧ x ≤ 2 * T - 1) ∨ (2 * T + 1 ≤ x ∧ x ≤ stepM h T - 1) →
      x ∉ stepThreeH h T c := by
    intro x hx hxH
    rw [stepThreeH_def] at hxH
    rcases hxH with (((rfl | ⟨_, _⟩) | rfl) | ⟨_, _⟩) <;>
      rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨fun x hx ↦ Or.inr ⟨⟨hx.1, by have := hx.2; omega⟩, hnot12 x (Or.inl hx)⟩,
    fun x hx ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩, hnot12 x (Or.inr hx)⟩,
    fun x ⟨hx, hxne⟩ ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩, fun hxH ↦ ?_⟩⟩
  rw [stepThreeH_def] at hxH
  rcases hxH with (((rfl | ⟨_, _⟩) | rfl) | ⟨_, _⟩)
  · have := hx.1; omega
  · have := hx.1; omega
  · exact hxne rfl
  · have := hx.2; omega

private lemma stepThree_F_cover {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hdD : Set.Icc (10 * h) (12 * h) ⊆ D)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) (hcC : c ∈ C) :
    Set.Icc (T + 1) (stepQ h T) ⊆ h • stepThreeF h T c D := by
  have ⟨hT900, hlt, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have hc1T := step_C_subset_Icc_T h0D hCD_part hCD_disj hcC
  have hy := stepThreeY_bounds hh hT hc1T.1 hc1T.2
  have hDF := D_subset_stepThreeF h T c D
  set F := stepThreeF h T c D
  have h0F : 0 ∈ F := hDF h0D
  have hdF : Set.Icc (10 * h) (12 * h) ⊆ F := hdD.trans hDF
  obtain ⟨hF1, hF2, hF3⟩ := stepThree_F_notMem_H (D := D) hh hT hc1T.1 hc1T.2
  have h2T_mem : 2 * T ∈ h • F := by
    have hLdF : 2 * T - 10 * h ∈ F := hF1 ⟨by omega, by omega⟩
    have h10F : 10 * h ∈ F := hdF ⟨le_rfl, by omega⟩
    have hsum : (2 * T - 10 * h) + 10 * h + (h - 2) * 0 = 2 * T := by omega
    exact hsum ▸ mem_nsmul_pivot_plus_const hh hLdF h10F h0F
  have hM_cov : Set.Icc (stepM h T) (2 * stepM h T) ⊆ h • F := by
    by_cases hh4 : 4 ≤ h
    · have hM_ge : 4 * T + 2 ≤ stepM h T := by
        rw [stepM_def]; zify [show 3 ≤ 2 * h by omega]; nlinarith
      have h2J : Set.Icc (4 * T + 2) (2 * stepM h T - 2) ⊆ h • F := by
        have hsub := nsmul_Icc_add_zero_subset_nsmul (S := F) (h := h) (s := 2)
          (a := 2 * T + 1) (b := stepM h T - 1) (by omega) (by omega) h0F hF2
        intro z ⟨hz1, hz2⟩
        exact hsub ⟨by omega, by omega⟩
      have h3J : Set.Icc (6 * T + 3) (3 * stepM h T - 3) ⊆ h • F := by
        have hsub := nsmul_Icc_add_zero_subset_nsmul (S := F) (h := h) (s := 3)
          (a := 2 * T + 1) (b := stepM h T - 1) (by omega) (by omega) h0F hF2
        intro z ⟨hz1, hz2⟩
        exact hsub ⟨by omega, by omega⟩
      intro z ⟨hz1, hz2⟩
      by_cases hz2' : z ≤ 2 * stepM h T - 2
      · exact h2J ⟨by omega, hz2'⟩
      · exact h3J ⟨by omega, by omega⟩
    · have hh3 : h = 3 := by omega
      subst hh3
      have hM_eq : stepM 3 T = 3 * T + 1 := by rw [stepM_def]
      have hM_sub : stepM 3 T - 1 = 3 * T := by rw [hM_eq]; omega
      have hF2' : Set.Icc (2 * T + 1) (3 * T) ⊆ F := hM_sub ▸ hF2
      have h2J : Set.Icc (4 * T + 2) (6 * T) ⊆ 3 • F := by
        have hsub := nsmul_Icc_add_zero_subset_nsmul (S := F) (h := 3) (s := 2)
          (a := 2 * T + 1) (b := 3 * T) (by omega) (by omega) h0F hF2'
        intro z ⟨hz1, hz2⟩
        exact hsub ⟨by omega, by omega⟩
      have h12J : Set.Icc (3 * T + 2) (5 * T - 1) ⊆ 3 • F := by
        have hsub := Icc_add_Icc_add_const_subset_nsmul (S := F) (h := 3) (r := 1) (p := 0)
          (by omega) h0F (by omega) (by omega) hF1 hF2'
        intro z ⟨hz1, hz2⟩
        exact hsub ⟨by omega, by omega⟩
      have h30F : 30 ∈ F := hdF ⟨by omega, by omega⟩
      have h31F : 31 ∈ F := hdF ⟨by omega, by omega⟩
      have h32F : 32 ∈ F := hdF ⟨by omega, by omega⟩
      have h3TF : 3 * T ∈ F := hF2' ⟨by omega, le_rfl⟩
      have h3T30 : 3 * T - 30 ∈ F := hF2' ⟨by omega, by omega⟩
      intro z ⟨hz1, hz2⟩
      rw [hM_eq] at hz1 hz2
      by_cases hzM : z = 3 * T + 1
      · have hsum : (3 * T - 29) + 30 + (3 - 2) * 0 = 3 * T + 1 := by omega
        exact hzM ▸ hsum ▸ mem_nsmul_pivot_plus_const le_rfl (hF2' ⟨by omega, by omega⟩) h30F h0F
      · by_cases hzmid : z ≤ 6 * T
        · by_cases hz5 : z ≤ 5 * T - 1
          · exact h12J ⟨by omega, hz5⟩
          · exact h2J ⟨by omega, hzmid⟩
        · by_cases hz61 : z = 6 * T + 1
          · have hsum : 3 * T + (3 * T - 30) + (3 - 2) * 31 = 6 * T + 1 := by omega
            exact hz61 ▸ hsum ▸ mem_nsmul_pivot_plus_const le_rfl h3TF h3T30 h31F
          · have hz62 : z = 6 * T + 2 := by omega
            have hsum : 3 * T + (3 * T - 30) + (3 - 2) * 32 = 6 * T + 2 := by omega
            exact hz62 ▸ hsum ▸ mem_nsmul_pivot_plus_const le_rfl h3TF h3T30 h32F
  have hy_cov : stepThreeY h T c ∈ h • F := by
    have hyd : 2 * stepM h T + 1 ≤ stepThreeY h T c - 10 * h := by omega
    have hybF : stepThreeY h T c - 10 * h ∈ F :=
      hF3 ⟨⟨hyd, by omega⟩, by simp only [Set.mem_singleton_iff]; omega⟩
    have hsum : (stepThreeY h T c - 10 * h) + 10 * h + (h - 2) * 0 = stepThreeY h T c := by omega
    exact hsum ▸ mem_nsmul_pivot_plus_const hh hybF (hdF ⟨le_rfl, by omega⟩) h0F
  have htop_cov : Set.Icc (stepQ h T - h + 2) (stepQ h T) ⊆ h • F := by
    intro z ⟨hz1, hz2⟩
    let b := if z - 10 * h = stepThreeY h T c then 10 * h + 1 else 10 * h
    have hbD : b ∈ F := hdF ⟨by dsimp [b]; split_ifs <;> omega, by dsimp [b]; split_ifs <;> omega⟩
    have hzb_lo : 2 * stepM h T + 1 ≤ z - b := by
      have hMQ : h ≤ stepQ h T := by omega
      have hzb1 : 2 * stepM h T + 1 + (10 * h + 1) ≤ stepQ h T - h + 2 := by
        rw [stepQ_def]
        zify [show h ≤ 2 * h * stepM h T + 1 by nlinarith]
        nlinarith
      have hzb2 : 2 * stepM h T + 1 + (10 * h + 1) ≤ z := hzb1.trans hz1
      dsimp [b] at *; split_ifs <;> omega
    have hzb_hi : z - b ≤ stepQ h T - h + 1 := by
      dsimp [b]; split_ifs <;> omega
    have hzb_ne : z - b ≠ stepThreeY h T c := by
      dsimp [b]
      split_ifs with hif
      · omega
      · exact hif
    have hzbF : z - b ∈ F := hF3 ⟨⟨hzb_lo, hzb_hi⟩, hzb_ne⟩
    have hsum : (z - b) + b + (h - 2) * 0 = z := by
      have : b ≤ z := by dsimp [b]; split_ifs <;> omega
      omega
    exact hsum ▸ mem_nsmul_pivot_plus_const hh hzbF hbD h0F
  intro z hz
  by_cases hzH : z ∈ stepThreeH h T c
  · rw [stepThreeH_def] at hzH
    rcases hzH with (((rfl | hM) | rfl) | htop)
    · exact h2T_mem
    · exact hM_cov hM
    · exact hy_cov
    · exact htop_cov htop
  · have hzF : z ∈ F := Or.inr ⟨hz, hzH⟩
    have hsing : Set.Icc z z ⊆ F := fun y hy ↦ by
      rw [Set.mem_Icc] at hy
      obtain rfl : y = z := by omega
      exact hzF
    exact Icc_subset_nsmul_of_subset_of_zero (by omega) h0F hsing (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

/-- Second-stage sumset covering:
`[T + 1, stepQ h T] ⊆ h • stepThreeE h T c C ∩ h • stepThreeF h T c D`. -/
theorem Icc_subset_nsmul_stepThreeE_inter_stepThreeF {h T U c : ℕ} (hh : 3 ≤ h)
    (hT : 100 * h ^ 2 ≤ T) (hTU : T + 2 = 2 * U) {C D : Set ℕ} (h0D : 0 ∈ D) (h1C : 1 ∈ C)
    (hdD : Set.Icc (10 * h) (12 * h) ⊆ D) (hCD_part : C ∪ D = Set.Icc 0 T)
    (hCD_disj : Disjoint C D) (hUC : Set.Icc U T ⊆ C) (hcC : c ∈ C) :
    Set.Icc (T + 1) (stepQ h T) ⊆
      h • stepThreeE h T c C ∩ h • stepThreeF h T c D := fun _ hz ↦
  ⟨stepThree_E_cover hh hT hTU h0D h1C hCD_part hCD_disj hUC hcC hz,
    stepThree_F_cover hh hT h0D hdD hCD_part hCD_disj hcC hz⟩

/-! ### 3. Second doubling extension and `h = 3` non-vacuity check -/

/-- Transition boundary `2 * stepQ h T + 2` for the second doubling extension. -/
def stepFiveR (h T : ℕ) : ℕ := 2 * stepQ h T + 2

/-- Definitional unfolding of `Set.stepFiveR`. -/
theorem stepFiveR_def (h T : ℕ) : stepFiveR h T = 2 * stepQ h T + 2 := rfl

/-- Second doubling basis extension `stepThreeE h T c C ∪ [stepQ h T + 1, stepFiveR h T]`. -/
def stepFiveX (h T c : ℕ) (C : Set ℕ) : Set ℕ :=
  stepThreeE h T c C ∪ Set.Icc (stepQ h T + 1) (stepFiveR h T)

/-- Definitional unfolding of `Set.stepFiveX`. -/
theorem stepFiveX_def (h T c : ℕ) (C : Set ℕ) :
    stepFiveX h T c C = stepThreeE h T c C ∪ Set.Icc (stepQ h T + 1) (stepFiveR h T) := rfl

/-- Second doubling nonbasis extension
`stepThreeF h T c D ∪ [stepFiveR h T + 1, 2 * stepFiveR h T + 1]`. -/
def stepFiveY (h T c : ℕ) (D : Set ℕ) : Set ℕ :=
  stepThreeF h T c D ∪ Set.Icc (stepFiveR h T + 1) (2 * stepFiveR h T + 1)

/-- Definitional unfolding of `Set.stepFiveY`. -/
theorem stepFiveY_def (h T c : ℕ) (D : Set ℕ) :
    stepFiveY h T c D =
      stepThreeF h T c D ∪ Set.Icc (stepFiveR h T + 1) (2 * stepFiveR h T + 1) := rfl

/-- `stepThreeE h T c C ⊆ stepFiveX h T c C`. -/
theorem stepThreeE_subset_stepFiveX (h T c : ℕ) (C : Set ℕ) :
    stepThreeE h T c C ⊆ stepFiveX h T c C := fun _ hx ↦ Or.inl hx

/-- `stepThreeF h T c D ⊆ stepFiveY h T c D`. -/
theorem stepThreeF_subset_stepFiveY (h T c : ℕ) (D : Set ℕ) :
    stepThreeF h T c D ⊆ stepFiveY h T c D := fun _ hx ↦ Or.inl hx

/-- `[stepFiveR h T + 1, 2 * stepFiveR h T + 1] ⊆ stepFiveY h T c D`. -/
theorem Icc_subset_stepFiveY (h T c : ℕ) (D : Set ℕ) :
    Set.Icc (stepFiveR h T + 1) (2 * stepFiveR h T + 1) ⊆ stepFiveY h T c D :=
  fun _ hx ↦ Or.inr hx

/-- `stepFiveX` and `stepFiveY` partition `[0, 2R + 1]`. -/
theorem stepFiveX_union_stepFiveY {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepFiveX h T c C ∪ stepFiveY h T c D = Set.Icc 0 (2 * stepFiveR h T + 1) := by
  have hpartEF := stepThreeE_union_stepThreeF hh hT h0D hCD_part hCD_disj hcC
  have hE := stepThreeE_subset_Icc hh hT h0D hCD_part hCD_disj hcC
  have hF := stepThreeF_subset_Icc hh hT hCD_part (c := c)
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  ext x
  simp only [stepFiveX_def, stepFiveY_def, stepFiveR_def, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ((hxE | ⟨_, _⟩) | (hxF | ⟨_, _⟩))
    · have ⟨_, _⟩ := hE hxE; omega
    · omega
    · have ⟨_, _⟩ := hF hxF; omega
    · omega
  · rintro ⟨_, hx2R⟩
    by_cases hxW : x ≤ stepQ h T
    · have hEF : x ∈ stepThreeE h T c C ∪ stepThreeF h T c D := by
        rw [hpartEF]; exact ⟨by omega, hxW⟩
      rcases hEF with hxE | hxF
      · exact Or.inl (Or.inl hxE)
      · exact Or.inr (Or.inl hxF)
    · by_cases hxR : x ≤ 2 * stepQ h T + 2
      · exact Or.inl (Or.inr ⟨by omega, hxR⟩)
      · exact Or.inr (Or.inr ⟨by omega, hx2R⟩)

/-- `stepFiveX` and `stepFiveY` are disjoint. -/
theorem disjoint_stepFiveX_stepFiveY {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    Disjoint (stepFiveX h T c C) (stepFiveY h T c D) := by
  have hdisjEF := disjoint_stepThreeE_stepThreeF hh hT h0D hCD_part hCD_disj hcC
  have hE := stepThreeE_subset_Icc hh hT h0D hCD_part hCD_disj hcC
  have hF := stepThreeF_subset_Icc hh hT hCD_part (c := c)
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  rw [Set.disjoint_left]
  intro x hxX hxY
  rw [stepFiveX_def] at hxX
  rw [stepFiveY_def] at hxY
  rcases hxX with hxE | ⟨_, hx2⟩
  · rcases hxY with hxF | ⟨hy1, _⟩
    · exact Set.disjoint_left.mp hdisjEF hxE hxF
    · have ⟨_, _⟩ := hE hxE; rw [stepFiveR_def] at hy1; omega
  · rcases hxY with hxF | ⟨hy1, _⟩
    · have ⟨_, _⟩ := hF hxF; omega
    · rw [stepFiveR_def] at hx2 hy1; omega

/-- Prefix preservation `stepFiveX h T c C ∩ Set.Iic (stepQ h T) = stepThreeE h T c C`. -/
theorem stepFiveX_inter_Iic {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepFiveX h T c C ∩ Set.Iic (stepQ h T) = stepThreeE h T c C := by
  have hE := stepThreeE_subset_Icc hh hT h0D hCD_part hCD_disj hcC
  ext x
  simp only [stepFiveX_def, Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, Set.mem_Iic]
  exact ⟨fun ⟨hx, hxW⟩ ↦ hx.elim id fun h ↦ by omega, fun hxE ↦ ⟨Or.inl hxE, (hE hxE).2⟩⟩

/-- Prefix preservation `stepFiveY h T c D ∩ Set.Iic T = D`. -/
theorem stepFiveY_inter_Iic {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (hCD_part : C ∪ D = Set.Icc 0 T) :
    stepFiveY h T c D ∩ Set.Iic T = D := by
  have hQ := stepQ_gt hh hT
  have hF_int := stepThreeF_inter_Iic (h := h) (c := c) (C := C) hCD_part
  ext x
  simp only [stepFiveY_def, stepFiveR_def, Set.mem_inter_iff, Set.mem_union, Set.mem_Icc,
    Set.mem_Iic]
  constructor
  · rintro ⟨hxF | ⟨hx1, _⟩, hxT⟩
    · rw [← hF_int]; exact ⟨hxF, hxT⟩
    · omega
  · intro hxD
    rw [← hF_int] at hxD
    exact ⟨Or.inl hxD.1, hxD.2⟩

private lemma stepFive_X_cover {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C : Set ℕ} (h1C : 1 ∈ C) :
    Set.Icc (stepQ h T + 1) (2 * stepFiveR h T + h) ⊆ h • stepFiveX h T c C := by
  have ⟨hT900, hlt, _, _, hQ18⟩ := stepM_bounds hh hT
  have hR_eq : stepFiveR h T = 2 * stepQ h T + 2 := stepFiveR_def h T
  have hEX := stepThreeE_subset_stepFiveX h T c C
  have h1X : 1 ∈ stepFiveX h T c C := hEX (Or.inl h1C)
  have htailX : Set.Icc (stepQ h T - h + 2) (stepQ h T) ⊆ stepFiveX h T c C :=
    (Icc_tail_subset_stepThreeE h T c C).trans hEX
  have hIccX : Set.Icc (stepQ h T + 1) (stepFiveR h T) ⊆ stepFiveX h T c C := fun _ hx ↦ Or.inr hx
  have h1 : Set.Icc (stepQ h T + 1) (stepQ h T + h - 1) ⊆ h • stepFiveX h T c C := by
    have hsh := const_mul_add_Icc_subset_nsmul (S := stepFiveX h T c C) (h := h) (r := h - 1)
      (m := 1) (p := 1) (by omega) h1X (by simpa [one_nsmul] using htailX)
    have hlo : (h - 1) * 1 + (stepQ h T - h + 2) ≤ stepQ h T + 1 := by omega
    have hhi : stepQ h T + h - 1 ≤ (h - 1) * 1 + stepQ h T := by omega
    intro z ⟨hz1, hz2⟩
    exact hsh ⟨hz1.trans' hlo, hz2.trans hhi⟩
  have h2 : Set.Icc (stepQ h T + h) (h * stepFiveR h T) ⊆ h • stepFiveX h T c C := by
    have hcov := Set.Icc_add_mul_subset_nsmul (S := stepFiveX h T c C) (p := 1)
      (u := stepQ h T + 1) (v := stepFiveR h T) (m := h)
      (by rw [hR_eq]; omega) h1X hIccX (by rw [hR_eq]; omega) (by omega)
    intro z ⟨hz1, hz2⟩
    exact hcov ⟨by omega, hz2⟩
  have htop : 2 * stepFiveR h T + h ≤ h * stepFiveR h T := by
    have h3R : 3 * stepFiveR h T ≤ h * stepFiveR h T := Nat.mul_le_mul_right _ hh
    rw [hR_eq] at h3R ⊢
    omega
  intro z ⟨hz1, hz2⟩
  by_cases hz_low : z ≤ stepQ h T + h - 1
  · exact h1 ⟨hz1, hz_low⟩
  · exact h2 ⟨by omega, hz2.trans htop⟩

/-- Second doubling sumset covering:
`[stepQ h T + 1, 2 * stepFiveR h T + 1] ⊆ h • stepFiveX h T c C ∩ h • stepFiveY h T c D`. -/
theorem Icc_subset_nsmul_stepFiveX_inter_stepFiveY {h T c : ℕ} (hh : 3 ≤ h)
    (hT : 100 * h ^ 2 ≤ T) {C D : Set ℕ} (h0D : 0 ∈ D) (h1C : 1 ∈ C)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) (hcC : c ∈ C) :
    Set.Icc (stepQ h T + 1) (2 * stepFiveR h T + 1) ⊆
      h • stepFiveX h T c C ∩ h • stepFiveY h T c D := by
  have ⟨hT900, hlt, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have hc1T := step_C_subset_Icc_T h0D hCD_part hCD_disj hcC
  have hy := stepThreeY_bounds hh hT hc1T.1 hc1T.2
  have hX := stepFive_X_cover (c := c) (C := C) hh hT h1C
  have hR_eq : stepFiveR h T = 2 * stepQ h T + 2 := stepFiveR_def h T
  have hKY : Set.Icc (2 * stepM h T + 1) (stepThreeY h T c - 1) ⊆ stepFiveY h T c D :=
    (Icc_mid_subset_stepThreeF hh hT hc1T.1 hc1T.2 D).trans (stepThreeF_subset_stepFiveY h T c D)
  have h0Y : 0 ∈ stepFiveY h T c D := Or.inl (Or.inl h0D)
  have hY1 : Set.Icc (stepQ h T + 1) (stepFiveR h T) ⊆ h • stepFiveY h T c D := by
    have hy_sub := hy.2.2.2.2
    have h4M : 4 * stepM h T + 1 ≤ (2 * h - 1) * stepM h T := by
      zify [show 1 ≤ 2 * h by omega]; nlinarith
    have hcov := Set.Icc_subset_nsmul_of_zero_mem (S := stepFiveY h T c D)
      (u := 2 * stepM h T + 1) (v := stepThreeY h T c - 1) (m := h)
      (by omega) h0Y hKY (by omega) (by omega)
    have htop : stepFiveR h T ≤ h * (stepThreeY h T c - 1) := by
      rw [hR_eq, stepQ_def]
      zify [show 1 ≤ 2 * h by omega] at hy_sub ⊢
      nlinarith
    intro z ⟨hz1, hz2⟩
    exact hcov ⟨by omega, hz2.trans htop⟩
  have hY2 : Set.Icc (stepFiveR h T + 1) (2 * stepFiveR h T + 1) ⊆ h • stepFiveY h T c D :=
    Icc_subset_nsmul_of_subset_of_zero (by omega) h0Y (Icc_subset_stepFiveY h T c D)
  intro z ⟨hz1, hz2⟩
  refine ⟨hX ⟨hz1, by omega⟩, ?_⟩
  by_cases hzR : z ≤ stepFiveR h T
  · exact hY1 ⟨hz1, hzR⟩
  · exact hY2 ⟨by omega, hz2⟩

/-- Seed interval covering for the next stage:
`[2 * stepFiveR h T + 2, 2 * stepFiveR h T + h] ⊆ h • stepFiveX h T c C`. -/
theorem Icc_add_two_subset_nsmul_stepFiveX {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C : Set ℕ} (h1C : 1 ∈ C) :
    Set.Icc (2 * stepFiveR h T + 2) (2 * stepFiveR h T + h) ⊆ h • stepFiveX h T c C := by
  have hX := stepFive_X_cover (c := c) (C := C) hh hT h1C
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  intro z ⟨hz1, hz2⟩
  rw [stepFiveR_def] at hz1
  exact hX ⟨by omega, hz2⟩

private lemma sanity_h3_lem2_lem3 :
    let C₁ : Set ℕ := {1, 2, 3, 4} ∪ Set.Icc 901 1802
    let D₁ : Set ℕ := {0} ∪ Set.Icc 5 900 ∪ Set.Icc 1803 3605
    (100 * 3 ^ 2 ≤ 3605 ∧ 2 * 1803 ≤ 3605 + 1 ∧ 0 ∈ D₁ ∧ 1 ∈ C₁ ∧ 2 ∈ C₁ ∧
      C₁ ∪ D₁ = Set.Icc 0 3605 ∧ Disjoint C₁ D₁ ∧ Set.Icc 1803 3605 ⊆ D₁ ∧
      Set.Icc (3605 + 1) (3605 + 3 - 1) ⊆ 3 • C₁) ∧
    (100 * 3 ^ 2 ≤ stepFourR 3 3605 * 2 ∧
      stepFourR 3 3605 * 2 + 2 = 2 * (stepFourR 3 3605 + 1)) := by
  intro C₁ D₁
  have hpart : C₁ ∪ D₁ = Set.Icc 0 3605 := by
    ext x
    simp only [C₁, D₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  have hdisj : Disjoint C₁ D₁ := by
    rw [Set.disjoint_left]
    intro x hxC hxD
    simp only [C₁, D₁, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hxC hxD
    omega
  have hcov : Set.Icc (3605 + 1) (3605 + 3 - 1) ⊆ 3 • C₁ := by
    have h1C : 1 ∈ C₁ := Or.inl (Or.inl rfl)
    have hIcc : Set.Icc 901 1802 ⊆ C₁ := fun _ hx ↦ Or.inr hx
    have hsm := Set.Icc_add_mul_subset_nsmul (S := C₁) (p := 1) (u := 901) (v := 1802) (m := 3)
      (by omega) h1C hIcc (by omega) (by omega)
    intro z ⟨hz1, hz2⟩
    exact hsm ⟨by omega, by omega⟩
  refine ⟨⟨by omega, by omega, Or.inl (Or.inl rfl), Or.inl (Or.inl rfl),
    Or.inl (Or.inr (Or.inl rfl)), hpart, hdisj, fun _ hx ↦ Or.inr hx, hcov⟩, ⟨?_, rfl⟩⟩
  have hQ := (stepM_bounds (h := 3) (T := 3605) (by omega) (by omega)).2.2.2.2
  rw [stepFourR_def]
  omega

end Papers.arxiv_2609_07361
