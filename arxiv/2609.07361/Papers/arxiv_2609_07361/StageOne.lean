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

public import PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic
public import PaperLib.Combinatorics.Additive.AsymptoticBasis.OrderTwo

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Stage Extension Lemmas (Lemmas 2.2 and 2.4)

This module formalizes the first-stage extension step from Section 2 (Lemmas 2.2 and 2.4, and
equations `(2.1)`–`(2.4)` and `(2.7)`) of Shi-Qiang Chen's preprint *"On a problem of Nathanson
related to minimal asymptotic bases and maximal asymptotic nonbases"* (`arXiv:2609.07361v1`),
together with shared step-parameter and sumset helpers used by the second stage.

## Main declarations

* `Papers.arxiv_2609_07361.stepM`, `Papers.arxiv_2609_07361.stepQ`,
  `Papers.arxiv_2609_07361.stepTwoG`, `Papers.arxiv_2609_07361.stepTwoE`,
  `Papers.arxiv_2609_07361.stepTwoF`: first-stage partition constructions on `[0, Q]` for order
  `h ≥ 3`, with `_def`, partition, disjointness, and prefix-truncation APIs.
* `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepTwoE`,
  `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepTwoF`,
  `Papers.arxiv_2609_07361.stepQ_notMem_nsmul_stepTwoF`,
  `Papers.arxiv_2609_07361.stepQ_mem_nsmul_insert_stepTwoF`: Lemma 2.2 covering, nonbasis
  exclusion at `Q`, and maximality recovery for `c ∈ C`.
* `Papers.arxiv_2609_07361.stepFourR`, `Papers.arxiv_2609_07361.stepFourX`,
  `Papers.arxiv_2609_07361.stepFourY`,
  `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepFourX_inter_stepFourY`: Lemma 2.4 doubling step on
  `[Q + 1, 2R]`.

## Source correspondence

Corresponds to Lemmas 2.2 and 2.4 of Section 2 in `Chen20260907.tex`
(`arXiv:2609.07361v1`):

* Lemma 2.1: `Set.Icc_add_mul_subset_nsmul`, `Set.Icc_subset_nsmul_of_zero_mem` (imported from
  `PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic`, generalizing `p < u` to `u ≤ v`).
* Lemma 2.2, `(2.1)`–`(2.4)`: `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepTwoE`,
  `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepTwoF`,
  `Papers.arxiv_2609_07361.stepQ_notMem_nsmul_stepTwoF`,
  `Papers.arxiv_2609_07361.stepQ_mem_nsmul_insert_stepTwoF` (generalizing away redundant `0 < T`,
  `0 < U`).
* Lemma 2.4, `(2.7)`: `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepFourX_inter_stepFourY`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_07361

/-! ### 1. Arithmetic, sumset, and pivot-elimination helpers -/

/-- Shifting a covered `m • S` interval `[a, b]` by `r` copies of `p ∈ S` (`r + m = h`). -/
theorem const_mul_add_Icc_subset_nsmul {S : Set ℕ} {h r m p a b : ℕ} (hrm : r + m = h)
    (hp : p ∈ S) (hIcc : Set.Icc a b ⊆ m • S) :
    Set.Icc (r * p + a) (r * p + b) ⊆ h • S := by
  intro z ⟨hz1, hz2⟩
  rw [← hrm, add_nsmul, Set.mem_add]
  refine ⟨r * p, ?_, z - r * p, hIcc ⟨by omega, by omega⟩, by omega⟩
  have hsin : r * p ∈ r • ({p} : Set ℕ) := by
    rw [Set.nsmul_singleton, smul_eq_mul]
    exact Set.mem_singleton (r * p)
  exact Set.nsmul_subset_nsmul_left (Set.singleton_subset_iff.mpr hp) hsin

/-- Embedding a single interval `Set.Icc a b ⊆ S` into `h • S` using `0 ∈ S` when `1 ≤ h`. -/
theorem Icc_subset_nsmul_of_subset_of_zero {S : Set ℕ} {h a b : ℕ} (hh : 1 ≤ h)
    (h0 : 0 ∈ S) (hIcc : Set.Icc a b ⊆ S) : Set.Icc a b ⊆ h • S := by
  have hsub : Set.Icc (0 + a) (0 + b) ⊆ h • S := by
    have hr : (h - 1) * 0 = 0 := Nat.mul_zero _
    simpa [hr] using const_mul_add_Icc_subset_nsmul (S := S) (h := h) (r := h - 1) (m := 1)
      (p := 0) (by omega) h0 (by simpa [one_nsmul] using hIcc)
  simpa using hsub

/-- Covering `[r * p + a + c, r * p + b + d]` inside `h • S` from two subintervals in `S` and
`p ∈ S` (`2 + r = h`). -/
theorem Icc_add_Icc_add_const_subset_nsmul {S : Set ℕ} {h r p a b c d : ℕ}
    (hr : 2 + r = h) (hp : p ∈ S) (hab : a ≤ b) (hcd : c ≤ d)
    (h1 : Set.Icc a b ⊆ S) (h2 : Set.Icc c d ⊆ S) :
    Set.Icc (r * p + (a + c)) (r * p + (b + d)) ⊆ h • S := by
  have h2S : Set.Icc (a + c) (b + d) ⊆ 2 • S := by
    rw [← Set.Icc_add_Icc_nat hab hcd, two_nsmul]
    exact Set.add_subset_add h1 h2
  exact const_mul_add_Icc_subset_nsmul (by omega) hp h2S

/-- Embedding `s`-fold scaled intervals `[s * a, s * b]` into `h • S` via `0 ∈ S` (`s ≤ h`). -/
theorem nsmul_Icc_add_zero_subset_nsmul {S : Set ℕ} {h s a b : ℕ} (hs : s ≤ h)
    (hab : a ≤ b) (h0 : 0 ∈ S) (hIcc : Set.Icc a b ⊆ S) :
    Set.Icc (s * a) (s * b) ⊆ h • S := by
  have h0sub : (h - s) * 0 = 0 := Nat.mul_zero _
  have hs_sub : Set.Icc (s * a) (s * b) ⊆ s • S := by
    rw [← Set.nsmul_Icc_nat hab s]
    exact Set.nsmul_subset_nsmul_left hIcc
  simpa [h0sub] using const_mul_add_Icc_subset_nsmul (S := S) (h := h) (r := h - s) (m := s)
    (p := 0) (by omega) h0 hs_sub

/-- Witnessing `x + c + (h - 2) * p ∈ h • S` when `3 ≤ h` and `x, c, p ∈ S`. -/
theorem mem_nsmul_pivot_plus_const {S : Set ℕ} {h x c p : ℕ} (hh : 3 ≤ h)
    (hx : x ∈ S) (hc : c ∈ S) (hp : p ∈ S) :
    x + c + (h - 2) * p ∈ h • S := by
  let g : Fin h → ℕ := fun i ↦ if i.val = 0 then x else if i.val = 1 then c else p
  refine Set.mem_nsmul_iff_fin.mpr ⟨g, fun i ↦ ?_, ?_⟩
  · dsimp only [g]; split_ifs <;> assumption
  · let i₀ : Fin h := ⟨0, by omega⟩
    let i₁ : Fin h := ⟨1, by omega⟩
    have hne : i₁ ≠ i₀ := Fin.ne_of_val_ne Nat.one_ne_zero
    have hmem₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
    have hsum : ∑ i : Fin h, g i =
        g i₀ + (g i₁ + ∑ j ∈ (Finset.univ.erase i₀).erase i₁, g j) := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)]
      congr 1
      exact (Finset.add_sum_erase (Finset.univ.erase i₀) g hmem₁).symm
    have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, g j = (h - 2) * p := by
      have hcongr : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, g j =
          ∑ _ ∈ (Finset.univ.erase i₀).erase i₁, p := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj₁ : j ≠ i₁ := (Finset.mem_erase.mp hj).1
        have hj₀ : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hv₀ : j.val ≠ 0 := fun h0 ↦ hj₀ (Fin.ext h0)
        have hv₁ : j.val ≠ 1 := fun h1 ↦ hj₁ (Fin.ext h1)
        simp [g, hv₀, hv₁]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem₁,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      congr 1
    have hgi₀ : g i₀ = x := by simp [g, i₀]
    have hgi₁ : g i₁ = c := by simp [g, i₁]
    rw [hsum, hgi₀, hgi₁, hrest, add_assoc]

/-! ### 2. Shared parameters and first-stage extension constructions -/

/-- Threshold parameter `M = (2h - 3)T + 1` for the first- and second-stage extensions. -/
def stepM (h T : ℕ) : ℕ := (2 * h - 3) * T + 1

/-- Definitional unfolding of `Set.stepM`. -/
theorem stepM_def (h T : ℕ) : stepM h T = (2 * h - 3) * T + 1 := rfl

/-- Target integer `Q = 2hM + 1` for the first- and second-stage extensions. -/
def stepQ (h T : ℕ) : ℕ := 2 * h * stepM h T + 1

/-- Definitional unfolding of `Set.stepQ`. -/
theorem stepQ_def (h T : ℕ) : stepQ h T = 2 * h * stepM h T + 1 := rfl

/-- Separating subset `{2T} ∪ [M, 2M] ∪ {Q - (h - 2)(2T) - c : c ∈ C}` inserted into the
nonbasis part in the first-stage extension. -/
def stepTwoG (h T : ℕ) (C : Set ℕ) : Set ℕ :=
  {2 * T} ∪ Set.Icc (stepM h T) (2 * stepM h T) ∪
    {x | ∃ c ∈ C, x = stepQ h T - (h - 2) * (2 * T) - c}

/-- Definitional unfolding of `Set.stepTwoG`. -/
theorem stepTwoG_def (h T : ℕ) (C : Set ℕ) :
    stepTwoG h T C = {2 * T} ∪ Set.Icc (stepM h T) (2 * stepM h T) ∪
      {x | ∃ c ∈ C, x = stepQ h T - (h - 2) * (2 * T) - c} := rfl

/-- First-stage extended basis part `C ∪ ([T + 1, Q] \ stepTwoG h T C)`. -/
def stepTwoE (h T : ℕ) (C : Set ℕ) : Set ℕ :=
  C ∪ (Set.Icc (T + 1) (stepQ h T) \ stepTwoG h T C)

/-- Definitional unfolding of `Set.stepTwoE`. -/
theorem stepTwoE_def (h T : ℕ) (C : Set ℕ) :
    stepTwoE h T C = C ∪ (Set.Icc (T + 1) (stepQ h T) \ stepTwoG h T C) := rfl

/-- First-stage extended nonbasis part `D ∪ stepTwoG h T C`. -/
def stepTwoF (h T : ℕ) (C D : Set ℕ) : Set ℕ := D ∪ stepTwoG h T C

/-- Definitional unfolding of `Set.stepTwoF`. -/
theorem stepTwoF_def (h T : ℕ) (C D : Set ℕ) :
    stepTwoF h T C D = D ∪ stepTwoG h T C := rfl

/-- Standing numeric lower bounds on `T`, `stepM h T`, and `stepQ h T` under `3 ≤ h` and
`100 * h^2 ≤ T`. -/
theorem stepM_bounds {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T) :
    900 ≤ T ∧ 12 * h < T ∧ 3 * T + 1 ≤ stepM h T ∧
      stepM h T + 3 * T = 2 * h * T + 1 ∧ 18 * T + 7 ≤ stepQ h T := by
  have hsq : 9 ≤ h ^ 2 := by nlinarith
  have hT900 : 900 ≤ T := by omega
  have h1 : 100 * (h * h) ≤ T := by simpa [sq] using hT
  have hlt : 12 * h < T := by nlinarith
  have h2h3 : 3 ≤ 2 * h - 3 := by omega
  have hM1 : 3 * T + 1 ≤ stepM h T := by rw [stepM_def]; nlinarith
  have hM2 : stepM h T + 3 * T = 2 * h * T + 1 := by
    rw [stepM_def]
    zify [show 3 ≤ 2 * h by omega]
    ring
  have hQ : 18 * T + 7 ≤ stepQ h T := by rw [stepQ_def]; nlinarith
  exact ⟨hT900, hlt, hM1, hM2, hQ⟩

/-- Strict monotonicity `T < stepQ h T` when `3 ≤ h` and `100 * h^2 ≤ T`. -/
theorem stepQ_gt {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T) : T < stepQ h T := by
  have ⟨hT900, _, _, _, hQ⟩ := stepM_bounds hh hT
  omega

/-- Under `0 ∈ D`, `C ∪ D = [0, T]`, `Disjoint C D`, we have `C ⊆ [1, T]`. -/
theorem step_C_subset_Icc_T {T : ℕ} {C D : Set ℕ} (h0D : 0 ∈ D)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) : C ⊆ Set.Icc 1 T := by
  intro c hc
  have hmem : c ∈ C ∪ D := Or.inl hc
  rw [hCD_part] at hmem
  refine ⟨?_, hmem.2⟩
  by_contra hc0
  have hcz : c = 0 := by omega
  subst hcz
  exact Set.disjoint_left.mp hCD_disj hc h0D

private lemma stepTwo_C_bounds {T U : ℕ} (hT1 : 1 ≤ T) (hTU : 2 * U ≤ T + 1) {C D : Set ℕ}
    (h0D : 0 ∈ D) (h1C : 1 ∈ C) (hCD_part : C ∪ D = Set.Icc 0 T)
    (hCD_disj : Disjoint C D) (hUD : Set.Icc U T ⊆ D) :
    C ⊆ Set.Icc 1 (U - 1) ∧ 2 ≤ U ∧ U ≤ T ∧ (2 ∈ C → 3 ≤ U) := by
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hU_ge : 2 ≤ U := by
    by_contra hlt
    have h1U : U ≤ 1 := by omega
    exact Set.disjoint_left.mp hCD_disj h1C (hUD ⟨h1U, hT1⟩)
  have hUT : U ≤ T := by omega
  refine ⟨fun c hc ↦ ?_, hU_ge, hUT, fun h2C ↦ ?_⟩
  · have hc1T := hC1T hc
    refine ⟨hc1T.1, ?_⟩
    by_contra hlt
    exact Set.disjoint_left.mp hCD_disj hc (hUD ⟨by omega, hc1T.2⟩)
  · by_contra hlt
    exact Set.disjoint_left.mp hCD_disj h2C (hUD ⟨by omega, by omega⟩)

/-- Exact arithmetic bounds on the pivot element `stepQ h T - (h - 2) * (2 * T) - c` for
`c ≤ T`. -/
theorem step_xc_bounds {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T) (hcT : c ≤ T) :
    (h - 2) * (2 * T) + c ≤ stepM h T - 1 ∧
      (stepQ h T - (h - 2) * (2 * T) - c) + ((h - 2) * (2 * T) + c) = stepQ h T ∧
      2 * stepM h T < stepQ h T - (h - 2) * (2 * T) - c ∧
      stepQ h T - (h - 2) * (2 * T) - c < stepQ h T ∧
      stepQ h T < 2 * (stepQ h T - (h - 2) * (2 * T) - c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hm3 : m + 3 - 2 = m + 1 := by omega
  have hm23 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
  have hT900 := (stepM_bounds hh hT).1
  have hM_eq : stepM (m + 3) T = (2 * m + 3) * T + 1 := by rw [stepM_def, hm23]
  have hM_sub : stepM (m + 3) T - 1 = (2 * m + 3) * T := by rw [hM_eq]; omega
  have hsub_le : (m + 3 - 2) * (2 * T) + c ≤ stepM (m + 3) T - 1 := by
    rw [hm3, hM_sub]; nlinarith
  have hQ_eq : stepQ (m + 3) T = 2 * (m + 3) * stepM (m + 3) T + 1 := stepQ_def _ _
  have hM_le_Q : stepM (m + 3) T ≤ stepQ (m + 3) T := by rw [hQ_eq]; nlinarith
  let x := stepQ (m + 3) T - (m + 3 - 2) * (2 * T) - c
  have hadd : x + ((m + 3 - 2) * (2 * T) + c) = stepQ (m + 3) T := by
    dsimp [x]; omega
  have hadd' : x + (m + 1) * (2 * T) + c = 2 * (m + 3) * stepM (m + 3) T + 1 := by
    rw [← hQ_eq, ← hm3]; omega
  have h1 : 2 * stepM (m + 3) T < x := by nlinarith
  have h2 : x < stepQ (m + 3) T := by rw [hQ_eq]; nlinarith
  have h3 : stepQ (m + 3) T < 2 * x := by rw [hQ_eq]; nlinarith
  exact ⟨hsub_le, hadd, h1, h2, h3⟩

/-- Eliminating the remaining `h - 1` summands in a representation of `stepQ h T` using a single
pivot `stepQ h T - (h - 2) * (2 * T) - c`. -/
theorem pivot_sum_eq_elim {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hc1 : 1 ≤ c) (hcT : c ≤ T) {X : Set ℕ}
    (hX_sub : X ⊆ Set.Icc 0 T) (f : Fin h → ℕ) (i₀ : Fin h)
    (hi₀ : f i₀ = stepQ h T - (h - 2) * (2 * T) - c)
    (hrest_mem : ∀ j ≠ i₀, f j ∈ X ∪ {2 * T})
    (hsum : ∑ i : Fin h, f i = stepQ h T) :
    ∃ j ≠ i₀, f j = c ∧ f j ∈ X := by
  let rest : Finset (Fin h) := Finset.univ.erase i₀
  have hrest_card : rest.card = h - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hxc_add := (step_xc_bounds hh hT hcT).2.1
  have hrest_sum : ∑ j ∈ rest, f j = (h - 2) * (2 * T) + c := by
    have hsplit : f i₀ + ∑ j ∈ rest, f j = stepQ h T := by
      rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
      exact hsum
    rw [hi₀] at hsplit
    omega
  let Lset : Finset (Fin h) := rest.filter fun j ↦ f j = 2 * T
  let Xset : Finset (Fin h) := rest.filter fun j ↦ f j ≠ 2 * T
  let r := Lset.card
  have hr_le : r ≤ h - 1 := by
    simpa [r, hrest_card] using Finset.card_filter_le rest (fun j ↦ f j = 2 * T)
  have hsplit_sum : ∑ j ∈ rest, f j = ∑ j ∈ Lset, f j + ∑ j ∈ Xset, f j := by
    simpa [Lset, Xset] using
      (Finset.sum_filter_add_sum_filter_not rest (fun j ↦ f j = 2 * T) f).symm
  have hLsum : ∑ j ∈ Lset, f j = r * (2 * T) := by
    calc ∑ j ∈ Lset, f j = ∑ _ ∈ Lset, (2 * T) :=
          Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
      _ = r * (2 * T) := by rw [Finset.sum_const, smul_eq_mul]
  have hXcard : Xset.card = h - 1 - r := by
    have hc := Finset.card_filter_add_card_filter_not (fun j ↦ f j = 2 * T) (s := rest)
    change r + Xset.card = rest.card at hc
    omega
  have hXmem : ∀ j ∈ Xset, f j ∈ X := fun j hj ↦ by
    have hj' := Finset.mem_filter.mp hj
    have hne : j ≠ i₀ := (Finset.mem_erase.mp hj'.1).1
    exact (hrest_mem j hne).resolve_right (by simpa using hj'.2)
  have hXub : ∑ j ∈ Xset, f j ≤ (h - 1 - r) * T := by
    calc ∑ j ∈ Xset, f j ≤ ∑ _ ∈ Xset, T :=
          Finset.sum_le_sum fun j hj ↦ (hX_sub (hXmem j hj)).2
      _ = (h - 1 - r) * T := by rw [Finset.sum_const, hXcard, smul_eq_mul]
  by_cases hr1 : r ≤ h - 3
  · exfalso
    have hcoeff : 2 * r + (h - 1 - r) ≤ 2 * (h - 2) := by omega
    have hmul : r * (2 * T) + (h - 1 - r) * T = (2 * r + (h - 1 - r)) * T := by ring
    have hmul2 : (2 * r + (h - 1 - r)) * T ≤ 2 * (h - 2) * T := Nat.mul_le_mul_right T hcoeff
    have hmul3 : 2 * (h - 2) * T = (h - 2) * (2 * T) := by ring
    omega
  · by_cases hr2 : r = h - 1
    · exfalso
      have hXempty : Xset = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hXempty, Finset.sum_empty, add_zero] at hsplit_sum
      rw [hr2] at hLsum
      have h_eq : h - 1 = (h - 2) + 1 := by omega
      rw [h_eq, add_mul, one_mul] at hLsum
      omega
    · have hr_eq : r = h - 2 := by omega
      have hX1 : Xset.card = 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hX1
      have hjX : j ∈ Xset := hj ▸ Finset.mem_singleton_self j
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hjX).1).1
      rw [hj, Finset.sum_singleton] at hsplit_sum
      rw [hr_eq] at hLsum
      exact ⟨j, hjne, by omega, hXmem j hjX⟩

private lemma stepTwoG_subset_Icc {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C : Set ℕ} (hC : C ⊆ Set.Icc 1 T) :
    stepTwoG h T C ⊆ Set.Icc (T + 1) (stepQ h T - 1) := by
  have ⟨hT900, _, hM1, _, hQ⟩ := stepM_bounds hh hT
  have hMQ : 2 * stepM h T ≤ stepQ h T - 1 := by
    have h1 : 2 * stepM h T ≤ 2 * h * stepM h T := by nlinarith
    rw [stepQ_def]
    omega
  intro x hx
  rw [stepTwoG_def] at hx
  rcases hx with ((rfl | ⟨h1, h2⟩) | ⟨c, hc, rfl⟩)
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · have hcT := (hC hc).2
    obtain ⟨hsub_le, hadd, h1, h2, _⟩ := step_xc_bounds hh hT hcT
    exact ⟨by omega, Nat.le_pred_of_lt h2⟩

/-- `C ⊆ stepTwoE h T C`. -/
theorem C_subset_stepTwoE (h T : ℕ) (C : Set ℕ) : C ⊆ stepTwoE h T C :=
  fun _ hx ↦ Or.inl hx

/-- `D ⊆ stepTwoF h T C D`. -/
theorem D_subset_stepTwoF (h T : ℕ) (C D : Set ℕ) : D ⊆ stepTwoF h T C D :=
  fun _ hx ↦ Or.inl hx

/-- `stepTwoE` and `stepTwoF` partition `[0, Q]`. -/
theorem stepTwoE_union_stepTwoF {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepTwoE h T C ∪ stepTwoF h T C D = Set.Icc 0 (stepQ h T) := by
  have hQ := stepQ_gt hh hT
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  have hG := stepTwoG_subset_Icc hh hT hC1T
  ext x
  simp only [stepTwoE_def, stepTwoF_def, Set.mem_union, Set.mem_sdiff, Set.mem_Icc]
  constructor
  · rintro ((hxC | ⟨⟨_, _⟩, _⟩) | (hxD | hxG))
    · have ⟨_, _⟩ := hC1T hxC; omega
    · omega
    · have ⟨_, _⟩ := hD0T hxD; omega
    · have ⟨_, _⟩ := hG hxG; omega
  · rintro ⟨_, hxQ⟩
    by_cases hxT : x ≤ T
    · have hCD : x ∈ C ∪ D := by rw [hCD_part]; exact ⟨by omega, hxT⟩
      rcases hCD with hxC | hxD
      · exact Or.inl (Or.inl hxC)
      · exact Or.inr (Or.inl hxD)
    · by_cases hxG : x ∈ stepTwoG h T C
      · exact Or.inr (Or.inr hxG)
      · exact Or.inl (Or.inr ⟨⟨by omega, hxQ⟩, hxG⟩)

/-- `stepTwoE` and `stepTwoF` are disjoint. -/
theorem disjoint_stepTwoE_stepTwoF {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    Disjoint (stepTwoE h T C) (stepTwoF h T C D) := by
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  have hG := stepTwoG_subset_Icc hh hT hC1T
  rw [Set.disjoint_left]
  intro x hxE hxF
  rw [stepTwoE_def] at hxE
  rw [stepTwoF_def] at hxF
  rcases hxE with hxC | ⟨⟨hx1, _⟩, hxnG⟩
  · rcases hxF with hxD | hxG
    · exact Set.disjoint_left.mp hCD_disj hxC hxD
    · have ⟨_, _⟩ := hC1T hxC; have ⟨_, _⟩ := hG hxG; omega
  · rcases hxF with hxD | hxG
    · have ⟨_, _⟩ := hD0T hxD; omega
    · exact hxnG hxG

/-- `stepTwoE h T C ⊆ Set.Icc 1 (stepQ h T)`. -/
theorem stepTwoE_subset_Icc {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepTwoE h T C ⊆ Set.Icc 1 (stepQ h T) := by
  have hQ := stepQ_gt hh hT
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  intro x hx
  rw [stepTwoE_def] at hx
  rcases hx with hxC | ⟨⟨hx1, hx2⟩, _⟩
  · have ⟨_, _⟩ := hC1T hxC; exact ⟨by omega, by omega⟩
  · exact ⟨by omega, hx2⟩

/-- `stepTwoF h T C D ⊆ Set.Icc 0 (stepQ h T - 1)`. -/
theorem stepTwoF_subset_Icc {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepTwoF h T C D ⊆ Set.Icc 0 (stepQ h T - 1) := by
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  have hG := stepTwoG_subset_Icc hh hT hC1T
  intro x hx
  rw [stepTwoF_def] at hx
  rcases hx with hxD | hxG
  · have ⟨_, _⟩ := hD0T hxD; exact ⟨by omega, by omega⟩
  · have ⟨_, _⟩ := hG hxG; exact ⟨by omega, by omega⟩

/-- Prefix preservation `stepTwoE h T C ∩ Set.Iic T = C`. -/
theorem stepTwoE_inter_Iic {h T : ℕ} {C D : Set ℕ} (h0D : 0 ∈ D)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepTwoE h T C ∩ Set.Iic T = C := by
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  ext x
  simp only [stepTwoE_def, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_Icc,
    Set.mem_Iic]
  exact ⟨fun ⟨hx, hxT⟩ ↦ hx.elim id fun h ↦ by omega, fun hxC ↦ ⟨Or.inl hxC, (hC1T hxC).2⟩⟩

/-- Prefix preservation `stepTwoF h T C D ∩ Set.Iic T = D`. -/
theorem stepTwoF_inter_Iic {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepTwoF h T C D ∩ Set.Iic T = D := by
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  have hG := stepTwoG_subset_Icc hh hT (step_C_subset_Icc_T h0D hCD_part hCD_disj)
  ext x
  simp only [stepTwoF_def, Set.mem_inter_iff, Set.mem_union, Set.mem_Iic]
  refine ⟨fun ⟨hx, hxT⟩ ↦ hx.elim id fun hxG ↦ ?_, fun hxD ↦ ⟨Or.inl hxD, (hD0T hxD).2⟩⟩
  have ⟨_, _⟩ := hG hxG; omega

/-! ### 3. First-stage covering and exclusion theorems -/

private lemma stepTwo_Icc_low_sub_E {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C : Set ℕ} (hC : C ⊆ Set.Icc 1 T) :
    Set.Icc (T + 1) (2 * T - 1) ⊆ stepTwoE h T C ∧
      Set.Icc (2 * T + 1) (stepM h T - 1) ⊆ stepTwoE h T C := by
  have ⟨hT900, _, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have hMQ : stepM h T ≤ stepQ h T := by rw [stepQ_def]; nlinarith
  have hnot : ∀ x, (T + 1 ≤ x ∧ x ≤ 2 * T - 1) ∨ (2 * T + 1 ≤ x ∧ x ≤ stepM h T - 1) →
      x ∉ stepTwoG h T C := by
    intro x hx hxG
    rw [stepTwoG_def] at hxG
    rcases hxG with ((rfl | ⟨_, _⟩) | ⟨c, hc, rfl⟩)
    · rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · obtain ⟨_, _, h1, _, _⟩ := step_xc_bounds hh hT (hC hc).2
      have hM_sub : stepM h T - 1 ≤ stepM h T := Nat.sub_le _ 1
      rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨fun x hx ↦ Or.inr ⟨⟨hx.1, by have := hx.2; omega⟩, hnot x (Or.inl hx)⟩,
    fun x hx ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩, hnot x (Or.inr hx)⟩⟩

private lemma stepTwo_Icc_tail_sub_E {h T U : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C : Set ℕ} (hC : C ⊆ Set.Icc 1 (U - 1)) (hUT : U ≤ T) :
    let V := stepQ h T - (h - 2) * (2 * T) - U
    Set.Icc (2 * stepM h T + 1) V ⊆ stepTwoE h T C := by
  intro V x ⟨hx1, hx2⟩
  have ⟨hT900, _, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have hV_lt : V < stepQ h T := (step_xc_bounds hh hT hUT).2.2.2.1
  refine Or.inr ⟨⟨by omega, by omega⟩, fun hxG ↦ ?_⟩
  rw [stepTwoG_def] at hxG
  rcases hxG with ((rfl | ⟨_, _⟩) | ⟨c, hc, rfl⟩)
  · omega
  · omega
  · obtain ⟨hc1, hcU2⟩ := hC hc
    have hV_add := (step_xc_bounds hh hT hUT).2.1
    have hc_le : c ≤ T := le_trans hcU2 (le_trans (Nat.sub_le _ _) hUT)
    have hxc_add := (step_xc_bounds hh hT hc_le).2.1
    have hV_eq : V = stepQ h T - (h - 2) * (2 * T) - U := rfl
    have hU_lt : c < U := by omega
    omega

private lemma stepTwo_V_ineqs {h T U : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hTU : 2 * U ≤ T + 1) (hUT : U ≤ T) :
    let V := stepQ h T - (h - 2) * (2 * T) - U
    4 * stepM h T < V ∧ stepQ h T ≤ 2 * V + h - 2 ∧
      (2 * h - 1) * stepM h T + 1 ≤ V := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hm3 : m + 3 - 2 = m + 1 := by omega
  have hm23 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
  have hm1 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
  have ⟨hT900, hlt, _, _, _⟩ := stepM_bounds hh hT
  have hM_eq : stepM (m + 3) T = (2 * m + 3) * T + 1 := by rw [stepM_def, hm23]
  have hQ_eq : stepQ (m + 3) T = 2 * (m + 3) * stepM (m + 3) T + 1 := stepQ_def _ _
  let V := stepQ (m + 3) T - (m + 3 - 2) * (2 * T) - U
  have hV_add := (step_xc_bounds hh hT hUT).2.1
  have hV_eq : V + (m + 1) * (2 * T) + U = 2 * (m + 3) * stepM (m + 3) T + 1 := by
    dsimp [V]; rw [← hQ_eq, ← hm3]; omega
  have h1 : 4 * stepM (m + 3) T < V := by nlinarith
  have h2' : stepQ (m + 3) T ≤ 2 * V + m + 1 := by rw [hQ_eq]; nlinarith
  have h2 : stepQ (m + 3) T ≤ 2 * V + (m + 3) - 2 := by omega
  have h3 : (2 * (m + 3) - 1) * stepM (m + 3) T + 1 ≤ V := by rw [hm1]; nlinarith
  exact ⟨h1, h2, h3⟩

/-- First-stage basis covering: `[T + 1, stepQ h T] ⊆ h • stepTwoE h T C`. -/
theorem Icc_subset_nsmul_stepTwoE {h T U : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hTU : 2 * U ≤ T + 1) {C D : Set ℕ} (h0D : 0 ∈ D) (h1C : 1 ∈ C) (h2C : 2 ∈ C)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) (hUD : Set.Icc U T ⊆ D)
    (hCh : Set.Icc (T + 1) (T + h - 1) ⊆ h • C) :
    Set.Icc (T + 1) (stepQ h T) ⊆ h • stepTwoE h T C := by
  have ⟨hT900, hlt, hM1, hM2, hQ18⟩ := stepM_bounds hh hT
  obtain ⟨hCU, hU2, hUT, _⟩ := stepTwo_C_bounds (by omega) hTU h0D h1C hCD_part hCD_disj hUD
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  obtain ⟨hE1, hE2⟩ := stepTwo_Icc_low_sub_E hh hT hC1T
  have hE3 := stepTwo_Icc_tail_sub_E hh hT hCU hUT
  obtain ⟨hV_ge, h_top, _⟩ := stepTwo_V_ineqs hh hT hTU hUT
  set V := stepQ h T - (h - 2) * (2 * T) - U
  have h1E : 1 ∈ stepTwoE h T C := Or.inl h1C
  have h2E : 2 ∈ stepTwoE h T C := Or.inl h2C
  have hT1E : T + 1 ∈ stepTwoE h T C := hE1 ⟨le_rfl, by omega⟩
  have h_seed : Set.Icc (T + 1) (T + h - 1) ⊆ h • stepTwoE h T C :=
    Set.Subset.trans hCh (Set.nsmul_subset_nsmul_left (C_subset_stepTwoE h T C))
  have h_shift : Set.Icc (T + h) (2 * T + h - 2) ⊆ h • stepTwoE h T C := by
    have hsub := const_mul_add_Icc_subset_nsmul (S := stepTwoE h T C) (h := h) (r := h - 1)
      (m := 1) (p := 1) (by omega) h1E (by simpa [one_nsmul] using hE1)
    intro z ⟨hz1, hz2⟩
    exact hsub ⟨by omega, by omega⟩
  have h_cov1 : Set.Icc (T + 2 * h - 1) (h * (2 * T - 1)) ⊆ h • stepTwoE h T C := by
    have hcov := Set.Icc_add_mul_subset_nsmul (S := stepTwoE h T C) (p := 2) (u := T + 1)
      (v := 2 * T - 1) (m := h) (by omega) h2E hE1 (by omega) (by omega)
    intro z ⟨hz1, hz2⟩
    exact hcov ⟨by omega, hz2⟩
  have h_cov2 : Set.Icc (2 * T + 1 + (h - 1) * (T + 1)) (h * (stepM h T - 1)) ⊆
      h • stepTwoE h T C := by
    refine Set.Icc_add_mul_subset_nsmul (by omega) hT1E hE2 ?_ (by omega)
    zify [show 3 ≤ 2 * h by omega, show 1 ≤ stepM h T by omega]
    nlinarith
  have h_cov3 : Set.Icc (2 * stepM h T + h) (2 * V + h - 2) ⊆ h • stepTwoE h T C := by
    have h2E' := Set.Icc_add_mul_subset_nsmul (S := stepTwoE h T C) (p := 1)
      (u := 2 * stepM h T + 1) (v := V) (m := 2) (by omega) h1E hE3 (by omega) le_rfl
    have hsh := const_mul_add_Icc_subset_nsmul (S := stepTwoE h T C) (h := h) (r := h - 2)
      (m := 2) (p := 1) (by omega) h1E h2E'
    intro z ⟨hz1, hz2⟩
    exact hsh ⟨by omega, by omega⟩
  have h_ov2 : T + 2 * h - 1 ≤ 2 * T + h - 2 + 1 := by omega
  have h_ov3 : 2 * T + 1 + (h - 1) * (T + 1) ≤ h * (2 * T - 1) + 1 := by
    zify [show 1 ≤ h by omega, show 1 ≤ 2 * T by omega]
    nlinarith
  have h_ov4 : 2 * stepM h T + h ≤ h * (stepM h T - 1) + 1 := by
    zify [show 1 ≤ stepM h T by omega]
    nlinarith
  intro z ⟨hz1, hz2⟩
  by_cases c1 : z ≤ T + h - 1
  · exact h_seed ⟨hz1, c1⟩
  · by_cases c2 : z ≤ 2 * T + h - 2
    · exact h_shift ⟨by omega, c2⟩
    · by_cases c3 : z ≤ h * (2 * T - 1)
      · exact h_cov1 ⟨by omega, c3⟩
      · by_cases c4 : z ≤ h * (stepM h T - 1)
        · exact h_cov2 ⟨by omega, c4⟩
        · exact h_cov3 ⟨by omega, hz2.trans h_top⟩

/-- First-stage nonbasis covering below `stepQ h T`:
`[T + 1, stepQ h T - 1] ⊆ h • stepTwoF h T C D`. -/
theorem Icc_subset_nsmul_stepTwoF {h T U : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    (hTU : 2 * U ≤ T + 1) {C D : Set ℕ} (h0D : 0 ∈ D) (h1C : 1 ∈ C)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) (hUD : Set.Icc U T ⊆ D) :
    Set.Icc (T + 1) (stepQ h T - 1) ⊆ h • stepTwoF h T C D := by
  have ⟨hT900, _, hM1, hM2, _⟩ := stepM_bounds hh hT
  obtain ⟨_, hU2, hUT, _⟩ := stepTwo_C_bounds (by omega) hTU h0D h1C hCD_part hCD_disj hUD
  have hD_sub := D_subset_stepTwoF h T C D
  have h0F : 0 ∈ stepTwoF h T C D := hD_sub h0D
  have hLF : 2 * T ∈ stepTwoF h T C D := Or.inr (Or.inl (Or.inl rfl))
  have hMF : Set.Icc (stepM h T) (2 * stepM h T) ⊆ stepTwoF h T C D :=
    fun _ hx ↦ Or.inr (Or.inl (Or.inr hx))
  have hlow_r : ∀ r, r ≤ h - 2 →
      Set.Icc (2 * r * T + U) ((h + r) * T) ⊆ h • stepTwoF h T C D := by
    intro r hr
    have hDr : Set.Icc U ((h - r) * T) ⊆ (h - r) • D :=
      Set.Icc_subset_nsmul_of_zero_mem hUT h0D hUD hTU (by omega)
    have hFr : Set.Icc U ((h - r) * T) ⊆ (h - r) • stepTwoF h T C D :=
      Set.Subset.trans hDr (Set.nsmul_subset_nsmul_left hD_sub)
    have hshift := const_mul_add_Icc_subset_nsmul (S := stepTwoF h T C D) (h := h) (r := r)
      (m := h - r) (p := 2 * T) (by omega) hLF hFr
    have hL_eq : r * (2 * T) + U = 2 * r * T + U := by ring
    have hR_eq : r * (2 * T) + (h - r) * T = (h + r) * T := by
      zify [show r ≤ h by omega]; ring
    rwa [hL_eq, hR_eq] at hshift
  have hlow_union : ∀ r, r ≤ h - 2 →
      Set.Icc U ((h + r) * T) ⊆ h • stepTwoF h T C D := by
    intro r
    induction r with
    | zero => intro hr; simpa using hlow_r 0 hr
    | succ r ih =>
      intro hr z hz
      by_cases hz_prev : z ≤ (h + r) * T
      · exact ih (by omega) ⟨hz.1, hz_prev⟩
      · refine hlow_r (r + 1) hr ⟨?_, hz.2⟩
        have hr3 : r + 3 ≤ h := by omega
        have hgap : 2 * (r + 1) * T + U ≤ (h + r) * T + 1 := by
          zify [hr3]; nlinarith
        omega
  have hlow : Set.Icc (T + 1) (stepM h T - 1) ⊆ h • stepTwoF h T C D := by
    have htop := hlow_union (h - 2) le_rfl
    have h2h : (h + (h - 2)) * T + 3 * T = 2 * h * T + T := by
      zify [show 2 ≤ h by omega]; ring
    have hle : stepM h T - 1 ≤ (h + (h - 2)) * T := by omega
    intro z ⟨hz1, hz2⟩
    exact htop ⟨by omega, hz2.trans hle⟩
  have hhi_s : ∀ s, 1 ≤ s → s ≤ h →
      Set.Icc (s * stepM h T) (2 * s * stepM h T) ⊆ h • stepTwoF h T C D := fun s _ hs ↦ by
    simpa [mul_assoc, mul_left_comm] using
      nsmul_Icc_add_zero_subset_nsmul hs (by omega) h0F hMF
  have hhi_union : ∀ s, 1 ≤ s → s ≤ h →
      Set.Icc (stepM h T) (2 * s * stepM h T) ⊆ h • stepTwoF h T C D := by
    intro s hs1
    induction s, hs1 using Nat.le_induction with
    | base => intro h1h; simpa using hhi_s 1 le_rfl h1h
    | succ s hs ih =>
      intro hs1 z hz
      by_cases hz_prev : z ≤ 2 * s * stepM h T
      · exact ih (by omega) ⟨hz.1, hz_prev⟩
      · refine hhi_s (s + 1) (by omega) hs1 ⟨?_, hz.2⟩
        have hgap : (s + 1) * stepM h T ≤ 2 * s * stepM h T + 1 := by nlinarith
        omega
  have hhi : Set.Icc (stepM h T) (stepQ h T - 1) ⊆ h • stepTwoF h T C D := by
    have htop := hhi_union h (by omega) le_rfl
    simpa [stepQ_def, mul_assoc] using htop
  intro z ⟨hz1, hz2⟩
  by_cases hzM : z ≤ stepM h T - 1
  · exact hlow ⟨hz1, hzM⟩
  · exact hhi ⟨by omega, hz2⟩

/-- First-stage nonbasis exclusion: `stepQ h T ∉ h • stepTwoF h T C D`. -/
theorem stepQ_notMem_nsmul_stepTwoF {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepQ h T ∉ h • stepTwoF h T C D := by
  have ⟨hT900, _, hM1, _, hQ18⟩ := stepM_bounds hh hT
  have hC1T := step_C_subset_Icc_T h0D hCD_part hCD_disj
  have hD0T : D ⊆ Set.Icc 0 T := hCD_part ▸ Set.subset_union_right
  rw [Set.mem_nsmul_iff_fin]
  rintro ⟨f, hf, hsum⟩
  by_cases hall : ∀ i, f i ≤ 2 * stepM h T
  · have hle : ∑ i : Fin h, f i ≤ ∑ _ : Fin h, (2 * stepM h T) :=
      Finset.sum_le_sum fun i _ ↦ hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    rw [hsum, stepQ_def] at hle
    nlinarith
  · push Not at hall
    obtain ⟨i₀, hi₀gt⟩ := hall
    have hi₀F := hf i₀
    rw [stepTwoF_def, stepTwoG_def] at hi₀F
    have hc_ex : ∃ c ∈ C, f i₀ = stepQ h T - (h - 2) * (2 * T) - c := by
      rcases hi₀F with hD | ((h2T | ⟨_, _⟩) | ⟨c, hcC, hxc⟩)
      · have ⟨_, _⟩ := hD0T hD; omega
      · rw [Set.mem_singleton_iff] at h2T; omega
      · omega
      · exact ⟨c, hcC, hxc⟩
    obtain ⟨c, hcC, hfi₀⟩ := hc_ex
    have hc1T := hC1T hcC
    have hxc := step_xc_bounds hh hT hc1T.2
    have hrest : ∀ j ≠ i₀, f j ∈ D ∪ {2 * T} := by
      intro j hjne
      have hle_sum : f i₀ + f j ≤ ∑ i : Fin h, f i := by
        have hmem := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
        have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hmem
        have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
        omega
      have hfj_lt : f j ≤ stepM h T - 1 := by omega
      have hfjF := hf j
      rw [stepTwoF_def, stepTwoG_def] at hfjF
      rcases hfjF with hD | ((h2T | ⟨_, _⟩) | ⟨d, hdC, hxd⟩)
      · exact Or.inl hD
      · exact Or.inr h2T
      · omega
      · have := (step_xc_bounds hh hT (hC1T hdC).2).2.2.1
        rw [hxd] at hfj_lt
        omega
    obtain ⟨j, _, hfjc, hfjD⟩ :=
      pivot_sum_eq_elim hh hT hc1T.1 hc1T.2 hD0T f i₀ hfi₀ hrest hsum
    exact Set.disjoint_left.mp hCD_disj hcC (hfjc ▸ hfjD)

/-- First-stage maximality witness: inserting any `c ∈ C` places `stepQ h T` into
`h • insert c (stepTwoF h T C D)`. -/
theorem stepQ_mem_nsmul_insert_stepTwoF {h T c : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D)
    (hcC : c ∈ C) :
    stepQ h T ∈ h • insert c (stepTwoF h T C D) := by
  have hc1T := step_C_subset_Icc_T h0D hCD_part hCD_disj hcC
  have hxc_add := (step_xc_bounds hh hT hc1T.2).2.1
  have hxc_mem : stepQ h T - (h - 2) * (2 * T) - c ∈ insert c (stepTwoF h T C D) :=
    Set.mem_insert_of_mem c (Or.inr (Or.inr ⟨c, hcC, rfl⟩))
  have hc_mem : c ∈ insert c (stepTwoF h T C D) := Set.mem_insert c _
  have hL_mem : 2 * T ∈ insert c (stepTwoF h T C D) :=
    Set.mem_insert_of_mem c (Or.inr (Or.inl (Or.inl rfl)))
  have hsum_eq : (stepQ h T - (h - 2) * (2 * T) - c) + c + (h - 2) * (2 * T) = stepQ h T := by
    omega
  exact hsum_eq ▸ mem_nsmul_pivot_plus_const hh hxc_mem hc_mem hL_mem

/-! ### 4. First doubling extension -/

/-- Transition boundary `2 * stepQ h T + 2` for the first doubling extension. -/
def stepFourR (h T : ℕ) : ℕ := 2 * stepQ h T + 2

/-- Definitional unfolding of `Set.stepFourR`. -/
theorem stepFourR_def (h T : ℕ) : stepFourR h T = 2 * stepQ h T + 2 := rfl

/-- First doubling basis extension `stepTwoE h T C ∪ [stepFourR h T + 1, 2 * stepFourR h T]`. -/
def stepFourX (h T : ℕ) (C : Set ℕ) : Set ℕ :=
  stepTwoE h T C ∪ Set.Icc (stepFourR h T + 1) (2 * stepFourR h T)

/-- Definitional unfolding of `Set.stepFourX`. -/
theorem stepFourX_def (h T : ℕ) (C : Set ℕ) :
    stepFourX h T C = stepTwoE h T C ∪ Set.Icc (stepFourR h T + 1) (2 * stepFourR h T) := rfl

/-- First doubling nonbasis extension `stepTwoF h T C D ∪ [stepQ h T + 1, stepFourR h T]`. -/
def stepFourY (h T : ℕ) (C D : Set ℕ) : Set ℕ :=
  stepTwoF h T C D ∪ Set.Icc (stepQ h T + 1) (stepFourR h T)

/-- Definitional unfolding of `Set.stepFourY`. -/
theorem stepFourY_def (h T : ℕ) (C D : Set ℕ) :
    stepFourY h T C D = stepTwoF h T C D ∪ Set.Icc (stepQ h T + 1) (stepFourR h T) := rfl

/-- `stepTwoE h T C ⊆ stepFourX h T C`. -/
theorem stepTwoE_subset_stepFourX (h T : ℕ) (C : Set ℕ) :
    stepTwoE h T C ⊆ stepFourX h T C := fun _ hx ↦ Or.inl hx

/-- `stepTwoF h T C D ⊆ stepFourY h T C D`. -/
theorem stepTwoF_subset_stepFourY (h T : ℕ) (C D : Set ℕ) :
    stepTwoF h T C D ⊆ stepFourY h T C D := fun _ hx ↦ Or.inl hx

/-- `[stepFourR h T + 1, 2 * stepFourR h T] ⊆ stepFourX h T C`. -/
theorem Icc_subset_stepFourX (h T : ℕ) (C : Set ℕ) :
    Set.Icc (stepFourR h T + 1) (2 * stepFourR h T) ⊆ stepFourX h T C :=
  fun _ hx ↦ Or.inr hx

/-- `stepFourX` and `stepFourY` partition `[0, 2R]`. -/
theorem stepFourX_union_stepFourY {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepFourX h T C ∪ stepFourY h T C D = Set.Icc 0 (2 * stepFourR h T) := by
  have hpartEF := stepTwoE_union_stepTwoF hh hT h0D hCD_part hCD_disj
  have hE := stepTwoE_subset_Icc hh hT h0D hCD_part hCD_disj
  have hF := stepTwoF_subset_Icc hh hT h0D hCD_part hCD_disj
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  ext x
  simp only [stepFourX_def, stepFourY_def, stepFourR_def, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ((hxE | ⟨_, _⟩) | (hxF | ⟨_, _⟩))
    · have ⟨_, _⟩ := hE hxE; omega
    · omega
    · have ⟨_, _⟩ := hF hxF; omega
    · omega
  · rintro ⟨_, hx2R⟩
    by_cases hxQ : x ≤ stepQ h T
    · have hEF : x ∈ stepTwoE h T C ∪ stepTwoF h T C D := by rw [hpartEF]; exact ⟨by omega, hxQ⟩
      rcases hEF with hxE | hxF
      · exact Or.inl (Or.inl hxE)
      · exact Or.inr (Or.inl hxF)
    · by_cases hxR : x ≤ 2 * stepQ h T + 2
      · exact Or.inr (Or.inr ⟨by omega, hxR⟩)
      · exact Or.inl (Or.inr ⟨by omega, hx2R⟩)

/-- `stepFourX` and `stepFourY` are disjoint. -/
theorem disjoint_stepFourX_stepFourY {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    Disjoint (stepFourX h T C) (stepFourY h T C D) := by
  have hdisjEF := disjoint_stepTwoE_stepTwoF hh hT h0D hCD_part hCD_disj
  have hE := stepTwoE_subset_Icc hh hT h0D hCD_part hCD_disj
  have hF := stepTwoF_subset_Icc hh hT h0D hCD_part hCD_disj
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  rw [Set.disjoint_left]
  intro x hxX hxY
  rw [stepFourX_def] at hxX
  rw [stepFourY_def] at hxY
  rcases hxX with hxE | ⟨hx1, _⟩
  · rcases hxY with hxF | ⟨hy1, _⟩
    · exact Set.disjoint_left.mp hdisjEF hxE hxF
    · have ⟨_, _⟩ := hE hxE; omega
  · rcases hxY with hxF | ⟨_, hy2⟩
    · have hle : x ≤ stepQ h T := (hF hxF).2.trans (Nat.sub_le _ 1)
      rw [stepFourR_def] at hx1; omega
    · rw [stepFourR_def] at hx1 hy2; omega

/-- `stepFourX h T C ⊆ Set.Icc 1 (2 * stepFourR h T)`. -/
theorem stepFourX_subset_Icc {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepFourX h T C ⊆ Set.Icc 1 (2 * stepFourR h T) := by
  have hE := stepTwoE_subset_Icc hh hT h0D hCD_part hCD_disj
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  intro x hx
  rw [stepFourX_def] at hx
  rcases hx with hxE | ⟨hx1, hx2⟩
  · have ⟨_, _⟩ := hE hxE; rw [stepFourR_def]; exact ⟨by omega, by omega⟩
  · rw [stepFourR_def] at hx1 ⊢; exact ⟨by omega, hx2⟩

/-- Prefix preservation `stepFourX h T C ∩ Set.Iic T = C`. -/
theorem stepFourX_inter_Iic {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepFourX h T C ∩ Set.Iic T = C := by
  have hQ := stepQ_gt hh hT
  have hE_int := stepTwoE_inter_Iic (h := h) h0D hCD_part hCD_disj
  ext x
  simp only [stepFourX_def, stepFourR_def, Set.mem_inter_iff, Set.mem_union, Set.mem_Icc,
    Set.mem_Iic]
  constructor
  · rintro ⟨hxE | ⟨hx1, _⟩, hxT⟩
    · rw [← hE_int]; exact ⟨hxE, hxT⟩
    · omega
  · intro hxC
    rw [← hE_int] at hxC
    exact ⟨Or.inl hxC.1, hxC.2⟩

/-- Prefix preservation `stepFourY h T C D ∩ Set.Iic (stepQ h T) = stepTwoF h T C D`. -/
theorem stepFourY_inter_Iic {h T : ℕ} (hh : 3 ≤ h) (hT : 100 * h ^ 2 ≤ T)
    {C D : Set ℕ} (h0D : 0 ∈ D) (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) :
    stepFourY h T C D ∩ Set.Iic (stepQ h T) = stepTwoF h T C D := by
  have hQ := stepQ_gt hh hT
  have hT900 := (stepM_bounds hh hT).1
  have hF := stepTwoF_subset_Icc hh hT h0D hCD_part hCD_disj
  ext x
  simp only [stepFourY_def, Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, Set.mem_Iic]
  exact ⟨fun ⟨hx, hxQ⟩ ↦ hx.elim id fun h ↦ by omega,
    fun hxF ↦ ⟨Or.inl hxF, by have := (hF hxF).2; omega⟩⟩

/-- First doubling sumset covering:
`[stepQ h T + 1, 2 * stepFourR h T] ⊆ h • stepFourX h T C ∩ h • stepFourY h T C D`. -/
theorem Icc_subset_nsmul_stepFourX_inter_stepFourY {h T U : ℕ} (hh : 3 ≤ h)
    (hT : 100 * h ^ 2 ≤ T) (hTU : 2 * U ≤ T + 1) {C D : Set ℕ} (h0D : 0 ∈ D) (h1C : 1 ∈ C)
    (hCD_part : C ∪ D = Set.Icc 0 T) (hCD_disj : Disjoint C D) (hUD : Set.Icc U T ⊆ D) :
    Set.Icc (stepQ h T + 1) (2 * stepFourR h T) ⊆
      h • stepFourX h T C ∩ h • stepFourY h T C D := by
  have ⟨hT900, hlt, hM1, _, hQ18⟩ := stepM_bounds hh hT
  obtain ⟨hCU, _, hUT, _⟩ := stepTwo_C_bounds (by omega) hTU h0D h1C hCD_part hCD_disj hUD
  have hR_eq : stepFourR h T = 2 * stepQ h T + 2 := stepFourR_def h T
  have hQ_eq : stepQ h T = 2 * h * stepM h T + 1 := stepQ_def h T
  have hY : Set.Icc (stepQ h T + 1) (2 * stepFourR h T) ⊆ h • stepFourY h T C D := by
    have h0Y : 0 ∈ stepFourY h T C D := Or.inl (Or.inl h0D)
    have hIccY : Set.Icc (stepQ h T + 1) (stepFourR h T) ⊆ stepFourY h T C D :=
      fun _ hx ↦ Or.inr hx
    have hY1 : Set.Icc (stepQ h T + 1) (stepFourR h T) ⊆ h • stepFourY h T C D :=
      Icc_subset_nsmul_of_subset_of_zero (by omega) h0Y hIccY
    have hY2 : Set.Icc (stepFourR h T + 1) (2 * stepFourR h T) ⊆ h • stepFourY h T C D := by
      have h2Y := nsmul_Icc_add_zero_subset_nsmul (S := stepFourY h T C D) (h := h) (s := 2)
        (a := stepQ h T + 1) (b := stepFourR h T) (by omega) (by rw [hR_eq]; omega) h0Y hIccY
      intro z ⟨hz1, hz2⟩
      rw [hR_eq] at hz1
      exact h2Y ⟨by omega, hz2⟩
    intro z ⟨hz1, hz2⟩
    by_cases hzR : z ≤ stepFourR h T
    · exact hY1 ⟨hz1, hzR⟩
    · exact hY2 ⟨by omega, hz2⟩
  have hX : Set.Icc (stepQ h T + 1) (2 * stepFourR h T) ⊆ h • stepFourX h T C := by
    have h1X : 1 ∈ stepFourX h T C := Or.inl (Or.inl h1C)
    have hE_mid : Set.Icc (2 * stepM h T + 1) ((2 * h - 1) * stepM h T + 1) ⊆
        stepTwoE h T C := by
      have hV_sub := stepTwo_Icc_tail_sub_E hh hT hCU hUT
      have hV_ge := (stepTwo_V_ineqs hh hT hTU hUT).2.2
      exact fun z hz ↦ hV_sub ⟨hz.1, hz.2.trans hV_ge⟩
    have hX_mid : Set.Icc (2 * stepM h T + 1) ((2 * h - 1) * stepM h T + 1) ⊆
        stepFourX h T C :=
      hE_mid.trans (stepTwoE_subset_stepFourX h T C)
    have hX1 : Set.Icc (stepQ h T + 1) (stepFourR h T + h - 1) ⊆ h • stepFourX h T C := by
      have hcov := Set.Icc_add_mul_subset_nsmul (S := stepFourX h T C) (p := 1)
        (u := 2 * stepM h T + 1) (v := (2 * h - 1) * stepM h T + 1) (m := h)
        (by zify [show 1 ≤ 2 * h by omega]; nlinarith) h1X hX_mid
        (by zify [show 1 ≤ 2 * h by omega]; nlinarith) (by omega)
      have hlo : 2 * stepM h T + 1 + (h - 1) * 1 ≤ stepQ h T + 1 := by
        rw [hQ_eq]; zify [show 1 ≤ h by omega]; nlinarith
      have h4 : 2 * (2 * h * stepM h T + 1) = 4 * (h * stepM h T) + 2 := by ring
      have hhi1 : stepFourR h T + h - 1 = 4 * (h * stepM h T) + h + 3 := by
        rw [hR_eq, hQ_eq, h4]; omega
      have hhi2 : 4 * (h * stepM h T) + h + 3 ≤ h * ((2 * h - 1) * stepM h T + 1) := by
        zify [show 1 ≤ 2 * h by omega]; nlinarith
      intro z ⟨hz1, hz2⟩
      exact hcov ⟨hz1.trans' hlo, hz2.trans (hhi1.le.trans hhi2)⟩
    have hX2 : Set.Icc (stepFourR h T + h) (2 * stepFourR h T) ⊆ h • stepFourX h T C := by
      have hIccX : Set.Icc (stepFourR h T + 1) (2 * stepFourR h T) ⊆ stepFourX h T C :=
        Icc_subset_stepFourX h T C
      have hcov := Set.Icc_add_mul_subset_nsmul (S := stepFourX h T C) (p := 1)
        (u := stepFourR h T + 1) (v := 2 * stepFourR h T) (m := h)
        (by rw [hR_eq]; omega) h1X hIccX (by rw [hR_eq]; omega) (by omega)
      intro z ⟨hz1, hz2⟩
      exact hcov ⟨by omega, hz2.trans (Nat.le_mul_of_pos_left (2 * stepFourR h T) (by omega))⟩
    intro z ⟨hz1, hz2⟩
    by_cases hzR : z ≤ stepFourR h T + h - 1
    · exact hX1 ⟨hz1, hzR⟩
    · exact hX2 ⟨by omega, hz2⟩
  exact fun z hz ↦ ⟨hX hz, hY hz⟩

end Papers.arxiv_2609_07361
