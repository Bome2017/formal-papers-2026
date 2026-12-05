module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiqi Cao, Huihua Gao, Sergey Kitaev,
   Yitian Li, "Counting permutations avoiding two flat partially ordered patterns",
   arXiv:2603.03474, https://arxiv.org/abs/2603.03474. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03474.FunctionalSystem

import Papers.arxiv_2603_03474.StankovaTools
import PaperLib.Combinatorics.PermutationPattern.SkewSum
import Mathlib.Tactic

/-!
# Coefficient-Level Stankova Decomposition Identities for Theorem 4.2

Coefficient-level Finset summation identities establishing Case 1 (`\eqref{eq:5.2}`) and Case 2
(`\eqref{eq:5.3}`) of Theorem 4.2 of `main.tex`
for all `3 ≤ j` and `3 ≤ \ell ≤ 5` (noting that the structural proof requires only `3 ≤ j` and
`3 ≤ \ell ≤ 5`, which is strictly stronger than `3 ≤ j, \ell ≤ 5`), proved in Lean with standard
axioms.

## Main declarations

- `sum_filter_sepFlatLeftPred_eq`: coefficient-level sum identity over `SepFlatLeftPred j l i n`.
- `sum_filter_sepFlatRightPred_eq`: coefficient-level sum identity over `SepFlatRightPred j l i n`.

## Source correspondence

Corresponds to the coefficient bijections for `\eqref{eq:5.2}` and `\eqref{eq:5.3}` in
Section 4 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_03474

open Finset

/-! ### 1. Reducible Prefix/Tail Extraction Helpers and Coefficient Filters -/

section Helpers

private lemma coeff_sepTopGF_filter (k m : ℕ) :
    PowerSeries.coeff m (sepTopGF k) =
      ∑ σ ∈ Finset.univ.filter (SepTopPred k m), statWeight σ := by
  classical
  rw [sepTopGF_def, coeff_permGF_filter]

private lemma coeff_sepBotGF_filter (k m : ℕ) :
    PowerSeries.coeff m (sepBotGF k) =
      ∑ σ ∈ Finset.univ.filter (SepBotPred k m), statWeight σ := by
  classical
  rw [sepBotGF_def, coeff_permGF_filter]

private lemma coeff_sepGF_filter (m : ℕ) :
    PowerSeries.coeff m sepGF =
      ∑ σ ∈ Finset.univ.filter (SepPred m), statWeight σ := by
  classical
  rw [sepGF_def, coeff_permGF_filter]

private lemma coeff_sepFlatGF_filter (j l m : ℕ) :
    PowerSeries.coeff m (sepFlatGF j l) =
      ∑ σ ∈ Finset.univ.filter (SepFlatPred j l m), statWeight σ := by
  classical
  rw [sepFlatGF_def, coeff_permGF_filter]

private lemma mul_sum_two {α β : Type*} (s : Finset α) (t : Finset β)
    (c : CoeffPoly) (f : α → CoeffPoly) (g : β → CoeffPoly) :
    c * (∑ x ∈ s, f x) * (∑ y ∈ t, g y) = ∑ p ∈ s ×ˢ t, c * f p.1 * g p.2 := by
  rw [show c * (∑ x ∈ s, f x) = ∑ x ∈ s, c * f x from Finset.mul_sum _ _ _]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_product' s t (fun x y ↦ c * f x * g y)).symm

private lemma mul_sum_three {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (c : CoeffPoly) (f : α → CoeffPoly) (g : β → CoeffPoly) (h : γ → CoeffPoly) :
    c * (∑ x ∈ s, f x) * (∑ y ∈ t, g y) * (∑ z ∈ u, h z) =
      ∑ p ∈ (s ×ˢ t) ×ˢ u, c * f p.1.1 * g p.1.2 * h p.2 := by
  rw [mul_sum_two s t c f g, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_product' (s ×ˢ t) u (fun p z ↦ c * f p.1 * g p.2 * h z)).symm

private lemma mul_sum_four {α β γ δ : Type*} (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset δ) (c : CoeffPoly) (f : α → CoeffPoly) (g : β → CoeffPoly)
    (h : γ → CoeffPoly) (k : δ → CoeffPoly) :
    c * (∑ x ∈ s, f x) * (∑ y ∈ t, g y) * (∑ z ∈ u, h z) * (∑ w ∈ v, k w) =
      ∑ p ∈ ((s ×ˢ t) ×ˢ u) ×ˢ v, c * f p.1.1.1 * g p.1.1.2 * h p.1.2 * k p.2 := by
  rw [mul_sum_three s t u c f g h, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_product' ((s ×ˢ t) ×ˢ u) v
    (fun p w ↦ c * f p.1.1 * g p.1.2 * h p.2 * k w)).symm

private lemma sepFlatLeftPred_iff_ofPerm {j l i n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    SepFlatLeftPred j l i n σ ↔
      (PatternPerm.ofPerm hn σ).IsSeparablePerm ∧
        AvoidsPOP (PatternPerm.ofPerm hn σ).perm (flatTopPOP j) ∧
        AvoidsPOP (PatternPerm.ofPerm hn σ).perm (flatBotPOP l) ∧
        rightOfMax (PatternPerm.ofPerm hn σ) = i ∧
        secondMaxLeft (PatternPerm.ofPerm hn σ) := by
  have h : permOfPattern (PatternPerm.ofPerm hn σ) (PatternPerm.size_ofPerm hn σ) = σ := by
    ext x; rfl
  have hl := @sepFlatLeftPred_iff_pattern j l i n hn (PatternPerm.ofPerm hn σ)
    (PatternPerm.size_ofPerm hn σ)
  rwa [h] at hl

private lemma sepFlatRightPred_iff_ofPerm {j l i n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    SepFlatRightPred j l i n σ ↔
      (PatternPerm.ofPerm hn σ).IsSeparablePerm ∧
        AvoidsPOP (PatternPerm.ofPerm hn σ).perm (flatTopPOP j) ∧
        AvoidsPOP (PatternPerm.ofPerm hn σ).perm (flatBotPOP l) ∧
        rightOfMax (PatternPerm.ofPerm hn σ) = i ∧
        secondMaxRight (PatternPerm.ofPerm hn σ) := by
  have h : permOfPattern (PatternPerm.ofPerm hn σ) (PatternPerm.size_ofPerm hn σ) = σ := by
    ext x; rfl
  have hr := @sepFlatRightPred_iff_pattern j l i n hn (PatternPerm.ofPerm hn σ)
    (PatternPerm.size_ofPerm hn σ)
  rwa [h] at hr

private noncomputable def redPref {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : PatternPerm :=
  ((sumLastComp (PatternPerm.ofPerm hn σ)).1).getD PatternPerm.perm1

private noncomputable def redTail {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : PatternPerm :=
  (sumLastComp (PatternPerm.ofPerm hn σ)).2

private lemma redTail_irr {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (redTail hn σ).IsSumIrreducible :=
  sumLastComp_snd_irr _

private lemma redPref_directSum_redTail {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin n)}
    (hnotirr : ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible) :
    (redPref hn σ).directSum (redTail hn σ) = PatternPerm.ofPerm hn σ := by
  rcases sumLastComp_of_not_irr hnotirr with ⟨D, h1, h2⟩
  dsimp only [redPref, redTail]
  rw [h1]
  exact h2

private lemma redPref_of_directSum {n : ℕ} (hn : 0 < n) {D M : PatternPerm}
    (hsz : (D.directSum M).size = n) (hMirr : M.IsSumIrreducible) :
    redPref hn (permOfPattern (D.directSum M) hsz) = D := by
  dsimp only [redPref]
  rw [ofPerm_permOfPattern hn, sumLastComp_directSum hMirr]; rfl

private lemma redTail_of_directSum {n : ℕ} (hn : 0 < n) {D M : PatternPerm}
    (hsz : (D.directSum M).size = n) (hMirr : M.IsSumIrreducible) :
    redTail hn (permOfPattern (D.directSum M) hsz) = M := by
  dsimp only [redTail]
  rw [ofPerm_permOfPattern hn, sumLastComp_directSum hMirr]

private lemma sepFlatLeft_red_props {j l i n : ℕ} (hj2 : 2 ≤ j) (hl2 : 2 ≤ l) (hi1 : 1 ≤ i)
    (hn : 0 < n) {σ : Equiv.Perm (Fin n)} (hL : SepFlatLeftPred j l i n σ)
    (hnotirr : ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible) :
    let D := redPref hn σ
    let M := redTail hn σ
    D.directSum M = PatternPerm.ofPerm hn σ ∧ D.size + M.size = n ∧
      (D.IsSeparablePerm ∧ AvoidsPOP D.perm (flatTopPOP j) ∧ AvoidsPOP D.perm (flatBotPOP l)) ∧
      (M.IsSeparablePerm ∧ AvoidsPOP M.perm (flatTopPOP j) ∧ AvoidsPOP M.perm (flatBotPOP l) ∧
        rightOfMax M = i ∧ secondMaxLeft M ∧ M.IsSumIrreducible) := by
  have hDeq := redPref_directSum_redTail hn hnotirr
  have hMirr := redTail_irr hn σ
  rw [sepFlatLeftPred_iff_ofPerm hn σ] at hL
  obtain ⟨⟨hDsep, hDtop, hDbot⟩, ⟨hMsep, hMtop, hMbot, hMright⟩⟩ :=
    (reducible_split_iff hj2 hl2 (redPref hn σ) (redTail hn σ)).mp
      ⟨hDeq ▸ hL.1, hDeq ▸ hL.2.1, hDeq ▸ hL.2.2.1, hDeq ▸ hL.2.2.2.1⟩
  have hM2 : 2 ≤ (redTail hn σ).size := by
    have : (redTail hn σ).size - 1 - (maxPos (redTail hn σ)).val = i := hMright
    omega
  have hMleft : secondMaxLeft (redTail hn σ) :=
    (secondMaxLeft_directSum_iff (redPref hn σ) (redTail hn σ) hM2).mp (hDeq ▸ hL.2.2.2.2)
  have htot : (redPref hn σ).size + (redTail hn σ).size = n := by
    rw [← PatternPerm.size_directSum, hDeq, PatternPerm.size_ofPerm]
  exact ⟨hDeq, htot, ⟨hDsep, hDtop, hDbot⟩, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩

private lemma sepFlatRight_red_props {j l i n : ℕ} (hj2 : 2 ≤ j) (hl2 : 2 ≤ l) (hi1 : 1 ≤ i)
    (hn : 0 < n) {σ : Equiv.Perm (Fin n)} (hR : SepFlatRightPred j l i n σ)
    (hnotirr : ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible) :
    let D := redPref hn σ
    let M := redTail hn σ
    D.directSum M = PatternPerm.ofPerm hn σ ∧ D.size + M.size = n ∧
      (D.IsSeparablePerm ∧ AvoidsPOP D.perm (flatTopPOP j) ∧ AvoidsPOP D.perm (flatBotPOP l)) ∧
      (M.IsSeparablePerm ∧ AvoidsPOP M.perm (flatTopPOP j) ∧ AvoidsPOP M.perm (flatBotPOP l) ∧
        rightOfMax M = i ∧ secondMaxRight M ∧ M.IsSumIrreducible) := by
  have hDeq := redPref_directSum_redTail hn hnotirr
  have hMirr := redTail_irr hn σ
  rw [sepFlatRightPred_iff_ofPerm hn σ] at hR
  obtain ⟨⟨hDsep, hDtop, hDbot⟩, ⟨hMsep, hMtop, hMbot, hMright⟩⟩ :=
    (reducible_split_iff hj2 hl2 (redPref hn σ) (redTail hn σ)).mp
      ⟨hDeq ▸ hR.1, hDeq ▸ hR.2.1, hDeq ▸ hR.2.2.1, hDeq ▸ hR.2.2.2.1⟩
  have hM2 : 2 ≤ (redTail hn σ).size := by
    have : (redTail hn σ).size - 1 - (maxPos (redTail hn σ)).val = i := hMright
    omega
  have hMsec : secondMaxRight (redTail hn σ) :=
    (secondMaxRight_directSum_iff (redPref hn σ) (redTail hn σ) hM2).mp (hDeq ▸ hR.2.2.2.2)
  have htot : (redPref hn σ).size + (redTail hn σ).size = n := by
    rw [← PatternPerm.size_directSum, hDeq, PatternPerm.size_ofPerm]
  exact ⟨hDeq, htot, ⟨hDsep, hDtop, hDbot⟩, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩

end Helpers

/-! ### 2. Case 1 Coefficient Decomposition (`sum_filter_sepFlatLeftPred_eq`) -/

section CaseOneDecomposition

private lemma sum_filter_case1_irr {j l i n : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (hn : 0 < n) :
    ∑ σ ∈ (Finset.univ.filter (SepFlatLeftPred j l i n)).filter
        (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible), statWeight σ =
      ∑ a ∈ Finset.Icc 1 (l - 3),
        if n = a + i + 1 then
          varP * varQ * varU * varV *
            evalVars varP varQ varU 1 varS 1 (UPoly j i a) *
            evalVars varP varQ 1 varV varS varT (VPoly l a i)
        else 0 := by
  classical
  let Firr := (Finset.univ.filter (SepFlatLeftPred j l i n)).filter
    (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible)
  let leftA : Equiv.Perm (Fin n) → ℕ := fun σ ↦ (case1A (PatternPerm.ofPerm hn σ)).size
  have hmaps : ∀ σ ∈ Firr, leftA σ ∈ (Finset.Icc 1 (l - 3)).filter (fun a ↦ n = a + i + 1) := by
    intro σ hσ
    obtain ⟨hL, hirr⟩ := Finset.mem_filter.mp hσ
    have hL' := (sepFlatLeftPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hL).2
    obtain ⟨hMeq, hBsz, hA1, hAl, _⟩ :=
      case1_irreducible_split hj3 hl3 hl5 hi1 hL'.1 hirr hL'.2.1 hL'.2.2.1 hL'.2.2.2.1 hL'.2.2.2.2
    have hMsz : (PatternPerm.ofPerm hn σ).size =
        (case1A (PatternPerm.ofPerm hn σ)).size + 1 + (case1B (PatternPerm.ofPerm hn σ)).size := by
      conv_lhs => rw [hMeq]
      simp [PatternPerm.size_skewSum, PatternPerm.size_appendTop]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA1, hAl⟩, ?_⟩
    dsimp only [leftA] at *; rw [PatternPerm.size_ofPerm] at hMsz; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨ha1, hal⟩ := Finset.mem_Icc.mp ha
  split_ifs with hneq
  · simp only [UPoly_def, sepTopCoeff_def, coeff_sepTopGF_filter,
      VPoly_def, sepBotCoeff_def, coeff_sepBotGF_filter, map_sum]
    rw [mul_sum_two]
    refine Finset.sum_bij'
      (fun σ hσ ↦
        let π := PatternPerm.ofPerm hn σ
        have hAsz : (case1A π).size = a := (Finset.mem_filter.mp hσ).2
        have hBsz : (case1B π).size = i := by
          obtain ⟨hL, hirr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
          have hL' := (sepFlatLeftPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hL).2
          exact (case1_irreducible_split hj3 hl3 hl5 hi1 hL'.1 hirr hL'.2.1 hL'.2.2.1
            hL'.2.2.2.1 hL'.2.2.2.2).2.1
        (permOfPattern (case1A π) hAsz, permOfPattern (case1B π) hBsz))
      (fun p _ ↦
        let A := PatternPerm.ofPerm ha1 p.1
        let B := PatternPerm.ofPerm hi1 p.2
        have hMsz : (A.appendTop.skewSum B).size = n := by
          simp [A, B, PatternPerm.size_skewSum, PatternPerm.size_appendTop]; omega
        permOfPattern (A.appendTop.skewSum B) hMsz)
      (fun σ hσ ↦ ?_) (fun p hp ↦ ?_) (fun σ hσ ↦ ?_) (fun p _ ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hσF, hAsz⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hL, hirr⟩ := Finset.mem_filter.mp hσF
      have hL' := (sepFlatLeftPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hL).2
      obtain ⟨_, _, _, _, hAsep, hAtop, hBsep, hBbot⟩ :=
        case1_irreducible_split hj3 hl3 hl5 hi1 hL'.1 hirr hL'.2.1 hL'.2.2.1 hL'.2.2.2.1 hL'.2.2.2.2
      have hAsz' : (case1A (PatternPerm.ofPerm hn σ)).size = a := hAsz
      rw [hAsz'] at hBbot
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [sepTopPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
        exact ⟨hAsep, hAtop⟩
      · rw [sepBotPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
        exact ⟨hBsep, hBbot⟩
    · obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
      have hA := (Finset.mem_filter.mp hpA).2; rw [sepTopPred_def] at hA
      have hB := (Finset.mem_filter.mp hpB).2; rw [sepBotPred_def] at hB
      let A := PatternPerm.ofPerm ha1 p.1
      let B := PatternPerm.ofPerm hi1 p.2
      obtain ⟨hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
        case1_irreducible_construct hj3 hl3 hij ha1 hal rfl rfl
          ((PatternPerm.isSeparablePerm_iff_perm A).mpr hA.1) hA.2
          ((PatternPerm.isSeparablePerm_iff_perm B).mpr hB.1) hB.2
      have hMsz : (A.appendTop.skewSum B).size = n := by
        simp [A, B, PatternPerm.size_skewSum, PatternPerm.size_appendTop]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ?_⟩, ?_⟩, ?_⟩
      · rw [sepFlatLeftPred_iff_pattern hn _ hMsz]; exact ⟨hMsep, hMtop, hMbot, hMright, hMleft⟩
      · rwa [ofPerm_permOfPattern hn]
      · dsimp only [leftA]; rw [ofPerm_permOfPattern hn, case1A_recover]; rfl
    · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hL, hirr⟩ := Finset.mem_filter.mp hσF
      have hL' := (sepFlatLeftPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hL).2
      obtain ⟨hMeq, _⟩ :=
        case1_irreducible_split hj3 hl3 hl5 hi1 hL'.1 hirr hL'.2.1 hL'.2.2.1 hL'.2.2.2.1 hL'.2.2.2.2
      refine PatternPerm.ofPerm_injective hn ?_
      rw [ofPerm_permOfPattern hn, ofPerm_permOfPattern ha1, ofPerm_permOfPattern hi1, ← hMeq]
    · refine Prod.ext ?_ ?_
      · refine PatternPerm.ofPerm_injective ha1 ?_
        rw [ofPerm_permOfPattern ha1, ofPerm_permOfPattern hn, case1A_recover]
      · refine PatternPerm.ofPerm_injective hi1 ?_
        rw [ofPerm_permOfPattern hi1, ofPerm_permOfPattern hn, case1B_recover]
    · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hL, hirr⟩ := Finset.mem_filter.mp hσF
      have hL' := (sepFlatLeftPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hL).2
      obtain ⟨hMeq, _⟩ :=
        case1_irreducible_split hj3 hl3 hl5 hi1 hL'.1 hirr hL'.2.1 hL'.2.2.1 hL'.2.2.2.1 hL'.2.2.2.2
      have hsw := statWeight_perm_case1_noC (case1A (PatternPerm.ofPerm hn σ))
        (case1B (PatternPerm.ofPerm hn σ))
      rw [← hMeq] at hsw
      rw [statWeight_permOfPattern, statWeight_permOfPattern]
      exact hsw
  · rfl

private lemma sum_filter_case1_red {j l i n : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (hn : 0 < n) :
    ∑ σ ∈ (Finset.univ.filter (SepFlatLeftPred j l i n)).filter
        (fun σ ↦ ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible), statWeight σ =
      ∑ a ∈ Finset.Icc 1 (l - 3),
        if a + i + 1 < n then
          varP ^ 2 * varQ * varU * varV *
            evalVars varP varQ varU 1 1 1 (UPoly j i a) *
            evalVars varP varQ 1 varV 1 varT (VPoly l a i) *
            evalV1 (PowerSeries.coeff (n - (a + i + 1)) (sepFlatGF j l))
        else 0 := by
  classical
  let Fred := (Finset.univ.filter (SepFlatLeftPred j l i n)).filter
    (fun σ ↦ ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible)
  let leftA : Equiv.Perm (Fin n) → ℕ := fun σ ↦ (case1A (redTail hn σ)).size
  have hmaps : ∀ σ ∈ Fred, leftA σ ∈ (Finset.Icc 1 (l - 3)).filter (fun a ↦ a + i + 1 < n) := by
    intro σ hσ
    obtain ⟨hL, hnotirr⟩ := Finset.mem_filter.mp hσ
    obtain ⟨_, htot, _, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
      sepFlatLeft_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hL).2 hnotirr
    obtain ⟨hMeq, hBsz, hA1, hAl, _⟩ :=
      case1_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMleft
    have hMsz : (redTail hn σ).size = (case1A (redTail hn σ)).size + 1 +
        (case1B (redTail hn σ)).size := by
      conv_lhs => rw [hMeq]; simp [PatternPerm.size_skewSum, PatternPerm.size_appendTop]
    have hD1 := (redPref hn σ).size_pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA1, hAl⟩, ?_⟩
    dsimp only [leftA] at *; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨ha1, hal⟩ := Finset.mem_Icc.mp ha
  split_ifs with hlt
  · let d := n - (a + i + 1)
    have hd1 : 0 < d := by omega
    simp only [UPoly_def, sepTopCoeff_def, coeff_sepTopGF_filter,
      VPoly_def, sepBotCoeff_def, coeff_sepBotGF_filter, coeff_sepFlatGF_filter, map_sum]
    rw [mul_sum_three]
    refine Finset.sum_bij'
      (fun σ hσ ↦
        have hAsz : (case1A (redTail hn σ)).size = a := (Finset.mem_filter.mp hσ).2
        have hBsz : (case1B (redTail hn σ)).size = i := by
          obtain ⟨hL, hnotirr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
          obtain ⟨_, _, _, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
            sepFlatLeft_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hL).2 hnotirr
          exact (case1_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot
            hMright hMleft).2.1
        have hDsz : (redPref hn σ).size = d := by
          obtain ⟨hL, hnotirr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
          obtain ⟨_, htot, _, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
            sepFlatLeft_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hL).2 hnotirr
          have hMeq :=
            (case1_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMleft).1
          have hMsz : (redTail hn σ).size = a + 1 + i := by
            conv_lhs => rw [hMeq]
            simp [PatternPerm.size_skewSum, PatternPerm.size_appendTop, hAsz, hBsz]
          dsimp only [d]; omega
        ((permOfPattern (case1A (redTail hn σ)) hAsz,
          permOfPattern (case1B (redTail hn σ)) hBsz), permOfPattern (redPref hn σ) hDsz))
      (fun p _ ↦
        let A := PatternPerm.ofPerm ha1 p.1.1
        let B := PatternPerm.ofPerm hi1 p.1.2
        let D := PatternPerm.ofPerm hd1 p.2
        have hsz : (D.directSum (A.appendTop.skewSum B)).size = n := by
          simp [A, B, D, PatternPerm.size_directSum, PatternPerm.size_skewSum,
            PatternPerm.size_appendTop, d]; omega
        permOfPattern (D.directSum (A.appendTop.skewSum B)) hsz)
      (fun σ hσ ↦ ?_) (fun p hp ↦ ?_) (fun σ hσ ↦ ?_) (fun p _ ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hσF, hAsz⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hL, hnotirr⟩ := Finset.mem_filter.mp hσF
      obtain ⟨_, _, ⟨hDsep, hDtop, hDbot⟩, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
        sepFlatLeft_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hL).2 hnotirr
      obtain ⟨_, _, _, _, hAsep, hAtop, hBsep, hBbot⟩ :=
        case1_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMleft
      have hAsz' : (case1A (redTail hn σ)).size = a := hAsz
      rw [hAsz'] at hBbot
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [sepTopPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
        exact ⟨hAsep, hAtop⟩
      · rw [sepBotPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
        exact ⟨hBsep, hBbot⟩
      · rw [sepFlatPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern,
          avoidsPOP_permOfPattern]
        exact ⟨hDsep, hDtop, hDbot⟩
    · obtain ⟨hpAB, hpD⟩ := Finset.mem_product.mp hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
      have hA := (Finset.mem_filter.mp hpA).2; rw [sepTopPred_def] at hA
      have hB := (Finset.mem_filter.mp hpB).2; rw [sepBotPred_def] at hB
      have hD := (Finset.mem_filter.mp hpD).2; rw [sepFlatPred_def] at hD
      let A := PatternPerm.ofPerm ha1 p.1.1
      let B := PatternPerm.ofPerm hi1 p.1.2
      let D := PatternPerm.ofPerm hd1 p.2
      obtain ⟨hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
        case1_irreducible_construct hj3 hl3 hij ha1 hal rfl rfl
          ((PatternPerm.isSeparablePerm_iff_perm A).mpr hA.1) hA.2
          ((PatternPerm.isSeparablePerm_iff_perm B).mpr hB.1) hB.2
      obtain ⟨hsep, htop, hbot, hright⟩ :=
        (reducible_split_iff (by omega) (by omega) D (A.appendTop.skewSum B)).mpr
          ⟨⟨(PatternPerm.isSeparablePerm_iff_perm D).mpr hD.1, hD.2.1, hD.2.2⟩,
           ⟨hMsep, hMtop, hMbot, hMright⟩⟩
      have hM2 : 2 ≤ (A.appendTop.skewSum B).size := by
        simp [PatternPerm.size_skewSum, PatternPerm.size_appendTop, A, B]; omega
      have hleft := (secondMaxLeft_directSum_iff D _ hM2).mpr hMleft
      have hsz : (D.directSum (A.appendTop.skewSum B)).size = n := by
        simp [A, B, D, PatternPerm.size_directSum, PatternPerm.size_skewSum,
          PatternPerm.size_appendTop, d]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ?_⟩, ?_⟩, ?_⟩
      · rw [sepFlatLeftPred_iff_pattern hn _ hsz]; exact ⟨hsep, htop, hbot, hright, hleft⟩
      · rw [ofPerm_permOfPattern hn]
        intro hirr; exact hirr (PatternPerm.isSumReducible_directSum _ _)
      · dsimp only [leftA]; rw [redTail_of_directSum hn hsz hMirr, case1A_recover]; rfl
    · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hL, hnotirr⟩ := Finset.mem_filter.mp hσF
      obtain ⟨hDeq, _, _, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
        sepFlatLeft_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hL).2 hnotirr
      have hMeq :=
        (case1_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMleft).1
      refine PatternPerm.ofPerm_injective hn ?_
      rw [ofPerm_permOfPattern hn, ofPerm_permOfPattern ha1, ofPerm_permOfPattern hi1,
        ofPerm_permOfPattern hd1, ← hMeq, hDeq]
    · have hMirr := isSumIrreducible_skewSum (PatternPerm.ofPerm ha1 p.1.1).appendTop
        (PatternPerm.ofPerm hi1 p.1.2)
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · refine PatternPerm.ofPerm_injective ha1 ?_
        rw [ofPerm_permOfPattern ha1, redTail_of_directSum hn _ hMirr, case1A_recover]
      · refine PatternPerm.ofPerm_injective hi1 ?_
        rw [ofPerm_permOfPattern hi1, redTail_of_directSum hn _ hMirr, case1B_recover]
      · refine PatternPerm.ofPerm_injective hd1 ?_
        rw [ofPerm_permOfPattern hd1, redPref_of_directSum hn _ hMirr]
    · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hL, hnotirr⟩ := Finset.mem_filter.mp hσF
      obtain ⟨hDeq, _, _, hMsep, hMtop, hMbot, hMright, hMleft, hMirr⟩ :=
        sepFlatLeft_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hL).2 hnotirr
      have hMeq :=
        (case1_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMleft).1
      have hsw := statWeight_perm_case1_withC (redPref hn σ) (case1A (redTail hn σ))
        (case1B (redTail hn σ))
      rw [← hMeq, hDeq] at hsw
      rw [statWeight_permOfPattern, statWeight_permOfPattern, statWeight_permOfPattern]
      exact hsw
  · rfl

/-- Coefficient-level sum identity for the Case 1 slice `SepFlatLeftPred j l i n`. -/
theorem sum_filter_sepFlatLeftPred_eq {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (n : ℕ) :
    ∑ σ ∈ Finset.univ.filter (SepFlatLeftPred j l i n), statWeight σ =
      (∑ a ∈ Finset.Icc 1 (l - 3),
        if n = a + i + 1 then
          varP * varQ * varU * varV *
            evalVars varP varQ varU 1 varS 1 (UPoly j i a) *
            evalVars varP varQ 1 varV varS varT (VPoly l a i)
        else 0) +
      (∑ a ∈ Finset.Icc 1 (l - 3),
        if a + i + 1 < n then
          varP ^ 2 * varQ * varU * varV *
            evalVars varP varQ varU 1 1 1 (UPoly j i a) *
            evalVars varP varQ 1 varV 1 varT (VPoly l a i) *
            evalV1 (PowerSeries.coeff (n - (a + i + 1)) (sepFlatGF j l))
        else 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hno : ∀ σ : Equiv.Perm (Fin 0), ¬ SepFlatLeftPred j l i 0 σ :=
      fun _ ⟨_, hn', _⟩ ↦ Nat.lt_irrefl 0 hn'
    simp [hno]
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (SepFlatLeftPred j l i n))
      (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible)]
    rw [sum_filter_case1_irr hj3 hl3 hl5 hi1 hij hn,
      sum_filter_case1_red hj3 hl3 hl5 hi1 hij hn]

end CaseOneDecomposition

/-! ### 3. Case 2 Coefficient Decomposition (`sum_filter_sepFlatRightPred_eq`) -/

section CaseTwoDecomposition

private lemma sum_filter_case2a_irr {j l i n : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (hn : 0 < n) :
    ∑ σ ∈ ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
        (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible)).filter
        (fun σ ↦ (maxPos (PatternPerm.ofPerm hn σ)).val = 0), statWeight σ =
      if n = i + 1 then
        varQ * varU * varV * varS * evalVars varP varQ 1 varV varS varT (WPoly l i)
      else 0 := by
  classical
  by_cases hneq : n = i + 1
  · rw [ite_eq_left hneq]
    simp only [WPoly_def, sepBotCoeff_def, coeff_sepBotGF_filter, map_sum, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun σ hσ ↦
        let π := PatternPerm.ofPerm hn σ
        have hRsz : (case2aR π).size = i := by
          obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
          obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
          have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
          rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
              hR'.2.2.2.1 hR'.2.2.2.2 with
            ⟨_, _, hRsz, _⟩ | ⟨hpos, _⟩
          · exact hRsz
          · exact absurd hmax (Nat.ne_of_gt hpos)
        permOfPattern (case2aR π) hRsz)
      (fun R _ ↦
        let R' := PatternPerm.ofPerm hi1 R
        have hsz : (PatternPerm.perm1.skewSum R').size = n := by
          simp [R', PatternPerm.size_skewSum, PatternPerm.size_perm1]; omega
        permOfPattern (PatternPerm.perm1.skewSum R') hsz)
      (fun σ hσ ↦ ?_) (fun R hR ↦ ?_) (fun σ hσ ↦ ?_) (fun R _ ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
      have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
      rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
          hR'.2.2.2.1 hR'.2.2.2.2 with
        ⟨_, _, _, hRsep, hRbot⟩ | ⟨hpos, _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [sepBotPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
        exact ⟨hRsep, hRbot⟩
      · exact absurd hmax (Nat.ne_of_gt hpos)
    · have hR' := (Finset.mem_filter.mp hR).2; rw [sepBotPred_def] at hR'
      let R' := PatternPerm.ofPerm hi1 R
      obtain ⟨hsep, htop, hbot, hright, hsec, hirr, hmax⟩ :=
        case2a_construct hj3 hl3 hij rfl ((PatternPerm.isSeparablePerm_iff_perm R').mpr hR'.1) hR'.2
      have hsz : (PatternPerm.perm1.skewSum R').size = n := by
        simp [R', PatternPerm.size_skewSum, PatternPerm.size_perm1]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ?_⟩, ?_⟩, ?_⟩
      · rw [sepFlatRightPred_iff_pattern hn _ hsz]; exact ⟨hsep, htop, hbot, hright, hsec⟩
      · rwa [ofPerm_permOfPattern hn]
      · rwa [ofPerm_permOfPattern hn]
    · obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
      have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
      rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
          hR'.2.2.2.1 hR'.2.2.2.2 with
        ⟨_, hMeq, _⟩ | ⟨hpos, _⟩
      · refine PatternPerm.ofPerm_injective hn ?_
        rw [ofPerm_permOfPattern hn, ofPerm_permOfPattern hi1, ← hMeq]
      · exact absurd hmax (Nat.ne_of_gt hpos)
    · refine PatternPerm.ofPerm_injective hi1 ?_
      rw [ofPerm_permOfPattern hi1, ofPerm_permOfPattern hn, case2aR_recover]
    · obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
      have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
      rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
          hR'.2.2.2.1 hR'.2.2.2.2 with
        ⟨_, hMeq, _⟩ | ⟨hpos, _⟩
      · have hsw := statWeight_perm_case2a_noD (case2aR (PatternPerm.ofPerm hn σ))
        rw [← hMeq] at hsw
        rw [statWeight_permOfPattern]
        exact hsw
      · exact absurd hmax (Nat.ne_of_gt hpos)
  · rw [ite_eq_right hneq]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    exfalso
    obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
    have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
    rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
        hR'.2.2.2.1 hR'.2.2.2.2 with
      ⟨_, hMeq, hRsz, _⟩ | ⟨hpos, _⟩
    · have hsz : (PatternPerm.ofPerm hn σ).size = 1 + (case2aR (PatternPerm.ofPerm hn σ)).size := by
        conv_lhs => rw [hMeq]
        simp [PatternPerm.size_skewSum, PatternPerm.size_perm1]
      rw [PatternPerm.size_ofPerm] at hsz; omega
    · exact absurd hmax (Nat.ne_of_gt hpos)

private lemma sum_filter_case2a_red {j l i n : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (hn : 0 < n) :
    ∑ σ ∈ ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
        (fun σ ↦ ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible)).filter
        (fun σ ↦ (maxPos (redTail hn σ)).val = 0), statWeight σ =
      if i + 1 < n then
        varP * varQ * varU * varV *
          evalVars varP varQ 1 varV 1 varT (WPoly l i) *
          evalV1 (PowerSeries.coeff (n - (i + 1)) (sepFlatGF j l))
      else 0 := by
  classical
  by_cases hlt : i + 1 < n
  · rw [ite_eq_left hlt]
    let d := n - (i + 1)
    have hd1 : 0 < d := by omega
    simp only [WPoly_def, sepBotCoeff_def, coeff_sepBotGF_filter,
      coeff_sepFlatGF_filter, map_sum]
    rw [mul_sum_two]
    refine Finset.sum_bij'
      (fun σ hσ ↦
        have hRsz : (case2aR (redTail hn σ)).size = i := by
          obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
          obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
          obtain ⟨_, _, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
            sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
          rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot
              hMright hMsec with
            ⟨_, _, hRsz, _⟩ | ⟨hpos, _⟩
          · exact hRsz
          · exact absurd hmax (Nat.ne_of_gt hpos)
        have hDsz : (redPref hn σ).size = d := by
          obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
          obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
          obtain ⟨_, htot, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
            sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
          rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot
              hMright hMsec with
            ⟨_, hMeq, _⟩ | ⟨hpos, _⟩
          · have hMsz : (redTail hn σ).size = 1 + i := by
              conv_lhs => rw [hMeq]
              simp [PatternPerm.size_skewSum, PatternPerm.size_perm1, hRsz]
            dsimp only [d]; omega
          · exact absurd hmax (Nat.ne_of_gt hpos)
        (permOfPattern (case2aR (redTail hn σ)) hRsz, permOfPattern (redPref hn σ) hDsz))
      (fun p _ ↦
        let R' := PatternPerm.ofPerm hi1 p.1
        let D := PatternPerm.ofPerm hd1 p.2
        have hsz : (D.directSum (PatternPerm.perm1.skewSum R')).size = n := by
          simp [R', D, PatternPerm.size_directSum, PatternPerm.size_skewSum,
            PatternPerm.size_perm1, d]; omega
        permOfPattern (D.directSum (PatternPerm.perm1.skewSum R')) hsz)
      (fun σ hσ ↦ ?_) (fun p hp ↦ ?_) (fun σ hσ ↦ ?_) (fun p _ ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
      obtain ⟨_, _, ⟨hDsep, hDtop, hDbot⟩, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
        sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
      rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
        ⟨_, _, _, hRsep, hRbot⟩ | ⟨hpos, _⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [sepBotPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
          exact ⟨hRsep, hRbot⟩
        · rw [sepFlatPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern,
            avoidsPOP_permOfPattern]
          exact ⟨hDsep, hDtop, hDbot⟩
      · exact absurd hmax (Nat.ne_of_gt hpos)
    · obtain ⟨hpR, hpD⟩ := Finset.mem_product.mp hp
      have hR := (Finset.mem_filter.mp hpR).2; rw [sepBotPred_def] at hR
      have hD := (Finset.mem_filter.mp hpD).2; rw [sepFlatPred_def] at hD
      let R' := PatternPerm.ofPerm hi1 p.1
      let D := PatternPerm.ofPerm hd1 p.2
      obtain ⟨hMsep, hMtop, hMbot, hMright, hMsec, hMirr, hmax⟩ :=
        case2a_construct hj3 hl3 hij rfl ((PatternPerm.isSeparablePerm_iff_perm R').mpr hR.1) hR.2
      obtain ⟨hsep, htop, hbot, hright⟩ :=
        (reducible_split_iff (by omega) (by omega) D (PatternPerm.perm1.skewSum R')).mpr
          ⟨⟨(PatternPerm.isSeparablePerm_iff_perm D).mpr hD.1, hD.2.1, hD.2.2⟩,
           ⟨hMsep, hMtop, hMbot, hMright⟩⟩
      have hM2 : 2 ≤ (PatternPerm.perm1.skewSum R').size := by
        simp [PatternPerm.size_skewSum, PatternPerm.size_perm1, R']; omega
      have hsec := (secondMaxRight_directSum_iff D _ hM2).mpr hMsec
      have hsz : (D.directSum (PatternPerm.perm1.skewSum R')).size = n := by
        simp [R', D, PatternPerm.size_directSum, PatternPerm.size_skewSum,
          PatternPerm.size_perm1, d]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ?_⟩, ?_⟩, ?_⟩
      · rw [sepFlatRightPred_iff_pattern hn _ hsz]; exact ⟨hsep, htop, hbot, hright, hsec⟩
      · rw [ofPerm_permOfPattern hn]
        intro hirr; exact hirr (PatternPerm.isSumReducible_directSum _ _)
      · rw [redTail_of_directSum hn hsz hMirr]; exact hmax
    · obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
      obtain ⟨hDeq, _, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
        sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
      rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
        ⟨_, hMeq, _⟩ | ⟨hpos, _⟩
      · refine PatternPerm.ofPerm_injective hn ?_
        rw [ofPerm_permOfPattern hn, ofPerm_permOfPattern hi1, ofPerm_permOfPattern hd1,
          ← hMeq, hDeq]
      · exact absurd hmax (Nat.ne_of_gt hpos)
    · have hMirr := isSumIrreducible_perm1_skewSum (PatternPerm.ofPerm hi1 p.1)
      refine Prod.ext ?_ ?_
      · refine PatternPerm.ofPerm_injective hi1 ?_
        rw [ofPerm_permOfPattern hi1, redTail_of_directSum hn _ hMirr, case2aR_recover]
      · refine PatternPerm.ofPerm_injective hd1 ?_
        rw [ofPerm_permOfPattern hd1, redPref_of_directSum hn _ hMirr]
    · obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
      obtain ⟨hDeq, _, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
        sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
      rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
        ⟨_, hMeq, _⟩ | ⟨hpos, _⟩
      · have hsw := statWeight_perm_case2a_withD (redPref hn σ) (case2aR (redTail hn σ))
        rw [← hMeq, hDeq] at hsw
        rw [statWeight_permOfPattern, statWeight_permOfPattern]
        exact hsw
      · exact absurd hmax (Nat.ne_of_gt hpos)
  · rw [ite_eq_right hlt]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    exfalso
    obtain ⟨hF, hmax⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
    obtain ⟨_, htot, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
      sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
    rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
      ⟨_, hMeq, hRsz, _⟩ | ⟨hpos, _⟩
    · have hMsz : (redTail hn σ).size = 1 + i := by
        conv_lhs => rw [hMeq]; simp [PatternPerm.size_skewSum, PatternPerm.size_perm1, hRsz]
      have hD1 := (redPref hn σ).size_pos
      omega
    · exact absurd hmax (Nat.ne_of_gt hpos)

private lemma sum_Icc_filter_le {l h : ℕ} (hh1 : 1 ≤ h) (f : ℕ → CoeffPoly) :
    (∑ m ∈ Finset.Icc 1 (l - 4), if m ≤ l - h - 3 then f m else 0) =
      ∑ m ∈ Finset.Icc 1 (l - h - 3), f m := by
  rw [← Finset.sum_filter, show (Finset.Icc 1 (l - 4)).filter (fun m ↦ m ≤ l - h - 3) =
      Finset.Icc 1 (l - h - 3) from by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]

private lemma sum_filter_case2b_irr {j l i n : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (hn : 0 < n) :
    ∑ σ ∈ ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
        (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible)).filter
        (fun σ ↦ (maxPos (PatternPerm.ofPerm hn σ)).val ≠ 0), statWeight σ =
      ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          if n = m + i + 1 then
            varP * varQ ^ 2 * varU * varV *
              evalVars varP varQ 1 varV 1 1 (XPoly h) *
              evalVars varP varQ varU 1 varS 1 (ZPoly j i h m) *
              evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))
          else 0 := by
  classical
  let G2b := ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
    (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible)).filter
    (fun σ ↦ (maxPos (PatternPerm.ofPerm hn σ)).val ≠ 0)
  let pairHM : Equiv.Perm (Fin n) → ℕ × ℕ := fun σ ↦
    ((case2bA (PatternPerm.ofPerm hn σ)).size, (case2bB (PatternPerm.ofPerm hn σ)).size)
  let T := (Finset.Icc 1 (min (i - 1) (l - 4)) ×ˢ Finset.Icc 1 (l - 4)).filter
    (fun p ↦ p.2 ≤ l - p.1 - 3 ∧ n = p.2 + i + 1)
  have hmaps : ∀ σ ∈ G2b, pairHM σ ∈ T := by
    intro σ hσ
    obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
    have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
    rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
        hR'.2.2.2.1 hR'.2.2.2.2 with
      ⟨hmax0, _⟩ | ⟨_, hMeq, hA1, hAl, hB1, hBm, hRsz, _⟩
    · exact absurd hmax0 hne
    · have hMsz : (PatternPerm.ofPerm hn σ).size =
          (case2bB (PatternPerm.ofPerm hn σ)).size +
            (1 + (case2bA (PatternPerm.ofPerm hn σ)).size) +
            (case2bR (PatternPerm.ofPerm hn σ)).size := by
        conv_lhs => rw [hMeq]
        simp [PatternPerm.size_skewSum, PatternPerm.size_directSum, PatternPerm.size_perm1]
      rw [PatternPerm.size_ofPerm] at hMsz
      have hAl1 : (case2bA (PatternPerm.ofPerm hn σ)).size ≤ i - 1 :=
        le_trans hAl (min_le_left _ _)
      have hAl2 : (case2bA (PatternPerm.ofPerm hn σ)).size ≤ l - 4 :=
        le_trans hAl (min_le_right _ _)
      have hBm4 : (case2bB (PatternPerm.ofPerm hn σ)).size ≤ l - 4 := by omega
      dsimp only [pairHM]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hA1, hAl⟩,
        Finset.mem_Icc.mpr ⟨hB1, hBm4⟩⟩, hBm, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  obtain ⟨hh1, hhmin⟩ := Finset.mem_Icc.mp hh
  rw [← sum_Icc_filter_le hh1]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  by_cases hml : m ≤ l - h - 3
  · simp only [hml, true_and]
    split_ifs with hneq
    · have hih : 0 < i - h := by have : h ≤ i - 1 := le_trans hhmin (min_le_left _ _); omega
      simp only [XPoly_def, sepCoeff_def, coeff_sepGF_filter,
        ZPoly_def, sepTopCoeff_def, coeff_sepTopGF_filter,
        YPoly_def, sepBotCoeff_def, coeff_sepBotGF_filter, map_sum]
      rw [mul_sum_three]
      refine Finset.sum_bij'
        (fun σ hσ ↦
          let π := PatternPerm.ofPerm hn σ
          have hpair : pairHM σ = (h, m) := (Finset.mem_filter.mp hσ).2
          have hAsz : (case2bA π).size = h := congrArg Prod.fst hpair
          have hBsz : (case2bB π).size = m := congrArg Prod.snd hpair
          have hRsz : (case2bR π).size = i - h := by
            obtain ⟨hF, hne⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
            obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
            have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
            rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
                hR'.2.2.2.1 hR'.2.2.2.2 with
              ⟨hmax0, _⟩ | ⟨_, _, _, _, _, _, hRsz', _⟩
            · exact absurd hmax0 hne
            · rw [hRsz', hAsz]
          ((permOfPattern (case2bA π) hAsz, permOfPattern (case2bB π) hBsz),
            permOfPattern (case2bR π) hRsz))
        (fun p _ ↦
          let A := PatternPerm.ofPerm hh1 p.1.1
          let B := PatternPerm.ofPerm hm1 p.1.2
          let R' := PatternPerm.ofPerm hih p.2
          have hsz : ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R').size = n := by
            simp [A, B, R', PatternPerm.size_skewSum, PatternPerm.size_directSum,
              PatternPerm.size_perm1]; omega
          permOfPattern ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R') hsz)
        (fun σ hσ ↦ ?_) (fun p hp ↦ ?_) (fun σ hσ ↦ ?_) (fun p _ ↦ ?_) (fun σ hσ ↦ ?_)
      · obtain ⟨hσF, hpair⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσF
        obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
        have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
        rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
            hR'.2.2.2.1 hR'.2.2.2.2 with
          ⟨hmax0, _⟩ | ⟨_, _, _, _, _, _, _, hAsep, hBsep, hBtop, hRsep, hRbot⟩
        · exact absurd hmax0 hne
        · have hAsz : (case2bA (PatternPerm.ofPerm hn σ)).size = h := congrArg Prod.fst hpair
          have hBsz : (case2bB (PatternPerm.ofPerm hn σ)).size = m := congrArg Prod.snd hpair
          rw [hAsz] at hBtop hRbot; rw [hBsz] at hRbot
          refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [sepPred_def, isSeparablePerm_permOfPattern]; exact hAsep
          · rw [sepTopPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
            exact ⟨hBsep, hBtop⟩
          · rw [sepBotPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
            exact ⟨hRsep, hRbot⟩
      · obtain ⟨hpAB, hpR⟩ := Finset.mem_product.mp hp
        obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
        have hA := (Finset.mem_filter.mp hpA).2; rw [sepPred_def] at hA
        have hB := (Finset.mem_filter.mp hpB).2; rw [sepTopPred_def] at hB
        have hR := (Finset.mem_filter.mp hpR).2; rw [sepBotPred_def] at hR
        let A := PatternPerm.ofPerm hh1 p.1.1
        let B := PatternPerm.ofPerm hm1 p.1.2
        let R' := PatternPerm.ofPerm hih p.2
        obtain ⟨hsep, htop, hbot, hright, hsec, hirr, hmax⟩ :=
          case2b_construct hj3 hl3 hi1 hij hh1 hhmin hm1 hml rfl rfl rfl
            ((PatternPerm.isSeparablePerm_iff_perm A).mpr hA)
            ((PatternPerm.isSeparablePerm_iff_perm B).mpr hB.1) hB.2
            ((PatternPerm.isSeparablePerm_iff_perm R').mpr hR.1) hR.2
        have hsz : ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R').size = n := by
          simp [A, B, R', PatternPerm.size_skewSum, PatternPerm.size_directSum,
            PatternPerm.size_perm1]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [sepFlatRightPred_iff_pattern hn _ hsz]; exact ⟨hsep, htop, hbot, hright, hsec⟩
        · rwa [ofPerm_permOfPattern hn]
        · rw [ofPerm_permOfPattern hn]; exact Nat.ne_of_gt hmax
        · dsimp only [pairHM]; rw [ofPerm_permOfPattern hn, case2bA_recover, case2bB_recover]; rfl
      · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσF
        obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
        have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
        rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
            hR'.2.2.2.1 hR'.2.2.2.2 with
          ⟨hmax0, _⟩ | ⟨_, hMeq, _⟩
        · exact absurd hmax0 hne
        · refine PatternPerm.ofPerm_injective hn ?_
          rw [ofPerm_permOfPattern hn, ofPerm_permOfPattern hh1, ofPerm_permOfPattern hm1,
            ofPerm_permOfPattern hih, ← hMeq]
      · refine Prod.ext (Prod.ext ?_ ?_) ?_
        · refine PatternPerm.ofPerm_injective hh1 ?_
          rw [ofPerm_permOfPattern hh1, ofPerm_permOfPattern hn, case2bA_recover]
        · refine PatternPerm.ofPerm_injective hm1 ?_
          rw [ofPerm_permOfPattern hm1, ofPerm_permOfPattern hn, case2bB_recover]
        · refine PatternPerm.ofPerm_injective hih ?_
          rw [ofPerm_permOfPattern hih, ofPerm_permOfPattern hn, case2bR_recover]
      · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσF
        obtain ⟨hG, hirr⟩ := Finset.mem_filter.mp hF
        have hR' := (sepFlatRightPred_iff_ofPerm hn σ).mp (Finset.mem_filter.mp hG).2
        rcases case2_irreducible_split hj3 hl3 hl5 hi1 hR'.1 hirr hR'.2.1 hR'.2.2.1
            hR'.2.2.2.1 hR'.2.2.2.2 with
          ⟨hmax0, _⟩ | ⟨_, hMeq, _⟩
        · exact absurd hmax0 hne
        · have hsw := statWeight_perm_case2b_noD (case2bB (PatternPerm.ofPerm hn σ))
            (case2bA (PatternPerm.ofPerm hn σ)) (case2bR (PatternPerm.ofPerm hn σ))
          rw [← hMeq] at hsw
          rw [statWeight_permOfPattern, statWeight_permOfPattern, statWeight_permOfPattern]
          exact hsw
    · rfl
  · simp [hml]

private lemma sum_filter_case2b_red {j l i n : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (hn : 0 < n) :
    ∑ σ ∈ ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
        (fun σ ↦ ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible)).filter
        (fun σ ↦ (maxPos (redTail hn σ)).val ≠ 0), statWeight σ =
      ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          if m + i + 1 < n then
            varP ^ 2 * varQ ^ 2 * varU * varV *
              evalVars varP varQ 1 varV 1 1 (XPoly h) *
              evalVars varP varQ varU 1 1 1 (ZPoly j i h m) *
              evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h)) *
              evalV1 (PowerSeries.coeff (n - (m + i + 1)) (sepFlatGF j l))
          else 0 := by
  classical
  let G2b := ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
    (fun σ ↦ ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible)).filter
    (fun σ ↦ (maxPos (redTail hn σ)).val ≠ 0)
  let pairHM : Equiv.Perm (Fin n) → ℕ × ℕ := fun σ ↦
    ((case2bA (redTail hn σ)).size, (case2bB (redTail hn σ)).size)
  let T := (Finset.Icc 1 (min (i - 1) (l - 4)) ×ˢ Finset.Icc 1 (l - 4)).filter
    (fun p ↦ p.2 ≤ l - p.1 - 3 ∧ p.2 + i + 1 < n)
  have hmaps : ∀ σ ∈ G2b, pairHM σ ∈ T := by
    intro σ hσ
    obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
    obtain ⟨_, htot, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
      sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
    rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
      ⟨hmax0, _⟩ | ⟨_, hMeq, hA1, hAl, hB1, hBm, hRsz, _⟩
    · exact absurd hmax0 hne
    · have hMsz : (redTail hn σ).size = (case2bB (redTail hn σ)).size +
          (1 + (case2bA (redTail hn σ)).size) + (case2bR (redTail hn σ)).size := by
        conv_lhs => rw [hMeq]
        simp [PatternPerm.size_skewSum, PatternPerm.size_directSum, PatternPerm.size_perm1]
      have hD1 := (redPref hn σ).size_pos
      have hAl1 : (case2bA (redTail hn σ)).size ≤ i - 1 := le_trans hAl (min_le_left _ _)
      have hAl2 : (case2bA (redTail hn σ)).size ≤ l - 4 := le_trans hAl (min_le_right _ _)
      have hBm4 : (case2bB (redTail hn σ)).size ≤ l - 4 := by omega
      dsimp only [pairHM]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hA1, hAl⟩,
        Finset.mem_Icc.mpr ⟨hB1, hBm4⟩⟩, hBm, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  obtain ⟨hh1, hhmin⟩ := Finset.mem_Icc.mp hh
  rw [← sum_Icc_filter_le hh1]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  by_cases hml : m ≤ l - h - 3
  · simp only [hml, true_and]
    split_ifs with hlt
    · have hih : 0 < i - h := by have : h ≤ i - 1 := le_trans hhmin (min_le_left _ _); omega
      let d := n - (m + i + 1)
      have hd1 : 0 < d := by omega
      simp only [XPoly_def, sepCoeff_def, coeff_sepGF_filter,
        ZPoly_def, sepTopCoeff_def, coeff_sepTopGF_filter,
        YPoly_def, sepBotCoeff_def, coeff_sepBotGF_filter, coeff_sepFlatGF_filter, map_sum]
      rw [mul_sum_four]
      refine Finset.sum_bij'
        (fun σ hσ ↦
          have hpair : pairHM σ = (h, m) := (Finset.mem_filter.mp hσ).2
          have hAsz : (case2bA (redTail hn σ)).size = h := congrArg Prod.fst hpair
          have hBsz : (case2bB (redTail hn σ)).size = m := congrArg Prod.snd hpair
          have hRsz : (case2bR (redTail hn σ)).size = i - h := by
            obtain ⟨hF, hne⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
            obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
            obtain ⟨_, _, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
              sepFlatRight_red_props (by omega) (by omega) hi1 hn
                (Finset.mem_filter.mp hG).2 hnotirr
            rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot
                hMright hMsec with
              ⟨hmax0, _⟩ | ⟨_, _, _, _, _, _, hRsz', _⟩
            · exact absurd hmax0 hne
            · rw [hRsz', hAsz]
          have hDsz : (redPref hn σ).size = d := by
            obtain ⟨hF, hne⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
            obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
            obtain ⟨_, htot, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
              sepFlatRight_red_props (by omega) (by omega) hi1 hn
                (Finset.mem_filter.mp hG).2 hnotirr
            rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot
                hMright hMsec with
              ⟨hmax0, _⟩ | ⟨_, hMeq, _⟩
            · exact absurd hmax0 hne
            · have hMsz : (redTail hn σ).size = m + (1 + h) + (i - h) := by
                conv_lhs => rw [hMeq]
                simp [PatternPerm.size_skewSum, PatternPerm.size_directSum, PatternPerm.size_perm1,
                  hAsz, hBsz, hRsz]
              dsimp only [d]; omega
          (((permOfPattern (case2bA (redTail hn σ)) hAsz,
            permOfPattern (case2bB (redTail hn σ)) hBsz),
            permOfPattern (case2bR (redTail hn σ)) hRsz), permOfPattern (redPref hn σ) hDsz))
        (fun p _ ↦
          let A := PatternPerm.ofPerm hh1 p.1.1.1
          let B := PatternPerm.ofPerm hm1 p.1.1.2
          let R' := PatternPerm.ofPerm hih p.1.2
          let D := PatternPerm.ofPerm hd1 p.2
          have hsz : (D.directSum ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R')).size =
              n := by
            simp [A, B, R', D, PatternPerm.size_directSum, PatternPerm.size_skewSum,
              PatternPerm.size_perm1, d]; omega
          permOfPattern (D.directSum ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R')) hsz)
        (fun σ hσ ↦ ?_) (fun p hp ↦ ?_) (fun σ hσ ↦ ?_) (fun p _ ↦ ?_) (fun σ hσ ↦ ?_)
      · obtain ⟨hσF, hpair⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσF
        obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
        obtain ⟨_, _, ⟨hDsep, hDtop, hDbot⟩, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
          sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
        rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
          ⟨hmax0, _⟩ | ⟨_, _, _, _, _, _, _, hAsep, hBsep, hBtop, hRsep, hRbot⟩
        · exact absurd hmax0 hne
        · have hAsz : (case2bA (redTail hn σ)).size = h := congrArg Prod.fst hpair
          have hBsz : (case2bB (redTail hn σ)).size = m := congrArg Prod.snd hpair
          rw [hAsz] at hBtop hRbot; rw [hBsz] at hRbot
          refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [sepPred_def, isSeparablePerm_permOfPattern]; exact hAsep
          · rw [sepTopPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
            exact ⟨hBsep, hBtop⟩
          · rw [sepBotPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern]
            exact ⟨hRsep, hRbot⟩
          · rw [sepFlatPred_def, isSeparablePerm_permOfPattern, avoidsPOP_permOfPattern,
              avoidsPOP_permOfPattern]
            exact ⟨hDsep, hDtop, hDbot⟩
      · obtain ⟨hpABR, hpD⟩ := Finset.mem_product.mp hp
        obtain ⟨hpAB, hpR⟩ := Finset.mem_product.mp hpABR
        obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
        have hA := (Finset.mem_filter.mp hpA).2; rw [sepPred_def] at hA
        have hB := (Finset.mem_filter.mp hpB).2; rw [sepTopPred_def] at hB
        have hR := (Finset.mem_filter.mp hpR).2; rw [sepBotPred_def] at hR
        have hD := (Finset.mem_filter.mp hpD).2; rw [sepFlatPred_def] at hD
        let A := PatternPerm.ofPerm hh1 p.1.1.1
        let B := PatternPerm.ofPerm hm1 p.1.1.2
        let R' := PatternPerm.ofPerm hih p.1.2
        let D := PatternPerm.ofPerm hd1 p.2
        obtain ⟨hMsep, hMtop, hMbot, hMright, hMsec, hMirr, hmax⟩ :=
          case2b_construct hj3 hl3 hi1 hij hh1 hhmin hm1 hml rfl rfl rfl
            ((PatternPerm.isSeparablePerm_iff_perm A).mpr hA)
            ((PatternPerm.isSeparablePerm_iff_perm B).mpr hB.1) hB.2
            ((PatternPerm.isSeparablePerm_iff_perm R').mpr hR.1) hR.2
        obtain ⟨hsep, htop, hbot, hright⟩ :=
          (reducible_split_iff (by omega) (by omega) D
            ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R')).mpr
            ⟨⟨(PatternPerm.isSeparablePerm_iff_perm D).mpr hD.1, hD.2.1, hD.2.2⟩,
             ⟨hMsep, hMtop, hMbot, hMright⟩⟩
        have hM2 : 2 ≤ ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R').size := by
          simp [PatternPerm.size_skewSum, PatternPerm.size_directSum, PatternPerm.size_perm1,
            A, B, R']; omega
        have hsec := (secondMaxRight_directSum_iff D _ hM2).mpr hMsec
        have hsz : (D.directSum ((B.directSum (PatternPerm.perm1.skewSum A)).skewSum R')).size =
            n := by
          simp [A, B, R', D, PatternPerm.size_directSum, PatternPerm.size_skewSum,
            PatternPerm.size_perm1, d]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [sepFlatRightPred_iff_pattern hn _ hsz]; exact ⟨hsep, htop, hbot, hright, hsec⟩
        · rw [ofPerm_permOfPattern hn]
          intro hirr; exact hirr (PatternPerm.isSumReducible_directSum _ _)
        · rw [redTail_of_directSum hn hsz hMirr]; exact Nat.ne_of_gt hmax
        · dsimp only [pairHM]
          rw [redTail_of_directSum hn hsz hMirr, case2bA_recover, case2bB_recover]; rfl
      · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσF
        obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
        obtain ⟨hDeq, _, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
          sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
        rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
          ⟨hmax0, _⟩ | ⟨_, hMeq, _⟩
        · exact absurd hmax0 hne
        · refine PatternPerm.ofPerm_injective hn ?_
          rw [ofPerm_permOfPattern hn, ofPerm_permOfPattern hh1, ofPerm_permOfPattern hm1,
            ofPerm_permOfPattern hih, ofPerm_permOfPattern hd1, ← hMeq, hDeq]
      · have hMirr := isSumIrreducible_skewSum
          ((PatternPerm.ofPerm hm1 p.1.1.2).directSum
            (PatternPerm.perm1.skewSum (PatternPerm.ofPerm hh1 p.1.1.1)))
          (PatternPerm.ofPerm hih p.1.2)
        refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
        · refine PatternPerm.ofPerm_injective hh1 ?_
          rw [ofPerm_permOfPattern hh1, redTail_of_directSum hn _ hMirr, case2bA_recover]
        · refine PatternPerm.ofPerm_injective hm1 ?_
          rw [ofPerm_permOfPattern hm1, redTail_of_directSum hn _ hMirr, case2bB_recover]
        · refine PatternPerm.ofPerm_injective hih ?_
          rw [ofPerm_permOfPattern hih, redTail_of_directSum hn _ hMirr, case2bR_recover]
        · refine PatternPerm.ofPerm_injective hd1 ?_
          rw [ofPerm_permOfPattern hd1, redPref_of_directSum hn _ hMirr]
      · obtain ⟨hσF, _⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hF, hne⟩ := Finset.mem_filter.mp hσF
        obtain ⟨hG, hnotirr⟩ := Finset.mem_filter.mp hF
        obtain ⟨hDeq, _, _, hMsep, hMtop, hMbot, hMright, hMsec, hMirr⟩ :=
          sepFlatRight_red_props (by omega) (by omega) hi1 hn (Finset.mem_filter.mp hG).2 hnotirr
        rcases case2_irreducible_split hj3 hl3 hl5 hi1 hMsep hMirr hMtop hMbot hMright hMsec with
          ⟨hmax0, _⟩ | ⟨_, hMeq, _⟩
        · exact absurd hmax0 hne
        · have hsw := statWeight_perm_case2b_withD (redPref hn σ) (case2bB (redTail hn σ))
            (case2bA (redTail hn σ)) (case2bR (redTail hn σ))
          rw [← hMeq, hDeq] at hsw
          rw [statWeight_permOfPattern, statWeight_permOfPattern, statWeight_permOfPattern,
            statWeight_permOfPattern]
          exact hsw
    · rfl
  · simp [hml]

/-- Coefficient-level sum identity for the Case 2 slice `SepFlatRightPred j l i n`. -/
theorem sum_filter_sepFlatRightPred_eq {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) (n : ℕ) :
    ∑ σ ∈ Finset.univ.filter (SepFlatRightPred j l i n), statWeight σ =
      (if n = i + 1 then
        varQ * varU * varV * varS * evalVars varP varQ 1 varV varS varT (WPoly l i)
      else 0) +
      (if i + 1 < n then
        varP * varQ * varU * varV *
          evalVars varP varQ 1 varV 1 varT (WPoly l i) *
          evalV1 (PowerSeries.coeff (n - (i + 1)) (sepFlatGF j l))
      else 0) +
      (∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          if n = m + i + 1 then
            varP * varQ ^ 2 * varU * varV *
              evalVars varP varQ 1 varV 1 1 (XPoly h) *
              evalVars varP varQ varU 1 varS 1 (ZPoly j i h m) *
              evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))
          else 0) +
      (∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          if m + i + 1 < n then
            varP ^ 2 * varQ ^ 2 * varU * varV *
              evalVars varP varQ 1 varV 1 1 (XPoly h) *
              evalVars varP varQ varU 1 1 1 (ZPoly j i h m) *
              evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h)) *
              evalV1 (PowerSeries.coeff (n - (m + i + 1)) (sepFlatGF j l))
          else 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hno : ∀ σ : Equiv.Perm (Fin 0), ¬ SepFlatRightPred j l i 0 σ :=
      fun _ ⟨_, h2, _⟩ ↦ by omega
    simp [hno]
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (SepFlatRightPred j l i n))
      (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible)]
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
        (fun σ ↦ (PatternPerm.ofPerm hn σ).IsSumIrreducible))
      (fun σ ↦ (maxPos (PatternPerm.ofPerm hn σ)).val = 0)]
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ.filter (SepFlatRightPred j l i n)).filter
        (fun σ ↦ ¬ (PatternPerm.ofPerm hn σ).IsSumIrreducible))
      (fun σ ↦ (maxPos (redTail hn σ)).val = 0)]
    rw [sum_filter_case2a_irr hj3 hl3 hl5 hi1 hij hn,
      sum_filter_case2b_irr hj3 hl3 hl5 hi1 hij hn,
      sum_filter_case2a_red hj3 hl3 hl5 hi1 hij hn,
      sum_filter_case2b_red hj3 hl3 hl5 hi1 hij hn]
    ring

end CaseTwoDecomposition

end Papers.arxiv_2603_03474
