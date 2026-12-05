module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian
public import Papers.arxiv_2605_22813.SampleBased
public import Papers.arxiv_2605_22813.GLSampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Distance Soundness for Semi-Sample-Based Testers (Lemmas 5.6, 5.11, A.2)

This module proves the unified small-distance soundness bound `semiSample_small_distance`
(`main.tex:1091-1147, 1299-1302, 1602-1605`) for affine-invariant families of functions.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section SmallDistanceHelpers

variable {F : Type*} [Field F] [Fintype F]

/-- Lower bound `0.98 ≤ Pr[S₁ ∈ E1]` where `E1` requires `S₁` to distinguish `Ck` and avoid `0`. -/
private theorem prob_E1_ge {k s s₁ : ℕ} {Ck : Set ((Fin k → F) → F)} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀ : δ₀ ≤ codeMinDist Ck)
    (hCk_ge2 : 2 ≤ Ck.ncard) (hs₁_pos : 1 ≤ s₁) (hs₁_le : (s₁ : ℝ) ≤ (s : ℝ) / 10)
    (hs₁_ge8 : 8 * Real.log (Ck.ncard : ℝ) / δ₀ ≤ (s₁ : ℝ))
    (hsq : (Fintype.card F : ℝ) * (s : ℝ) / (Fintype.card F : ℝ) ^ k ≤ 1 / 1000) :
    let _ : DecidablePred (fun S₁ : Fin s₁ → (Fin k → F) ↦
        Distinguishes Ck S₁ ∧ ∀ i : Fin s₁, S₁ i ≠ 0) := Classical.decPred _
    (0.98 : ℝ) ≤
      ((Finset.univ.filter fun S₁ : Fin s₁ → (Fin k → F) ↦
          Distinguishes Ck S₁ ∧ ∀ i : Fin s₁, S₁ i ≠ 0).card : ℝ) /
        (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) := by
  classical
  intro _
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  let E1 : Finset (Fin s₁ → (Fin k → F)) :=
    Finset.univ.filter fun S₁ ↦ Distinguishes Ck S₁ ∧ ∀ i : Fin s₁, S₁ i ≠ 0
  have hdist_p := distinguishProb_ge (C := Ck) (M := s₁)
  have hexp_le : Real.exp (-(codeMinDist Ck * (s₁ : ℝ))) * (Ck.ncard : ℝ) ^ 2 ≤ 1 / 64 := by
    have hCk_pos : (0 : ℝ) < (Ck.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge : 8 * Real.log (Ck.ncard : ℝ) ≤ codeMinDist Ck * (s₁ : ℝ) := by
      have h1 : 8 * Real.log (Ck.ncard : ℝ) ≤ δ₀ * (s₁ : ℝ) := by
        linarith [(div_le_iff₀ hδ₀_pos).mp hs₁_ge8]
      exact h1.trans (mul_le_mul_of_nonneg_right hδ₀ (Nat.cast_nonneg _))
    have hpow : Real.exp (-(8 * Real.log (Ck.ncard : ℝ))) = ((Ck.ncard : ℝ) ^ 8)⁻¹ := by
      rw [Real.exp_neg, show (8 : ℝ) * Real.log (Ck.ncard : ℝ) =
          ((8 : ℕ) : ℝ) * Real.log (Ck.ncard : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hCk_pos 8)]
    have h1 : Real.exp (-(codeMinDist Ck * (s₁ : ℝ))) ≤ ((Ck.ncard : ℝ) ^ 8)⁻¹ := by
      rw [← hpow]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : ((Ck.ncard : ℝ) ^ 8)⁻¹ * (Ck.ncard : ℝ) ^ 2 = ((Ck.ncard : ℝ) ^ 6)⁻¹ := by
      have hne : (Ck.ncard : ℝ) ≠ 0 := ne_of_gt hCk_pos
      field_simp
    have h6 : (64 : ℝ) ≤ (Ck.ncard : ℝ) ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ (Ck.ncard : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hCk_ge2) 6
    calc
      Real.exp (-(codeMinDist Ck * (s₁ : ℝ))) * (Ck.ncard : ℝ) ^ 2
        ≤ ((Ck.ncard : ℝ) ^ 8)⁻¹ * (Ck.ncard : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ((Ck.ncard : ℝ) ^ 6)⁻¹ := h2
      _ ≤ (64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h6
      _ = 1 / 64 := by norm_num
  let hasZero : Finset (Fin s₁ → (Fin k → F)) :=
    Finset.univ.filter fun S₁ ↦ ∃ i : Fin s₁, S₁ i = 0
  have hzero_prob :
      (hasZero.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) ≤ 1 / 2000 := by
    have hsub : hasZero ⊆ Finset.univ.biUnion fun i : Fin s₁ ↦
        Finset.univ.filter fun S₁ : Fin s₁ → (Fin k → F) ↦ S₁ i = 0 := by
      intro S₁ hS₁
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hS₁).2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcard_i : ∀ i : Fin s₁,
        (Finset.univ.filter fun S₁ : Fin s₁ → (Fin k → F) ↦ S₁ i = 0).card =
          (Fintype.card F ^ k) ^ (s₁ - 1) := fun i ↦ by
      let e := Equiv.piSplitAt i (fun _ : Fin s₁ ↦ Fin k → F)
      refine Finset.card_bij (fun S₁ _ ↦ (e S₁).2) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ e.injective (Prod.ext
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h))
        (fun rest _ ↦ ⟨e.symm (0, rest), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (e (e.symm (0, rest))).1 = 0; simp⟩, by simp⟩) |>.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique (α :=
          {j : Fin s₁ // j = i})]
    have hcard_le : hasZero.card ≤ s₁ * (Fintype.card F ^ k) ^ (s₁ - 1) := by
      calc
        hasZero.card ≤ ∑ i : Fin s₁,
            (Finset.univ.filter fun S₁ : Fin s₁ → (Fin k → F) ↦ S₁ i = 0).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = s₁ * (Fintype.card F ^ k) ^ (s₁ - 1) := by
          simp_rw [hcard_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have htot : (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) = (q ^ k) ^ s₁ := by simp [q]
    rw [htot, div_le_iff₀ (pow_pos hqk_pos s₁)]
    have hpow : (q ^ k) ^ s₁ = q ^ k * (q ^ k) ^ (s₁ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs₁_pos]
    have hcast : (hasZero.card : ℝ) ≤ (s₁ : ℝ) * (q ^ k) ^ (s₁ - 1) := by
      simpa [q] using (Nat.cast_le (α := ℝ)).mpr hcard_le
    have hsq' : q * (s : ℝ) ≤ (1 / 1000 : ℝ) * q ^ k := (div_le_iff₀ hqk_pos).mp hsq
    have hs₁_q : (s₁ : ℝ) ≤ (1 / 2000 : ℝ) * q ^ k := by nlinarith
    have hpow_nn : (0 : ℝ) ≤ (q ^ k) ^ (s₁ - 1) := pow_nonneg hqk_pos.le _
    rw [hpow]; nlinarith
  let distSet : Finset (Fin s₁ → (Fin k → F)) :=
    Finset.univ.filter fun S₁ ↦ Distinguishes Ck S₁
  have hsub_u : distSet ⊆ E1 ∪ hasZero := by
    intro S₁ hS₁
    by_cases hz : ∃ i : Fin s₁, S₁ i = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    · push Not at hz
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS₁).2, hz⟩)
  have hcard_u : (distSet.card : ℝ) ≤ (E1.card : ℝ) + (hasZero.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_u).trans (Finset.card_union_le E1 hasZero)
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdist_ge : 1 - 1 / 64 ≤
      (distSet.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) := by
    have h1 : 1 - 1 / 64 ≤ 1 - Real.exp (-codeMinDist Ck * (s₁ : ℝ)) * (Ck.ncard : ℝ) ^ 2 := by
      rw [neg_mul]; linarith
    have h2 : 1 - Real.exp (-codeMinDist Ck * (s₁ : ℝ)) * (Ck.ncard : ℝ) ^ 2 ≤
        distinguishProb Ck s₁ := hdist_p.2.trans hdist_p.1
    rw [distinguishProb_eq] at h2
    exact h1.trans h2
  have hdiv := div_le_div_of_nonneg_right hcard_u htot_pos.le
  rw [add_div] at hdiv
  have hE1_eq : (E1.card : ℝ) = ((Finset.univ.filter fun S₁ : Fin s₁ → (Fin k → F) ↦
      Distinguishes Ck S₁ ∧ ∀ i : Fin s₁, S₁ i ≠ 0).card : ℝ) := rfl
  linarith

/-- Clean version of the double-counting reduction (`Pr[E1] * Pr[Good₂] * α ≤ avg reject prob`). -/
private theorem avg_reject_lower {n k s s₁ s₂ : ℕ} (hs_add : s₁ + s₂ = s)
    {C : Set ((Fin n → F) → F)} (hC : IsAffineInvariant C) (U₀ : LinearSubspaceK F n k)
    (f gstar : (Fin n → F) → F) (hgstar_mem : gstar ∈ C)
    (Δ : Finset (Fin n → F)) (hΔ : ∀ x, x ∈ Δ ↔ f x ≠ gstar x)
    (E1 : Finset (Fin s₁ → (Fin k → F)))
    (hE1_dist : ∀ S₁ ∈ E1, Distinguishes (restrictedFamily C k) S₁)
    (Good₂ : Finset (Fin s₂ → (Fin k → F))) (α : ℝ)
    (hα : ∀ S₁ ∈ E1, ∀ S₂ ∈ Good₂,
      let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
      let _ : DecidablePred (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
          (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)) := Classical.decPred _
      α ≤ ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
          (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) /
        (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) :
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    ((E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) *
      ((Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ)) * α ≤
    (∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        sampleBasedRejectProb (restrictedFamily C k) s (f ∘ T ∘ linearEmbed U₀)) /
      (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
  classical
  intro _
  set Ck := restrictedFamily C k
  let eIdx : Fin s₁ ⊕ Fin s₂ ≃ Fin s := finSumFinEquiv.trans (finCongr hs_add)
  let eProd : (Fin s → (Fin k → F)) ≃ (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F)) :=
    (Equiv.arrowCongr eIdx.symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow (Fin s₁) (Fin s₂) (Fin k → F))
  have heProd_inl : ∀ (p : (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F))) (i : Fin s₁),
      eProd.symm p (eIdx (Sum.inl i)) = p.1 i := fun p i ↦ by
    simp [eProd, Equiv.sumArrowEquivProdArrow]
  have heProd_inr : ∀ (p : (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F))) (j : Fin s₂),
      eProd.symm p (eIdx (Sum.inr j)) = p.2 j := fun p j ↦ by
    simp [eProd, Equiv.sumArrowEquivProdArrow]
  have hGL_pos : (0 : ℝ) < (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hS1_pos : (0 : ℝ) < (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hS2_pos : (0 : ℝ) < (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hS_eq : (Fintype.card (Fin s → (Fin k → F)) : ℝ) =
      (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) * (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
    have h := Fintype.card_congr eProd
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hT_rej : ∀ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
      ((Finset.univ.filter fun p : (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F)) ↦
          p.1 ∈ E1 ∧ p.2 ∈ Good₂ ∧
          (∀ i : Fin s₁, T (linearEmbed U₀ (p.1 i)) ∉ Δ) ∧
          (∃ j : Fin s₂, T (linearEmbed U₀ (p.2 j)) ∈ Δ)).card : ℝ) ≤
      ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
          ¬ ∃ h ∈ Ck, ∀ idx : Fin s, h (S idx) = (f ∘ T ∘ linearEmbed U₀) (S idx)).card : ℝ) := by
    intro T
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun p ↦ eProd.symm p)
      (fun p hp ↦ ?_) (fun a _ b _ h ↦ eProd.symm.injective h))
    obtain ⟨hE1, -, hE2, ⟨j, hj⟩⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨h, hh_mem, hagree⟩
    have hgT_mem : (gstar ∘ T ∘ linearEmbed U₀) ∈ Ck :=
      mem_restrictedFamily_iff.mpr
        ⟨gstar ∘ T, hC.comp_linearEquiv hgstar_mem T, U₀, by ext z; simp [restrictLinear_apply]⟩
    have hagree1 : ∀ i : Fin s₁, h (p.1 i) = (gstar ∘ T ∘ linearEmbed U₀) (p.1 i) := fun i ↦ by
      have h1 := hagree (eIdx (Sum.inl i))
      dsimp only at h1
      rw [heProd_inl] at h1
      have hnotΔ : f (T (linearEmbed U₀ (p.1 i))) = gstar (T (linearEmbed U₀ (p.1 i))) := by
        by_contra hne
        exact hE2 i ((hΔ _).mpr hne)
      simp only [Function.comp_apply] at h1 ⊢
      rw [h1, hnotΔ]
    have heq_h : h = gstar ∘ T ∘ linearEmbed U₀ := by
      by_contra hne
      obtain ⟨i, hi⟩ := (distinguishes_iff Ck p.1).mp (hE1_dist p.1 hE1) h hh_mem _ hgT_mem hne
      exact hi (hagree1 i)
    have h2 := hagree (eIdx (Sum.inr j))
    dsimp only at h2
    rw [heProd_inr, heq_h] at h2
    exact ((hΔ _).mp hj) h2.symm
  have hsum_ge : (E1.card : ℝ) * (Good₂.card : ℝ) *
        (α * (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) ≤
      ∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
          ¬ ∃ h ∈ Ck, ∀ idx : Fin s, h (S idx) = (f ∘ T ∘ linearEmbed U₀) (S idx)).card : ℝ) := by
    have hswap : ∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
          ((Finset.univ.filter fun p : (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F)) ↦
              p.1 ∈ E1 ∧ p.2 ∈ Good₂ ∧
              (∀ i : Fin s₁, T (linearEmbed U₀ (p.1 i)) ∉ Δ) ∧
              (∃ j : Fin s₂, T (linearEmbed U₀ (p.2 j)) ∈ Δ)).card : ℝ) =
        ∑ S₁ ∈ E1, ∑ S₂ ∈ Good₂,
          ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
              (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
              (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) := by
      have hL : ∀ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
          ((Finset.univ.filter fun p : (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F)) ↦
              p.1 ∈ E1 ∧ p.2 ∈ Good₂ ∧
              (∀ i : Fin s₁, T (linearEmbed U₀ (p.1 i)) ∉ Δ) ∧
              (∃ j : Fin s₂, T (linearEmbed U₀ (p.2 j)) ∈ Δ)).card : ℝ) =
          ∑ S₁ ∈ E1, ∑ S₂ ∈ Good₂,
            if (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
               (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ) then (1 : ℝ) else 0 := fun T ↦ by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type]
        simp only [Nat.cast_one]
        rw [← Finset.sum_subset (Finset.subset_univ E1) (fun S₁ _ hS₁ ↦
          Finset.sum_eq_zero fun S₂ _ ↦ by simp [hS₁])]
        refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ Good₂) (fun S₂ _ hS₂ ↦ by simp [hS₂])]
        refine Finset.sum_congr rfl fun S₂ hS₂ ↦ by simp [hS₁, hS₂]
      simp_rw [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc
      (E1.card : ℝ) * (Good₂.card : ℝ) *
          (α * (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ))
        = ∑ _S₁ ∈ E1, ∑ _S₂ ∈ Good₂,
            (α * (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ ∑ S₁ ∈ E1, ∑ S₂ ∈ Good₂,
            ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
                (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
                (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) :=
          Finset.sum_le_sum fun S₁ hS₁ ↦ Finset.sum_le_sum fun S₂ hS₂ ↦ by
            have h1 := (le_div_iff₀ hGL_pos).mp (hα S₁ hS₁ S₂ hS₂)
            exact h1.trans_eq (by congr 2; ext; simp only [Finset.mem_filter])
      _ = ∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
            ((Finset.univ.filter fun p : (Fin s₁ → (Fin k → F)) × (Fin s₂ → (Fin k → F)) ↦
                p.1 ∈ E1 ∧ p.2 ∈ Good₂ ∧
                (∀ i : Fin s₁, T (linearEmbed U₀ (p.1 i)) ∉ Δ) ∧
                (∃ j : Fin s₂, T (linearEmbed U₀ (p.2 j)) ∈ Δ)).card : ℝ) := hswap.symm
      _ ≤ _ := Finset.sum_le_sum fun T _ ↦ hT_rej T
  have hrew : (∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        sampleBasedRejectProb Ck s (f ∘ T ∘ linearEmbed U₀)) /
        (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) =
      (∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
          ¬ ∃ h ∈ Ck, ∀ idx : Fin s, h (S idx) = (f ∘ T ∘ linearEmbed U₀) (S idx)).card : ℝ)) /
        ((Fintype.card (Fin s → (Fin k → F)) : ℝ) *
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) := by
    have hterm : ∀ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        sampleBasedRejectProb Ck s (f ∘ T ∘ linearEmbed U₀) =
          ((Finset.univ.filter fun S : Fin s → (Fin k → F) ↦
            ¬ ∃ h ∈ Ck, ∀ idx : Fin s, h (S idx) = (f ∘ T ∘ linearEmbed U₀) (S idx)).card : ℝ) /
            (Fintype.card (Fin s → (Fin k → F)) : ℝ) := fun T ↦
      sampleBasedRejectProb_eq_div Ck s (f ∘ T ∘ linearEmbed U₀)
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [hrew, hS_eq]
  have hden_pos : (0 : ℝ) < (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) *
      (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) *
      (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcalc : (E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) *
        ((Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ)) * α *
        ((Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) *
          (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) *
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) =
      (E1.card : ℝ) * (Good₂.card : ℝ) *
        (α * (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) := by
    field_simp
  rw [hcalc]
  exact hsum_ge

/-- Upper bound on `Pr_T[∃ i, T (linearEmbed U₀ (S₁ i)) ∈ Δ]` when all `S₁ i ≠ 0`. -/
private theorem prob_E2_fail_le [DecidableEq F] {n k s₁ : ℕ} (U₀ : LinearSubspaceK F n k)
    (Δ : Finset (Fin n → F)) (S₁ : Fin s₁ → (Fin k → F)) (hnz : ∀ i : Fin s₁, S₁ i ≠ 0) :
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    let _ : DecidablePred (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) := Classical.decPred _
    ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) /
      (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤
      (s₁ : ℝ) * (((Δ.erase 0).card : ℝ) / ((Fintype.card F : ℝ) ^ n - 1)) := by
  classical
  intro _ _
  let Δ' : Finset (Fin n → F) := Δ.erase 0
  have h0_notΔ' : (0 : Fin n → F) ∉ Δ' := Finset.notMem_erase 0 Δ
  have hGL_pos : (0 : ℝ) < (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsub : (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ⊆
      Finset.univ.biUnion fun i : Fin s₁ ↦
        Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          T (linearEmbed U₀ (S₁ i)) ∈ Δ' := by
    intro T hT
    have hnot := (Finset.mem_filter.mp hT).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hu_ne : linearEmbed U₀ (S₁ i) ≠ 0 := fun h ↦
      hnz i (linearEmbed_injective U₀ (h.trans (map_zero (linearEmbed U₀)).symm))
    have hTu_ne : T (linearEmbed U₀ (S₁ i)) ≠ 0 := fun h ↦
      hu_ne (T.injective (h.trans (map_zero T).symm))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hTu_ne, hi⟩⟩⟩
  have hle : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) ≤
      ∑ i : Fin s₁, ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        T (linearEmbed U₀ (S₁ i)) ∈ Δ').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ (∑ i : Fin s₁, ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          T (linearEmbed U₀ (S₁ i)) ∈ Δ').card : ℝ)) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) :=
        div_le_div_of_nonneg_right hle hGL_pos.le
    _ = ∑ i : Fin s₁, ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          T (linearEmbed U₀ (S₁ i)) ∈ Δ').card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ _i : Fin s₁, ((Δ'.card : ℝ) / ((Fintype.card F : ℝ) ^ n - 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hu_ne : linearEmbed U₀ (S₁ i) ≠ 0 := fun h ↦
          hnz i (linearEmbed_injective U₀ (h.trans (map_zero (linearEmbed U₀)).symm))
        have hc := card_linearEquiv_apply_mem hu_ne Δ' h0_notΔ'
        refine Eq.trans ?_ hc
        congr 3; ext; simp only [Finset.mem_filter]
    _ = (s₁ : ℝ) * ((Δ'.card : ℝ) / ((Fintype.card F : ℝ) ^ n - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Subcase 1a (`0 ∈ Δ ∧ Δ.card ≤ 4`): choosing `Good₂ = {S₂ | ∃ j, S₂ j = 0}` yields rejection
probability at least `s * εf / 8`. -/
private theorem smallDist_subcase_zero_small {n k s s₁ s₂ : ℕ}
    (hkn_lt : k + 1 ≤ n) (hn3 : 3 ≤ n)
    (hs₁_le : (s₁ : ℝ) ≤ (s : ℝ) / 10) (hs₂_ge : (0.9 : ℝ) * (s : ℝ) ≤ (s₂ : ℝ))
    (hs₂_le : (s₂ : ℝ) ≤ (s : ℝ))
    (hsq : (Fintype.card F : ℝ) * (s : ℝ) / (Fintype.card F : ℝ) ^ k ≤ 1 / 1000)
    (U₀ : LinearSubspaceK F n k) (Δ : Finset (Fin n → F))
    (hsmall0 : (0 : Fin n → F) ∈ Δ ∧ Δ.card ≤ 4)
    {εf : ℝ} (hΔ_card : (Δ.card : ℝ) = εf * (Fintype.card F : ℝ) ^ n) (hεf0 : 0 < εf)
    (E1 : Finset (Fin s₁ → (Fin k → F)))
    (hE1_nz : ∀ S₁ ∈ E1, ∀ i : Fin s₁, S₁ i ≠ 0)
    (hE1_prob : (0.98 : ℝ) ≤ (E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) :
    ∃ (Good₂ : Finset (Fin s₂ → (Fin k → F))) (α : ℝ),
      (∀ S₁ ∈ E1, ∀ S₂ ∈ Good₂,
        let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
        let _ : DecidablePred (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
            (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)) := Classical.decPred _
        α ≤ ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
            (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) ∧
      (s : ℝ) * εf / 8 ≤
        ((E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) *
          ((Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ)) * α := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  have hqn_ge8 : (8 : ℝ) ≤ q ^ n := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq2 3
      _ ≤ q ^ n := pow_le_pow_right₀ (by linarith) hn3
  have hqn_sub1 : (7 / 8 : ℝ) * q ^ n ≤ q ^ n - 1 := by linarith
  have hqn_sub1_pos : (0 : ℝ) < q ^ n - 1 := by linarith
  let Good₂ : Finset (Fin s₂ → (Fin k → F)) := Finset.univ.filter fun S₂ ↦ ∃ j : Fin s₂, S₂ j = 0
  refine ⟨Good₂, 0.99, ?_, ?_⟩
  · intro S₁ hS₁ S₂ hS₂
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hS₂).2
    have hE3_always : ∀ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        ∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ := fun T ↦
      ⟨j₀, by rw [hj₀, map_zero, map_zero]; exact hsmall0.1⟩
    have hfail := prob_E2_fail_le U₀ Δ S₁ (hE1_nz S₁ hS₁)
    have hΔ'_le : ((Δ.erase 0).card : ℝ) ≤ 3 := by
      have h1 : (Δ.erase 0).card = Δ.card - 1 := Finset.card_erase_of_mem hsmall0.1
      have h2 : (Δ.erase 0).card ≤ 3 := by omega
      exact_mod_cast h2
    have hqn_ge_qqk : q * q ^ k ≤ q ^ n := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) hkn_lt
    have hfail_le : (s₁ : ℝ) * (((Δ.erase 0).card : ℝ) / (q ^ n - 1)) ≤ 0.01 := by
      have hsq' : q * (s : ℝ) ≤ (1 / 1000 : ℝ) * q ^ k := (div_le_iff₀ hqk_pos).mp hsq
      have h1 : ((Δ.erase 0).card : ℝ) / (q ^ n - 1) ≤ 3 / ((7 / 8 : ℝ) * (q * q ^ k)) := by
        rw [div_le_div_iff₀ hqn_sub1_pos (by positivity)]
        nlinarith
      have h2 : (s₁ : ℝ) * (((Δ.erase 0).card : ℝ) / (q ^ n - 1)) ≤
          ((s : ℝ) / 10) * (3 / ((7 / 8 : ℝ) * (q * q ^ k))) :=
        mul_le_mul hs₁_le h1 (by positivity) (by positivity)
      have h3 : ((s : ℝ) / 10) * (3 / ((7 / 8 : ℝ) * (q * q ^ k))) ≤ 0.01 := by
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        nlinarith only [hsq', hq2, hqk_pos]
      exact h2.trans h3
    have hGL_pos : (0 : ℝ) < (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin n → F) ≃ₗ[F] (Fin n → F))))
      (p := fun T ↦ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ)
    have hfilt_eq : (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
          (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)) =
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) := by
      ext T; simp [hE3_always T]
    have hcast : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) +
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) =
        (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
      rw [Finset.card_univ] at hcompl; exact_mod_cast hcompl
    have hdiv : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) +
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) = 1 := by
      rw [← add_div, hcast, div_self (ne_of_gt hGL_pos)]
    have hmain : (0.99 : ℝ) ≤
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
      have hfail' : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤ 0.01 := by
        refine le_trans ?_ hfail_le
        refine le_trans (le_of_eq ?_) hfail
        congr 3; ext; simp only [Finset.mem_filter]
      linarith
    refine hmain.trans_eq ?_
    congr 3
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h, hE3_always T⟩, fun h ↦ h.1⟩
  · have hGood₂_prob : (0.45 : ℝ) * (s : ℝ) / q ^ k ≤
        (Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
      let noZero : Finset (Fin s₂ → (Fin k → F)) :=
        Finset.univ.filter fun S₂ ↦ ∀ j : Fin s₂, S₂ j ≠ 0
      have hnoZero_card : noZero.card = (Fintype.card F ^ k - 1) ^ s₂ := by
        have hbi : noZero = Fintype.piFinset (fun _ : Fin s₂ ↦
            (Finset.univ.erase (0 : Fin k → F))) := by
          ext S₂; simp [noZero, Fintype.mem_piFinset]
        rw [hbi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
      have hcompl : (Good₂.card : ℝ) + (noZero.card : ℝ) =
          (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin s₂ → (Fin k → F))))
          (p := fun S₂ ↦ ∃ j : Fin s₂, S₂ j = 0)
        have hno_eq : noZero = Finset.univ.filter (fun S₂ ↦ ¬ ∃ j : Fin s₂, S₂ j = 0) := by
          ext S₂; simp [noZero]
        rw [← hno_eq, Finset.card_univ] at h
        exact_mod_cast h
      have htot : (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) = (q ^ k) ^ s₂ := by simp [q]
      have h1_le : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow k _ (Fintype.card_pos (α := F))
      have hprob_eq : (Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) =
          1 - (1 - 1 / q ^ k) ^ s₂ := by
        rw [htot]
        have hno_cast : (noZero.card : ℝ) = (q ^ k - 1) ^ s₂ := by
          rw [hnoZero_card, Nat.cast_pow, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one]
        have hratio : (q ^ k - 1) ^ s₂ / (q ^ k) ^ s₂ = (1 - 1 / q ^ k) ^ s₂ := by
          rw [← div_pow, sub_div, div_self (ne_of_gt hqk_pos)]
        have hpow_ne : (q ^ k) ^ s₂ ≠ 0 := ne_of_gt (pow_pos hqk_pos s₂)
        rw [← hratio, ← hno_cast]
        have hsub : (Good₂.card : ℝ) = (q ^ k) ^ s₂ - (noZero.card : ℝ) := by linarith
        rw [hsub, sub_div, div_self hpow_ne]
      rw [hprob_eq]
      have hge := one_sub_pow_ge_min (ε := 1 / q ^ k) (by positivity)
        (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) hqk_pos.le) s₂
      have hle_half : (s₂ : ℝ) * (1 / q ^ k) / 2 ≤ 1 / 2 := by
        have hsq' : q * (s : ℝ) ≤ (1 / 1000 : ℝ) * q ^ k := (div_le_iff₀ hqk_pos).mp hsq
        rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hmin_ge : (0.45 : ℝ) * (s : ℝ) / q ^ k ≤ min (1 / 2) ((s₂ : ℝ) * (1 / q ^ k) / 2) := by
        refine le_min (le_trans ?_ hle_half) ?_
        · rw [mul_one_div, div_div, div_le_div_iff₀ hqk_pos (by positivity)]; nlinarith
        · rw [mul_one_div, div_div, div_le_div_iff₀ hqk_pos (by positivity)]; nlinarith
      exact hmin_ge.trans hge
    have hε_le_qk : εf / 2 ≤ 1 / q ^ k := by
      have hΔ4 : (Δ.card : ℝ) ≤ 4 := by exact_mod_cast hsmall0.2
      have hqn_ge : 2 * q ^ k ≤ q ^ n := by
        calc 2 * q ^ k ≤ q * q ^ k := by gcongr
          _ = q ^ (k + 1) := (pow_succ' q k).symm
          _ ≤ q ^ n := pow_le_pow_right₀ (by linarith) hkn_lt
      rw [div_le_div_iff₀ (by norm_num) hqk_pos]
      have h1 : εf * q ^ n ≤ 4 := by linarith
      nlinarith
    have hGood_ge : (0.45 : ℝ) * (s : ℝ) * (εf / 2) ≤
        (Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
      have h1 : (0.45 : ℝ) * (s : ℝ) * (εf / 2) ≤ (0.45 : ℝ) * (s : ℝ) * (1 / q ^ k) :=
        mul_le_mul_of_nonneg_left hε_le_qk (by positivity)
      have h2 : (0.45 : ℝ) * (s : ℝ) * (1 / q ^ k) = (0.45 : ℝ) * (s : ℝ) / q ^ k := by ring
      linarith
    have hprod : (0.98 : ℝ) * ((0.45 : ℝ) * (s : ℝ) * (εf / 2)) ≤
        ((E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) *
          ((Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ)) :=
      mul_le_mul hE1_prob hGood_ge (by positivity) (by positivity)
    nlinarith

/-- Subcase 1b (`0 ∉ Δ ∨ 5 ≤ Δ.card`): Bonferroni on pairwise linearly independent points of `S₂`
yields rejection probability at least `s * εf / 8`. -/
private theorem smallDist_subcase_bonferroni {n k s s₁ s₂ : ℕ} (hn3 : 3 ≤ n)
    (hs_pos : (0 : ℝ) < (s : ℝ)) (hs₁_le : (s₁ : ℝ) ≤ (s : ℝ) / 10)
    (hs₂_pos : 0 < s₂) (hs₂_ge : (0.9 : ℝ) * (s : ℝ) ≤ (s₂ : ℝ)) (hs₂_le : (s₂ : ℝ) ≤ (s : ℝ))
    (hsq : (Fintype.card F : ℝ) * (s : ℝ) / (Fintype.card F : ℝ) ^ k ≤ 1 / 1000)
    (U₀ : LinearSubspaceK F n k) (Δ : Finset (Fin n → F))
    (hnot_small0 : ¬ ((0 : Fin n → F) ∈ Δ ∧ Δ.card ≤ 4))
    {εf : ℝ} (hΔ_card : (Δ.card : ℝ) = εf * (Fintype.card F : ℝ) ^ n)
    (hεf0 : 0 < εf) (hdist_le : εf ≤ 1 / (2 * (s : ℝ)))
    (E1 : Finset (Fin s₁ → (Fin k → F)))
    (hE1_nz : ∀ S₁ ∈ E1, ∀ i : Fin s₁, S₁ i ≠ 0)
    (hE1_prob : (0.98 : ℝ) ≤ (E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) :
    ∃ (Good₂ : Finset (Fin s₂ → (Fin k → F))) (α : ℝ),
      (∀ S₁ ∈ E1, ∀ S₂ ∈ Good₂,
        let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
        let _ : DecidablePred (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
            (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)) := Classical.decPred _
        α ≤ ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
            (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)) ∧
      (s : ℝ) * εf / 8 ≤
        ((E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) *
          ((Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ)) * α := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  have hqn_ge8 : (8 : ℝ) ≤ q ^ n := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq2 3
      _ ≤ q ^ n := pow_le_pow_right₀ (by linarith) hn3
  have hqn_sub1 : (7 / 8 : ℝ) * q ^ n ≤ q ^ n - 1 := by linarith
  have hqn_sub1_pos : (0 : ℝ) < q ^ n - 1 := by linarith
  let Δ' : Finset (Fin n → F) := Δ.erase 0
  have h0_notΔ' : (0 : Fin n → F) ∉ Δ' := Finset.notMem_erase 0 Δ
  have hΔ'_ge : (4 / 5 : ℝ) * (Δ.card : ℝ) ≤ (Δ'.card : ℝ) := by
    by_cases h0in : (0 : Fin n → F) ∈ Δ
    · have h5 : 5 ≤ Δ.card := by
        by_contra hlt; exact hnot_small0 ⟨h0in, by omega⟩
      have hcard' : Δ'.card = Δ.card - 1 := Finset.card_erase_of_mem h0in
      have hcast : (Δ'.card : ℝ) = (Δ.card : ℝ) - 1 := by
        rw [hcard', Nat.cast_sub (by omega : 1 ≤ Δ.card), Nat.cast_one]
      have h5R : (5 : ℝ) ≤ (Δ.card : ℝ) := by exact_mod_cast h5
      linarith
    · have heq : Δ' = Δ := Finset.erase_eq_of_notMem h0in
      rw [heq]; linarith [Nat.cast_nonneg (α := ℝ) Δ.card]
  have hΔ'_le : (Δ'.card : ℝ) ≤ (Δ.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset 0 Δ))
  set p : ℝ := (Δ'.card : ℝ) / (q ^ n - 1)
  have hp_ge : (4 / 5 : ℝ) * εf ≤ p := by rw [le_div_iff₀ hqn_sub1_pos]; nlinarith
  have hp_le : p ≤ (8 / 7 : ℝ) * εf := by rw [div_le_iff₀ hqn_sub1_pos]; nlinarith
  have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hqn_sub1_pos.le
  let Good₂ : Finset (Fin s₂ → (Fin k → F)) :=
    Finset.univ.filter fun S₂ ↦ (0.98 : ℝ) * (s₂ : ℝ) ≤ ((linIndepIdx S₂).card : ℝ)
  refine ⟨Good₂, (0.35 : ℝ) * (s : ℝ) * εf, ?_, ?_⟩
  · intro S₁ hS₁ S₂ hS₂
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    let I : Finset (Fin s₂) := linIndepIdx S₂
    set m : ℝ := (I.card : ℝ)
    have hm_ge : (0.882 : ℝ) * (s : ℝ) ≤ m := by
      have h1 : (0.98 : ℝ) * (s₂ : ℝ) ≤ m := (Finset.mem_filter.mp hS₂).2
      linarith
    have hm_le : m ≤ (s : ℝ) := by
      have h1 : I.card ≤ s₂ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      exact (Nat.cast_le.mpr h1).trans hs₂_le
    have hGL_pos : (0 : ℝ) < (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hI_nz : ∀ j ∈ I, linearEmbed U₀ (S₂ j) ≠ 0 := fun j hj ↦ by
      have h1 := ((mem_linIndepIdx_iff S₂ j).mp hj).1
      exact fun h ↦ h1 (linearEmbed_injective U₀ (h.trans (map_zero _).symm))
    have hI_indep : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≠ j₂ →
        ∀ c : F, linearEmbed U₀ (S₂ j₂) ≠ c • linearEmbed U₀ (S₂ j₁) := by
      intro j₁ hj₁ j₂ hj₂ hne c hcol
      have hcol' : S₂ j₂ = c • S₂ j₁ :=
        linearEmbed_injective U₀ (hcol.trans (map_smul (linearEmbed U₀) c (S₂ j₁)).symm)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ((mem_linIndepIdx_iff S₂ j₂).mp hj₂).2 j₁ hlt c hcol'
      · have hc0 : c ≠ 0 := by
          rintro rfl; rw [zero_smul] at hcol'; exact ((mem_linIndepIdx_iff S₂ j₂).mp hj₂).1 hcol'
        have hcol'' : S₂ j₁ = c⁻¹ • S₂ j₂ := by
          rw [hcol', smul_smul, inv_mul_cancel₀ hc0, one_smul]
        exact ((mem_linIndepIdx_iff S₂ j₁).mp hj₁).2 j₂ hgt c⁻¹ hcol''
    have hbonf := bonferroni_exists I (fun j (T : (Fin n → F) ≃ₗ[F] (Fin n → F)) ↦
      T (linearEmbed U₀ (S₂ j)) ∈ Δ')
    have hbonf_div := div_le_div_of_nonneg_right hbonf hGL_pos.le
    rw [sub_div, mul_div_assoc] at hbonf_div
    have hsum1 : (∑ j ∈ I, ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          T (linearEmbed U₀ (S₂ j)) ∈ Δ').card : ℝ)) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) = m * p := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      have hterm : ∀ j ∈ I,
          ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            T (linearEmbed U₀ (S₂ j)) ∈ Δ').card : ℝ) *
            (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)⁻¹ = p := fun j hj ↦ by
        have hc := card_linearEquiv_apply_mem (hI_nz j hj) Δ' h0_notΔ'
        rw [← div_eq_mul_inv]
        refine Eq.trans ?_ hc
        congr 3; ext; simp only [Finset.mem_filter]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hratio_le : (q ^ n - 1) / (q ^ n - q) ≤ 7 / 6 := by
      have hq3_le : q ^ 3 ≤ q ^ n := pow_le_pow_right₀ (by linarith) hn3
      have hden_pos : 0 < q ^ n - q := by
        have : q < q ^ 3 := by nlinarith [show q ^ 3 = q * q * q by ring]
        linarith
      rw [div_le_iff₀ hden_pos]
      have hq3_ge : 7 * q - 6 ≤ q ^ 3 := by
        have hfact : q ^ 3 - 7 * q + 6 = (q - 1) * (q - 2) * (q + 3) := by ring
        have h1 : 0 ≤ q - 1 := by linarith
        have h2 : 0 ≤ q - 2 := by linarith
        have h3 : 0 ≤ q + 3 := by linarith
        have hprod : 0 ≤ (q - 1) * (q - 2) * (q + 3) := by positivity
        linarith
      linarith
    have hpair_le : ∀ j₁ ∈ I, ∀ j₂ ∈ I.erase j₁,
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            T (linearEmbed U₀ (S₂ j₁)) ∈ Δ' ∧ T (linearEmbed U₀ (S₂ j₂)) ∈ Δ').card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤ (7 / 6 : ℝ) * p ^ 2 := by
      intro j₁ hj₁ j₂ hj₂
      have hne : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
      have hj₂I : j₂ ∈ I := (Finset.mem_erase.mp hj₂).2
      have h1 := card_linearEquiv_apply_pair_mem (hI_nz j₁ hj₁)
        (hI_indep j₁ hj₁ j₂ hj₂I hne) Δ' h0_notΔ'
      have h1' : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            T (linearEmbed U₀ (S₂ j₁)) ∈ Δ' ∧ T (linearEmbed U₀ (S₂ j₂)) ∈ Δ').card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤
          (Δ'.card : ℝ) ^ 2 / ((q ^ n - 1) * (q ^ n - q)) := by
        refine le_trans (le_of_eq ?_) h1
        congr 3; ext; simp only [Finset.mem_filter]
      refine h1'.trans ?_
      have hden_pos : 0 < q ^ n - q := by
        have hq3_le : q ^ 3 ≤ q ^ n := pow_le_pow_right₀ (by linarith) hn3
        have : q < q ^ 3 := by nlinarith [show q ^ 3 = q * q * q by ring]
        linarith
      have hrew : (Δ'.card : ℝ) ^ 2 / ((q ^ n - 1) * (q ^ n - q)) =
          ((q ^ n - 1) / (q ^ n - q)) * p ^ 2 := by
        simp only [p]
        have hne1 : q ^ n - 1 ≠ 0 := ne_of_gt hqn_sub1_pos
        have hneq : q ^ n - q ≠ 0 := ne_of_gt hden_pos
        field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hratio_le (sq_nonneg p)
    have hsum2 : (∑ j₁ ∈ I, ∑ j₂ ∈ I.erase j₁,
          ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            T (linearEmbed U₀ (S₂ j₁)) ∈ Δ' ∧ T (linearEmbed U₀ (S₂ j₂)) ∈ Δ').card : ℝ)) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤
        m ^ 2 * ((7 / 6 : ℝ) * p ^ 2) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      calc
        ∑ j₁ ∈ I, ∑ j₂ ∈ I.erase j₁,
            ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
              T (linearEmbed U₀ (S₂ j₁)) ∈ Δ' ∧ T (linearEmbed U₀ (S₂ j₂)) ∈ Δ').card : ℝ) *
              (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ)⁻¹
          ≤ ∑ j₁ ∈ I, ∑ _j₂ ∈ I.erase j₁, ((7 / 6 : ℝ) * p ^ 2) :=
              Finset.sum_le_sum fun j₁ hj₁ ↦ Finset.sum_le_sum fun j₂ hj₂ ↦ by
                rw [← div_eq_mul_inv]; exact hpair_le j₁ hj₁ j₂ hj₂
        _ ≤ ∑ _j₁ ∈ I, (m * ((7 / 6 : ℝ) * p ^ 2)) := by
              refine Finset.sum_le_sum fun j₁ _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset j₁ I))
        _ = m ^ 2 * ((7 / 6 : ℝ) * p ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hE3_ge : (0.47 : ℝ) * (s : ℝ) * εf ≤
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
      have hsub3 : (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ∃ j ∈ I, T (linearEmbed U₀ (S₂ j)) ∈ Δ') ⊆
          (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ) := by
        intro T hT
        obtain ⟨j, -, hjΔ'⟩ := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, (Finset.mem_erase.mp hjΔ').2⟩
      have hcard3 : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ∃ j ∈ I, T (linearEmbed U₀ (S₂ j)) ∈ Δ').card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤
          ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            ∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub3)) hGL_pos.le
      have hmp_le : m * p ≤ 4 / 7 := by
        have hsε : (s : ℝ) * εf ≤ 1 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))).mp hdist_le
          linarith
        have h1 : m * p ≤ (s : ℝ) * ((8 / 7 : ℝ) * εf) :=
          mul_le_mul hm_le hp_le hp_nn hs_pos.le
        linarith
      have hquad : (2 / 3 : ℝ) * (m * p) ≤
          m * p - (1 / 2 : ℝ) * (m ^ 2 * ((7 / 6 : ℝ) * p ^ 2)) := by
        have hmp_nn : 0 ≤ m * p := mul_nonneg (Nat.cast_nonneg _) hp_nn
        have hrew : m ^ 2 * ((7 / 6 : ℝ) * p ^ 2) = (7 / 6 : ℝ) * (m * p) ^ 2 := by ring
        rw [hrew]
        nlinarith only [hmp_nn, hmp_le]
      have hmp_ge : (0.7056 : ℝ) * (s : ℝ) * εf ≤ m * p := by
        have h1 : ((0.882 : ℝ) * (s : ℝ)) * ((4 / 5 : ℝ) * εf) ≤ m * p :=
          mul_le_mul hm_ge hp_ge (by positivity) (Nat.cast_nonneg _)
        linarith only [h1]
      have hse_nn : 0 ≤ (s : ℝ) * εf := by positivity
      rw [hsum1] at hbonf_div
      linarith only [hcard3, hbonf_div, hsum2, hquad, hmp_ge, hse_nn]
    have hE2_le : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) /
        (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤ (0.115 : ℝ) * (s : ℝ) * εf := by
      have h1 := prob_E2_fail_le U₀ Δ S₁ (hE1_nz S₁ hS₁)
      have h2 : (s₁ : ℝ) * p ≤ ((s : ℝ) / 10) * ((8 / 7 : ℝ) * εf) :=
        mul_le_mul hs₁_le hp_le hp_nn (by positivity)
      have h3 : ((s : ℝ) / 10) * ((8 / 7 : ℝ) * εf) ≤ (0.115 : ℝ) * (s : ℝ) * εf := by
        have hnn : 0 ≤ (s : ℝ) * εf := by positivity
        nlinarith only [hnn]
      refine le_trans ?_ (h2.trans h3)
      refine le_trans (le_of_eq ?_) h1
      congr 3; ext; simp only [Finset.mem_filter]
    have hsub_and : (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ) ⊆
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
          (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)) ∪
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) := by
      intro T hT
      by_cases hE2 : ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE2,
          (Finset.mem_filter.mp hT).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE2⟩)
    have hcard_u : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ).card : ℝ) ≤
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
          (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) +
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          ¬ ∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_and).trans (Finset.card_union_le _ _)
    have hdiv := div_le_div_of_nonneg_right hcard_u hGL_pos.le
    rw [add_div] at hdiv
    have hse_nn : 0 ≤ (s : ℝ) * εf := by positivity
    have hmain : (0.35 : ℝ) * (s : ℝ) * εf ≤
        ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
            (∀ i : Fin s₁, T (linearEmbed U₀ (S₁ i)) ∉ Δ) ∧
            (∃ j : Fin s₂, T (linearEmbed U₀ (S₂ j)) ∈ Δ)).card : ℝ) /
          (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
      linarith only [hdiv, hE3_ge, hE2_le, hse_nn]
    refine hmain.trans_eq ?_
    congr 3; ext; simp only [Finset.mem_filter]
  · have hsq2 : q * (s₂ : ℝ) / q ^ k ≤ 1 / 1000 :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs₂_le hqpos.le) hqk_pos.le).trans hsq
    have hGood₂_prob : (0.95 : ℝ) ≤
        (Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
      have h := prob_linIndepIdx_large hs₂_pos hsq2
      refine h.trans_eq ?_
      congr 3
    have hprod : (0.98 : ℝ) * (0.95 : ℝ) ≤
        ((E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ)) *
          ((Good₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ)) :=
      mul_le_mul hE1_prob hGood₂_prob (by norm_num) (by positivity)
    have hnn : 0 ≤ (s : ℝ) * εf := by positivity
    nlinarith only [hprod, hnn]

end SmallDistanceHelpers

section SmallDistanceMain

variable {F : Type*} [Field F] [Fintype F]

/-- **Small-Distance Soundness Lemma** (**Lemmas 5.6, 5.11, and A.2**,
`lm: small distance general`, `lm: small distance non-lin`, `lm: small distance non-lin app`,
`main.tex:1091-1147, 1299-1302, 1602-1605`):
For any affine-invariant family `C` over `F^n`, `1 ≤ k ≤ n`, `0 < δ₀ ≤ codeMinDist (C_k)`,
query count `s ≥ 100 ln |C_k| / δ₀` satisfying `q * s / q^k ≤ 1 / 1000`, and any function `f` with
`distToFamily f C ≤ 1 / (2 * s)`, the semi-sample-based tester rejects with probability at least
`s * distToFamily f C / 8`. -/
theorem semiSample_small_distance {n k s : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀ : δ₀ ≤ codeMinDist (restrictedFamily C k))
    (hs_log : 100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀ ≤ (s : ℝ))
    (hsq : (Fintype.card F : ℝ) * (s : ℝ) / (Fintype.card F : ℝ) ^ k ≤ 1 / 1000)
    (f : (Fin n → F) → F) (hdist_le : distToFamily f C ≤ 1 / (2 * (s : ℝ))) :
    (s : ℝ) * distToFamily f C / 8 ≤ semiSampleRejectProb C k s f := by
  classical
  set Ck := restrictedFamily C k
  have hCk_cd_pos : 0 < codeMinDist Ck := lt_of_lt_of_le hδ₀_pos hδ₀
  have hCk_nt : Ck.Nontrivial := nontrivial_of_codeMinDist_pos hCk_cd_pos
  have hδ₀_le1 : δ₀ ≤ 1 := hδ₀.trans (codeMinDist_le_one hCk_nt)
  have hC_ne : C.Nonempty := by
    obtain ⟨g, hg, -, -, -⟩ := hCk_nt
    obtain ⟨h, hh, -, -⟩ := mem_restrictedFamily_iff.mp hg
    exact ⟨h, hh⟩
  have hCk_ge2 : 2 ≤ Ck.ncard := by
    obtain ⟨a, ha, b, hb, hab⟩ := hCk_nt
    have hsub : ({a, b} : Set _) ⊆ Ck := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have h2 : ({a, b} : Set _).ncard = 2 := Set.ncard_pair hab
    exact h2 ▸ Set.ncard_le_ncard hsub (Set.toFinite Ck)
  have hs_ge50 : (50 : ℝ) ≤ (s : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h1; exact h1
    have hlog_ge : Real.log 2 ≤ Real.log (Ck.ncard : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hCk_ge2)
    have h1 : 100 * Real.log (Ck.ncard : ℝ) ≤ 100 * Real.log (Ck.ncard : ℝ) / δ₀ :=
      le_div_self (by linarith) hδ₀_pos hδ₀_le1
    linarith
  have hs_ge50_nat : 50 ≤ s := by exact_mod_cast hs_ge50
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  -- Case 0: `k = n` reduces directly to Lemma 4.2 (`sampleBased_oblivious_soundness`)
  by_cases hkn_eq : k = n
  · subst hkn_eq
    rw [semiSampleRejectProb_self hC]
    have hCn : Ck = C := restrictedFamily_self hC
    have hC_nt : C.Nontrivial := hCn ▸ hCk_nt
    have hs_10 : 10 * Real.log (C.ncard : ℝ) / codeMinDist C ≤ (s : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (Ck.ncard : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Ck.ncard))
      rw [← hCn]
      have h1 : 10 * Real.log (Ck.ncard : ℝ) / codeMinDist Ck ≤
          100 * Real.log (Ck.ncard : ℝ) / codeMinDist Ck :=
        div_le_div_of_nonneg_right (by linarith) hCk_cd_pos.le
      have h2 : 100 * Real.log (Ck.ncard : ℝ) / codeMinDist Ck ≤
          100 * Real.log (Ck.ncard : ℝ) / δ₀ :=
        div_le_div_of_nonneg_left (by linarith) hδ₀_pos hδ₀
      exact (h1.trans h2).trans hs_log
    have hlem := sampleBased_oblivious_soundness hC_nt.nonempty (ε := distToFamily f C)
      (distToFamily_nonneg f hC_ne) ((isFar_iff _ _ _).mpr le_rfl) (fun _ ↦ hs_10)
    have hmin : (s : ℝ) * distToFamily f C / 8 ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))).mp hdist_le
      linarith
    exact (le_min hmin le_rfl).trans hlem
  -- Case 1: `k + 1 ≤ n`
  have hkn_lt : k + 1 ≤ n := by omega
  set εf : ℝ := distToFamily f C
  by_cases hεf0 : εf ≤ 0
  · have hnonneg : 0 ≤ semiSampleRejectProb C k s f := semiSampleRejectProb_nonneg C k s f
    nlinarith
  push Not at hεf0
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqn_pos : 0 < q ^ n := pow_pos hqpos n
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1' : k = 1 := by omega
    rw [hk1', pow_one, mul_div_cancel_left₀ _ (ne_of_gt hqpos)] at hsq
    linarith
  have hn3 : 3 ≤ n := by omega
  obtain ⟨gstar, hgstar_mem, hgstar_dist⟩ := exists_closest_in_family f hC_ne
  let Δ : Finset (Fin n → F) := Finset.univ.filter fun x ↦ f x ≠ gstar x
  have hΔ_mem : ∀ x, x ∈ Δ ↔ f x ≠ gstar x := fun x ↦ by simp [Δ]
  have hΔ_card : (Δ.card : ℝ) = εf * q ^ n := by
    have h1 : εf = (Δ.card : ℝ) / q ^ n := by
      change distToFamily f C = (Δ.card : ℝ) / q ^ n
      rw [← hgstar_dist, relHammingDist_eq_div]
      rfl
    exact ((eq_div_iff (ne_of_gt hqn_pos)).mp h1).symm
  let s₁ : ℕ := s / 10
  let s₂ : ℕ := s - s₁
  have hs_add : s₁ + s₂ = s := by omega
  have hs₁_pos : 1 ≤ s₁ := by omega
  have hs₁_le : (s₁ : ℝ) ≤ (s : ℝ) / 10 := by
    have : 10 * s₁ ≤ s := by omega
    have hcast : (10 : ℝ) * (s₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
    linarith
  have hs₁_ge8 : 8 * Real.log (Ck.ncard : ℝ) / δ₀ ≤ (s₁ : ℝ) := by
    have h1 : (8 : ℝ) * (s : ℝ) ≤ 100 * (s₁ : ℝ) := by
      have : 8 * s ≤ 100 * s₁ := by omega
      exact_mod_cast this
    have h2 : 8 * Real.log (Ck.ncard : ℝ) / δ₀ =
      (8 / 100 : ℝ) * (100 * Real.log (Ck.ncard : ℝ) / δ₀) := by
      ring
    linarith
  have hs₂_ge : (0.9 : ℝ) * (s : ℝ) ≤ (s₂ : ℝ) := by
    have hcast : (s₁ : ℝ) + (s₂ : ℝ) = (s : ℝ) := by exact_mod_cast hs_add
    linarith
  have hs₂_pos : 0 < s₂ := by omega
  have hs₂_le : (s₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : s₂ ≤ s)
  let U₀ : LinearSubspaceK F n k := stdSubspaceK hkn
  let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
  rw [semiSampleRejectProb_eq_avg_linearEquiv hC hkn U₀ f]
  let E1 : Finset (Fin s₁ → (Fin k → F)) :=
    Finset.univ.filter fun S₁ ↦ Distinguishes Ck S₁ ∧ ∀ i : Fin s₁, S₁ i ≠ 0
  have hE1_dist : ∀ S₁ ∈ E1, Distinguishes Ck S₁ := fun S₁ hS₁ ↦ (Finset.mem_filter.mp hS₁).2.1
  have hE1_nz : ∀ S₁ ∈ E1, ∀ i : Fin s₁, S₁ i ≠ 0 := fun S₁ hS₁ ↦ (Finset.mem_filter.mp hS₁).2.2
  have hE1_prob : (0.98 : ℝ) ≤ (E1.card : ℝ) / (Fintype.card (Fin s₁ → (Fin k → F)) : ℝ) := by
    have h := prob_E1_ge hδ₀_pos hδ₀ hCk_ge2 hs₁_pos hs₁_le hs₁_ge8 hsq
    refine h.trans_eq ?_
    congr 3; ext; simp only [E1, Finset.mem_filter]
  by_cases hsmall0 : (0 : Fin n → F) ∈ Δ ∧ Δ.card ≤ 4
  · obtain ⟨Good₂, α, hα, hfin⟩ := smallDist_subcase_zero_small hkn_lt hn3 hs₁_le hs₂_ge
      hs₂_le hsq U₀ Δ hsmall0 hΔ_card hεf0 E1 hE1_nz hE1_prob
    exact hfin.trans (avg_reject_lower hs_add hC U₀ f gstar hgstar_mem Δ hΔ_mem E1 hE1_dist Good₂ α
      hα)
  · obtain ⟨Good₂, α, hα, hfin⟩ := smallDist_subcase_bonferroni hn3 hs_pos hs₁_le hs₂_pos hs₂_ge
      hs₂_le hsq U₀ Δ hsmall0 hΔ_card hεf0 hdist_le E1 hE1_nz hE1_prob
    exact hfin.trans (avg_reject_lower hs_add hC U₀ f gstar hgstar_mem Δ hΔ_mem E1 hE1_dist Good₂ α
      hα)

end SmallDistanceMain

end Papers.arxiv_2605_22813
