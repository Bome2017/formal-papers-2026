module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.WittAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Papers.arxiv_2607_08389.KaplanskySantharoubaneRays
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Kaplansky–Santharoubane Classification of Indecomposable Witt Weight Modules (Theorem 3.1)

This module formalizes the Kaplansky–Santharoubane classification of indecomposable weight
representations of the complex Witt algebra `WittAlgebra ℂ` whose weight spaces along a single
coset `λ + ℤ` are all one-dimensional, cited as Theorem `\ref{isom-rep}` in Section 3.1 of
Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras" (`arXiv:2607.08389v3`), proved directly
over standard Lean axioms.

## Main declarations

* `witt_indecomposable_weight_rep_classification`: every indecomposable weight representation `V`
  of `WittAlgebra ℂ` decomposing as `⨁_{i ∈ ℤ} V_{λ + i}` with `dim_ℂ V_{λ + i} = 1` for all
  `i ∈ ℤ` is isomorphic as a `WittAlgebra ℂ`-module to one of `WittVAlpha ℂ α`, `WittVBeta ℂ β`,
  or `WittVAlphaBeta ℂ α β` (with `0 ≤ α.re < 1`).

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex`: Theorem `\ref{isom-rep}`
  (lines 1076–1078), citing Kaplansky–Santharoubane (1985).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule

section ClassificationCases

private lemma classify_one_int_root {lam : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (i : ℂ) * ((i : ℂ) + 2 * lam + 1))
    (h2lam : ∀ i : ℤ, 2 * lam + (i : ℂ) ≠ 0) : MatchesStandard c := by
  have haux : ∀ {lam₀ : ℂ} {c₀ : ℤ → ℤ → ℂ}, IsIndecWittCoeffs lam₀ c₀ →
      (∀ i : ℤ, c₀ 1 i * c₀ (-1) (i + 1) = (i : ℂ) * ((i : ℂ) + 2 * lam₀ + 1)) →
      (∀ i : ℤ, 2 * lam₀ + (i : ℂ) ≠ 0) → c₀ 1 0 = 0 → MatchesStandard c₀ := by
    intro lam₀ c₀ hc₀ hd₀ h2l ha0
    obtain ⟨u, β₁, β₂, hu, hβ₁, hβ₂, hP, hN⟩ :=
      two_ray_normal_form (β := -lam₀) hc₀ 1 0 (by omega) (fun i ↦ by rw [hd₀ i]; ring)
        (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : (i : ℂ) ≠ 0) (by linear_combination h0))
        (fun i _ h0 ↦ h2l (i + 1) (by push_cast; linear_combination h0))
        (fun i _ h0 ↦ h2l i (by linear_combination h0))
        (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - 1 : ℤ) : ℂ) ≠ 0)
          (by push_cast; linear_combination h0))
    apply MatchesStandard.of_rescale hu; set c₁ := rescaleCoeff u c₀
    have hc₁ : IsIndecWittCoeffs lam₀ c₁ := hc₀.rescale hu
    have ha0₁ : c₁ 1 0 = 0 := by simp [c₁, rescaleCoeff_def, ha0]
    have hlam0 : lam₀ ≠ 0 := fun h0 ↦ h2l 0 (by push_cast; linear_combination 2 * h0)
    have hlam1 : lam₀ + 1 ≠ 0 := fun h0 ↦ h2l 2 (by push_cast; linear_combination 2 * h0)
    have h2p1 : 2 * lam₀ + 1 ≠ 0 := by simpa using h2l 1
    have hβ₁_eq : β₁ = -lam₀ := hβ₁.resolve_right fun hbad ↦ by
      have h := hc₁.lie_1_m2 2; norm_num at h
      rw [ha0₁, mul_zero, hP 1 (by decide) 2 (by omega) (by omega),
        hP (-2) (by decide) 3 (by omega) (by omega), hP (-1) (by decide) 2 (by omega) (by omega),
        hbad] at h
      exact mul_ne_zero hlam0 h2p1 (by push_cast at h; linear_combination h)
    have hβ₂_eq : β₂ = -lam₀ := hβ₂.resolve_right fun hbad ↦ by
      have h := hc₁.lie_1_m2 0; norm_num at h
      rw [ha0₁, zero_mul, hN (-2) (by decide) 0 (le_refl 0) (by omega),
        hN 1 (by decide) (-2) (by omega) (by omega), hN (-1) (by decide) 0 (le_refl 0) (by omega),
        hbad] at h
      exact mul_ne_zero hlam1 h2p1 (by push_cast at h; linear_combination -h)
    subst hβ₁_eq; subst hβ₂_eq
    have hb1_ne : c₁ (-1) 1 ≠ 0 := fun h0 ↦ by
      have h := hc₁.lie_m1_2 (-1); norm_num at h
      rw [h0, mul_zero, hN (-1) (by decide) (-1) (by omega) (by omega),
        hN 2 (by decide) (-2) (by omega) (by omega),
        hN 1 (by decide) (-1) (by omega) (by omega)] at h
      exact mul_ne_zero hlam1 h2p1 (by push_cast at h; linear_combination h)
    let u₂ : ℤ → ℂ := fun i ↦ if i ≤ 0 then c₁ (-1) 1 / (2 * lam₀ + 1) else 1
    have hu₂ : ∀ i, u₂ i ≠ 0 := fun i ↦ by
      dsimp [u₂]; split_ifs <;> [exact div_ne_zero hb1_ne h2p1; exact one_ne_zero]
    apply MatchesStandard.of_rescale hu₂; set c₂ := rescaleCoeff u₂ c₁
    have hc₂ : IsIndecWittCoeffs lam₀ c₂ := hc₁.rescale hu₂
    have hge : ∀ m i : ℤ, 1 ≤ i → 1 ≤ m + i → c₂ m i = c₁ m i := fun m i h1 h2 ↦
      rescaleCoeff_eq_of_eq hu₂ c₁ (by simp [u₂, show ¬i ≤ 0 by omega, show ¬m + i ≤ 0 by omega])
    have hle : ∀ m i : ℤ, i ≤ 0 → m + i ≤ 0 → c₂ m i = c₁ m i := fun m i h1 h2 ↦
      rescaleCoeff_eq_of_eq hu₂ c₁ (by simp [u₂, h1, h2])
    have hP₂ : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ, 1 ≤ i → 1 ≤ m + i →
        c₂ m i = lam₀ + (i : ℂ) + (m : ℂ) * -lam₀ := fun m hm i h1 h2 ↦ by
      rw [hge m i h1 h2, hP m hm i h1 h2]
    have hN₂ : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ, i ≤ 0 → m + i ≤ 0 →
        c₂ m i = lam₀ + (i : ℂ) + (m : ℂ) * -lam₀ := fun m hm i h1 h2 ↦ by
      rw [hle m i h1 h2, hN m hm i h1 h2]
    have ha₂ : ∀ i : ℤ, c₂ 1 i = (i : ℂ) := fun i ↦ by
      by_cases hi : 1 ≤ i; · rw [hP₂ 1 (by decide) i hi (by omega)]; push_cast; ring
      · by_cases h0 : i = 0; · subst h0; simp [c₂, rescaleCoeff_def, ha0₁]
        · rw [hN₂ 1 (by decide) i (by omega) (by omega)]; push_cast; ring
    have hb₂ : ∀ i : ℤ, c₂ (-1) i = 2 * lam₀ + (i : ℂ) := fun i ↦ by
      by_cases hi : 2 ≤ i; · rw [hP₂ (-1) (by decide) i (by omega) (by omega)]; push_cast; ring
      · by_cases h1 : i = 1
        · subst h1; simp only [c₂, rescaleCoeff_def, u₂, show ¬(1 : ℤ) ≤ 0 by omega,
            show (-1 : ℤ) + 1 ≤ 0 by omega, ↓reduceIte]; field_simp [hb1_ne, h2p1]; ring
        · rw [hN₂ (-1) (by decide) i (by omega) (by omega)]; push_cast; ring
    have hc2_0 : c₂ 2 0 = -lam₀ := by
      have h := hc₂.lie_m1_2 1; norm_num at h
      rw [hP₂ 2 (by decide) 1 (le_refl 1) (by omega), hb₂ 3, hb₂ 1, ha₂ 1] at h
      exact eq_of_mul_sub_eq_zero h2p1 (by push_cast at h; linear_combination -h)
    have hc2_m1 : c₂ 2 (-1) = -1 - lam₀ := by
      have h := hc₂.lie_m1_2 0; norm_num at h; rw [hc2_0, hb₂ 2, hb₂ 0, ha₂ 0] at h
      exact eq_of_mul_sub_eq_zero hlam0 (by push_cast at h; linear_combination -h / 2)
    have hc2_all : ∀ i : ℤ, c₂ 2 i = (i : ℂ) - lam₀ := fun i ↦ by
      by_cases h1 : 1 ≤ i; · rw [hP₂ 2 (by decide) i h1 (by omega)]; push_cast; ring
      · by_cases h2 : i ≤ -2; · rw [hN₂ 2 (by decide) i (by omega) (by omega)]; push_cast; ring
        · rcases (show i = 0 ∨ i = -1 by omega) with rfl | rfl <;>
            [simpa using hc2_0; (push_cast; exact hc2_m1)]
    have hcm2_2 : c₂ (-2) 2 = 3 * lam₀ + 2 := by
      have h := hc₂.lie_m2_2 0; norm_num at h
      rw [hc2_all 0, hc2_all (-2), hN₂ (-2) (by decide) 0 (le_refl 0) (by omega)] at h
      exact eq_of_mul_sub_eq_zero hlam0 (by push_cast at h; linear_combination -h)
    have hcm2_1 : c₂ (-2) 1 = 3 * lam₀ + 1 := by
      have h := hc₂.lie_1_m2 1; norm_num at h
      rw [ha₂ (-1), ha₂ 1, hb₂ 1, hcm2_2] at h; push_cast at h; linear_combination -h
    have hcm2_all : ∀ i : ℤ, c₂ (-2) i = 3 * lam₀ + (i : ℂ) := fun i ↦ by
      by_cases h1 : i ≤ 0; · rw [hN₂ (-2) (by decide) i h1 (by omega)]; push_cast; ring
      · by_cases h2 : 3 ≤ i; · rw [hP₂ (-2) (by decide) i (by omega) (by omega)]; push_cast; ring
        · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
            [simpa using hcm2_1; simpa using hcm2_2]
    exact matchesStandard_of_vAlphaBeta_small hc₂ (-lam₀)
      (fun i ↦ by rw [hcm2_all i]; ring) (fun i ↦ by rw [hb₂ i]; ring)
      (fun i ↦ by rw [ha₂ i]; ring) (fun i ↦ by rw [hc2_all i]; ring)
  rcases mul_eq_zero.mp (by simpa using hd 0 : c 1 0 * c (-1) 1 = 0) with ha0 | hb1
  · exact haux hc hd h2lam ha0
  · apply MatchesStandard.of_flip; apply MatchesStandard.of_shift (-1)
    exact haux (hc.flip.shift (-1)) (fun i ↦ by
      have h := hd (-i)
      rw [neg_neg, show -(i + 1 + -1) = -i by omega, show -(i + -1) = -i + 1 by omega,
        neg_mul_neg, mul_comm, h]; push_cast; ring)
      (fun i h0 ↦ h2lam (2 - i) (by push_cast at h0 ⊢; linear_combination -h0)) (by simp [hb1])

private lemma classify_double_root {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs (-1 / 2) c)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (i : ℂ) * (i : ℂ)) : MatchesStandard c := by
  have haux : ∀ {c₀ : ℤ → ℤ → ℂ}, IsIndecWittCoeffs (-1 / 2) c₀ →
      (∀ i : ℤ, c₀ 1 i * c₀ (-1) (i + 1) = (i : ℂ) * (i : ℂ)) →
      c₀ 1 0 = 0 → MatchesStandard c₀ := by
    intro c₀ hc₀ hd₀ ha0
    obtain ⟨u, β₁, β₂, hu, hβ₁, hβ₂, hP, hN⟩ :=
      two_ray_normal_form (β := 1 / 2) hc₀ 1 0 (by omega) (fun i ↦ by rw [hd₀ i]; ring)
        (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : (i : ℂ) ≠ 0) (by linear_combination h0))
        (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : (i : ℂ) ≠ 0) (by linear_combination h0))
        (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - 1 : ℤ) : ℂ) ≠ 0)
          (by push_cast; linear_combination h0))
        (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - 1 : ℤ) : ℂ) ≠ 0)
          (by push_cast; linear_combination h0))
    have h1 : β₁ = 1 / 2 := by rcases hβ₁ with rfl | rfl <;> ring
    have h2 : β₂ = 1 / 2 := by rcases hβ₂ with rfl | rfl <;> ring
    subst h1; subst h2; apply MatchesStandard.of_rescale hu; set c₂ := rescaleCoeff u c₀
    have hc₂ : IsIndecWittCoeffs (-1 / 2) c₂ := hc₀.rescale hu
    have ha₂_all : ∀ i : ℤ, c₂ 1 i = (i : ℂ) := fun i ↦ by
      by_cases hi : 1 ≤ i; · rw [hP 1 (by decide) i hi (by omega)]; push_cast; ring
      · by_cases h0 : i = 0; · subst h0; simp [c₂, rescaleCoeff_def, ha0]
        · rw [hN 1 (by decide) i (by omega) (by omega)]; push_cast; ring
    have hb₂_ne1 : ∀ i : ℤ, i ≠ 1 → c₂ (-1) i = (i : ℂ) - 1 := fun i hi ↦ by
      by_cases hle : i ≤ 0
      · rw [hN (-1) (by decide) i hle (by omega)]; push_cast; ring
      · rw [hP (-1) (by decide) i (by omega) (by omega)]; push_cast; ring
    have hbc0 : c₂ (-1) 1 * c₂ 2 0 = 0 := by
      have h := hc₂.lie_m1_2 1; norm_num at h
      rw [hP 2 (by decide) 1 (le_refl 1) (by omega), hb₂_ne1 3 (by omega), ha₂_all 1] at h
      push_cast at h; linear_combination -h
    have hsym_c2 : c₂ 2 (-1) = -c₂ 2 0 := by
      have h := hc₂.lie_m1_2 0; norm_num at h
      rw [hb₂_ne1 2 (by omega), hb₂_ne1 0 (by omega), ha₂_all 0] at h
      push_cast at h; linear_combination h
    have hsum_cm2 : c₂ (-2) 1 + c₂ (-2) 2 = 3 * c₂ (-1) 1 := by
      have h := hc₂.lie_1_m2 1; norm_num at h
      rw [ha₂_all (-1), ha₂_all 1] at h; push_cast at h; linear_combination -h
    have hprod_neg1 : c₂ 2 0 * c₂ (-2) 1 = -1 / 4 := by
      have h := hc₂.lie_m2_2 (-1); norm_num at h
      rw [hsym_c2, hN (-2) (by decide) (-1) (by omega) (by omega),
        hN 2 (by decide) (-3) (by omega) (by omega)] at h; push_cast at h; linear_combination -h
    have hc2_0_ne : c₂ 2 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod_neg1; norm_num at hprod_neg1
    have hb1_zero : c₂ (-1) 1 = 0 := (mul_eq_zero.mp hbc0).resolve_right hc2_0_ne
    let u₃ : ℤ → ℂ := fun i ↦ if 1 ≤ i then 2 * c₂ 2 0 else 1
    have hu₃ : ∀ i, u₃ i ≠ 0 := fun i ↦ by
      dsimp [u₃]; split_ifs <;> [exact mul_ne_zero (by norm_num) hc2_0_ne; exact one_ne_zero]
    apply MatchesStandard.of_rescale hu₃; set c₃ := rescaleCoeff u₃ c₂
    have hsame : ∀ m i : ℤ, ((1 ≤ i ∧ 1 ≤ m + i) ∨ (i ≤ 0 ∧ m + i ≤ 0)) → c₃ m i = c₂ m i := by
      intro m i h; refine rescaleCoeff_eq_of_eq hu₃ c₂ ?_
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [u₃, h1, h2]
      · simp [u₃, show ¬(1 : ℤ) ≤ i by omega, show ¬(1 : ℤ) ≤ m + i by omega]
    refine matchesStandard_of_vAlphaBeta_small (hc₂.rescale hu₃) (1 / 2) (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · by_cases hi : i ≤ 0
      · rw [hsame (-2) i (Or.inr ⟨hi, by omega⟩), hN (-2) (by decide) i hi (by omega)]
        push_cast; ring
      · by_cases hi3 : 3 ≤ i
        · rw [hsame (-2) i (Or.inl ⟨by omega, by omega⟩),
            hP (-2) (by decide) i (by omega) (by omega)]; push_cast; ring
        · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · simp only [c₃, rescaleCoeff_def, u₃, show (1 : ℤ) ≤ 1 by omega,
              show ¬(1 : ℤ) ≤ -2 + 1 by omega, ↓reduceIte, div_one]
            push_cast; linear_combination 2 * hprod_neg1
          · simp only [c₃, rescaleCoeff_def, u₃, show (1 : ℤ) ≤ 2 by omega,
              show ¬(1 : ℤ) ≤ -2 + 2 by omega, ↓reduceIte, div_one,
              show c₂ (-2) 2 = -c₂ (-2) 1 by rw [hb1_zero] at hsum_cm2; linear_combination hsum_cm2]
            push_cast; linear_combination -2 * hprod_neg1
    · by_cases h1 : i = 1; · subst h1; simp [c₃, rescaleCoeff_def, hb1_zero]; ring
      · rw [hsame (-1) i (if h : i ≤ 0 then Or.inr ⟨h, by omega⟩ else Or.inl ⟨by omega, by omega⟩),
          hb₂_ne1 i h1]; ring
    · by_cases h0 : i = 0; · subst h0; simp [c₃, rescaleCoeff_def, ha₂_all 0]; norm_num
      · rw [hsame 1 i (if h : i ≤ 0 then Or.inr ⟨h, by omega⟩ else Or.inl ⟨by omega, by omega⟩),
          ha₂_all i]; ring
    · by_cases hi1 : 1 ≤ i
      · rw [hsame 2 i (Or.inl ⟨hi1, by omega⟩), hP 2 (by decide) i hi1 (by omega)]; push_cast; ring
      · by_cases him2 : i ≤ -2
        · rw [hsame 2 i (Or.inr ⟨by omega, by omega⟩), hN 2 (by decide) i (by omega) (by omega)]
          push_cast; ring
        · rcases (show i = 0 ∨ i = -1 by omega) with rfl | rfl
          · simp only [c₃, rescaleCoeff_def, u₃, show ¬(1 : ℤ) ≤ 0 by omega,
              show (1 : ℤ) ≤ 2 + 0 by omega, ↓reduceIte]; field_simp [hc2_0_ne]; ring
          · simp only [c₃, rescaleCoeff_def, u₃, show ¬(1 : ℤ) ≤ -1 by omega,
              show (1 : ℤ) ≤ 2 + -1 by omega, ↓reduceIte, hsym_c2]; field_simp [hc2_0_ne]; ring
  rcases mul_eq_zero.mp (by simpa using hd 0 : c 1 0 * c (-1) 1 = 0) with ha0 | hb1
  · exact haux hc hd ha0
  · apply MatchesStandard.of_flip; apply MatchesStandard.of_shift (-1)
    exact haux (show IsIndecWittCoeffs (-1 / 2) _ by
        have h := hc.flip.shift (-1)
        rwa [show -(-1 / 2 : ℂ) + ((-1 : ℤ) : ℂ) = -1 / 2 by norm_num] at h)
      (fun i ↦ by
        have h := hd (-i)
        rw [neg_neg, show -(i + 1 + -1) = -i by omega, show -(i + -1) = -i + 1 by omega,
          neg_mul_neg, mul_comm, h]; push_cast; ring) (by simp [hb1])

private lemma classify_two_roots_ge_two (p : ℤ) (hp : 2 ≤ p) {c : ℤ → ℤ → ℂ}
    (hc : IsIndecWittCoeffs (-((p : ℂ) + 1) / 2) c)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (i : ℂ) * ((i : ℂ) - (p : ℂ))) :
    MatchesStandard c := by
  let lam : ℂ := -((p : ℂ) + 1) / 2
  let βA : ℂ := ((p : ℂ) + 1) / 2; let βB : ℂ := (1 - (p : ℂ)) / 2
  have hp_ne : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hpm1_ne : (p : ℂ) - 1 ≠ 0 := fun h0 ↦
    (Int.cast_ne_zero.mpr (by omega) : ((p - 1 : ℤ) : ℂ) ≠ 0) (by push_cast; exact h0)
  have hpp1_ne : (p : ℂ) + 1 ≠ 0 := fun h0 ↦
    (Int.cast_ne_zero.mpr (by omega) : ((p + 1 : ℤ) : ℂ) ≠ 0) (by push_cast; exact h0)
  have hposA : ∀ {c₀ : ℤ → ℤ → ℂ} {β₂ : ℂ}, IsIndecWittCoeffs lam c₀ →
      (∀ i : ℤ, c₀ 1 i * c₀ (-1) (i + 1) = (i : ℂ) * ((i : ℂ) - (p : ℂ))) → (β₂ = βA ∨ β₂ = βB) →
      (∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
        p + 1 ≤ i → p + 1 ≤ m + i → c₀ m i = lam + (i : ℂ) + (m : ℂ) * βA) →
      (∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
        i ≤ 0 → m + i ≤ 0 → c₀ m i = lam + (i : ℂ) + (m : ℂ) * β₂) → MatchesStandard c₀ := by
    intro c₀ β₂ hc₀ hd₀ hβ₂ hP hN
    have hap_ne : c₀ 1 p ≠ 0 := fun h0 ↦ by
      have h := hc₀.lie_1_m2 (p + 2)
      rw [show p + 2 - 2 = p by omega, show p + 2 + 1 = p + 3 by omega, h0, mul_zero,
        hP 1 (by decide) (p + 2) (by omega) (by omega),
        hP (-2) (by decide) (p + 3) (by omega) (by omega),
        hP (-1) (by decide) (p + 2) (by omega) (by omega)] at h
      exact mul_ne_zero hp_ne hpm1_ne
        (by dsimp [lam, βA] at h; push_cast at h; linear_combination 2 * h)
    have hbp1_zero : c₀ (-1) (p + 1) = 0 :=
      (mul_eq_zero.mp (by simpa using hd₀ p)).resolve_left hap_ne
    have ha_mid : ∀ i : ℤ, 1 ≤ i → i ≤ p → c₀ 1 i ≠ 0 := fun i h1 h2 hz ↦ by
      by_cases hip : i = p; · exact hap_ne (hip ▸ hz)
      · have h0 := hd₀ i; rw [hz, zero_mul] at h0
        exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (fun h ↦
          (Int.cast_ne_zero.mpr (by omega) : ((i - p : ℤ) : ℂ) ≠ 0) (by push_cast; exact h)) h0.symm
    let r : ℤ → ℂ := fun i ↦ if 2 ≤ i then ((i - 1 : ℤ) : ℂ) / c₀ 1 (i - 1) else 1
    obtain ⟨u₃, hu₃, hu₃_ge, hu₃_step⟩ := exists_rescale_ray_down (p + 1) r (fun i hi ↦ by
      dsimp [r]; split_ifs with h2
      · exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) (ha_mid (i - 1) (by omega) (by omega))
      · exact one_ne_zero)
    have hu₃_le1 : ∀ i ≤ 1, u₃ i = u₃ 1 := fun i hi ↦ prop_down (P := fun j ↦ u₃ j = u₃ 1) rfl
      (fun j _ _ hj ↦ by
        rw [hu₃_step j (by omega), show r j = 1 from ite_eq_right_iff.mpr (by omega), one_mul, hj])
      hi
    apply MatchesStandard.of_rescale hu₃; set c₃ := rescaleCoeff u₃ c₀
    have hc₃ : IsIndecWittCoeffs lam c₃ := hc₀.rescale hu₃
    have hge3 : ∀ m i : ℤ, p + 1 ≤ i → p + 1 ≤ m + i → c₃ m i = c₀ m i := fun m i h1 h2 ↦
      rescaleCoeff_eq_of_eq hu₃ c₀ (by rw [hu₃_ge i h1, hu₃_ge (m + i) h2])
    have hle3 : ∀ m i : ℤ, i ≤ 1 → m + i ≤ 1 → c₃ m i = c₀ m i := fun m i h1 h2 ↦
      rescaleCoeff_eq_of_eq hu₃ c₀ (by rw [hu₃_le1 i h1, hu₃_le1 (m + i) h2])
    have ha₃_ge1 : ∀ i ≥ 1, c₃ 1 i = (i : ℂ) := fun i hi ↦ by
      by_cases hi1 : p + 1 ≤ i
      · rw [hge3 1 i hi1 (by omega), hP 1 (by decide) i hi1 (by omega)]; dsimp [lam, βA]; ring
      · simp only [c₃, rescaleCoeff_def, show (1 : ℤ) + i = i + 1 by omega]
        have hws := hu₃_step (i + 1) (by omega); rw [add_sub_cancel_right] at hws
        rw [hws, show r (i + 1) = (i : ℂ) / c₀ 1 i by
          dsimp [r]; rw [ite_eq_left_iff.mpr (by omega), add_sub_cancel_right]]
        field_simp [hu₃ (i + 1), ha_mid i hi (by omega)]
    have hb₃_ge2 : ∀ i ≥ 2, c₃ (-1) i = (i : ℂ) - (p : ℂ) - 1 := fun i hi ↦ by
      by_cases hp1 : i = p + 1; · subst hp1; simp [c₃, rescaleCoeff_def, hbp1_zero]
      · have hprod := rescaleCoeff_prod hu₃ c₀ (i - 1); rw [hd₀ (i - 1), sub_add_cancel] at hprod
        change c₃ 1 (i - 1) * c₃ (-1) i = _ at hprod; rw [ha₃_ge1 (i - 1) (by omega)] at hprod
        exact eq_of_mul_sub_eq_zero (Int.cast_ne_zero.mpr (by omega) : ((i - 1 : ℤ) : ℂ) ≠ 0)
          (by push_cast at hprod ⊢; linear_combination hprod)
    have hcm2_ge3 : ∀ i ≥ 3, c₃ (-2) i = (i : ℂ) - 3 * ((p : ℂ) + 1) / 2 := fun i hi ↦ by
      by_cases hbig : p + 3 ≤ i
      · rw [hge3 (-2) i (by omega) (by omega), hP (-2) (by decide) i (by omega) (by omega)]
        dsimp [lam, βA]; push_cast; ring
      · exact prop_down (P := fun j ↦ c₃ (-2) j = (j : ℂ) - 3 * ((p : ℂ) + 1) / 2)
          (by rw [hge3 (-2) (p + 3) (by omega) (by omega),
                hP (-2) (by decide) (p + 3) (by omega) (by omega)]
              dsimp [lam, βA]; push_cast; ring)
          (fun j hj1 _ hj ↦ by
            have h := hc₃.lie_1_m2 (j - 1)
            rw [show j - 1 - 2 = j - 3 by omega, sub_add_cancel, ha₃_ge1 (j - 3) (by omega),
              ha₃_ge1 (j - 1) (by omega), hb₃_ge2 (j - 1) (by omega), hj] at h
            exact eq_of_mul_sub_eq_zero (Int.cast_ne_zero.mpr (by omega) : ((j - 3 : ℤ) : ℂ) ≠ 0)
              (by push_cast at h ⊢; linear_combination h)) (by omega)
    have hN₃ : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
        i ≤ 0 → m + i ≤ 0 → c₃ m i = lam + (i : ℂ) + (m : ℂ) * β₂ := fun m hm i h1 h2 ↦ by
      rw [hle3 m i (by omega) (by omega), hN m hm i h1 h2]
    rcases hβ₂ with rfl | rfl
    · have hb1_ne : c₃ (-1) 1 ≠ 0 := fun h0 ↦ by
        have h := hc₃.lie_m1_2 (-1); norm_num at h
        rw [h0, mul_zero, hN₃ (-1) (by decide) (-1) (by omega) (by omega),
          hN₃ 2 (by decide) (-2) (by omega) (by omega),
          hN₃ 1 (by decide) (-1) (by omega) (by omega)] at h
        exact mul_ne_zero hp_ne hpm1_ne
          (by dsimp [lam, βA] at h; push_cast at h; linear_combination 2 * h)
      have ha0_zero : c₃ 1 0 = 0 := (mul_eq_zero.mp (by
        have h := rescaleCoeff_prod hu₃ c₀ 0; rw [hd₀ 0] at h; simpa using h)).resolve_right hb1_ne
      let u₄ : ℤ → ℂ := fun i ↦ if i ≤ 0 then c₃ (-1) 1 / -(p : ℂ) else 1
      have hu₄ : ∀ i, u₄ i ≠ 0 := fun i ↦ by
        dsimp [u₄]; split_ifs
        · exact div_ne_zero hb1_ne (neg_ne_zero.mpr hp_ne)
        · exact one_ne_zero
      apply MatchesStandard.of_rescale hu₄; set c₄ := rescaleCoeff u₄ c₃
      have hc₄ : IsIndecWittCoeffs lam c₄ := hc₃.rescale hu₄
      have hge4 : ∀ m i : ℤ, 1 ≤ i → 1 ≤ m + i → c₄ m i = c₃ m i := fun m i h1 h2 ↦
        rescaleCoeff_eq_of_eq hu₄ c₃ (by simp [u₄, show ¬i ≤ 0 by omega, show ¬m + i ≤ 0 by omega])
      have hN₄ : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
          i ≤ 0 → m + i ≤ 0 → c₄ m i = lam + (i : ℂ) + (m : ℂ) * βA := fun m hm i h1 h2 ↦ by
        rw [show c₄ m i = c₃ m i from rescaleCoeff_eq_of_eq hu₄ c₃ (by simp [u₄, h1, h2]),
          hN₃ m hm i h1 h2]
      have ha₄ : ∀ i : ℤ, c₄ 1 i = (i : ℂ) := fun i ↦ by
        by_cases hi : 1 ≤ i; · rw [hge4 1 i hi (by omega), ha₃_ge1 i hi]
        · by_cases h0 : i = 0; · subst h0; simp [c₄, rescaleCoeff_def, ha0_zero]
          · rw [hN₄ 1 (by decide) i (by omega) (by omega)]; dsimp [lam, βA]; ring
      have hb₄ : ∀ i : ℤ, c₄ (-1) i = (i : ℂ) - (p : ℂ) - 1 := fun i ↦ by
        by_cases hi : 2 ≤ i; · rw [hge4 (-1) i (by omega) (by omega), hb₃_ge2 i hi]
        · by_cases h1 : i = 1
          · subst h1; simp only [c₄, rescaleCoeff_def, u₄, show ¬(1 : ℤ) ≤ 0 by omega,
              show (-1 : ℤ) + 1 ≤ 0 by omega, ↓reduceIte]; field_simp [hb1_ne, hp_ne]; ring
          · rw [hN₄ (-1) (by decide) i (by omega) (by omega)]; dsimp [lam, βA]; push_cast; ring
      have hc2_lep2 : ∀ i ≤ p - 2, c₄ 2 i = (i : ℂ) + ((p : ℂ) + 1) / 2 := fun i hi ↦ by
        by_cases hsm : i ≤ -2
        · rw [hN₄ 2 (by decide) i (by omega) (by omega)]; dsimp [lam, βA]; push_cast; ring
        · exact prop_up (P := fun j ↦ c₄ 2 j = (j : ℂ) + ((p : ℂ) + 1) / 2)
            (by rw [hN₄ 2 (by decide) (-2) (by omega) (by omega)]; dsimp [lam, βA]; push_cast; ring)
            (fun j _ hj2 hj ↦ by
              have h := hc₄.lie_m1_2 (j + 1)
              rw [show j + 1 + 2 = j + 3 by omega, add_sub_cancel_right, hb₄ (j + 3), hb₄ (j + 1),
                ha₄ (j + 1), hj] at h
              exact eq_of_mul_sub_eq_zero
                (Int.cast_ne_zero.mpr (by omega) : ((j - p + 2 : ℤ) : ℂ) ≠ 0)
                (by push_cast at h ⊢; linear_combination h)) (by omega)
      have hcm2_2 : c₄ (-2) 2 = 2 - 3 * ((p : ℂ) + 1) / 2 := by
        have h := hc₄.lie_m2_2 0; norm_num at h
        rw [hc2_lep2 0 (by omega), hc2_lep2 (-2) (by omega),
          hN₄ (-2) (by decide) 0 (le_refl 0) (by omega)] at h
        exact eq_of_mul_sub_eq_zero hpp1_ne
          (by dsimp [lam, βA] at h; push_cast at h; linear_combination 2 * h)
      have hcm2_1 : c₄ (-2) 1 = 1 - 3 * ((p : ℂ) + 1) / 2 := by
        have h := hc₄.lie_1_m2 1; norm_num at h
        rw [ha₄ (-1), ha₄ 1, hb₄ 1, hcm2_2] at h; push_cast at h; linear_combination -h
      have hcm2_all : ∀ i : ℤ, c₄ (-2) i = (i : ℂ) - 3 * ((p : ℂ) + 1) / 2 := fun i ↦ by
        by_cases h1 : i ≤ 0
        · rw [hN₄ (-2) (by decide) i h1 (by omega)]; dsimp [lam, βA]; push_cast; ring
        · by_cases h2 : 3 ≤ i; · rw [hge4 (-2) i (by omega) (by omega), hcm2_ge3 i h2]
          · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
              [simpa using hcm2_1; simpa using hcm2_2]
      have hc2_p : c₄ 2 p = (p : ℂ) + ((p : ℂ) + 1) / 2 := by
        have h := hc₄.lie_m2_2 p
        rw [hcm2_all (p + 2), hcm2_all p, hc2_lep2 (p - 2) (le_refl _)] at h
        exact eq_of_mul_sub_eq_zero hpm1_ne
          (by dsimp [lam] at h; push_cast at h; linear_combination -2 * h)
      have hc2_pm1 : c₄ 2 (p - 1) = ((p - 1 : ℤ) : ℂ) + ((p : ℂ) + 1) / 2 := by
        have h := hc₄.lie_m1_2 p
        rw [hb₄ (p + 2), hb₄ p, ha₄ p, hc2_p] at h; push_cast at h ⊢; linear_combination h
      have hc2_all : ∀ i : ℤ, c₄ 2 i = (i : ℂ) + ((p : ℂ) + 1) / 2 := fun i ↦ by
        by_cases h1 : i ≤ p - 2; · exact hc2_lep2 i h1
        · by_cases h2 : p + 1 ≤ i
          · rw [hge4 2 i (by omega) (by omega), hge3 2 i h2 (by omega),
              hP 2 (by decide) i h2 (by omega)]; dsimp [lam, βA]; push_cast; ring
          · rcases (show i = p - 1 ∨ i = p by omega) with rfl | rfl <;> assumption
      exact matchesStandard_of_vAlphaBeta_small hc₄ βA
        (fun i ↦ by rw [hcm2_all i]; dsimp [lam, βA]; ring)
        (fun i ↦ by rw [hb₄ i]; dsimp [lam, βA]; ring)
        (fun i ↦ by rw [ha₄ i]; dsimp [lam, βA]; ring)
        (fun i ↦ by rw [hc2_all i]; dsimp [lam, βA]; ring)
    · exfalso
      have ha0_ne : c₃ 1 0 ≠ 0 := fun h0 ↦ by
        have h := hc₃.lie_1_m2 0; norm_num at h
        rw [h0, zero_mul, hN₃ (-2) (by decide) 0 (le_refl 0) (by omega),
          hN₃ 1 (by decide) (-2) (by omega) (by omega),
          hN₃ (-1) (by decide) 0 (le_refl 0) (by omega)] at h
        exact mul_ne_zero hp_ne hpm1_ne
          (by dsimp [lam, βB] at h; push_cast at h; linear_combination -2 * h)
      have hb1_zero : c₃ (-1) 1 = 0 := (mul_eq_zero.mp (by
        have h := rescaleCoeff_prod hu₃ c₀ 0; rw [hd₀ 0] at h; simpa using h)).resolve_left ha0_ne
      have hcm2_2 : c₃ (-2) 2 = 0 := by
        have h := hc₃.lie_1_m2 2; norm_num at h
        rw [ha₃_ge1 2 (by omega), hb₃_ge2 2 (le_refl 2), hcm2_ge3 3 (le_refl 3)] at h
        exact (mul_eq_zero.mp (show c₃ (-2) 2 * c₃ 1 0 = 0 by
          push_cast at h; linear_combination h)).resolve_right ha0_ne
      have hcm2_1 : c₃ (-2) 1 = 0 := by
        have h := hc₃.lie_1_m2 1; norm_num at h
        rw [hN₃ 1 (by decide) (-1) (by omega) (by omega),
          ha₃_ge1 1 (le_refl _), hb1_zero, hcm2_2] at h
        exact (mul_eq_zero.mp (show ((p : ℂ) + 1) * c₃ (-2) 1 = 0 by
          dsimp [lam, βB] at h; push_cast at h; linear_combination -h)).resolve_left hpp1_ne
      have h := hc₃.lie_1_m2 0; norm_num at h
      rw [hN₃ 1 (by decide) (-2) (by omega) (by omega), hcm2_1,
        hN₃ (-1) (by decide) 0 (le_refl 0) (by omega),
        hN₃ (-2) (by decide) 0 (le_refl 0) (by omega)] at h
      exact mul_ne_zero hp_ne hpm1_ne
        (by dsimp [lam, βB] at h; push_cast at h; linear_combination -2 * h)
  obtain ⟨u, β₁, β₂, hu, hβ₁, hβ₂, hP₂, hN₂⟩ :=
    two_ray_normal_form (β := βA) hc (p + 1) 0 (by omega)
      (fun i ↦ by rw [hd i]; dsimp [lam, βA]; ring)
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : (i : ℂ) ≠ 0)
        (by dsimp [lam, βA] at h0; linear_combination h0))
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - p : ℤ) : ℂ) ≠ 0)
        (by dsimp [lam, βA] at h0; push_cast; linear_combination h0))
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - p - 1 : ℤ) : ℂ) ≠ 0)
        (by dsimp [lam, βA] at h0; push_cast; linear_combination h0))
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - 1 : ℤ) : ℂ) ≠ 0)
        (by dsimp [lam, βA] at h0; push_cast; linear_combination h0))
  apply MatchesStandard.of_rescale hu; set c₂ := rescaleCoeff u c
  have hc₂ : IsIndecWittCoeffs lam c₂ := hc.rescale hu
  have hd₂ : ∀ i : ℤ, c₂ 1 i * c₂ (-1) (i + 1) = (i : ℂ) * ((i : ℂ) - (p : ℂ)) := fun i ↦ by
    rw [rescaleCoeff_prod hu c i, hd i]
  rw [show 1 - βA = βB by dsimp [βA, βB]; ring] at hβ₁ hβ₂
  have hlam_sh : -lam + ((-(p + 1) : ℤ) : ℂ) = lam := by dsimp [lam]; push_cast; ring
  have hneg_mem : ∀ {m : ℤ}, m ∈ ({-2, -1, 1, 2} : Finset ℤ) → -m ∈ ({-2, -1, 1, 2} : Finset ℤ) :=
    fun hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> omega
  rcases hβ₁ with rfl | rfl
  · exact hposA hc₂ hd₂ hβ₂ hP₂ hN₂
  · rcases hβ₂ with rfl | rfl
    · apply MatchesStandard.of_flip; apply MatchesStandard.of_shift (-(p + 1))
      exact hposA (hlam_sh ▸ hc₂.flip.shift (-(p + 1))) (fun i ↦ by
          have h := hd₂ (p - i)
          rw [neg_neg, show -(i + -(p + 1)) = p - i + 1 by omega,
            show -(i + 1 + -(p + 1)) = p - i by omega, neg_mul_neg, mul_comm, h]; push_cast; ring)
        (Or.inr rfl)
        (fun m hm i h1 h2 ↦ by
          rw [hN₂ (-m) (hneg_mem hm) _ (by omega) (by omega)]; dsimp [lam, βA]; push_cast; ring)
        (fun m hm i h1 h2 ↦ by
          rw [hP₂ (-m) (hneg_mem hm) _ (by omega) (by omega)]; dsimp [lam, βB]; push_cast; ring)
    · apply MatchesStandard.of_dual; apply MatchesStandard.of_shift (-(p + 1))
      exact hposA (hlam_sh ▸ hc₂.dual.shift (-(p + 1))) (fun i ↦ by
          have h := hd₂ (p - i)
          rw [neg_neg, show -1 - (i + -(p + 1)) = p - i by omega,
            show 1 - (i + 1 + -(p + 1)) = p - i + 1 by omega, neg_mul_neg, h]; push_cast; ring)
        (Or.inl rfl)
        (fun m hm i h1 h2 ↦ by
          rw [hN₂ m hm _ (by omega) (by omega)]; dsimp [lam, βA, βB]; push_cast; ring)
        (fun m hm i h1 h2 ↦ by
          rw [hP₂ m hm _ (by omega) (by omega)]; dsimp [lam, βA, βB]; push_cast; ring)

private lemma classify_two_roots_eq_one_bdry {c₀ : ℤ → ℤ → ℂ} (hc₀ : IsIndecWittCoeffs 0 c₀)
    (hstd : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
      i ≠ 0 → m + i ≠ 0 → c₀ m i = ((m + i : ℤ) : ℂ)) :
    c₀ 2 0 = 3 * c₀ 1 0 + c₀ (-1) 0 ∧ c₀ (-2) 0 = c₀ 1 0 + 3 * c₀ (-1) 0 ∧
    2 * c₀ 2 (-2) = 3 * c₀ 1 (-1) - c₀ (-1) 1 ∧
    2 * c₀ (-2) 2 = -c₀ 1 (-1) + 3 * c₀ (-1) 1 :=
  ⟨by have h := hc₀.lie_m1_2 0; norm_num at h
      rw [hstd (-1) (by decide) 2 (by omega) (by omega),
        hstd 2 (by decide) (-1) (by omega) (by omega)] at h; push_cast at h; linear_combination h,
   by have h := hc₀.lie_1_m2 0; norm_num at h
      rw [hstd 1 (by decide) (-2) (by omega) (by omega),
        hstd (-2) (by decide) 1 (by omega) (by omega)] at h
      push_cast at h; linear_combination -h,
   by have h := hc₀.lie_m1_2 (-1); norm_num at h
      rw [hstd 2 (by decide) (-1) (by omega) (by omega),
        hstd (-1) (by decide) (-1) (by omega) (by omega)] at h
      push_cast at h; linear_combination h,
   by have h := hc₀.lie_1_m2 1; norm_num at h
      rw [hstd (-2) (by decide) 1 (by omega) (by omega),
        hstd 1 (by decide) 1 (by omega) (by omega)] at h; push_cast at h; linear_combination -h⟩

private lemma classify_two_roots_eq_one_out {c₀ : ℤ → ℤ → ℂ} (hc₀ : IsIndecWittCoeffs 0 c₀)
    (hd₀ : ∀ i : ℤ, c₀ 1 i * c₀ (-1) (i + 1) = (i : ℂ) * ((i : ℂ) + 1))
    (hstd : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
      i ≠ 0 → m + i ≠ 0 → c₀ m i = ((m + i : ℤ) : ℂ))
    (hout : c₀ 1 0 ≠ 0 ∨ c₀ (-1) 0 ≠ 0) : MatchesStandard c₀ := by
  obtain ⟨h_c2_0, h_cm2_0, h_c2_m2, h_cm2_2⟩ := classify_two_roots_eq_one_bdry hc₀ hstd
  have ha0_cm2_2 : c₀ 1 0 * c₀ (-2) 2 = 0 := by
    have h := hc₀.lie_1_m2 2; norm_num at h
    rw [hstd 1 (by decide) 2 (by omega) (by omega), hstd (-2) (by decide) 3 (by omega) (by omega),
      hstd (-1) (by decide) 2 (by omega) (by omega)] at h; push_cast at h; linear_combination h
  have hb0_c2_m2 : c₀ (-1) 0 * c₀ 2 (-2) = 0 := by
    have h := hc₀.lie_m1_2 (-2); norm_num at h
    rw [hstd (-1) (by decide) (-2) (by omega) (by omega),
      hstd 2 (by decide) (-3) (by omega) (by omega),
      hstd 1 (by decide) (-2) (by omega) (by omega)] at h; push_cast at h; linear_combination h
  have hin : c₀ 1 (-1) = 0 ∧ c₀ (-1) 1 = 0 := by
    rcases hout with ha0 | hb0
    · have hb1 := (mul_eq_zero.mp (by simpa using hd₀ 0)).resolve_left ha0
      have hcm := (mul_eq_zero.mp ha0_cm2_2).resolve_left ha0
      exact ⟨by rw [hb1, hcm] at h_cm2_2; linear_combination h_cm2_2, hb1⟩
    · have ham1 := (mul_eq_zero.mp (by simpa using hd₀ (-1))).resolve_right hb0
      have hc2m := (mul_eq_zero.mp hb0_c2_m2).resolve_left hb0
      exact ⟨ham1, by rw [ham1, hc2m] at h_c2_m2; linear_combination h_c2_m2⟩
  have hc2m2 : c₀ 2 (-2) = 0 := by rw [hin.1, hin.2] at h_c2_m2; linear_combination h_c2_m2 / 2
  have hcm22 : c₀ (-2) 2 = 0 := by rw [hin.1, hin.2] at h_cm2_2; linear_combination h_cm2_2 / 2
  have hne0_all : ∀ {u : ℤ → ℂ} (hu : ∀ i, u i ≠ 0), (∀ i ≠ 0, u i = 1) →
      ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ, i ≠ 0 →
        rescaleCoeff u c₀ m i = ((m + i : ℤ) : ℂ) := fun {u} hu hu1 m hm i hi ↦ by
    by_cases hmi : m + i = 0
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hcz : c₀ m i = 0 := by
        rcases hm with rfl | rfl | rfl | rfl <;>
          [exact (show i = 2 by omega) ▸ hcm22; exact (show i = 1 by omega) ▸ hin.2;
           exact (show i = -1 by omega) ▸ hin.1; exact (show i = -2 by omega) ▸ hc2m2]
      simp [rescaleCoeff_def, hcz, hmi]
    · rw [rescaleCoeff_eq_of_eq hu c₀ (by rw [hu1 i hi, hu1 (m + i) hmi]), hstd m hm i hi hmi]
  let k₁ : ℂ := (c₀ 1 0 - c₀ (-1) 0) / 2; let k₂ : ℂ := (c₀ 1 0 + c₀ (-1) 0) / 2
  by_cases hk2 : k₂ = 0
  · have hk1_ne : k₁ ≠ 0 := fun hk1 ↦ hout.elim
      (fun h ↦ h (by dsimp [k₁, k₂] at hk1 hk2; linear_combination hk1 + hk2))
      (fun h ↦ h (by dsimp [k₁, k₂] at hk1 hk2; linear_combination hk2 - hk1))
    let u₄ : ℤ → ℂ := fun i ↦ if i = 0 then k₁⁻¹ else 1
    have hu₄ : ∀ i, u₄ i ≠ 0 := fun i ↦ by
      dsimp [u₄]; split_ifs <;> [exact inv_ne_zero hk1_ne; exact one_ne_zero]
    apply MatchesStandard.of_rescale hu₄
    have ha0_eq : c₀ 1 0 = k₁ := by dsimp [k₁, k₂] at hk2 ⊢; linear_combination hk2
    have hb0_eq : c₀ (-1) 0 = -k₁ := by dsimp [k₁, k₂] at hk2 ⊢; linear_combination hk2
    have hne := hne0_all hu₄ (fun j hj ↦ by simp [u₄, hj])
    have hv : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
        rescaleCoeff u₄ c₀ m i = 0 + (i : ℂ) + (m : ℂ) * 1 := fun m hm i ↦ by
      by_cases hi : i = 0
      · subst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;>
          (simp [rescaleCoeff_def, u₄, h_cm2_0, h_c2_0, ha0_eq, hb0_eq];
            field_simp [hk1_ne]) <;> ring
      · rw [hne m hm i hi]; push_cast; ring
    exact matchesStandard_of_vAlphaBeta_small (hc₀.rescale hu₄) 1
      (fun i ↦ by simpa using hv (-2) (by decide) i)
      (fun i ↦ by simpa using hv (-1) (by decide) i)
      (fun i ↦ by simpa using hv 1 (by decide) i) (fun i ↦ by simpa using hv 2 (by decide) i)
  · let u₄ : ℤ → ℂ := fun i ↦ if i = 0 then k₂⁻¹ else 1
    have hu₄ : ∀ i, u₄ i ≠ 0 := fun i ↦ by
      dsimp [u₄]; split_ifs <;> [exact inv_ne_zero hk2; exact one_ne_zero]
    apply MatchesStandard.of_rescale hu₄
    have ha0_eq : c₀ 1 0 = k₁ + k₂ := by dsimp [k₁, k₂]; ring
    have hb0_eq : c₀ (-1) 0 = k₂ - k₁ := by dsimp [k₁, k₂]; ring
    have hne := hne0_all hu₄ (fun j hj ↦ by simp [u₄, hj])
    exact matchesStandard_of_vAlpha_small (hc₀.rescale hu₄) (k₁ / k₂) fun m hm i ↦ by
      by_cases hi : i = 0
      · subst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;>
          (simp [rescaleCoeff_def, u₄, h_cm2_0, h_c2_0, ha0_eq, hb0_eq]; field_simp [hk2]) <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hne m hm i hi]

private lemma classify_two_roots_eq_one {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs 0 c)
    (hd : ∀ i : ℤ, c 1 i * c (-1) (i + 1) = (i : ℂ) * ((i : ℂ) + 1)) : MatchesStandard c := by
  obtain ⟨u, β₁, β₂, hu, hβ₁, hβ₂, hP, hN⟩ :=
    two_ray_normal_form (β := 1) hc 1 (-1) (by omega) (fun i ↦ by rw [hd i]; ring)
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i + 1 : ℤ) : ℂ) ≠ 0)
        (by push_cast; linear_combination h0))
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : (i : ℂ) ≠ 0) (by linear_combination h0))
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : ((i - 1 : ℤ) : ℂ) ≠ 0)
        (by push_cast; linear_combination h0))
      (fun i hi h0 ↦ (Int.cast_ne_zero.mpr (by omega) : (i : ℂ) ≠ 0) (by linear_combination h0))
  apply MatchesStandard.of_rescale hu; set c₂ := rescaleCoeff u c
  have hc₂ : IsIndecWittCoeffs 0 c₂ := hc.rescale hu
  let w : ℤ → ℂ := fun i ↦ if (1 ≤ i ∧ β₁ = 0) ∨ (i ≤ -1 ∧ β₂ = 0) then (i : ℂ)⁻¹ else 1
  have hw : ∀ i, w i ≠ 0 := fun i ↦ by
    dsimp [w]; split_ifs with h
    · exact inv_ne_zero (Int.cast_ne_zero.mpr (by omega))
    · exact one_ne_zero
  apply MatchesStandard.of_rescale hw; set c₂' := rescaleCoeff w c₂
  have hc₂' : IsIndecWittCoeffs 0 c₂' := hc₂.rescale hw
  have hwp : ∀ i ≥ 1, w i = if β₁ = 0 then (i : ℂ)⁻¹ else 1 := fun i hi ↦ by
    dsimp [w]; by_cases h0 : β₁ = 0 <;> simp [h0, hi, show ¬i ≤ -1 by omega]
  have hwn : ∀ i ≤ -1, w i = if β₂ = 0 then (i : ℂ)⁻¹ else 1 := fun i hi ↦ by
    dsimp [w]; by_cases h0 : β₂ = 0 <;> simp [h0, hi, show ¬(1 : ℤ) ≤ i by omega]
  have hray_norm : ∀ {β₀ : ℂ} {m i : ℤ}, (β₀ = 1 ∨ β₀ = 1 - 1) → i ≠ 0 → m + i ≠ 0 →
      (w i = if β₀ = 0 then (i : ℂ)⁻¹ else 1) →
      (w (m + i) = if β₀ = 0 then ((m + i : ℤ) : ℂ)⁻¹ else 1) →
      c₂ m i = 0 + (i : ℂ) + (m : ℂ) * β₀ → c₂' m i = ((m + i : ℤ) : ℂ) := by
    intro β₀ m i hβ₀ hi hmi hwi hwmi hcm; simp only [c₂', rescaleCoeff_def, hwi, hwmi, hcm]
    rcases hβ₀ with rfl | h0
    · simp only [show (1 : ℂ) ≠ 0 by norm_num, ↓reduceIte, div_one, one_mul]; push_cast; ring
    · rw [show β₀ = 0 by linear_combination h0]; simp only [↓reduceIte]
      field_simp [Int.cast_ne_zero.mpr hi, Int.cast_ne_zero.mpr hmi]; ring
  have hray₂ : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
      ((1 ≤ i ∧ 1 ≤ m + i) ∨ (i ≤ -1 ∧ m + i ≤ -1)) → c₂' m i = ((m + i : ℤ) : ℂ) := fun m hm i h ↦
    h.elim (fun ⟨hi, hmi⟩ ↦ hray_norm hβ₁ (by omega) (by omega) (hwp i hi) (hwp _ hmi)
        (hP m hm i hi hmi))
      (fun ⟨hi, hmi⟩ ↦ hray_norm hβ₂ (by omega) (by omega) (hwn i hi) (hwn _ hmi)
        (hN m hm i hi hmi))
  have hcross : c₂' 2 (-1) * c₂' (-2) 1 = -1 := by
    have h := hc₂'.lie_m2_2 (-1); norm_num at h
    rw [hray₂ (-2) (by decide) (-1) (Or.inr ⟨by omega, by omega⟩),
      hray₂ 2 (by decide) (-3) (Or.inr ⟨by omega, by omega⟩)] at h
    push_cast at h; linear_combination h
  have hc2m1_ne : c₂' 2 (-1) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hcross; norm_num at hcross
  let u₃ : ℤ → ℂ := fun i ↦ if 1 ≤ i then c₂' 2 (-1) else 1
  have hu₃ : ∀ i, u₃ i ≠ 0 := fun i ↦ by
    dsimp [u₃]; split_ifs <;> [exact hc2m1_ne; exact one_ne_zero]
  apply MatchesStandard.of_rescale hu₃; set c₃ := rescaleCoeff u₃ c₂'
  have hc₃ : IsIndecWittCoeffs 0 c₃ := hc₂'.rescale hu₃
  have hd₃ : ∀ i : ℤ, c₃ 1 i * c₃ (-1) (i + 1) = (i : ℂ) * ((i : ℂ) + 1) := fun i ↦ by
    rw [rescaleCoeff_prod hu₃ c₂' i, rescaleCoeff_prod hw c₂ i, rescaleCoeff_prod hu c i, hd i]
  have hstd₃ : ∀ m ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ i : ℤ,
      i ≠ 0 → m + i ≠ 0 → c₃ m i = ((m + i : ℤ) : ℂ) := fun m hm i hi hmi ↦ by
    by_cases h1 : (1 ≤ i ∧ 1 ≤ m + i) ∨ (i ≤ -1 ∧ m + i ≤ -1)
    · have hu_eq : u₃ i = u₃ (m + i) := h1.elim (fun ⟨a, b⟩ ↦ by simp [u₃, a, b])
        (fun ⟨a, b⟩ ↦ by simp [u₃, show ¬(1 : ℤ) ≤ i by omega, show ¬(1 : ℤ) ≤ m + i by omega])
      change rescaleCoeff u₃ c₂' m i = _
      rw [rescaleCoeff_eq_of_eq hu₃ c₂' hu_eq, hray₂ m hm i h1]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · have : i = 1 := by omega
        subst this; simp only [c₃, rescaleCoeff_def, u₃, show (1 : ℤ) ≤ 1 by omega,
          show ¬(1 : ℤ) ≤ -2 + 1 by omega, ↓reduceIte, div_one]; rw [hcross]; norm_num
      · omega
      · omega
      · have : i = -1 := by omega
        subst this; simp only [c₃, rescaleCoeff_def, u₃, show ¬(1 : ℤ) ≤ -1 by omega,
          show (1 : ℤ) ≤ 2 + -1 by omega, ↓reduceIte]; field_simp [hc2m1_ne]; norm_num
  by_cases hout : c₃ 1 0 ≠ 0 ∨ c₃ (-1) 0 ≠ 0
  · exact classify_two_roots_eq_one_out hc₃ hd₃ hstd₃ hout
  · push Not at hout
    have hin_ne : c₃ 1 (-1) ≠ 0 ∨ c₃ (-1) 1 ≠ 0 := by
      by_contra hno; push Not at hno
      obtain ⟨h_c2_0, h_cm2_0, h_c2_m2, h_cm2_2⟩ := classify_two_roots_eq_one_bdry hc₃ hstd₃
      have h0 : ∀ a : ℤ, a ∉ ({0} : Set ℤ)ᶜ → a = 0 := fun a h ↦ by simpa using h
      have hcl2 := closed_of_small hc₃.lie ({0} : Set ℤ)ᶜ
        (fun i _ hmi ↦ by
          rw [show i = 2 by have := h0 _ hmi; omega]; rw [hno.1, hno.2] at h_cm2_2
          linear_combination h_cm2_2 / 2)
        (fun i _ hmi ↦ (show i = 1 by have := h0 _ hmi; omega) ▸ hno.2)
        (fun i _ hmi ↦ (show i = -1 by have := h0 _ hmi; omega) ▸ hno.1)
        (fun i _ hmi ↦ by
          rw [show i = -2 by have := h0 _ hmi; omega]; rw [hno.1, hno.2] at h_c2_m2
          linear_combination h_c2_m2 / 2)
      exact hc₃.not_split ({0} : Set ℤ) ⟨0, rfl⟩ ⟨1, by simp⟩
        ⟨closed_of_small hc₃.lie {0}
           (fun i hi _ ↦ by rw [Set.mem_singleton_iff.mp hi, h_cm2_0, hout.1, hout.2]; ring)
           (fun i hi _ ↦ by rw [Set.mem_singleton_iff.mp hi]; exact hout.2)
           (fun i hi _ ↦ by rw [Set.mem_singleton_iff.mp hi]; exact hout.1)
           (fun i hi _ ↦ by rw [Set.mem_singleton_iff.mp hi, h_c2_0, hout.1, hout.2]; ring),
         fun m i hi hmi ↦ hcl2 m i hi (by simpa using hmi)⟩
    apply MatchesStandard.of_dual
    let wd : ℤ → ℂ := fun i ↦ if i = 0 then 1 else (i : ℂ)⁻¹
    have hwd : ∀ i, wd i ≠ 0 := fun i ↦ by
      dsimp [wd]; split_ifs with h
      · exact one_ne_zero
      · exact inv_ne_zero (Int.cast_ne_zero.mpr h)
    apply MatchesStandard.of_rescale hwd
    have hc_dual : IsIndecWittCoeffs 0 (fun m i ↦ -c₃ m (-m - i)) := by simpa using hc₃.dual
    refine classify_two_roots_eq_one_out (hc_dual.rescale hwd) (fun i ↦ by
        rw [rescaleCoeff_prod hwd]; have h := hd₃ (-i - 1)
        rw [neg_neg, show -1 - i = -i - 1 by omega, show 1 - (i + 1) = -i - 1 + 1 by omega,
          neg_mul_neg, h]; push_cast; ring)
      (fun m hm i hi hmi ↦ by
        simp only [rescaleCoeff_def, wd, hi, hmi, ↓reduceIte]
        rw [hstd₃ m hm (-m - i) (by omega) (by omega)]
        field_simp [Int.cast_ne_zero.mpr hi, Int.cast_ne_zero.mpr hmi]; push_cast; ring)
      (hin_ne.elim (fun h ↦ Or.inl (by simp [rescaleCoeff_def, wd, h]))
        (fun h ↦ Or.inr (by simp [rescaleCoeff_def, wd, h])))

private lemma classify_wittCoeffs {lam : ℂ} {c : ℤ → ℤ → ℂ} (hc : IsIndecWittCoeffs lam c) :
    MatchesStandard c := by
  obtain ⟨β, hd⟩ := sl2_product hc
  have hroot : ∀ {k : ℤ}, β = -(lam + (k : ℂ)) ∨ β = lam + (k : ℂ) + 1 → MatchesStandard c := by
    intro k hbeta; apply MatchesStandard.of_shift k
    let c' := fun m i ↦ c m (i + k); let lam' := lam + (k : ℂ)
    have hc' : IsIndecWittCoeffs lam' c' := hc.shift k
    have hd' : ∀ i : ℤ, c' 1 i * c' (-1) (i + 1) = (i : ℂ) * ((i : ℂ) + 2 * lam' + 1) := fun i ↦ by
      dsimp [c', lam']; rw [show i + 1 + k = i + k + 1 by omega, hd (i + k)]
      rcases hbeta with rfl | rfl <;> (push_cast; ring)
    by_cases hr2 : ∃ m : ℤ, 2 * lam' + (m : ℂ) = 0
    · rcases hr2 with ⟨m, hm⟩; let p : ℤ := m - 1
      have hlam'_eq : lam' = -((p : ℂ) + 1) / 2 := by
        dsimp [p]; push_cast; linear_combination hm / 2
      have hdp : ∀ i : ℤ, c' 1 i * c' (-1) (i + 1) = (i : ℂ) * ((i : ℂ) - (p : ℂ)) := fun i ↦ by
        rw [hd' i, hlam'_eq]; ring
      have hp_pos : ∀ {q : ℤ} {c₀ : ℤ → ℤ → ℂ}, 1 ≤ q → IsIndecWittCoeffs (-((q : ℂ) + 1) / 2) c₀ →
          (∀ i : ℤ, c₀ 1 i * c₀ (-1) (i + 1) = (i : ℂ) * ((i : ℂ) - (q : ℂ))) →
          MatchesStandard c₀ := fun {q c₀} hq hc₀ hd₀ ↦ by
        by_cases hq1 : q = 1
        · subst hq1; apply MatchesStandard.of_shift 1
          exact classify_two_roots_eq_one (show IsIndecWittCoeffs 0 (fun m i ↦ c₀ m (i + 1)) by
              have := hc₀.shift 1
              rwa [show -(((1 : ℤ) : ℂ) + 1) / 2 + ((1 : ℤ) : ℂ) = 0 by norm_num] at this)
            (fun i ↦ by
              have h := hd₀ (i + 1); rw [show i + 1 + 1 = (i + 1) + 1 by omega, h]; push_cast; ring)
        · exact classify_two_roots_ge_two q (by omega) hc₀ hd₀
      by_cases hp0 : p = 0
      · rw [show lam' = -1 / 2 by rw [hlam'_eq, hp0]; norm_num] at hc'
        exact classify_double_root hc' (fun i ↦ by simpa [hp0] using hdp i)
      · by_cases hpos : 0 < p
        · rw [hlam'_eq] at hc'; exact hp_pos (by omega) hc' hdp
        · apply MatchesStandard.of_shift p
          exact hp_pos (q := -p) (by omega)
            (show IsIndecWittCoeffs (-(((-p : ℤ) : ℂ) + 1) / 2) (fun m i ↦ c' m (i + p)) by
              have := hc'.shift p
              rwa [show lam' + (p : ℂ) = -(((-p : ℤ) : ℂ) + 1) / 2 by
                rw [hlam'_eq]; push_cast; ring] at this)
            (fun i ↦ by
              have h := hdp (i + p); rw [show i + 1 + p = i + p + 1 by omega, h]; push_cast; ring)
    · push Not at hr2; exact classify_one_int_root hc' hd' hr2
  by_cases hr1 : ∃ k : ℤ, lam + (k : ℂ) + β = 0
  · rcases hr1 with ⟨k, hk⟩; exact hroot (k := k) (Or.inl (by linear_combination hk))
  · by_cases hr2 : ∃ k : ℤ, lam + (k : ℂ) + 1 - β = 0
    · rcases hr2 with ⟨k, hk⟩; exact hroot (k := k) (Or.inr (by linear_combination -hk))
    · push Not at hr1 hr2; exact classify_no_int_roots hc hd hr1 hr2

end ClassificationCases

section MainTheorem

private def lieEquivOfBasis {V M : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (WittAlgebra ℂ) V] [LieModule ℂ (WittAlgebra ℂ) V]
    [AddCommGroup M] [Module ℂ M] [LieRingModule (WittAlgebra ℂ) M] [LieModule ℂ (WittAlgebra ℂ) M]
    (B : Module.Basis ℤ ℂ V) (BM : Module.Basis ℤ ℂ M)
    {c cM : ℤ → ℤ → ℂ} (k : ℤ) (u : ℤ → ℂ) (hu : ∀ i, u i ≠ 0)
    (hV : ∀ m i : ℤ, ⁅(W m : WittAlgebra ℂ), B i⁆ = c m i • B (m + i))
    (hM : ∀ m i : ℤ, ⁅(W m : WittAlgebra ℂ), BM i⁆ = cM m i • BM (m + i))
    (hmatch : ∀ m i : ℤ, rescaleCoeff u (fun m j ↦ c m (j + k)) m i = cM m i) :
    V ≃ₗ⁅ℂ, WittAlgebra ℂ⁆ M := by
  let B' : Module.Basis ℤ ℂ V :=
    (B.reindex (Equiv.addRight k).symm).unitsSMul (fun i ↦ Units.mk0 (u i) (hu i))
  have hB' : ∀ i : ℤ, B' i = u i • B (i + k) := fun i ↦ by
    simp [B', Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]
  let f : V ≃ₗ[ℂ] M := B'.equiv BM (Equiv.refl ℤ)
  have hfB' : ∀ i : ℤ, f (B' i) = BM i := fun i ↦ by simp [f]
  refine { f with map_lie' := fun {x v} ↦ ?_ }
  change f ⁅x, v⁆ = ⁅x, f v⁆
  rw [witt_eq_sum_W x, ← B'.linearCombination_repr v, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, sum_lie, lie_sum, map_sum, smul_lie, lie_smul, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_)
  rw [hfB' i, hM m i, hB' i, lie_smul, hV m (i + k), smul_smul, ← hmatch m i]
  have hrew : (u i * c m (i + k)) • B (m + (i + k)) =
      rescaleCoeff u (fun m j ↦ c m (j + k)) m i • B' (m + i) := by
    rw [hB' (m + i), smul_smul, show m + i + k = m + (i + k) by omega, rescaleCoeff_def]
    congr 1; field_simp [hu (m + i)]
  rw [hrew, map_smul, hfB' (m + i)]

/-- Kaplansky–Santharoubane classification of indecomposable weight representations of the complex
Witt algebra with one-dimensional weight spaces along a single coset `lam + ℤ` (Theorem 3.1 of the
source paper, citing Kaplansky–Santharoubane 1985). -/
theorem witt_indecomposable_weight_rep_classification
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (WittAlgebra ℂ) V] [LieModule ℂ (WittAlgebra ℂ) V]
    (lam : ℂ) (hind : IsIndecomposableLieModule ℂ (WittAlgebra ℂ) V)
    (hspan : ⨆ i : ℤ, wittWeightSpace ℂ V (lam + (i : ℂ)) = ⊤)
    (hdim : ∀ i : ℤ, Module.finrank ℂ (wittWeightSpace ℂ V (lam + (i : ℂ))) = 1) :
    (∃ α : ℂ, Nonempty (V ≃ₗ⁅ℂ, WittAlgebra ℂ⁆ WittVAlpha ℂ α)) ∨
    (∃ β : ℂ, Nonempty (V ≃ₗ⁅ℂ, WittAlgebra ℂ⁆ WittVBeta ℂ β)) ∨
    (∃ α β : ℂ, 0 ≤ α.re ∧ α.re < 1 ∧
      Nonempty (V ≃ₗ⁅ℂ, WittAlgebra ℂ⁆ WittVAlphaBeta ℂ α β)) := by
  classical
  have hex : ∀ i : ℤ, ∃ v : V, v ∈ wittWeightSpace ℂ V (lam + (i : ℂ)) ∧ v ≠ 0 ∧
      ∀ w ∈ wittWeightSpace ℂ V (lam + (i : ℂ)), ∃ a : ℂ, a • v = w := fun i ↦ by
    obtain ⟨⟨v, hv⟩, hv0, hsp⟩ := finrank_eq_one_iff'.mp (hdim i)
    exact ⟨v, hv, fun h0 ↦ hv0 (Subtype.ext h0), fun w hw ↦
      let ⟨a, ha⟩ := hsp ⟨w, hw⟩; ⟨a, congrArg Subtype.val ha⟩⟩
  let e : ℤ → V := fun i ↦ (hex i).choose
  have he_mem : ∀ i : ℤ, e i ∈ wittWeightSpace ℂ V (lam + (i : ℂ)) :=
    fun i ↦ (hex i).choose_spec.1
  have he_ne : ∀ i : ℤ, e i ≠ 0 := fun i ↦ (hex i).choose_spec.2.1
  have he_span : ∀ i : ℤ, ∀ w ∈ wittWeightSpace ℂ V (lam + (i : ℂ)), ∃ a : ℂ, a • e i = w :=
    fun i ↦ (hex i).choose_spec.2.2
  have hli : LinearIndependent ℂ e :=
    ((Module.End.eigenspaces_iSupIndep (LieModule.toEnd ℂ (WittAlgebra ℂ) V (W 0))).comp
      (fun i j h ↦ Int.cast_injective (add_left_cancel h))).linearIndependent _
      (fun i ↦ by
        dsimp only [Function.comp_apply]; rw [← wittWeightSpace_def]; exact he_mem i) he_ne
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    rw [← hspan, iSup_le_iff]; intro i v hv
    obtain ⟨a, rfl⟩ := he_span i v hv; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B : Module.Basis ℤ ℂ V := Module.Basis.mk hli hsp
  have hB : ∀ i : ℤ, B i = e i := fun i ↦ Module.Basis.mk_apply hli hsp i
  have hact_mem : ∀ m i : ℤ, ⁅(W m : WittAlgebra ℂ), e i⁆ ∈
      wittWeightSpace ℂ V (lam + ((m + i : ℤ) : ℂ)) := fun m i ↦ by
    rw [mem_wittWeightSpace_iff, leibniz_lie, wittBracket_W, sub_zero, zero_add,
      mem_wittWeightSpace_iff.mp (he_mem i), smul_lie, lie_smul, ← add_smul]
    congr 1; push_cast; ring
  let c : ℤ → ℤ → ℂ := fun m i ↦ (he_span (m + i) _ (hact_mem m i)).choose
  have hc_act : ∀ m i : ℤ, ⁅(W m : WittAlgebra ℂ), e i⁆ = c m i • e (m + i) :=
    fun m i ↦ (he_span (m + i) _ (hact_mem m i)).choose_spec.symm
  have hB_act : ∀ m i : ℤ, ⁅(W m : WittAlgebra ℂ), B i⁆ = c m i • B (m + i) := fun m i ↦ by
    rw [hB i, hB (m + i), hc_act m i]
  have hc : IsIndecWittCoeffs lam c :=
    { c0 := fun i ↦ smul_left_injective ℂ (he_ne i) <| by
        dsimp only; have h1 := hc_act 0 i; rw [zero_add] at h1
        rw [← h1, mem_wittWeightSpace_iff.mp (he_mem i)]
      lie := fun m n i ↦ smul_left_injective ℂ (he_ne (m + n + i)) <| by
        dsimp only; have h := leibniz_lie (W m : WittAlgebra ℂ) (W n : WittAlgebra ℂ) (e i)
        rw [wittBracket_W, smul_lie, hc_act n i, hc_act m i, hc_act (m + n) i,
          lie_smul, lie_smul, hc_act m (n + i), hc_act n (m + i), smul_smul, smul_smul, smul_smul,
          show m + (n + i) = m + n + i by omega, show n + (m + i) = m + n + i by omega] at h
        rw [sub_smul, sub_eq_iff_eq_add.mpr h]
      not_split := fun S hS hSc ⟨h1, h2⟩ ↦ by
        let mkSub : ∀ T : Set ℤ, (∀ m i : ℤ, i ∈ T → m + i ∉ T → c m i = 0) →
            LieSubmodule ℂ (WittAlgebra ℂ) V := fun T hT ↦
          { Submodule.span ℂ (e '' T) with
            lie_mem := fun {x v} hv ↦ by
              rw [witt_eq_sum_W x, Finsupp.sum, sum_lie]
              refine Submodule.sum_mem _ fun m _ ↦ by
                rw [smul_lie]; refine Submodule.smul_mem _ _ ?_
                refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
                  (fun u w _ _ hu hw ↦ by rw [lie_add]; exact Submodule.add_mem _ hu hw)
                  (fun r u _ hu ↦ by rw [lie_smul]; exact Submodule.smul_mem _ _ hu) hv
                rcases hu with ⟨i, hi, rfl⟩; rw [hc_act m i]
                by_cases hmi : m + i ∈ T
                · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + i, hmi, rfl⟩)
                · rw [hT m i hi hmi, zero_smul]; exact Submodule.zero_mem _ }
        let S₁ := mkSub S h1; let S₂ := mkSub Sᶜ (fun m i hi hmi ↦ h2 m i hi (by simpa using hmi))
        have hsup : S₁ ⊔ S₂ = ⊤ := eq_top_iff.mpr fun v _ ↦
          Submodule.span_induction (fun u ⟨i, hi⟩ ↦ hi ▸ if h : i ∈ S then
              LieSubmodule.mem_sup_left (Submodule.subset_span ⟨i, h, rfl⟩)
            else LieSubmodule.mem_sup_right (Submodule.subset_span ⟨i, h, rfl⟩))
            (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
            (fun r _ _ ↦ Submodule.smul_mem _ r) (hsp trivial : v ∈ _)
        have hcoord : ∀ (T : Set ℤ) (v : V), v ∈ Submodule.span ℂ (e '' T) →
            ∀ i ∉ T, B.repr v i = 0 := fun T v hv i hi ↦
          Submodule.span_induction (fun u ⟨j, hj, hu⟩ ↦ by
              rw [← hu, ← hB j, B.repr_self, Finsupp.single_eq_of_ne (by rintro rfl; exact hi hj)])
            (by simp) (fun _ _ _ _ hu hw ↦ by simp [hu, hw]) (fun _ _ _ hu ↦ by simp [hu]) hv
        have hinf : S₁ ⊓ S₂ = ⊥ := eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦
          B.repr.injective (Finsupp.ext fun i ↦ by
            simp only [map_zero, Finsupp.zero_apply]
            exact if hi : i ∈ S then hcoord Sᶜ v hv2 i (by simpa using hi)
              else hcoord S v hv1 i hi)
        rw [isIndecomposableLieModule_iff] at hind
        rcases hind S₁ S₂ hsup hinf with hbot | hbot
        · obtain ⟨i, hi⟩ := hS
          have hmem : e i ∈ S₁ := Submodule.subset_span ⟨i, hi, rfl⟩
          rw [hbot] at hmem
          exact he_ne i ((LieSubmodule.mem_bot _).mp hmem)
        · obtain ⟨i, hi⟩ := hSc
          have hmem : e i ∈ S₂ := Submodule.subset_span ⟨i, hi, rfl⟩
          rw [hbot] at hmem
          exact he_ne i ((LieSubmodule.mem_bot _).mp hmem) }
  obtain ⟨k, u, hu, ⟨α, hα⟩ | ⟨β, hβ⟩ | ⟨α, β, hαβ⟩⟩ := classify_wittCoeffs hc
  · exact Or.inl ⟨α, ⟨lieEquivOfBasis B (vAlphaBasis ℂ α) k u hu hB_act
      (fun m i ↦ by simp only [vAlphaBasis_apply, lie_vAlpha]; by_cases hi : i = 0 <;> simp [hi])
      hα⟩⟩
  · exact Or.inr (Or.inl ⟨β, ⟨lieEquivOfBasis B (vBetaBasis ℂ β) k u hu hB_act
      (fun m i ↦ by
        simp only [vBetaBasis_apply, lie_vBeta]; by_cases hmi : m + i = 0 <;> simp [hmi])
      hβ⟩⟩)
  · obtain ⟨α₀, ⟨hre1, hre2⟩, ⟨e₂⟩⟩ := exists_normalized_wittVAlphaBeta_equiv α β
    exact Or.inr (Or.inr ⟨α₀, β, hre1, hre2, ⟨(lieEquivOfBasis B (vAlphaBetaBasis ℂ α β) k u hu
      hB_act (fun m i ↦ by simp [vAlphaBetaBasis_apply, lie_vAlphaBeta]) hαβ).trans e₂⟩⟩)

end MainTheorem

end Papers.arxiv_2607_08389
