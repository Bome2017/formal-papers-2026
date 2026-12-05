module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Reduced Binomial Model, Minimax Equivalence, and Appendix A Dual Formulation

Formalizes the finite minimax theorem (`lemma:existence_of_lfp`), superadditivity and strict
monotonicity of unnormalized minimax risks (`lemma:unnormalized_minimax_risks_strictly_increasing`),
the Appendix A primal/dual convex program (`sec:computation`), and the reduced-model minimax
equivalence, uniqueness, posterior-mean characterization, and admissibility theorem
(`thm:simplified_model_minimax_risk`) from `arXiv:2608.13822`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_13822

/-! ### Finite Minimax Theorem (`lemma:existence_of_lfp`) -/

private lemma finiteQuadRisk_bddAbove' {Θ 𝒳 : Type*} [Finite Θ] [Fintype 𝒳]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (δ : 𝒳 → ℝ) :
    BddAbove (Set.range (ProbabilityTheory.finiteQuadRisk P g δ)) :=
  Set.Finite.bddAbove (Set.finite_range _)

private lemma iSup_finiteQuadRisk_bddBelow' {Θ 𝒳 : Type*} [Finite Θ] [Fintype 𝒳] [Nonempty Θ]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) :
    BddBelow (Set.range fun δ : 𝒳 → ℝ ↦ ⨆ θ : Θ, ProbabilityTheory.finiteQuadRisk P g δ θ) :=
  ⟨0, fun _ ⟨δ, hδ⟩ ↦ hδ ▸ le_ciSup_of_le (finiteQuadRisk_bddAbove' P g δ) (Classical.arbitrary Θ)
    (ProbabilityTheory.finiteQuadRisk_nonneg P g δ _)⟩

/-- **Finite Minimax Theorem** (`lemma:existence_of_lfp`): for finite nonempty `Θ`, finite `𝒳`,
and bounded estimand `g θ ∈ [-1, 1]`, minimax and maximin quadratic risks agree, clamping to
`[-1, 1]` preserves the minimax value, and both a least-favorable prior and a `[-1, 1]`-valued
minimax estimator exist. -/
theorem finite_minimax_lfp {Θ 𝒳 : Type*} [Fintype Θ] [Fintype 𝒳] [Nonempty Θ]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (hg : ∀ θ, g θ ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.finiteQuadMinimaxValue P g =
        ProbabilityTheory.finiteQuadMaximinValue P g ∧
      (⨅ δ : 𝒳 → Set.Icc (-1 : ℝ) 1,
        ⨆ θ : Θ, ProbabilityTheory.finiteQuadRisk P g (fun x ↦ (δ x).1) θ) =
        ProbabilityTheory.finiteQuadMinimaxValue P g ∧
      (∃ πStar : PMF Θ,
        ProbabilityTheory.finiteQuadBayesRisk P g πStar
            (ProbabilityTheory.finiteQuadPosteriorMean P g πStar) =
          ProbabilityTheory.finiteQuadMinimaxValue P g) ∧
      (∃ δStar : 𝒳 → Set.Icc (-1 : ℝ) 1,
        (⨆ θ : Θ, ProbabilityTheory.finiteQuadRisk P g (fun x ↦ (δStar x).1) θ) =
          ProbabilityTheory.finiteQuadMinimaxValue P g) := by
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨δ₀, hδ₀⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator P g
  let δStar : 𝒳 → Set.Icc (-1 : ℝ) 1 := fun x ↦
    ⟨max (-1 : ℝ) (min 1 (δ₀ x)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hδStar_eq :
      (⨆ θ : Θ, ProbabilityTheory.finiteQuadRisk P g (fun x ↦ (δStar x).1) θ) =
        ProbabilityTheory.finiteQuadMinimaxValue P g :=
    le_antisymm
      ((ciSup_le fun θ ↦ (ProbabilityTheory.finiteQuadRisk_clamp_le P hg δ₀ θ).trans
        (le_ciSup (finiteQuadRisk_bddAbove' P g δ₀) θ)).trans_eq hδ₀)
      (by rw [ProbabilityTheory.finiteQuadMinimaxValue_def]
          exact ciInf_le (iSup_finiteQuadRisk_bddBelow' P g) (fun x ↦ (δStar x).1))
  have hbdd_Icc : BddBelow (Set.range fun δ : 𝒳 → Set.Icc (-1 : ℝ) 1 ↦
      ⨆ θ : Θ, ProbabilityTheory.finiteQuadRisk P g (fun x ↦ (δ x).1) θ) :=
    ⟨0, fun _ ⟨δ, hδ⟩ ↦ hδ ▸ le_ciSup_of_le (finiteQuadRisk_bddAbove' P g _)
      (Classical.arbitrary Θ) (ProbabilityTheory.finiteQuadRisk_nonneg P g _ _)⟩
  refine ⟨ProbabilityTheory.finiteQuadMinimax_eq_maximin P g,
    le_antisymm ((ciInf_le hbdd_Icc δStar).trans_eq hδStar_eq) (le_ciInf fun δ ↦ by
      rw [ProbabilityTheory.finiteQuadMinimaxValue_def]
      exact ciInf_le (iSup_finiteQuadRisk_bddBelow' P g) (fun x ↦ (δ x).1)),
    ProbabilityTheory.exists_finiteQuadLeastFavorablePrior P g, ⟨δStar, hδStar_eq⟩⟩

/-! ### Superadditivity and Strict Monotonicity
(`lemma:unnormalized_minimax_risks_strictly_increasing`) -/

private lemma unnormReducedRisk_eq_sq_mul {n : ℕ} (hn : n ≠ 0) (f : Fin (n + 1) → ℝ)
    (s : ReducedPoint n) :
    unnormReducedRisk f s = (n : ℝ) ^ 2 * reducedRisk (fun k ↦ f k / n) s := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [unnormReducedRisk_apply, reducedRisk_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [unnormReducedEstimand_apply, reducedEstimand_apply]; field_simp [hnr]

private lemma unnormReducedRisk_mul_eq_sq_mul {n : ℕ} (g : Fin (n + 1) → ℝ)
    (s : ReducedPoint n) :
    unnormReducedRisk (fun k ↦ (n : ℝ) * g k) s = (n : ℝ) ^ 2 * reducedRisk g s := by
  simp only [unnormReducedRisk_apply, reducedRisk_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hn : n = 0
  · subst hn; have h0 : s.p = 0 ∧ s.q = 0 := by have := s.sum_eq; omega
    simp [unnormReducedEstimand_apply, reducedEstimand_apply, h0.1, h0.2]
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [unnormReducedEstimand_apply, reducedEstimand_apply]; field_simp [hnr]

private lemma zero_minimax_of_risk_zero {g : ReducedPoint 0 → ℝ}
    (hg : ∀ s : ReducedPoint 0,
      ProbabilityTheory.finiteQuadRisk (@reducedObsPMF 0) g (fun _ ↦ 0) s = 0) :
    ProbabilityTheory.finiteQuadMinimaxValue (@reducedObsPMF 0) g = 0 := by
  let s₀ : ReducedPoint 0 := ⟨0, 0, 0, rfl⟩
  rw [ProbabilityTheory.finiteQuadMinimaxValue_def]
  refine le_antisymm ?_ (le_ciInf fun f ↦
    (ProbabilityTheory.finiteQuadRisk_nonneg _ _ f s₀).trans
      (le_ciSup (finiteQuadRisk_bddAbove' _ _ f) s₀))
  refine (ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _) (fun _ ↦ 0)).trans_eq ?_
  exact le_antisymm (ciSup_le fun s ↦ (hg s).le)
    ((hg s₀).symm.trans_le (le_ciSup (finiteQuadRisk_bddAbove' _ _ (fun _ ↦ 0)) s₀))

/-- The unnormalized minimax risk satisfies `M_n^* = n^2 ρ_n^*`. -/
theorem unnormalizedMinimaxRisk_eq_sq_mul (n : ℕ) :
    unnormalizedMinimaxRisk n = (n : ℝ) ^ 2 * reducedMinimaxRisk n := by
  by_cases hn : n = 0
  · subst hn
    have h0 : ∀ g : ReducedPoint 0 → ℝ, (∀ s : ReducedPoint 0, s.p = 0 ∧ s.q = 0 →
        ProbabilityTheory.finiteQuadRisk (@reducedObsPMF 0) g (fun _ ↦ 0) s = 0) →
        ProbabilityTheory.finiteQuadMinimaxValue (@reducedObsPMF 0) g = 0 := fun g hg ↦
      zero_minimax_of_risk_zero fun s ↦ hg s (by have := s.sum_eq; omega)
    rw [unnormalizedMinimaxRisk_def, reducedMinimaxRisk_def,
      h0 _ (fun s ⟨hp, hq⟩ ↦ by
        rw [← unnormReducedRisk_def, unnormReducedRisk_apply]; simp [hp, hq]),
      h0 _ (fun s ⟨hp, hq⟩ ↦ by rw [← reducedRisk_def, reducedRisk_apply]; simp [hp, hq])]
    simp
  · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [unnormalizedMinimaxRisk_def, reducedMinimaxRisk_def]
    obtain ⟨g₀, hg₀⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator
      (@reducedObsPMF n) (@reducedEstimand n)
    obtain ⟨f₀, hf₀⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator
      (@reducedObsPMF n) (@unnormReducedEstimand n)
    refine le_antisymm ?_ ?_
    · rw [← hg₀, ProbabilityTheory.finiteQuadMinimaxValue_def]
      refine (ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _) (fun k ↦ (n : ℝ) * g₀ k)).trans
        (ciSup_le fun s ↦ ?_)
      rw [← unnormReducedRisk_def, unnormReducedRisk_mul_eq_sq_mul, reducedRisk_def]
      exact mul_le_mul_of_nonneg_left (le_ciSup (finiteQuadRisk_bddAbove' _ _ g₀) s) hpos.le
    · rw [← hf₀, ProbabilityTheory.finiteQuadMinimaxValue_def]
      refine (mul_le_mul_of_nonneg_left
        (ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _) (fun k ↦ f₀ k / n)) hpos.le).trans ?_
      rw [mul_comm, ← le_div_iff₀ hpos]
      refine ciSup_le fun s ↦ ?_
      rw [le_div_iff₀ hpos, mul_comm, ← reducedRisk_def, ← unnormReducedRisk_eq_sq_mul hn,
        unnormReducedRisk_def]
      exact le_ciSup (finiteQuadRisk_bddAbove' _ _ f₀) s

/-- Strict positivity of the unnormalized minimax risk at `n = 1` (`M_1^* > 0`). -/
theorem unnormalizedMinimaxRisk_one_pos : 0 < unnormalizedMinimaxRisk 1 := by
  let s₁ : ReducedPoint 1 := ⟨1, 0, 0, rfl⟩; let s₀ : ReducedPoint 1 := ⟨0, 0, 1, rfl⟩
  have h16 : (1 / 6 : ℝ) ≤ unnormalizedMinimaxRisk 1 := by
    rw [unnormalizedMinimaxRisk_def, ProbabilityTheory.finiteQuadMinimaxValue_def]
    refine le_ciInf fun f ↦ ?_
    have hr1 : unnormReducedRisk f s₁ = (f 1 - 1) ^ 2 := by
      rw [unnormReducedRisk_apply, Fin.sum_univ_two]; simp [s₁, reducedObsPMF_def]
    have hr0 : unnormReducedRisk f s₀ = (1 / 2 : ℝ) * (f 0) ^ 2 + (1 / 2 : ℝ) * (f 1) ^ 2 := by
      rw [unnormReducedRisk_apply, Fin.sum_univ_two]; simp [s₀, reducedObsPMF_def]
    have hle : ∀ s, unnormReducedRisk f s ≤ ⨆ s', ProbabilityTheory.finiteQuadRisk
        (@reducedObsPMF 1) (@unnormReducedEstimand 1) f s' := fun s ↦ by
      rw [unnormReducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ f) s
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1 - 2 / 3), hr1, hr0, hle s₁, hle s₀]
  linarith

private def addReducedPoint {m l : ℕ} (s₁ : ReducedPoint m) (s₂ : ReducedPoint l) :
    ReducedPoint (m + l) :=
  ⟨s₁.p + s₂.p, s₁.q + s₂.q, s₁.r + s₂.r, by have := s₁.sum_eq; have := s₂.sum_eq; omega⟩

private lemma unnormReducedEstimand_addReducedPoint {m l : ℕ}
    (s₁ : ReducedPoint m) (s₂ : ReducedPoint l) :
    unnormReducedEstimand (addReducedPoint s₁ s₂) =
      unnormReducedEstimand s₁ + unnormReducedEstimand s₂ := by
  simp only [unnormReducedEstimand_apply, addReducedPoint, Nat.cast_add]; ring

private lemma sum_reducedObsPMF_mul_fn {n : ℕ} (s : ReducedPoint n) (ψ : ℕ → ℝ) :
    ∑ k : Fin (n + 1), (reducedObsPMF s k).toReal * ψ k.1 =
      (2 : ℝ) ^ (-(s.r : ℤ)) *
        ∑ j ∈ Finset.range (s.r + 1), (s.r.choose j : ℝ) * ψ (s.p + j) := by
  have hpr : s.p + s.r ≤ n := by have := s.sum_eq; omega
  have h1 : ∀ k : Fin (n + 1), (reducedObsPMF s k).toReal * ψ k.1 =
      if s.p ≤ k.1 ∧ k.1 ≤ s.p + s.r then
        (2 : ℝ) ^ (-(s.r : ℤ)) * (s.r.choose (k.1 - s.p) : ℝ) * ψ k.1
      else 0 := fun k ↦ by
    rw [reducedObsPMF_def, shiftedBinomialPMF_toReal_apply]; split_ifs <;> ring
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    if s.p ≤ k ∧ k ≤ s.p + s.r then
      (2 : ℝ) ^ (-(s.r : ℤ)) * (s.r.choose (k - s.p) : ℝ) * ψ k
    else 0) (n + 1), ← Finset.sum_filter]
  have hfilt : (Finset.range (n + 1)).filter (fun k ↦ s.p ≤ k ∧ k ≤ s.p + s.r) =
      Finset.Icc s.p (s.p + s.r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt, Finset.mul_sum]
  refine (Finset.sum_bij (fun j _ ↦ s.p + j)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - s.p,
      by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega,
      by simp only [Finset.mem_Icc] at hk; omega⟩)
    (fun j _ ↦ by simp only [Nat.add_sub_cancel_left]; ring)).symm

private lemma unnormReducedRisk_eq_sum_range {n : ℕ} (f : Fin (n + 1) → ℝ)
    (s : ReducedPoint n) :
    unnormReducedRisk f s = (2 : ℝ) ^ (-(s.r : ℤ)) *
      ∑ j ∈ Finset.range (s.r + 1), (s.r.choose j : ℝ) *
        (if h : s.p + j < n + 1 then (f ⟨s.p + j, h⟩ - unnormReducedEstimand s) ^ 2 else 0) := by
  rw [unnormReducedRisk_apply]
  let ψ : ℕ → ℝ := fun k ↦
    if h : k < n + 1 then (f ⟨k, h⟩ - unnormReducedEstimand s) ^ 2 else 0
  have h1 : ∀ k : Fin (n + 1), (reducedObsPMF s k).toReal * (f k - unnormReducedEstimand s) ^ 2 =
      (reducedObsPMF s k).toReal * ψ k.1 := fun k ↦ by simp only [ψ, k.isLt, ↓reduceDIte, Fin.eta]
  simp_rw [h1]; exact sum_reducedObsPMF_mul_fn s ψ

private lemma sum_reducedObsPMF_addReducedPoint {m l : ℕ}
    (s₁ : ReducedPoint m) (s₂ : ReducedPoint l) (φ : ℕ → ℝ) :
    ∑ k : Fin (m + l + 1), (reducedObsPMF (addReducedPoint s₁ s₂) k).toReal * φ k.1 =
      ∑ k₁ : Fin (m + 1), ∑ k₂ : Fin (l + 1),
        (reducedObsPMF s₁ k₁).toReal * (reducedObsPMF s₂ k₂).toReal * φ (k₁.1 + k₂.1) := by
  rw [sum_reducedObsPMF_mul_fn (addReducedPoint s₁ s₂) φ]
  have hrhs :
      ∑ k₁ : Fin (m + 1), ∑ k₂ : Fin (l + 1),
          (reducedObsPMF s₁ k₁).toReal * (reducedObsPMF s₂ k₂).toReal * φ (k₁.1 + k₂.1) =
        (2 : ℝ) ^ (-(s₁.r : ℤ)) * (2 : ℝ) ^ (-(s₂.r : ℤ)) *
          ∑ j₁ ∈ Finset.range (s₁.r + 1), ∑ j₂ ∈ Finset.range (s₂.r + 1),
            (s₁.r.choose j₁ : ℝ) * (s₂.r.choose j₂ : ℝ) * φ (s₁.p + s₂.p + (j₁ + j₂)) :=
    calc ∑ k₁ : Fin (m + 1), ∑ k₂ : Fin (l + 1),
          (reducedObsPMF s₁ k₁).toReal * (reducedObsPMF s₂ k₂).toReal * φ (k₁.1 + k₂.1)
        = ∑ k₁ : Fin (m + 1), (2 : ℝ) ^ (-(s₂.r : ℤ)) * ∑ j₂ ∈ Finset.range (s₂.r + 1),
            (s₂.r.choose j₂ : ℝ) * ((reducedObsPMF s₁ k₁).toReal * φ (k₁.1 + (s₂.p + j₂))) :=
          Finset.sum_congr rfl fun k₁ _ ↦ by
            calc ∑ k₂ : Fin (l + 1), (reducedObsPMF s₁ k₁).toReal * (reducedObsPMF s₂ k₂).toReal *
                  φ (k₁.1 + k₂.1)
                = (reducedObsPMF s₁ k₁).toReal * ∑ k₂ : Fin (l + 1),
                    (reducedObsPMF s₂ k₂).toReal * φ (k₁.1 + k₂.1) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = _ := by
                  rw [sum_reducedObsPMF_mul_fn s₂ (fun x ↦ φ (k₁.1 + x)), ← mul_assoc,
                    mul_comm ((reducedObsPMF s₁ k₁).toReal), mul_assoc, Finset.mul_sum]
                  exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = (2 : ℝ) ^ (-(s₂.r : ℤ)) * ∑ j₂ ∈ Finset.range (s₂.r + 1), (s₂.r.choose j₂ : ℝ) *
            ((2 : ℝ) ^ (-(s₁.r : ℤ)) * ∑ j₁ ∈ Finset.range (s₁.r + 1),
              (s₁.r.choose j₁ : ℝ) * φ (s₁.p + j₁ + (s₂.p + j₂))) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg (_ * ·) (Finset.sum_congr rfl fun j₂ _ ↦ ?_)
          rw [← Finset.mul_sum, sum_reducedObsPMF_mul_fn s₁ (fun x ↦ φ (x + (s₂.p + j₂)))]
      _ = _ := by
          have hpull : ∀ j₂ ∈ Finset.range (s₂.r + 1), (s₂.r.choose j₂ : ℝ) *
                ((2 : ℝ) ^ (-(s₁.r : ℤ)) * ∑ j₁ ∈ Finset.range (s₁.r + 1),
                  (s₁.r.choose j₁ : ℝ) * φ (s₁.p + j₁ + (s₂.p + j₂))) =
              (2 : ℝ) ^ (-(s₁.r : ℤ)) * ∑ j₁ ∈ Finset.range (s₁.r + 1),
                (s₁.r.choose j₁ : ℝ) * (s₂.r.choose j₂ : ℝ) *
                  φ (s₁.p + s₂.p + (j₁ + j₂)) := fun j₂ _ ↦ by
            rw [← mul_assoc, mul_comm (s₂.r.choose j₂ : ℝ), mul_assoc, Finset.mul_sum]
            refine congrArg (_ * ·) (Finset.sum_congr rfl fun j₁ _ ↦ ?_)
            rw [show s₁.p + j₁ + (s₂.p + j₂) = s₁.p + s₂.p + (j₁ + j₂) by omega]; ring
          rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, ← mul_assoc,
            mul_comm ((2 : ℝ) ^ (-(s₂.r : ℤ))), Finset.sum_comm]
  have hpow : (2 : ℝ) ^ (-((addReducedPoint s₁ s₂).r : ℤ)) =
      (2 : ℝ) ^ (-(s₁.r : ℤ)) * (2 : ℝ) ^ (-(s₂.r : ℤ)) := by
    simp only [addReducedPoint, Nat.cast_add, neg_add]; exact zpow_add₀ (by norm_num) _ _
  rw [hrhs, hpow]; congr 1
  let term : ℕ × ℕ → ℝ := fun ij ↦
    (s₁.r.choose ij.1 : ℝ) * (s₂.r.choose ij.2 : ℝ) * φ (s₁.p + s₂.p + (ij.1 + ij.2))
  have h1 : ∑ j ∈ Finset.range ((addReducedPoint s₁ s₂).r + 1),
        ((addReducedPoint s₁ s₂).r.choose j : ℝ) * φ ((addReducedPoint s₁ s₂).p + j) =
      ∑ j ∈ Finset.range (s₁.r + s₂.r + 1), ∑ ij ∈ Finset.antidiagonal j, term ij := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((s₁.r + s₂.r).choose j : ℝ) * φ (s₁.p + s₂.p + j) = _
    rw [Nat.add_choose_eq s₁.r s₂.r j, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      simp only [term, Nat.cast_mul, Finset.mem_antidiagonal.mp hij]
  rw [h1, ← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (s₁.r + 1) ×ˢ Finset.range (s₂.r + 1))
    (t := Finset.range (s₁.r + s₂.r + 1)) (g := fun ij : ℕ × ℕ ↦ ij.1 + ij.2)
    (fun ij hij ↦ by simp only [Finset.mem_product, Finset.mem_range] at hij ⊢; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_subset
    (fun ij hij ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2)
    fun ij hij hnot ↦ ?_).symm
  rw [Finset.mem_antidiagonal] at hij
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
  by_cases h1lt : ij.1 < s₁.r + 1
  · simp [term, Nat.choose_eq_zero_of_lt (show s₂.r < ij.2 by
      have : ¬ ij.2 < s₂.r + 1 := fun hlt ↦ hnot ⟨h1lt, hlt⟩ hij; omega)]
  · simp [term, Nat.choose_eq_zero_of_lt (by omega : s₁.r < ij.1)]

private lemma posteriorMean_cross_term_eq_zero' {Θ 𝒳 : Type*} [Fintype Θ]
    (P : Θ → PMF 𝒳) (g : Θ → ℝ) (π : PMF Θ) (x : 𝒳) :
    ∑ θ : Θ, (π θ).toReal * (P θ x).toReal *
      (ProbabilityTheory.finiteQuadPosteriorMean P g π x - g θ) = 0 := by
  by_cases hx : 0 < ProbabilityTheory.finiteQuadMarginal P π x
  · have hμ : ProbabilityTheory.finiteQuadPosteriorMean P g π x *
        ProbabilityTheory.finiteQuadMarginal P π x =
        ∑ θ : Θ, (π θ).toReal * (P θ x).toReal * g θ := by
      rw [ProbabilityTheory.finiteQuadPosteriorMean_of_pos P g π hx, div_mul_cancel₀ _ hx.ne']
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← ProbabilityTheory.finiteQuadMarginal_apply]
    rw [mul_comm _ (ProbabilityTheory.finiteQuadPosteriorMean P g π x), hμ, sub_self]
  · have hle : ∑ θ : Θ, (π θ).toReal * (P θ x).toReal ≤ 0 := by
      rw [← ProbabilityTheory.finiteQuadMarginal_apply]; exact not_lt.mp hx
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
      (le_antisymm hle (by
        rw [← ProbabilityTheory.finiteQuadMarginal_apply]
        exact ProbabilityTheory.finiteQuadMarginal_nonneg P π x))
    exact Finset.sum_eq_zero fun θ hθ ↦ by rw [h0 θ hθ, zero_mul]

private lemma sum_reduced_joint_marginal {m : ℕ} (π : PMF (ReducedPoint m)) :
    ∑ k : Fin (m + 1), ∑ s : ReducedPoint m, (π s).toReal * (reducedObsPMF s k).toReal = 1 := by
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact PMF.sum_toReal_eq_one π

private lemma sum_prod_factor_left {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (A : α → γ → ℝ) (B : β → δ → ℝ) (G : α → γ → ℝ) :
    ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, A a c * B b d * G a c =
      (∑ d : δ, ∑ b : β, B b d) * ∑ c : γ, ∑ a : α, A a c * G a c := by
  have h1 : ∀ c d, ∑ a : α, ∑ b : β, A a c * B b d * G a c =
      (∑ b : β, B b d) * ∑ a : α, A a c * G a c := fun c d ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, ← Finset.sum_mul]; rw [← Finset.mul_sum]

private lemma sum_prod_orthog_decomp {α β : Type*} [Fintype α] [Fintype β]
    (w₁ : α → ℝ) (w₂ : β → ℝ) (θ₁ : α → ℝ) (θ₂ : β → ℝ) (F d₁ d₂ : ℝ)
    (hc₁ : ∑ a : α, w₁ a * (d₁ - θ₁ a) = 0)
    (hc₂ : ∑ b : β, w₂ b * (d₂ - θ₂ b) = 0) :
    ∑ a : α, ∑ b : β, w₁ a * w₂ b * (F - (θ₁ a + θ₂ b)) ^ 2 =
      (∑ a : α, ∑ b : β, w₁ a * w₂ b * (F - d₁ - d₂) ^ 2) +
      (∑ a : α, ∑ b : β, w₁ a * w₂ b * (d₁ - θ₁ a) ^ 2) +
      (∑ a : α, ∑ b : β, w₁ a * w₂ b * (d₂ - θ₂ b) ^ 2) := by
  have hexp : ∀ a b, w₁ a * w₂ b * (F - (θ₁ a + θ₂ b)) ^ 2 =
      w₁ a * w₂ b * (F - d₁ - d₂) ^ 2 + w₁ a * w₂ b * (d₁ - θ₁ a) ^ 2 +
        w₁ a * w₂ b * (d₂ - θ₂ b) ^ 2 + 2 * (F - d₁ - d₂) * w₂ b * (w₁ a * (d₁ - θ₁ a)) +
        2 * (F - d₁ - d₂) * w₁ a * (w₂ b * (d₂ - θ₂ b)) +
        2 * (w₁ a * (d₁ - θ₁ a)) * (w₂ b * (d₂ - θ₂ b)) := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [show ∑ a : α, ∑ b : β, 2 * (F - d₁ - d₂) * w₂ b * (w₁ a * (d₁ - θ₁ a)) = 0 from by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun _ _ ↦ by rw [← Finset.mul_sum, hc₁, mul_zero],
    show ∑ a : α, ∑ b : β, 2 * (F - d₁ - d₂) * w₁ a * (w₂ b * (d₂ - θ₂ b)) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by rw [← Finset.mul_sum, hc₂, mul_zero],
    show ∑ a : α, ∑ b : β, 2 * (w₁ a * (d₁ - θ₁ a)) * (w₂ b * (d₂ - θ₂ b)) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by rw [← Finset.mul_sum, hc₂, mul_zero]]
  simp only [add_zero]

/-- Superadditivity of unnormalized minimax risks: `M_m^* + M_l^* ≤ M_{m+l}^*`. -/
theorem unnormalizedMinimaxRisk_superadd (m l : ℕ) :
    unnormalizedMinimaxRisk m + unnormalizedMinimaxRisk l ≤ unnormalizedMinimaxRisk (m + l) := by
  obtain ⟨π₁, hπ₁⟩ := ProbabilityTheory.exists_finiteQuadLeastFavorablePrior
    (@reducedObsPMF m) (@unnormReducedEstimand m)
  obtain ⟨π₂, hπ₂⟩ := ProbabilityTheory.exists_finiteQuadLeastFavorablePrior
    (@reducedObsPMF l) (@unnormReducedEstimand l)
  obtain ⟨fStar, hfStar⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator
    (@reducedObsPMF (m + l)) (@unnormReducedEstimand (m + l))
  rw [← unnormalizedMinimaxRisk_def] at hπ₁ hπ₂ hfStar
  let δ₁ := ProbabilityTheory.finiteQuadPosteriorMean
    (@reducedObsPMF m) (@unnormReducedEstimand m) π₁
  let δ₂ := ProbabilityTheory.finiteQuadPosteriorMean
    (@reducedObsPMF l) (@unnormReducedEstimand l) π₂
  have hupper :
      ∑ s₁ : ReducedPoint m, ∑ s₂ : ReducedPoint l,
          (π₁ s₁).toReal * (π₂ s₂).toReal * unnormReducedRisk fStar (addReducedPoint s₁ s₂) ≤
        unnormalizedMinimaxRisk (m + l) :=
    calc _ ≤ ∑ s₁ : ReducedPoint m, ∑ s₂ : ReducedPoint l,
          (π₁ s₁).toReal * (π₂ s₂).toReal * unnormalizedMinimaxRisk (m + l) :=
        Finset.sum_le_sum fun s₁ _ ↦ Finset.sum_le_sum fun s₂ _ ↦ mul_le_mul_of_nonneg_left (by
          rw [← hfStar, unnormReducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ _) _)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = _ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        rw [PMF.sum_toReal_eq_one, one_mul]
  let w₁ (s₁ : ReducedPoint m) (k₁ : Fin (m + 1)) :=
    (π₁ s₁).toReal * (reducedObsPMF s₁ k₁).toReal
  let w₂ (s₂ : ReducedPoint l) (k₂ : Fin (l + 1)) :=
    (π₂ s₂).toReal * (reducedObsPMF s₂ k₂).toReal
  let term (s₁ : ReducedPoint m) (s₂ : ReducedPoint l) (k₁ : Fin (m + 1)) (k₂ : Fin (l + 1)) :=
    w₁ s₁ k₁ * w₂ s₂ k₂ * (fStar ⟨k₁.1 + k₂.1, by omega⟩ -
      (unnormReducedEstimand s₁ + unnormReducedEstimand s₂)) ^ 2
  have hterm : ∀ s₁ s₂,
      (π₁ s₁).toReal * (π₂ s₂).toReal * unnormReducedRisk fStar (addReducedPoint s₁ s₂) =
        ∑ k₁ : Fin (m + 1), ∑ k₂ : Fin (l + 1), term s₁ s₂ k₁ k₂ := fun s₁ s₂ ↦ by
    let φ : ℕ → ℝ := fun k ↦ if hk : k < m + l + 1 then
      (fStar ⟨k, hk⟩ - (unnormReducedEstimand s₁ + unnormReducedEstimand s₂)) ^ 2 else 0
    rw [unnormReducedRisk_apply]
    have hL : ∑ k : Fin (m + l + 1), (reducedObsPMF (addReducedPoint s₁ s₂) k).toReal *
          (fStar k - unnormReducedEstimand (addReducedPoint s₁ s₂)) ^ 2 =
        ∑ k : Fin (m + l + 1), (reducedObsPMF (addReducedPoint s₁ s₂) k).toReal * φ k.1 :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [φ, k.isLt, ↓reduceDIte, Fin.eta, unnormReducedEstimand_addReducedPoint]
    rw [hL, sum_reducedObsPMF_addReducedPoint s₁ s₂ φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by
      simp only [φ, show k₁.1 + k₂.1 < m + l + 1 by omega, ↓reduceDIte, term, w₁, w₂]; ring
  have hconv :
      ∑ s₁ : ReducedPoint m, ∑ s₂ : ReducedPoint l,
          (π₁ s₁).toReal * (π₂ s₂).toReal * unnormReducedRisk fStar (addReducedPoint s₁ s₂) =
        ∑ k₁ : Fin (m + 1), ∑ k₂ : Fin (l + 1),
          ∑ s₁ : ReducedPoint m, ∑ s₂ : ReducedPoint l, term s₁ s₂ k₁ k₂ := by
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  have hdecomp := fun (k₁ : Fin (m + 1)) (k₂ : Fin (l + 1)) ↦
    sum_prod_orthog_decomp (fun s₁ ↦ w₁ s₁ k₁) (fun s₂ ↦ w₂ s₂ k₂)
      (@unnormReducedEstimand m) (@unnormReducedEstimand l)
      (fStar ⟨k₁.1 + k₂.1, by omega⟩) (δ₁ k₁) (δ₂ k₂)
      (posteriorMean_cross_term_eq_zero' _ _ π₁ k₁)
      (posteriorMean_cross_term_eq_zero' _ _ π₂ k₂)
  have hm_eq :
      ∑ k₁, ∑ k₂, ∑ s₁, ∑ s₂, w₁ s₁ k₁ * w₂ s₂ k₂ * (δ₁ k₁ - unnormReducedEstimand s₁) ^ 2 =
        unnormalizedMinimaxRisk m := by
    rw [sum_prod_factor_left w₁ w₂ (fun s₁ k₁ ↦ (δ₁ k₁ - unnormReducedEstimand s₁) ^ 2),
      sum_reduced_joint_marginal π₂, one_mul, ← hπ₁,
      ProbabilityTheory.finiteQuadBayesRisk_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w₁, δ₁]; ring
  have hl_eq :
      ∑ k₁, ∑ k₂, ∑ s₁, ∑ s₂, w₁ s₁ k₁ * w₂ s₂ k₂ * (δ₂ k₂ - unnormReducedEstimand s₂) ^ 2 =
        unnormalizedMinimaxRisk l := by
    have hsw : ∑ k₁, ∑ k₂, ∑ s₁, ∑ s₂, w₁ s₁ k₁ * w₂ s₂ k₂ *
          (δ₂ k₂ - unnormReducedEstimand s₂) ^ 2 =
        ∑ k₂, ∑ k₁, ∑ s₂, ∑ s₁, w₂ s₂ k₂ * w₁ s₁ k₁ * (δ₂ k₂ - unnormReducedEstimand s₂) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsw, sum_prod_factor_left w₂ w₁ (fun s₂ k₂ ↦ (δ₂ k₂ - unnormReducedEstimand s₂) ^ 2),
      sum_reduced_joint_marginal π₁, one_mul, ← hπ₂,
      ProbabilityTheory.finiteQuadBayesRisk_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w₂, δ₂]; ring
  have hnonneg : 0 ≤ ∑ k₁, ∑ k₂, ∑ s₁, ∑ s₂,
      w₁ s₁ k₁ * w₂ s₂ k₂ * (fStar ⟨k₁.1 + k₂.1, by omega⟩ - δ₁ k₁ - δ₂ k₂) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (sq_nonneg _)
  exact le_trans (by rw [hconv]; simp_rw [term, hdecomp, Finset.sum_add_distrib]; linarith) hupper

/-- The sequence of unnormalized minimax risks `M_n^*` is strictly increasing in `n`. -/
theorem strictMono_unnormalizedMinimaxRisk : StrictMono unnormalizedMinimaxRisk :=
  strictMono_nat_of_lt_succ fun n ↦
    (lt_add_of_pos_right (unnormalizedMinimaxRisk n) unnormalizedMinimaxRisk_one_pos).trans_le
      (unnormalizedMinimaxRisk_superadd n 1)

/-! ### Appendix A Dual Formulation & Epigraph (`sec:computation`) -/

private lemma reducedEstimand_mem_Icc {n : ℕ} (s : ReducedPoint n) :
    reducedEstimand s ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [reducedEstimand_apply, Set.mem_Icc]
  by_cases hn : n = 0
  · subst hn; have h0 : s.p = 0 ∧ s.q = 0 := by have := s.sum_eq; omega
    simp only [h0.1, h0.2, Nat.cast_zero, sub_self, div_zero]; norm_num
  · have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : (s.p : ℝ) + (s.q : ℝ) ≤ n := by
      have := s.sum_eq; exact_mod_cast (by omega : s.p + s.q ≤ n)
    have hp0 : (0 : ℝ) ≤ s.p := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ s.q := Nat.cast_nonneg _
    rw [le_div_iff₀ hnp, div_le_iff₀ hnp]; constructor <;> linarith

/-- **Epigraph primal formulation** of Appendix A (`sec:computation`): `ρ_n^*` equals the infimal
`t` admitting a `[-1, 1]`-valued estimator `f` with `R_s(f) ≤ t` for all `s ∈ ℐ_n`. -/
theorem reducedMinimaxRisk_eq_epigraph (n : ℕ) :
    reducedMinimaxRisk n =
      sInf {t : ℝ | ∃ f : Fin (n + 1) → Set.Icc (-1 : ℝ) 1,
        ∀ s : ReducedPoint n, reducedRisk (fun k ↦ (f k).1) s ≤ t} := by
  set S : Set ℝ := {t : ℝ | ∃ f : Fin (n + 1) → Set.Icc (-1 : ℝ) 1,
    ∀ s : ReducedPoint n, reducedRisk (fun k ↦ (f k).1) s ≤ t}
  obtain ⟨_, _, _, ⟨fStar, hfStar⟩⟩ :=
    finite_minimax_lfp (@reducedObsPMF n) (@reducedEstimand n) reducedEstimand_mem_Icc
  rw [← reducedMinimaxRisk_def] at hfStar
  have hS_ne : S.Nonempty := ⟨reducedMinimaxRisk n, fStar, fun s ↦ by
    rw [← hfStar]; simp_rw [reducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ _) s⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ⟨f, hf⟩ ↦ by
    let s₀ : ReducedPoint n := ⟨0, 0, n, by omega⟩
    exact (by rw [reducedRisk_def]; exact ProbabilityTheory.finiteQuadRisk_nonneg _ _ _ s₀ :
      0 ≤ reducedRisk (fun k ↦ (f k).1) s₀).trans (hf s₀)⟩
  refine le_antisymm (le_csInf hS_ne fun t ⟨f, hf⟩ ↦ ?_) (csInf_le hS_bdd ⟨fStar, fun s ↦ by
    rw [← hfStar]; simp_rw [reducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ _) s⟩)
  rw [reducedMinimaxRisk_def, ProbabilityTheory.finiteQuadMinimaxValue_def]
  exact (ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _) (fun k ↦ (f k).1)).trans
    (ciSup_le fun s ↦ by rw [← reducedRisk_def]; exact hf s)

/-- Whenever `a_k(π) = 0`, the weighted numerator `b_k(π)` vanishes as well. -/
theorem dualWeightedSum_eq_zero_of_marginal_eq_zero {n : ℕ} (π : PMF (ReducedPoint n))
    {k : Fin (n + 1)} (hk : dualMarginal π k = 0) : dualWeightedSum π k = 0 := by
  rw [dualMarginal_def, ProbabilityTheory.finiteQuadMarginal_apply] at hk
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hk
  rw [dualWeightedSum_def]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  calc (π s).toReal * reducedEstimand s * (reducedObsPMF s k).toReal
      = (π s).toReal * (reducedObsPMF s k).toReal * reducedEstimand s := by ring
    _ = 0 := by rw [h0 s hs, zero_mul]

private lemma dualWeightedSum_eq_sum {n : ℕ} (π : PMF (ReducedPoint n)) (k : Fin (n + 1)) :
    dualWeightedSum π k =
      ∑ s : ReducedPoint n, (π s).toReal * (reducedObsPMF s k).toReal * reducedEstimand s := by
  rw [dualWeightedSum_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit dual Bayes risk formula `B_n(π) = c(π) - ∑_{a_k(π) > 0} b_k(π)^2 / a_k(π)` equals
the finite quadratic Bayes risk of the posterior mean under `π`. -/
theorem dualBayesRisk_eq_finiteQuadBayesRisk {n : ℕ} (π : PMF (ReducedPoint n)) :
    dualBayesRisk π =
      ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand π
        (ProbabilityTheory.finiteQuadPosteriorMean reducedObsPMF reducedEstimand π) := by
  let μ := ProbabilityTheory.finiteQuadPosteriorMean (@reducedObsPMF n) (@reducedEstimand n) π
  have hrhs : ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand π μ =
      dualSecondMoment π +
        ∑ k : Fin (n + 1), (dualMarginal π k * μ k ^ 2 - 2 * μ k * dualWeightedSum π k) := by
    rw [ProbabilityTheory.finiteQuadBayesRisk_apply]
    have hsplit : ∀ s : ReducedPoint n,
        (π s).toReal * ∑ k : Fin (n + 1),
            (reducedObsPMF s k).toReal * (μ k - reducedEstimand s) ^ 2 =
          (π s).toReal * reducedEstimand s ^ 2 * ∑ k : Fin (n + 1), (reducedObsPMF s k).toReal +
            ∑ k : Fin (n + 1),
              ((π s).toReal * (reducedObsPMF s k).toReal * μ k ^ 2 -
                2 * μ k * ((π s).toReal * reducedEstimand s * (reducedObsPMF s k).toReal)) :=
      fun s ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsplit, PMF.sum_toReal_eq_one, mul_one, Finset.sum_add_distrib, dualSecondMoment_def]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← ProbabilityTheory.finiteQuadMarginal_apply, ← dualMarginal_def, ← dualWeightedSum_def]
  rw [hrhs, dualBayesRisk_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < dualMarginal π k
  · have hμk : μ k = dualWeightedSum π k / dualMarginal π k := by
      dsimp only [μ]
      rw [ProbabilityTheory.finiteQuadPosteriorMean_of_pos _ _ _ (by rwa [← dualMarginal_def]),
        ← dualWeightedSum_eq_sum, ← dualMarginal_def]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hμk]; field_simp [hk.ne']; ring
  · have hm0 : dualMarginal π k = 0 := le_antisymm (not_lt.mp hk)
      (by rw [dualMarginal_def]; exact finiteQuadMarginal_nonneg _ _ _)
    dsimp only [μ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hm0,
      ProbabilityTheory.finiteQuadPosteriorMean_eq_zero_of_nonpos _ _ _
        (by rw [← dualMarginal_def]; exact not_lt.mp hk)]; ring

private lemma perspective_sq_convex {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : a₁ = 0 → b₁ = 0) (hb₂ : a₂ = 0 → b₂ = 0)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    (if 0 < c₁ * a₁ + c₂ * a₂ then (c₁ * b₁ + c₂ * b₂) ^ 2 / (c₁ * a₁ + c₂ * a₂) else 0) ≤
      c₁ * (if 0 < a₁ then b₁ ^ 2 / a₁ else 0) +
        c₂ * (if 0 < a₂ then b₂ ^ 2 / a₂ else 0) := by
  by_cases hc₁0 : c₁ = 0
  · subst hc₁0; rw [show c₂ = 1 by linarith]; simp
  · by_cases hc₂0 : c₂ = 0
    · subst hc₂0; rw [show c₁ = 1 by linarith]; simp
    · have hc₁p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
      have hc₂p : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc₂0)
      by_cases ha₁p : 0 < a₁ <;> by_cases ha₂p : 0 < a₂
      · have hden : 0 < c₁ * a₁ + c₂ * a₂ := by positivity
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hden h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha₁p h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha₂p h), ← sub_nonneg]
        have heq : c₁ * (b₁ ^ 2 / a₁) + c₂ * (b₂ ^ 2 / a₂) -
              (c₁ * b₁ + c₂ * b₂) ^ 2 / (c₁ * a₁ + c₂ * a₂) =
            c₁ * c₂ * (b₁ * a₂ - b₂ * a₁) ^ 2 / (a₁ * a₂ * (c₁ * a₁ + c₂ * a₂)) := by
          field_simp [ha₁p.ne', ha₂p.ne', hden.ne']; ring
        rw [heq]; positivity
      · have ha₂0 : a₂ = 0 := le_antisymm (not_lt.mp ha₂p) ha₂
        rw [ha₂0, hb₂ ha₂0]; simp only [mul_zero, add_zero, lt_irrefl, ↓reduceIte]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mul_pos hc₁p ha₁p) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha₁p h)]
        exact le_of_eq (by field_simp [hc₁p.ne', ha₁p.ne'])
      · have ha₁0 : a₁ = 0 := le_antisymm (not_lt.mp ha₁p) ha₁
        rw [ha₁0, hb₁ ha₁0]; simp only [mul_zero, zero_add, lt_irrefl, ↓reduceIte]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mul_pos hc₂p ha₂p) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha₂p h)]
        exact le_of_eq (by field_simp [hc₂p.ne', ha₂p.ne'])
      · have ha₁0 : a₁ = 0 := le_antisymm (not_lt.mp ha₁p) ha₁
        have ha₂0 : a₂ = 0 := le_antisymm (not_lt.mp ha₂p) ha₂
        rw [ha₁0, ha₂0, hb₁ ha₁0, hb₂ ha₂0]; simp

private lemma lin_comb_weighted_sum {α : Type*} [Fintype α]
    (p₁ p₂ : α → ℝ) (c₁ c₂ : ℝ) (w : α → ℝ) :
    ∑ s : α, (c₁ • p₁ + c₂ • p₂) s * w s =
      c₁ * (∑ s : α, p₁ s * w s) + c₂ * (∑ s : α, p₂ s * w s) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Concavity of the dual objective `B_n(π)` over the probability simplex `Π_n`. -/
theorem concaveOn_dualBayesRisk (n : ℕ) :
    ConcaveOn ℝ {p : ReducedPoint n → ℝ | ProbabilityTheory.IsProbDist p}
      (fun p ↦ (∑ s : ReducedPoint n, p s * reducedEstimand s ^ 2) -
        ∑ k : Fin (n + 1),
          if 0 < ∑ s : ReducedPoint n, p s * (reducedObsPMF s k).toReal then
            (∑ s : ReducedPoint n, p s * reducedEstimand s * (reducedObsPMF s k).toReal) ^ 2 /
              (∑ s : ReducedPoint n, p s * (reducedObsPMF s k).toReal)
          else 0) := by
  have hconv : Convex ℝ {p : ReducedPoint n → ℝ | ProbabilityTheory.IsProbDist p} := by
    intro p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ hsum
    rw [Set.mem_ofPred_eq, ProbabilityTheory.isProbDist_iff] at hp₁ hp₂ ⊢
    refine ⟨fun s ↦ add_nonneg (mul_nonneg hc₁ (hp₁.1 s)) (mul_nonneg hc₂ (hp₂.1 s)), ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp₁.2, hp₂.2, mul_one, hsum]
  refine ⟨hconv, fun p₁ hp₁ p₂ hp₂ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  have hp₁' : ProbabilityTheory.IsProbDist p₁ := hp₁
  have hp₂' : ProbabilityTheory.IsProbDist p₂ := hp₂
  let a (p : ReducedPoint n → ℝ) (k : Fin (n + 1)) :=
    ∑ s : ReducedPoint n, p s * (reducedObsPMF s k).toReal
  let b (p : ReducedPoint n → ℝ) (k : Fin (n + 1)) :=
    ∑ s : ReducedPoint n, p s * reducedEstimand s * (reducedObsPMF s k).toReal
  simp only [smul_eq_mul]
  change c₁ * ((∑ s, p₁ s * reducedEstimand s ^ 2) -
        ∑ k, if 0 < a p₁ k then b p₁ k ^ 2 / a p₁ k else 0) +
      c₂ * ((∑ s, p₂ s * reducedEstimand s ^ 2) -
        ∑ k, if 0 < a p₂ k then b p₂ k ^ 2 / a p₂ k else 0) ≤
    (∑ s, (c₁ • p₁ + c₂ • p₂) s * reducedEstimand s ^ 2) -
      ∑ k, if 0 < a (c₁ • p₁ + c₂ • p₂) k then
        b (c₁ • p₁ + c₂ • p₂) k ^ 2 / a (c₁ • p₁ + c₂ • p₂) k else 0
  have hc_lin := lin_comb_weighted_sum p₁ p₂ c₁ c₂ (fun s ↦ reducedEstimand s ^ 2)
  have hb_lin : ∀ k, b (c₁ • p₁ + c₂ • p₂) k = c₁ * b p₁ k + c₂ * b p₂ k := fun k ↦ by
    simpa only [← mul_assoc] using
      lin_comb_weighted_sum p₁ p₂ c₁ c₂ (fun s ↦ reducedEstimand s * (reducedObsPMF s k).toReal)
  have ha_nn : ∀ {p : ReducedPoint n → ℝ} (hp : ProbabilityTheory.IsProbDist p) k, 0 ≤ a p k :=
    fun hp k ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp.nonneg s) ENNReal.toReal_nonneg
  have hzero : ∀ {p : ReducedPoint n → ℝ} (hp : ProbabilityTheory.IsProbDist p) {k},
      a p k = 0 → b p k = 0 := fun hp k hk ↦ by
    have hk' : dualMarginal hp.toPMF k = 0 := by
      simpa only [dualMarginal_def, ProbabilityTheory.finiteQuadMarginal_apply,
        ProbabilityTheory.IsProbDist.toReal_toPMF_apply] using hk
    simpa only [dualWeightedSum_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply] using
      dualWeightedSum_eq_zero_of_marginal_eq_zero hp.toPMF hk'
  have hsum_persp :
      (∑ k, if 0 < a (c₁ • p₁ + c₂ • p₂) k then
        b (c₁ • p₁ + c₂ • p₂) k ^ 2 / a (c₁ • p₁ + c₂ • p₂) k else 0) ≤
      c₁ * (∑ k, if 0 < a p₁ k then b p₁ k ^ 2 / a p₁ k else 0) +
        c₂ * (∑ k, if 0 < a p₂ k then b p₂ k ^ 2 / a p₂ k else 0) :=
    calc _ ≤ ∑ k, (c₁ * (if 0 < a p₁ k then b p₁ k ^ 2 / a p₁ k else 0) +
          c₂ * (if 0 < a p₂ k then b p₂ k ^ 2 / a p₂ k else 0)) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [show a (c₁ • p₁ + c₂ • p₂) k = c₁ * a p₁ k + c₂ * a p₂ k from
            lin_comb_weighted_sum p₁ p₂ c₁ c₂ _, hb_lin k]
          exact perspective_sq_convex (ha_nn hp₁' k) (ha_nn hp₂' k) (hzero hp₁') (hzero hp₂')
            hc₁ hc₂ hsum
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Dual representation `ρ_n^* = sup_{π ∈ Π_n} B_n(π)`. -/
theorem reducedMinimaxRisk_eq_iSup_dualBayesRisk (n : ℕ) :
    reducedMinimaxRisk n = ⨆ π : PMF (ReducedPoint n), dualBayesRisk π := by
  rw [reducedMinimaxRisk_def,
    ProbabilityTheory.finiteQuadMinimax_eq_maximin (@reducedObsPMF n) (@reducedEstimand n),
    ProbabilityTheory.finiteQuadMaximinValue_def]
  have hpt : ∀ π : PMF (ReducedPoint n),
      (⨅ f : Fin (n + 1) → ℝ,
        ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand π f) =
        dualBayesRisk π := fun π ↦ by
    rw [dualBayesRisk_eq_finiteQuadBayesRisk π]
    exact le_antisymm (ciInf_le ⟨0, fun _ ⟨f, hf⟩ ↦
      hf ▸ ProbabilityTheory.finiteQuadBayesRisk_nonneg _ _ _ _⟩ _)
      (le_ciInf fun f ↦ ProbabilityTheory.finiteQuadBayesRisk_posteriorMean_le _ _ π f)
  simp_rw [hpt]

/-! ### Reduced Model Minimax Equivalence, Uniqueness & Admissibility
(`thm:simplified_model_minimax_risk`) -/

private def countTrue {n : ℕ} (s : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ s i = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private lemma finThree_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private lemma ite_partition {n : ℕ} (Δ : Fin n → Fin 3) :
    let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
    let Q := Finset.univ.filter fun i : Fin n ↦ Δ i = 0
    let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
    Finset.univ = P ∪ Q ∪ R ∧ Disjoint P Q ∧ Disjoint (P ∪ Q) R := by
  refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h2 h0 ↦ by simp [h2] at h0, ?_⟩
  · ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    rcases finThree_cases (Δ i) with h | h | h <;> simp [h]
  · refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rcases hi1 with h2 | h0 <;> simp [hi2] at *

private def iteToReduced {n : ℕ} (Δ : Fin n → Fin 3) : ReducedPoint n where
  p := (Finset.univ.filter fun i : Fin n ↦ Δ i = 2).card
  q := (Finset.univ.filter fun i : Fin n ↦ Δ i = 0).card
  r := (Finset.univ.filter fun i : Fin n ↦ Δ i = 1).card
  sum_eq := by
    obtain ⟨huniv, hPQ, hPQR⟩ := ite_partition Δ
    have hcard : (Finset.univ.filter fun i : Fin n ↦ Δ i = 2).card +
        (Finset.univ.filter fun i : Fin n ↦ Δ i = 0).card +
        (Finset.univ.filter fun i : Fin n ↦ Δ i = 1).card =
        (Finset.univ : Finset (Fin n)).card := by
      conv_rhs => rw [huniv]
      rw [Finset.card_union_of_disjoint hPQR, Finset.card_union_of_disjoint hPQ]
    simpa [Finset.card_fin] using hcard

private lemma iteToReduced_surjective (n : ℕ) : Function.Surjective (@iteToReduced n) := by
  intro t
  let Δ : Fin n → Fin 3 := fun i ↦ if i.1 < t.p then 2 else if i.1 < t.p + t.q then 0 else 1
  have hp : (iteToReduced Δ).p = t.p := by
    change (Finset.univ.filter fun i : Fin n ↦ Δ i = 2).card = t.p
    rw [← Finset.card_range t.p]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ] at hi
      split_ifs at hi with h1 <;> [exact Finset.mem_range.mpr h1; simp at hi; simp at hi]
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨⟨j, by have := t.sum_eq; omega⟩, by simp [Δ, hj], rfl⟩
  have hq : (iteToReduced Δ).q = t.q := by
    change (Finset.univ.filter fun i : Fin n ↦ Δ i = 0).card = t.q
    rw [← Finset.card_range t.q]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - t.p) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ] at hi
      split_ifs at hi with h1 h2 <;> [simp at hi; exact Finset.mem_range.mpr (by omega); simp at hi]
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ] at hi₁ hi₂
      split_ifs at hi₁ with h1₁ <;> split_ifs at hi₂ with h1₂ <;> simp at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨⟨t.p + j, by have := t.sum_eq; omega⟩, ?_, Nat.add_sub_cancel_left t.p j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Δ]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
  exact ⟨Δ, ReducedPoint.ext hp hq (by have := (iteToReduced Δ).sum_eq; have := t.sum_eq; omega)⟩

private lemma iteEstimand_eq_reducedEstimand {n : ℕ} (Δ : Fin n → Fin 3) :
    iteEstimand Δ = reducedEstimand (iteToReduced Δ) := by
  rw [iteEstimand_def, reducedEstimand_apply]; congr 1
  obtain ⟨huniv, hPQ, hPQR⟩ := ite_partition Δ
  let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
  let Q := Finset.univ.filter fun i : Fin n ↦ Δ i = 0
  let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
  have hsumP : ∑ i ∈ P, ((Δ i : ℤ) - 1 : ℝ) = (P.card : ℝ) := by
    simpa using Finset.sum_eq_card_nsmul (s := P) (f := fun i ↦ ((Δ i : ℤ) - 1 : ℝ))
      (b := (1 : ℝ)) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
  have hsumQ : ∑ i ∈ Q, ((Δ i : ℤ) - 1 : ℝ) = -(Q.card : ℝ) := by
    simpa using Finset.sum_eq_card_nsmul (s := Q) (f := fun i ↦ ((Δ i : ℤ) - 1 : ℝ))
      (b := (-1 : ℝ)) fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp
  have hsumR : ∑ i ∈ R, ((Δ i : ℤ) - 1 : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; simp
  conv_lhs => rw [huniv, Finset.sum_union hPQR, Finset.sum_union hPQ, hsumP, hsumQ, hsumR]
  simp only [iteToReduced, P, Q]; ring

private lemma countTrue_good_eq {n : ℕ} (Δ : Fin n → Fin 3) (s : Fin n → Bool)
    (hP : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ Δ i = 2), s i = true)
    (hQ : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ Δ i = 0), s i = false) :
    (countTrue s).1 =
      (Finset.univ.filter fun i : Fin n ↦ Δ i = 2).card +
        ((Finset.univ.filter fun i : Fin n ↦ Δ i = 1).filter fun i ↦ s i = true).card := by
  let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
  let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
  have hpart : Finset.univ.filter (fun i : Fin n ↦ s i = true) =
      P ∪ R.filter (fun i ↦ s i = true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, R]
    refine ⟨fun hsi ↦ ?_, fun h ↦ h.elim (fun h2 ↦ hP i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, h2⟩)) (fun ⟨_, hsi⟩ ↦ hsi)⟩
    rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
    · exact absurd (hQ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)) (by simp [hsi])
    · exact Or.inr ⟨hΔ, hsi⟩
    · exact Or.inl hΔ
  have hdisj : Disjoint P (R.filter fun i ↦ s i = true) :=
    Finset.disjoint_left.mpr fun i hiP hiR ↦ by
      simp only [P, R, Finset.mem_filter, Finset.mem_univ, true_and] at hiP hiR; simp [hiP] at hiR
  dsimp only [countTrue]; rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma sum_filter_countTrue_iteObsPMF {n : ℕ} (Δ : Fin n → Fin 3) (k : Fin (n + 1)) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool ↦ countTrue s = k), iteObsPMF Δ s =
      reducedObsPMF (iteToReduced Δ) k := by
  rw [reducedObsPMF_def, shiftedBinomialPMF_def]
  let P := Finset.univ.filter fun i : Fin n ↦ Δ i = 2
  let Q := Finset.univ.filter fun i : Fin n ↦ Δ i = 0
  let R := Finset.univ.filter fun i : Fin n ↦ Δ i = 1
  let p := P.card; let r := R.card
  let Fib := Finset.univ.filter fun s : Fin n → Bool ↦ countTrue s = k
  let Good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun s ↦ (∀ i ∈ P, s i = true) ∧ (∀ i ∈ Q, s i = false) ∧ countTrue s = k
  have hzero : ∀ s ∈ Fib, s ∉ Good → iteObsPMF Δ s = 0 := by
    intro s hs hng
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, hs, and_true, not_and] at hng
    rw [iteObsPMF_apply]
    by_cases hP : ∀ i ∈ P, s i = true
    · obtain ⟨i, hiQ, hsi⟩ := by have := hng hP; push Not at this; exact this
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [(Finset.mem_filter.mp hiQ).2, Bool.eq_true_of_not_eq_false hsi])
    · push Not at hP; obtain ⟨i, hiP, hsi⟩ := hP
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [(Finset.mem_filter.mp hiP).2, Bool.eq_false_of_not_eq_true hsi])
  have hval : ∀ s ∈ Good, iteObsPMF Δ s = ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    intro s hs; rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hQ, _⟩
    rw [iteObsPMF_apply]
    have hstep : ∀ i : Fin n,
        iteStepPMF (Δ i) (s i) = if Δ i = 1 then (2 : ℝ≥0∞)⁻¹ else 1 := fun i ↦ by
      rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
      · simp [hΔ, hQ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
      · simp [hΔ]
      · simp [hΔ, hP i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
    simp_rw [hstep, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact (ENNReal.inv_pow).symm
  have hsum : ∑ s ∈ Fib, iteObsPMF Δ s = (Good.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    have hsub : Good ⊆ Fib := fun s hs ↦ by
      simp only [Good, Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2.2
    rw [← Finset.sum_subset hsub hzero, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  change (Good.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ r)⁻¹ =
    if p ≤ k.1 ∧ k.1 ≤ p + r then ((2 : ℝ≥0∞) ^ r)⁻¹ * (r.choose (k.1 - p) : ℝ≥0∞) else 0
  by_cases hcond : p ≤ k.1 ∧ k.1 ≤ p + r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_comm]; congr 1; norm_cast
    have hPR : Disjoint P R := Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by simp [h2] at h1
    have hQR : Disjoint Q R := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun s _ ↦ R.filter fun i ↦ s i = true) ?_ ?_ ?_
    · intro s hs; rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hQ, hk⟩
      have hkval := countTrue_good_eq Δ s hP hQ
      change (countTrue s).1 = p + (R.filter fun i ↦ s i = true).card at hkval
      have hkeq : (countTrue s).1 = k.1 := congrArg Fin.val hk
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rcases (Finset.mem_filter.mp hs₁).2 with ⟨hP₁, hQ₁, _⟩
      rcases (Finset.mem_filter.mp hs₂).2 with ⟨hP₂, hQ₂, _⟩
      ext i; rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ
      · rw [hQ₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩),
          hQ₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
      · have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩
        have hiff : s₁ i = true ↔ s₂ i = true := by
          simpa [Finset.mem_filter, hiR] using Finset.ext_iff.mp heq i
        cases hs1i : s₁ i <;> cases hs2i : s₂ i <;> simp_all
      · rw [hP₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩),
          hP₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hΔ⟩)]
    · intro T hT; obtain ⟨hTR, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let s : Fin n → Bool := fun i ↦ decide (i ∈ P ∪ T)
      refine ⟨s, ?_, by
        ext i; simp only [Finset.mem_filter, s, decide_eq_true_eq, Finset.mem_union]
        exact ⟨fun ⟨hiR, h⟩ ↦ h.elim (fun hiP ↦ absurd hiR (Finset.disjoint_left.mp hPR hiP)) id,
          fun hiT ↦ ⟨hTR hiT, Or.inr hiT⟩⟩⟩
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hiP ↦ by simp [s, hiP], fun i hiQ ↦ ?_, ?_⟩
      · have hiNP : i ∉ P := fun hiP ↦ by
          have h2 := (Finset.mem_filter.mp hiP).2
          have h0 := (Finset.mem_filter.mp hiQ).2; simp [h2] at h0
        have hiNT : i ∉ T := fun hiT ↦ Finset.disjoint_left.mp hQR hiQ (hTR hiT)
        simp [s, hiNP, hiNT]
      · ext; dsimp only [countTrue]
        have hset : Finset.univ.filter (fun i : Fin n ↦ s i = true) = P ∪ T := by ext i; simp [s]
        rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hTR hPR),
          hTcard]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      show Good = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
        rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hQ, hk⟩
        have hkval := countTrue_good_eq Δ s hP hQ
        change (countTrue s).1 = p + (R.filter fun i ↦ s i = true).card at hkval
        have hle : (R.filter fun i ↦ s i = true).card ≤ r := Finset.card_filter_le _ _
        rw [congrArg Fin.val hk] at hkval; exact hcond ⟨by omega, by omega⟩]
    simp

private lemma finiteQuadRisk_ite_comp_countTrue {n : ℕ} (f : Fin (n + 1) → ℝ)
    (Δ : Fin n → Fin 3) :
    ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n)
        (fun s ↦ f (countTrue s)) Δ =
      reducedRisk f (iteToReduced Δ) := by
  rw [ProbabilityTheory.finiteQuadRisk_apply, reducedRisk_apply, iteEstimand_eq_reducedEstimand,
    ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → Bool)) countTrue]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : ∑ s ∈ Finset.univ.filter (fun s ↦ countTrue s = k),
        (iteObsPMF Δ s).toReal * (f (countTrue s) - reducedEstimand (iteToReduced Δ)) ^ 2 =
      (∑ s ∈ Finset.univ.filter (fun s ↦ countTrue s = k), (iteObsPMF Δ s).toReal) *
        (f k - reducedEstimand (iteToReduced Δ)) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hfib, ← ENNReal.toReal_sum (fun s _ ↦ (iteObsPMF Δ).apply_ne_top s),
    sum_filter_countTrue_iteObsPMF Δ k]

private lemma exists_perm_of_countTrue_eq {n : ℕ} {s₁ s₂ : Fin n → Bool}
    (h : countTrue s₁ = countTrue s₂) :
    ∃ τ : Equiv.Perm (Fin n), (fun i ↦ s₁ (τ i)) = s₂ := by
  have hcard :
      Fintype.card {i : Fin n // s₁ i = true} = Fintype.card {i : Fin n // s₂ i = true} := by
    simp only [Fintype.card_subtype]; exact congrArg Fin.val h
  have hcard' :
      Fintype.card {i : Fin n // ¬ s₁ i = true} = Fintype.card {i : Fin n // ¬ s₂ i = true} := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin n ↦ s₁ i = true)
    have h2 := Fintype.card_subtype_compl (fun i : Fin n ↦ s₂ i = true); omega
  let eT := Fintype.equivOfCardEq hcard.symm; let eF := Fintype.equivOfCardEq hcard'.symm
  let e₁ := Equiv.sumCompl (fun i : Fin n ↦ s₁ i = true)
  let e₂ := Equiv.sumCompl (fun i : Fin n ↦ s₂ i = true)
  refine ⟨e₂.symm.trans ((Equiv.sumCongr eT eF).trans e₁), funext fun i ↦ ?_⟩
  dsimp only [Equiv.trans_apply]
  by_cases hi : s₂ i = true
  · have hsym : e₂.symm i = Sum.inl ⟨i, hi⟩ := e₂.symm_apply_eq.mpr rfl
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inl]
    simp only [e₁, Equiv.sumCompl_apply_inl]; rw [(eT ⟨i, hi⟩).2, hi]
  · have hsym : e₂.symm i = Sum.inr ⟨i, hi⟩ := e₂.symm_apply_eq.mpr rfl
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inr]
    simp only [e₁, Equiv.sumCompl_apply_inr]
    rw [Bool.eq_false_of_not_eq_true (eF ⟨i, hi⟩).2, Bool.eq_false_of_not_eq_true hi]

private lemma iteObsPMF_comp_perm {n : ℕ} (Δ : Fin n → Fin 3) (σ : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    iteObsPMF Δ (fun i ↦ s (σ⁻¹ i)) = iteObsPMF (fun i ↦ Δ (σ i)) s := by
  simp only [iteObsPMF_apply]; exact Fintype.prod_equiv σ⁻¹ _ _ fun i ↦ by simp

private lemma iteEstimand_comp_perm {n : ℕ} (Δ : Fin n → Fin 3) (σ : Equiv.Perm (Fin n)) :
    iteEstimand (fun i ↦ Δ (σ i)) = iteEstimand Δ := by
  simp only [iteEstimand_apply]; congr 1; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Minimax equivalence between the coordinate-wise intermediate model `r_n^*` and the reduced
binomial model `ρ_n^*` (`thm:simplified_model_minimax_risk`, first equality). -/
theorem intermediateMinimaxRisk_eq_reducedMinimaxRisk (n : ℕ) :
    intermediateMinimaxRisk n = reducedMinimaxRisk n := by
  rw [intermediateMinimaxRisk_def, reducedMinimaxRisk_def]
  simp_rw [ProbabilityTheory.finiteQuadMinimaxValue_def]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun f ↦ (ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _)
      (fun s ↦ f (countTrue s))).trans (ciSup_le fun Δ ↦ ?_)
    rw [finiteQuadRisk_ite_comp_countTrue, reducedRisk_def]
    exact le_ciSup (finiteQuadRisk_bddAbove' (@reducedObsPMF n) (@reducedEstimand n) f) _
  · refine le_ciInf fun δ ↦ ?_
    let N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    let δBar : (Fin n → Bool) → ℝ := fun s ↦ (∑ σ : Equiv.Perm (Fin n), δ (fun i ↦ s (σ i))) / N
    have hinv : ∀ {s₁ s₂ : Fin n → Bool}, countTrue s₁ = countTrue s₂ → δBar s₁ = δBar s₂ := by
      intro s₁ s₂ hcnt; obtain ⟨τ, hτ⟩ := exists_perm_of_countTrue_eq hcnt
      dsimp only [δBar]; congr 1; symm
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦
        congrArg δ (funext fun i ↦ (congrFun hτ (σ i)).symm)
    let sRep : Fin (n + 1) → (Fin n → Bool) := fun k i ↦ decide (i.1 < k.1)
    have hsRep : ∀ k : Fin (n + 1), countTrue (sRep k) = k := fun k ↦ Fin.ext <| by
      dsimp only [countTrue, sRep]
      refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (by simpa using hi)) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
          by simpa using hj, rfl⟩)).trans (Finset.card_range k.1)
    let f : Fin (n + 1) → ℝ := fun k ↦ δBar (sRep k)
    have hjensen : ∀ Δ : Fin n → Fin 3,
        ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) δBar Δ ≤
          ⨆ Δ' : Fin n → Fin 3,
            ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) δ Δ' := by
      intro Δ; rw [ProbabilityTheory.finiteQuadRisk_apply]
      have hsq : ∀ s : Fin n → Bool, (δBar s - iteEstimand Δ) ^ 2 ≤
          (∑ σ : Equiv.Perm (Fin n), (δ (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2) / N :=
        fun s ↦ by
          have hsub : δBar s - iteEstimand Δ =
              (∑ σ : Equiv.Perm (Fin n), (δ (fun i ↦ s (σ i)) - iteEstimand Δ)) / N := by
            simp only [δBar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]; change _ / N - _ = (_ - N * _) / N; field_simp [hN_pos.ne']
          rw [hsub, div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
            (f := fun σ ↦ δ (fun i ↦ s (σ i)) - iteEstimand Δ)
          rw [Finset.card_univ] at hcs; change _ ^ 2 * N ≤ _ * N ^ 2; nlinarith [hcs, hN_pos]
      have hperm : ∀ σ : Equiv.Perm (Fin n), ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal *
            (δ (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2 =
          ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) δ
            (fun i ↦ Δ (σ i)) := fun σ ↦ by
        let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
          ⟨fun s i ↦ s (σ i), fun s i ↦ s (σ⁻¹ i),
            fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
        rw [ProbabilityTheory.finiteQuadRisk_apply]; refine Fintype.sum_equiv e _ _ fun s ↦ ?_
        have h1 : iteObsPMF Δ s = iteObsPMF (fun i ↦ Δ (σ i)) (e s) := by
          conv_lhs => rw [show s = fun i ↦ (e s) (σ⁻¹ i) from funext fun _ ↦ by simp [e]]
          exact iteObsPMF_comp_perm Δ σ (e s)
        rw [h1, iteEstimand_comp_perm]; rfl
      calc ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal * (δBar s - iteEstimand Δ) ^ 2
          ≤ ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal *
              ((∑ σ : Equiv.Perm (Fin n), (δ (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2) / N) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hsq s) ENNReal.toReal_nonneg
        _ = (∑ σ : Equiv.Perm (Fin n), ∑ s : Fin n → Bool,
              (iteObsPMF Δ s).toReal * (δ (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2) / N := by
            simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ (∑ _ : Equiv.Perm (Fin n), ⨆ Δ' : Fin n → Fin 3,
              ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) δ Δ') / N :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ ↦
              (hperm σ).symm ▸ le_ciSup (finiteQuadRisk_bddAbove' _ _ δ) _) hN_pos.le
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change N * _ / N = _; field_simp [hN_pos.ne']
    refine (ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _) f).trans (ciSup_le fun t ↦ ?_)
    obtain ⟨Δ, rfl⟩ := iteToReduced_surjective n t
    rw [← reducedRisk_def, ← finiteQuadRisk_ite_comp_countTrue f Δ,
      show (fun s ↦ f (countTrue s)) = δBar from funext fun s ↦ hinv (hsRep (countTrue s))]
    exact hjensen Δ

private lemma unnormReducedRisk_eq_of_shift {n m : ℕ} (f : Fin (n + 1) → ℝ)
    (f' : Fin (m + 1) → ℝ) (s : ReducedPoint n) (s' : ReducedPoint m) (c : ℝ)
    (hr : s.r = s'.r) (hest : unnormReducedEstimand s = unnormReducedEstimand s' + c)
    (hf : ∀ (j : ℕ), j ≤ s.r → ∀ (h1 : s.p + j < n + 1) (h2 : s'.p + j < m + 1),
      f ⟨s.p + j, h1⟩ = f' ⟨s'.p + j, h2⟩ + c) :
    unnormReducedRisk f s = unnormReducedRisk f' s' := by
  rw [unnormReducedRisk_eq_sum_range, unnormReducedRisk_eq_sum_range, hr]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjr : j ≤ s'.r := by rw [Finset.mem_range] at hj; omega
  have h1 : s.p + j < n + 1 := by have := s.sum_eq; omega
  have h2 : s'.p + j < m + 1 := by have := s'.sum_eq; omega
  refine congrArg (_ * ·) ?_; split_ifs
  rw [hf j (by omega) h1 h2, hest]; ring_nf

private lemma dualMarginal_pos_of_leastFavorable {n : ℕ} (πStar : PMF (ReducedPoint n))
    (hπ : ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand πStar
        (ProbabilityTheory.finiteQuadPosteriorMean reducedObsPMF reducedEstimand πStar) =
      reducedMinimaxRisk n) :
    ∀ k : Fin (n + 1), 0 < dualMarginal πStar k := by
  intro k; by_contra hk
  have hk0 : dualMarginal πStar k = 0 :=
    le_antisymm (not_lt.mp hk) (by rw [dualMarginal_def]; exact finiteQuadMarginal_nonneg _ _ _)
  by_cases hn : n = 0
  · subst hn; obtain rfl : k = 0 := Fin.eq_zero k
    have hobs1 : ∀ s : ReducedPoint 0, (reducedObsPMF s 0).toReal = 1 := fun s ↦ by
      have hs : s.p = 0 ∧ s.r = 0 := by have := s.sum_eq; omega
      simp [reducedObsPMF_def, hs.1, hs.2]
    rw [dualMarginal_def, ProbabilityTheory.finiteQuadMarginal_apply] at hk0
    simp_rw [hobs1, mul_one, PMF.sum_toReal_eq_one] at hk0; norm_num at hk0
  · have hsupp : ∀ s : ReducedPoint n, 0 < (πStar s).toReal →
        k.1 + 1 ≤ s.p ∨ s.p + s.r < k.1 := by
      intro s hs_pos; rw [dualMarginal_def, ProbabilityTheory.finiteQuadMarginal_apply] at hk0
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hk0 s (Finset.mem_univ s)
      have hobs0 : (reducedObsPMF s k).toReal = 0 :=
        (mul_eq_zero.mp hterm0).elim (fun h ↦ absurd h hs_pos.ne') id
      by_contra hnot; push Not at hnot
      have hcond : s.p ≤ k.1 ∧ k.1 ≤ s.p + s.r := ⟨by omega, by omega⟩
      rw [reducedObsPMF_def, shiftedBinomialPMF_toReal_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hobs0
      have hch : 0 < (s.r.choose (k.1 - s.p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(s.r : ℤ))) hch]
    let m₁ := n - k.1 - 1; let m₂ := k.1 - 1
    obtain ⟨f₁, hf₁⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator
      (@reducedObsPMF m₁) (@unnormReducedEstimand m₁)
    obtain ⟨f₂, hf₂⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator
      (@reducedObsPMF m₂) (@unnormReducedEstimand m₂)
    rw [← unnormalizedMinimaxRisk_def] at hf₁ hf₂
    let f : Fin (n + 1) → ℝ := fun j ↦
      if hjlt : j.1 < k.1 then f₂ ⟨j.1, by omega⟩ - ((n - k.1 + 1 : ℕ) : ℝ)
      else if hjgt : k.1 < j.1 then f₁ ⟨j.1 - (k.1 + 1), by omega⟩ + ((k.1 + 1 : ℕ) : ℝ)
      else 0
    have hrisk_lt : ∀ s : ReducedPoint n, 0 < (πStar s).toReal →
        unnormReducedRisk f s < unnormalizedMinimaxRisk n := by
      intro s hs_pos; rcases hsupp s hs_pos with hp | hq
      · have hm₁_lt : m₁ < n := by have := s.sum_eq; omega
        let s' : ReducedPoint m₁ := ⟨s.p - (k.1 + 1), s.q, s.r, by have := s.sum_eq; omega⟩
        have hreq : unnormReducedRisk f s = unnormReducedRisk f₁ s' :=
          unnormReducedRisk_eq_of_shift f f₁ s s' ((k.1 + 1 : ℕ) : ℝ) rfl (by
            simp only [unnormReducedEstimand_apply, s', Nat.cast_sub hp]; ring)
            fun j hj h1 h2 ↦ by
              dsimp only [f]; split_ifs with hlt hgt <;> try (exfalso; omega)
              exact congrArg (· + ((k.1 + 1 : ℕ) : ℝ))
                (congrArg f₁ (Fin.ext (by dsimp only [s']; omega)))
        rw [hreq]; refine lt_of_le_of_lt ?_ (strictMono_unnormalizedMinimaxRisk hm₁_lt)
        rw [← hf₁, unnormReducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ f₁) s'
      · have hm₂_lt : m₂ < n := by omega
        let s' : ReducedPoint m₂ := ⟨s.p, s.q - (n - k.1 + 1), s.r, by have := s.sum_eq; omega⟩
        have hq_ge : n - k.1 + 1 ≤ s.q := by have := s.sum_eq; omega
        have hreq : unnormReducedRisk f s = unnormReducedRisk f₂ s' :=
          unnormReducedRisk_eq_of_shift f f₂ s s' (-((n - k.1 + 1 : ℕ) : ℝ)) rfl (by
            simp only [unnormReducedEstimand_apply, s', Nat.cast_sub hq_ge]; ring)
            fun j hj h1 h2 ↦ by
              dsimp only [f]; split_ifs with hlt hgt <;> [ring; (exfalso; omega); (exfalso; omega)]
        rw [hreq]; refine lt_of_le_of_lt ?_ (strictMono_unnormalizedMinimaxRisk hm₂_lt)
        rw [← hf₂, unnormReducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ f₂) s'
    have hbayes_lt :
        ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF unnormReducedEstimand πStar f <
          unnormalizedMinimaxRisk n := by
      rw [ProbabilityTheory.finiteQuadBayesRisk_def]
      obtain ⟨s₀, _, hs₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (s := (Finset.univ : Finset (ReducedPoint n))) (f := fun s ↦ (πStar s).toReal)
        (by rw [PMF.sum_toReal_eq_one]; norm_num)
      have hs₀_pos : 0 < (πStar s₀).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs₀)
      calc ∑ s : ReducedPoint n, (πStar s).toReal *
              ProbabilityTheory.finiteQuadRisk reducedObsPMF unnormReducedEstimand f s
          < ∑ s : ReducedPoint n, (πStar s).toReal * unnormalizedMinimaxRisk n :=
            Finset.sum_lt_sum (fun s _ ↦ by
              by_cases h0 : (πStar s).toReal = 0
              · simp [h0]
              · have hp : 0 < (πStar s).toReal :=
                  lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
                rw [← unnormReducedRisk_def]
                exact mul_le_mul_of_nonneg_left (hrisk_lt s hp).le hp.le)
              ⟨s₀, Finset.mem_univ s₀, by
                rw [← unnormReducedRisk_def]
                exact mul_lt_mul_of_pos_left (hrisk_lt s₀ hs₀_pos) hs₀_pos⟩
        _ = unnormalizedMinimaxRisk n := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hbayes_ge : unnormalizedMinimaxRisk n ≤
        ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF unnormReducedEstimand πStar f := by
      rw [unnormalizedMinimaxRisk_eq_sq_mul, ← hπ]
      have hscale :
          ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF unnormReducedEstimand πStar f =
            (n : ℝ) ^ 2 * ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand πStar
              (fun j ↦ f j / n) := by
        rw [ProbabilityTheory.finiteQuadBayesRisk_def,
          ProbabilityTheory.finiteQuadBayesRisk_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← unnormReducedRisk_def, ← reducedRisk_def, unnormReducedRisk_eq_sq_mul hn]; ring
      rw [hscale]
      exact mul_le_mul_of_nonneg_left
        (ProbabilityTheory.finiteQuadBayesRisk_posteriorMean_le _ _ πStar _) (sq_nonneg _)
    linarith

/-- Existence of a least-favorable prior `πStar` on `ℐ_n` whose observation marginal `a_k(πStar)`
is strictly positive for every `k ∈ {0, …, n}`. -/
theorem exists_reduced_leastFavorablePrior_pos (n : ℕ) :
    ∃ πStar : PMF (ReducedPoint n),
      ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand πStar
          (ProbabilityTheory.finiteQuadPosteriorMean reducedObsPMF reducedEstimand πStar) =
        reducedMinimaxRisk n ∧
      ∀ k : Fin (n + 1), 0 < dualMarginal πStar k := by
  obtain ⟨πStar, hπ⟩ := ProbabilityTheory.exists_finiteQuadLeastFavorablePrior
    (@reducedObsPMF n) (@reducedEstimand n)
  rw [← reducedMinimaxRisk_def] at hπ
  exact ⟨πStar, hπ, dualMarginal_pos_of_leastFavorable πStar hπ⟩

/-- Every minimax estimator `fStar` in the reduced model equals the posterior mean under any
least-favorable prior `πStar`, and `ρ_n^* = B_n(πStar)`. -/
theorem reduced_minimax_estimator_eq_posteriorMean {n : ℕ}
    {fStar : Fin (n + 1) → ℝ} {πStar : PMF (ReducedPoint n)}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n)
    (hπ : ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand πStar
        (ProbabilityTheory.finiteQuadPosteriorMean reducedObsPMF reducedEstimand πStar) =
      reducedMinimaxRisk n) :
    fStar = ProbabilityTheory.finiteQuadPosteriorMean reducedObsPMF reducedEstimand πStar ∧
      reducedMinimaxRisk n = dualBayesRisk πStar := by
  have hpos := dualMarginal_pos_of_leastFavorable πStar hπ
  refine ⟨funext fun k ↦ ?_, hπ.symm.trans (dualBayesRisk_eq_finiteQuadBayesRisk πStar).symm⟩
  rw [reducedMinimaxRisk_def] at hf hπ; simp_rw [reducedRisk_def] at hf
  exact ProbabilityTheory.finiteQuadMinimax_eq_posteriorMean_of_marginal_pos
    (@reducedObsPMF n) (@reducedEstimand n) hf hπ k (by rw [← dualMarginal_def]; exact hpos k)

/-- Existence and uniqueness of the minimax estimator `f_n^*` in the reduced binomial model
(`thm:simplified_model_minimax_risk`). -/
theorem existsUnique_reduced_minimax_estimator (n : ℕ) :
    ∃! fStar : Fin (n + 1) → ℝ,
      (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n := by
  obtain ⟨fStar, hfStar⟩ := ProbabilityTheory.exists_finiteQuadMinimax_estimator
    (@reducedObsPMF n) (@reducedEstimand n)
  rw [← reducedMinimaxRisk_def] at hfStar
  obtain ⟨πStar, hπ, _⟩ := exists_reduced_leastFavorablePrior_pos n
  have hfStar' : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n := by
    simpa only [reducedRisk_def] using hfStar
  refine ⟨fStar, hfStar', fun f' hf' ↦ ?_⟩
  rw [(reduced_minimax_estimator_eq_posteriorMean hf' hπ).1,
    (reduced_minimax_estimator_eq_posteriorMean hfStar' hπ).1]

/-- Admissibility of the unique minimax estimator `f_n^*` in the reduced binomial model, both among
deterministic functions `Fin (n + 1) → ℝ` and among randomized Markov kernels
`ProbabilityTheory.IsAdmissibleEstimator` (`thm:simplified_model_minimax_risk`). -/
theorem reduced_minimax_estimator_admissible {n : ℕ} {fStar : Fin (n + 1) → ℝ}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n) :
    (¬ ∃ f' : Fin (n + 1) → ℝ,
      (∀ s : ReducedPoint n, reducedRisk f' s ≤ reducedRisk fStar s) ∧
        ∃ s₀ : ReducedPoint n, reducedRisk f' s₀ < reducedRisk fStar s₀) ∧
    (∀ [MeasurableSpace (ReducedPoint n)] [MeasurableSingletonClass (ReducedPoint n)],
      ProbabilityTheory.IsAdmissibleEstimator
        (fun s y ↦ ENNReal.ofReal ((y - reducedEstimand s) ^ 2))
        (ProbabilityTheory.Kernel.ofPMF reducedObsPMF)
        (ProbabilityTheory.Kernel.deterministic fStar (measurable_of_countable fStar))) := by
  have hdet : ¬ ∃ f' : Fin (n + 1) → ℝ,
      (∀ s : ReducedPoint n, reducedRisk f' s ≤ reducedRisk fStar s) ∧
        ∃ s₀ : ReducedPoint n, reducedRisk f' s₀ < reducedRisk fStar s₀ := by
    rintro ⟨f', hdom, s₀, hlt⟩
    have hsup_le : (⨆ s : ReducedPoint n, reducedRisk f' s) ≤ reducedMinimaxRisk n := by
      rw [← hf]; refine ciSup_le fun s ↦ (hdom s).trans ?_
      simp_rw [reducedRisk_def]; exact le_ciSup (finiteQuadRisk_bddAbove' _ _ fStar) s
    have hsup_ge : reducedMinimaxRisk n ≤ ⨆ s : ReducedPoint n, reducedRisk f' s := by
      rw [reducedMinimaxRisk_def, ProbabilityTheory.finiteQuadMinimaxValue_def]
      simpa only [reducedRisk_def] using ciInf_le (iSup_finiteQuadRisk_bddBelow' _ _) f'
    obtain ⟨_, _, hunique⟩ := existsUnique_reduced_minimax_estimator n
    rw [show f' = fStar from (hunique f' (le_antisymm hsup_le hsup_ge)).trans
      (hunique fStar hf).symm] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hdet, fun [MeasurableSpace (ReducedPoint n)] [MeasurableSingletonClass (ReducedPoint n)] ↦
    ProbabilityTheory.isAdmissibleEstimator_deterministic_of_finiteQuad reducedObsPMF
      reducedEstimand fStar (measurable_of_countable fStar)
      (by simpa only [← reducedRisk_def] using hdet)⟩

/-- Explicit dual-ratio characterization in Appendix A (`sec:computation`): if `πStar` maximizes
`B_n` and `fStar` attains `ρ_n^*`, then `a_k(πStar) > 0` and `fStar k = b_k(πStar) / a_k(πStar)`
for all `k ∈ {0, …, n}`. -/
theorem reduced_minimax_eq_dual_ratio {n : ℕ}
    {πStar : PMF (ReducedPoint n)} {fStar : Fin (n + 1) → ℝ}
    (hπ : dualBayesRisk πStar = reducedMinimaxRisk n)
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n) :
    ∀ k : Fin (n + 1), 0 < dualMarginal πStar k ∧
      fStar k = dualWeightedSum πStar k / dualMarginal πStar k := by
  have hπ' : ProbabilityTheory.finiteQuadBayesRisk reducedObsPMF reducedEstimand πStar
        (ProbabilityTheory.finiteQuadPosteriorMean reducedObsPMF reducedEstimand πStar) =
      reducedMinimaxRisk n := by rw [← dualBayesRisk_eq_finiteQuadBayesRisk πStar]; exact hπ
  have hpos := dualMarginal_pos_of_leastFavorable πStar hπ'
  have hpost := (reduced_minimax_estimator_eq_posteriorMean hf hπ').1
  intro k; refine ⟨hpos k, ?_⟩
  rw [hpost, ProbabilityTheory.finiteQuadPosteriorMean_of_pos _ _ _
    (by rw [← dualMarginal_def]; exact hpos k), ← dualWeightedSum_eq_sum, ← dualMarginal_def]

end Papers.arxiv_2608_13822
