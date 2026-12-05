module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.AmhMultivariate
public import PaperLib.Probability.Copula.Archimedean.Clayton
public import PaperLib.Probability.Copula.Archimedean.FrankMultivariate
public import PaperLib.Probability.Copula.Archimedean.Gumbel
public import Papers.arxiv_2604_26026.KOutOfN
public import Papers.arxiv_2604_26026.ParallelAndSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stochastic Ordering under PHR and PRHR Transformation Models

Formalization of Sections 4.1 and 4.2 (`phr.tex:1-192`) of Arab, Hadjikyriakou, and Oliveira
(`arXiv:2604.26026`):

1. **Section 4.1 (PHR model, `T_e(β, F) = 1 - (1 - F)^β`)**: coordinatewise dominance for parallel,
   series, and `(n - k)`-out-of-`n` systems (`phr.tex:14-16, 66-68, 111-113`), parallel
   majorization dominance under Clayton, Gumbel, and AMH copulas (`prop:exp-parallel`,
   `phr.tex:23-58`), and repaired series majorization dominance under Clayton, Frank, Gumbel, and
   AMH copulas in both positive and negative `d`-monotone regimes (`prop:seriesPHR`,
   `phr.tex:70-108`).
2. **Section 4.2 (PRHR model, `T_c(β, F) = F^β`)**: coordinatewise dominance for parallel, series,
   and `(n - k)`-out-of-`n` systems (`phr.tex:124-126, 182-184, 189-191`), and parallel
   majorization dominance under Clayton, independence (`γ₂ = 0` limit), and AMH copulas
   (`prop:exp-parallel-c`, `phr.tex:128-162`).
-/

public section

namespace Papers.arxiv_2604_26026

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Auxiliary Monotonicity and Reduction Lemmas -/

section Helpers

private lemma cdf_trichotomy (μ₀ : Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf μ₀ x = 0 ∨ ProbabilityTheory.cdf μ₀ x = 1 ∨
      ProbabilityTheory.cdf μ₀ x ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le (cdf_nonneg μ₀ x) with h0 | hpos
  · exact Or.inl h0.symm
  · rcases eq_or_lt_of_le (cdf_le_one μ₀ x) with h1 | hlt
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨hpos, hlt⟩)

private lemma monotoneOn_Ioo_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f' x) : MonotoneOn f (Ioo 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx))

private lemma antitoneOn_Ioo_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo (0 : ℝ) 1, f' x ≤ 0) : AntitoneOn f (Ioo 0 1) :=
  antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hnp x (interior_subset hx))

private lemma phr_parallel_of_monotoneOn_Se {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₂_d : IsDMonotoneOn d (Ioi 0) ψ₂)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) →
      archimedeanInv ψ₂ (ψ₁ x) + archimedeanInv ψ₂ (ψ₁ y) ≤ archimedeanInv ψ₂ (ψ₁ (x + y)))
    (hSe : MonotoneOn (fun u ↦ (1 - u) / deriv ψ₂ (archimedeanInv ψ₂ u)) (Ioo 0 1))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) := by
  refine parallel_stochDom_of_majorizedBy_on_pos hψ₁ hψ₂ hd hψ₂_d hsup (convex_Ioi (0 : ℝ))
    hα hβ hmaj (fun i x ↦ cdf_phrLaw (α i) (hα i) μ₀ x)
    (fun i x ↦ cdf_phrLaw (β i) (hβ i) μ₀ x) fun x ↦ ?_
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hF
  · exact Or.inl fun a _ ↦ phrTransform_zero h0
  · exact Or.inr (Or.inl fun a ha ↦ phrTransform_one (mem_Ioi.mp ha) h1)
  · refine Or.inr (Or.inr ⟨fun a ha ↦ phrTransform_mem_Ioo (mem_Ioi.mp ha) hF,
      fun a _ ↦ (hasDerivAt_phrTransform hF a).differentiableAt, fun a ha b hb hab ↦ ?_⟩)
    have hV : ∀ c ∈ Ioi (0 : ℝ),
        parallelV ψ₂ phrTransform (ProbabilityTheory.cdf μ₀) x c =
          (-Real.log (1 - ProbabilityTheory.cdf μ₀ x)) *
            ((1 - phrTransform c (ProbabilityTheory.cdf μ₀) x) /
              deriv ψ₂ (archimedeanInv ψ₂ (phrTransform c (ProbabilityTheory.cdf μ₀) x))) := by
      intro c _
      rw [parallelV_apply, (hasDerivAt_phrTransform hF c).deriv, phrTransform_apply]
      ring
    rw [hV a ha, hV b hb]
    have hlog : 0 < -Real.log (1 - ProbabilityTheory.cdf μ₀ x) :=
      neg_pos.mpr (Real.log_neg (by linarith [hF.2]) (by linarith [hF.1]))
    have hT_le := monotoneOn_phrTransform ⟨hF.1.le, hF.2.le⟩ ha hb hab
    exact mul_le_mul_of_nonneg_left
      (hSe (phrTransform_mem_Ioo (mem_Ioi.mp ha) hF)
        (phrTransform_mem_Ioo (mem_Ioi.mp hb) hF) hT_le)
      hlog.le

private lemma seriesV_phrTransform_eq {ψ : ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ}
    (hF : F x ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    seriesV ψ phrTransform F x c =
      Real.log (1 - F x) *
        (phrSurvival c F x / deriv ψ (archimedeanInv ψ (phrSurvival c F x))) := by
  have hfn : (fun b ↦ 1 - phrTransform b F x) = fun b ↦ phrSurvival b F x :=
    funext fun b ↦ one_sub_phrTransform b F x
  rw [seriesV_apply, hfn, one_sub_phrTransform, (hasDerivAt_phrSurvival hF c).deriv,
    phrSurvival_apply]
  ring

private lemma phr_series_of_monotoneOn_R {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₁_d : IsDMonotoneOn d (Ioi 0) ψ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    (hR : MonotoneOn (fun y ↦ y / deriv ψ₁ (archimedeanInv ψ₁ y)) (Ioo 0 1))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  refine series_stochDom_of_majorizedBy_monotone_V hψ₁ hψ₂ hd hψ₁_d hsup (convex_Ioi (0 : ℝ))
    hα hβ hmaj (fun i x ↦ cdf_phrLaw (α i) (hα i) μ₀ x)
    (fun i x ↦ cdf_phrLaw (β i) (hβ i) μ₀ x) fun x ↦ ?_
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hF
  · exact Or.inr (Or.inl fun a _ ↦ by rw [phrTransform_zero h0, sub_zero])
  · exact Or.inl fun a ha ↦ by rw [phrTransform_one (mem_Ioi.mp ha) h1, sub_self]
  · refine Or.inr (Or.inr ⟨fun a ha ↦ by
        rw [one_sub_phrTransform]; exact phrSurvival_mem_Ioo (mem_Ioi.mp ha) hF,
      fun a _ ↦ (hasDerivAt_phrTransform hF a).differentiableAt, fun a ha b hb hab ↦ ?_⟩)
    rw [seriesV_phrTransform_eq hF a, seriesV_phrTransform_eq hF b]
    have hlog : Real.log (1 - ProbabilityTheory.cdf μ₀ x) < 0 :=
      Real.log_neg (by linarith [hF.2]) (by linarith [hF.1])
    exact mul_le_mul_of_nonpos_left
      (hR (phrSurvival_mem_Ioo (mem_Ioi.mp hb) hF) (phrSurvival_mem_Ioo (mem_Ioi.mp ha) hF)
        (antitoneOn_phrSurvival ⟨hF.1.le, hF.2.le⟩ ha hb hab))
      hlog.le

private lemma phr_series_of_antitoneOn_R {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₁_d : IsDMonotoneOn d (Ioi 0) ψ₁)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) →
      archimedeanInv ψ₂ (ψ₁ x) + archimedeanInv ψ₂ (ψ₁ y) ≤ archimedeanInv ψ₂ (ψ₁ (x + y)))
    (hR : AntitoneOn (fun y ↦ y / deriv ψ₁ (archimedeanInv ψ₁ y)) (Ioo 0 1))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  refine series_stochDom_of_majorizedBy_on_pos hψ₁ hψ₂ hd hψ₁_d hsup (convex_Ioi (0 : ℝ))
    hα hβ hmaj (fun i x ↦ cdf_phrLaw (α i) (hα i) μ₀ x)
    (fun i x ↦ cdf_phrLaw (β i) (hβ i) μ₀ x) fun x ↦ ?_
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hF
  · exact Or.inr (Or.inl fun a _ ↦ by rw [phrTransform_zero h0, sub_zero])
  · exact Or.inl fun a ha ↦ by rw [phrTransform_one (mem_Ioi.mp ha) h1, sub_self]
  · refine Or.inr (Or.inr ⟨fun a ha ↦ by
        rw [one_sub_phrTransform]; exact phrSurvival_mem_Ioo (mem_Ioi.mp ha) hF,
      fun a _ ↦ (hasDerivAt_phrTransform hF a).differentiableAt, fun a ha b hb hab ↦ ?_⟩)
    rw [seriesV_phrTransform_eq hF a, seriesV_phrTransform_eq hF b]
    have hlog : Real.log (1 - ProbabilityTheory.cdf μ₀ x) < 0 :=
      Real.log_neg (by linarith [hF.2]) (by linarith [hF.1])
    exact mul_le_mul_of_nonpos_left
      (hR (phrSurvival_mem_Ioo (mem_Ioi.mp hb) hF) (phrSurvival_mem_Ioo (mem_Ioi.mp ha) hF)
        (antitoneOn_phrSurvival ⟨hF.1.le, hF.2.le⟩ ha hb hab))
      hlog.le

private lemma prhr_parallel_of_monotoneOn_R {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₂_d : IsDMonotoneOn d (Ioi 0) ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    (hR : MonotoneOn (fun y ↦ y / deriv ψ₂ (archimedeanInv ψ₂ y)) (Ioo 0 1))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ (fun i ↦ prhrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ prhrLaw (α i) (hα i) μ₀)) := by
  refine parallel_stochDom_of_majorizedBy hψ₁ hψ₂ hd hψ₂_d hsup (convex_Ioi (0 : ℝ)) hα hβ hmaj
    (fun i x ↦ cdf_prhrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_prhrLaw (β i) (hβ i) μ₀ x) fun x ↦ ?_
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hF
  · exact Or.inl fun a ha ↦ prhrTransform_zero (mem_Ioi.mp ha) h0
  · exact Or.inr (Or.inl fun a _ ↦ prhrTransform_one h1)
  · refine Or.inr (Or.inr ⟨fun a ha ↦ prhrTransform_mem_Ioo (mem_Ioi.mp ha) hF,
      fun a _ ↦ (hasDerivAt_prhrTransform hF a).differentiableAt, fun a ha b hb hab ↦ ?_⟩)
    have hV : ∀ c ∈ Ioi (0 : ℝ),
        parallelV ψ₂ prhrTransform (ProbabilityTheory.cdf μ₀) x c =
          Real.log (ProbabilityTheory.cdf μ₀ x) *
            (prhrTransform c (ProbabilityTheory.cdf μ₀) x /
              deriv ψ₂ (archimedeanInv ψ₂ (prhrTransform c (ProbabilityTheory.cdf μ₀) x))) := by
      intro c _
      rw [parallelV_apply, (hasDerivAt_prhrTransform hF c).deriv, prhrTransform_apply]
      ring
    rw [hV a ha, hV b hb]
    exact mul_le_mul_of_nonpos_left
      (hR (prhrTransform_mem_Ioo (mem_Ioi.mp hb) hF) (prhrTransform_mem_Ioo (mem_Ioi.mp ha) hF)
        (antitoneOn_prhrTransform ⟨hF.1.le, hF.2.le⟩ ha hb hab))
      (Real.log_neg hF.1 hF.2).le

/-! ### 2. Copula-Specific Monotonicity Lemmas for `S_e` and `R` -/

private lemma monotoneOn_clayton_Se {γ : ℝ} (hγ : -1 ≤ γ) :
    MonotoneOn (fun u : ℝ ↦ (1 - u) / (-(u ^ (γ + 1)))) (Ioo 0 1) := by
  refine monotoneOn_Ioo_of_hasDerivAt_nonneg
    (f' := fun u ↦ (u ^ γ * (1 + γ * (1 - u))) / (-(u ^ (γ + 1))) ^ 2) (fun u hu ↦ ?_)
    (fun u hu ↦ div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hu.1 γ).le
      (by nlinarith [hu.1, hu.2])) (sq_nonneg _))
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (γ + 1)) ((γ + 1) * u ^ γ) u := by
    simpa [add_sub_cancel_right] using (hasDerivAt_id u).rpow_const (p := γ + 1) (Or.inl hu.1.ne')
  have hden_ne : -(u ^ (γ + 1)) ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos hu.1 (γ + 1)).ne'
  refine (hnum.div hpow.fun_neg hden_ne).congr_deriv ?_
  rw [Real.rpow_add_one hu.1.ne' γ]
  ring

private lemma monotoneOn_gumbel_Se {γ : ℝ} (hγ : 1 ≤ γ) :
    MonotoneOn (fun u : ℝ ↦ (1 - u) / (-(u / γ) * (-Real.log u) ^ (1 - γ))) (Ioo 0 1) := by
  have hγ_pos : 0 < γ := by linarith
  have heq : EqOn (fun u : ℝ ↦ (1 - u) / (-(u / γ) * (-Real.log u) ^ (1 - γ)))
      (fun u : ℝ ↦ γ * (1 - u⁻¹) * (-Real.log u) ^ (γ - 1)) (Ioo 0 1) := fun u hu ↦ by
    dsimp only
    have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    have hpow_neg : (-Real.log u) ^ (1 - γ) = ((-Real.log u) ^ (γ - 1))⁻¹ := by
      rw [show (1 : ℝ) - γ = -(γ - 1) by ring, Real.rpow_neg hlog.le]
    rw [hpow_neg]
    have hpow_ne : (-Real.log u) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hlog (γ - 1)).ne'
    field_simp [hu.1.ne', hγ_pos.ne', hpow_ne]
    ring
  refine (monotoneOn_Ioo_of_hasDerivAt_nonneg
    (f' := fun u ↦ (γ / u ^ 2) * (-Real.log u) ^ (γ - 2) * (-Real.log u + (γ - 1) * (1 - u)))
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)).congr heq.symm
  · have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    have h1 : HasDerivAt (fun x : ℝ ↦ γ * (1 - x⁻¹)) (γ * (u ^ 2)⁻¹) u := by
      simpa using ((hasDerivAt_inv hu.1.ne').const_sub (1 : ℝ)).const_mul γ
    have h2 : HasDerivAt (fun x : ℝ ↦ (-Real.log x) ^ (γ - 1))
        ((γ - 1) * (-Real.log u) ^ (γ - 2) * (-u⁻¹)) u := by
      have hd := ((Real.hasDerivAt_log hu.1.ne').fun_neg).rpow_const (p := γ - 1) (Or.inl hlog.ne')
      refine hd.congr_deriv ?_
      rw [show γ - 1 - 1 = γ - 2 by ring]
      ring
    refine (h1.mul h2).congr_deriv ?_
    have hpow_eq : (-Real.log u) ^ (γ - 1) = (-Real.log u) ^ (γ - 2) * (-Real.log u) := by
      rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one hlog.ne' (γ - 2)]
    rw [hpow_eq]
    field_simp [hu.1.ne']
    ring
  · have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    exact mul_nonneg (mul_nonneg (div_nonneg hγ_pos.le (sq_nonneg u))
      (Real.rpow_pos_of_pos hlog (γ - 2)).le) (by nlinarith [hu.2])

private lemma monotoneOn_amh_Se {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1) :
    MonotoneOn (fun u : ℝ ↦ (1 - u) / (-(u * (1 - γ + γ * u) / (1 - γ)))) (Ioo 0 1) := by
  have h1γ : 0 < 1 - γ := by linarith [hγ.2]
  have heq : EqOn (fun u : ℝ ↦ (1 - u) / (-(u * (1 - γ + γ * u) / (1 - γ))))
      (fun u : ℝ ↦ -(1 - γ) * (1 - u) / (u * (1 - γ + γ * u))) (Ioo 0 1) := fun u hu ↦ by
    dsimp only
    have hlin : 0 < 1 - γ + γ * u := by nlinarith [hu.1, hu.2, hγ.2]
    field_simp [h1γ.ne', hu.1.ne', hlin.ne']
  refine (monotoneOn_Ioo_of_hasDerivAt_nonneg
    (f' := fun u ↦ (1 - γ) * ((1 - γ) * (1 - u) ^ 2 + u * (2 - u)) /
      (u * (1 - γ + γ * u)) ^ 2) (fun u hu ↦ ?_)
    (fun u hu ↦ div_nonneg (mul_nonneg h1γ.le (by nlinarith [hu.1, hu.2, sq_nonneg (1 - u)]))
      (sq_nonneg _))).congr heq.symm
  have hlin : 0 < 1 - γ + γ * u := by nlinarith [hu.1, hu.2, hγ.2]
  have hnum : HasDerivAt (fun x : ℝ ↦ -(1 - γ) * (1 - x)) (1 - γ) u := by
    simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul (-(1 - γ))
  have hden : HasDerivAt (fun x : ℝ ↦ x * (1 - γ + γ * x)) (1 - γ + 2 * γ * u) u := by
    have hlin_d : HasDerivAt (fun x : ℝ ↦ 1 - γ + γ * x) γ u := by
      simpa using ((hasDerivAt_id u).const_mul γ).const_add (1 - γ)
    exact ((hasDerivAt_id u).fun_mul hlin_d).congr_deriv (by simp only [id]; ring)
  refine (hnum.div hden (mul_pos hu.1 hlin).ne').congr_deriv ?_
  ring

private lemma monotoneOn_clayton_R {γ : ℝ} (hγ : 0 < γ) :
    MonotoneOn (fun y : ℝ ↦ y / (-(y ^ (γ + 1)))) (Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  have hrew : ∀ y ∈ Ioo (0 : ℝ) 1, y / (-(y ^ (γ + 1))) = -((y ^ γ)⁻¹) := fun y hy ↦ by
    rw [Real.rpow_add_one hy.1.ne' γ]
    field_simp [hy.1.ne', (Real.rpow_pos_of_pos hy.1 γ).ne']
  dsimp only
  rw [hrew y₁ hy₁, hrew y₂ hy₂, neg_le_neg_iff]
  exact inv_anti₀ (Real.rpow_pos_of_pos hy₁.1 γ) (Real.rpow_le_rpow hy₁.1.le hle hγ.le)

private lemma antitoneOn_clayton_R {γ : ℝ} (hγ : γ < 0) :
    AntitoneOn (fun y : ℝ ↦ y / (-(y ^ (γ + 1)))) (Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  have hrew : ∀ y ∈ Ioo (0 : ℝ) 1, y / (-(y ^ (γ + 1))) = -(y ^ (-γ)) := fun y hy ↦ by
    rw [Real.rpow_add_one hy.1.ne' γ, Real.rpow_neg hy.1.le γ]
    field_simp [hy.1.ne', (Real.rpow_pos_of_pos hy.1 γ).ne']
  dsimp only
  rw [hrew y₁ hy₁, hrew y₂ hy₂, neg_le_neg_iff]
  exact Real.rpow_le_rpow hy₁.1.le hle (by linarith)

private lemma hasDerivAt_frank_R_aux {γ y : ℝ} (hγ : γ ≠ 0) (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ γ * x / (1 - Real.exp (γ * x)))
      (γ * (1 - (1 - γ * y) * Real.exp (γ * y)) / (1 - Real.exp (γ * y)) ^ 2) y := by
  have hne : 1 - Real.exp (γ * y) ≠ 0 := fun h ↦
    mul_ne_zero hγ hy.ne' (Real.exp_injective ((by linarith : Real.exp (γ * y) = 1).trans
      Real.exp_zero.symm))
  have hnum : HasDerivAt (fun x : ℝ ↦ γ * x) γ y := by
    simpa using (hasDerivAt_id y).const_mul γ
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (γ * x)) (-(Real.exp (γ * y) * γ)) y := by
    simpa using (hnum.exp).const_sub (1 : ℝ)
  refine (hnum.div hden hne).congr_deriv ?_
  ring

private lemma frank_R_deriv_factor_nonneg (t : ℝ) : 0 ≤ 1 - (1 - t) * Real.exp t := by
  have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma monotoneOn_frank_R {γ : ℝ} (hγ : 0 < γ) :
    MonotoneOn (fun y : ℝ ↦ y / ((1 / γ) * (1 - Real.exp (γ * y)))) (Ioo 0 1) := by
  have heq : EqOn (fun y : ℝ ↦ y / ((1 / γ) * (1 - Real.exp (γ * y))))
      (fun y : ℝ ↦ γ * y / (1 - Real.exp (γ * y))) (Ioo 0 1) := fun y _ ↦ by
    dsimp only; field_simp [hγ.ne']
  refine (monotoneOn_Ioo_of_hasDerivAt_nonneg
    (fun y hy ↦ hasDerivAt_frank_R_aux hγ.ne' hy.1)
    (fun y _ ↦ div_nonneg (mul_nonneg hγ.le (frank_R_deriv_factor_nonneg (γ * y)))
      (sq_nonneg _))).congr heq.symm

private lemma antitoneOn_frank_R {γ : ℝ} (hγ : γ < 0) :
    AntitoneOn (fun y : ℝ ↦ y / ((1 / γ) * (1 - Real.exp (γ * y)))) (Ioo 0 1) := by
  have heq : EqOn (fun y : ℝ ↦ y / ((1 / γ) * (1 - Real.exp (γ * y))))
      (fun y : ℝ ↦ γ * y / (1 - Real.exp (γ * y))) (Ioo 0 1) := fun y _ ↦ by
    dsimp only; field_simp [hγ.ne]
  refine (antitoneOn_Ioo_of_hasDerivAt_nonpos
    (fun y hy ↦ hasDerivAt_frank_R_aux hγ.ne hy.1)
    (fun y _ ↦ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hγ.le (frank_R_deriv_factor_nonneg (γ * y)))
      (sq_nonneg _))).congr heq.symm

private lemma monotoneOn_gumbel_R {γ : ℝ} (hγ : 1 ≤ γ) :
    MonotoneOn (fun y : ℝ ↦ y / (-(y / γ) * (-Real.log y) ^ (1 - γ))) (Ioo 0 1) := by
  have hγ_pos : 0 < γ := by linarith
  have hrew : ∀ y ∈ Ioo (0 : ℝ) 1,
      y / (-(y / γ) * (-Real.log y) ^ (1 - γ)) = -γ * (-Real.log y) ^ (γ - 1) := fun y hy ↦ by
    have hlog : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy.1 hy.2)
    have hpow_neg : (-Real.log y) ^ (1 - γ) = ((-Real.log y) ^ (γ - 1))⁻¹ := by
      rw [show (1 : ℝ) - γ = -(γ - 1) by ring, Real.rpow_neg hlog.le]
    rw [hpow_neg]
    have hpow_ne : (-Real.log y) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hlog (γ - 1)).ne'
    field_simp [hy.1.ne', hγ_pos.ne', hpow_ne]
  intro y₁ hy₁ y₂ hy₂ hle
  dsimp only
  rw [hrew y₁ hy₁, hrew y₂ hy₂]
  have hlog2 : 0 < -Real.log y₂ := neg_pos.mpr (Real.log_neg hy₂.1 hy₂.2)
  exact mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow hlog2.le (neg_le_neg (Real.log_le_log hy₁.1 hle)) (by linarith))
    (by linarith)

private lemma amh_R_eq {γ y : ℝ} (hγ1 : γ < 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    y / (-(y * (1 - γ + γ * y) / (1 - γ))) = -((1 - γ) / (1 - γ + γ * y)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hlin : 0 < 1 - γ + γ * y := by nlinarith [hy.1, hy.2]
  field_simp [hy.1.ne', h1γ.ne', hlin.ne']

private lemma monotoneOn_amh_R {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) :
    MonotoneOn (fun y : ℝ ↦ y / (-(y * (1 - γ + γ * y) / (1 - γ)))) (Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  dsimp only
  rw [amh_R_eq hγ.2 hy₁, amh_R_eq hγ.2 hy₂, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by linarith [hγ.2]) (by nlinarith [hy₁.1, hy₁.2, hγ.2])
    (by nlinarith [hγ.1])

private lemma antitoneOn_amh_R {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 0) :
    AntitoneOn (fun y : ℝ ↦ y / (-(y * (1 - γ + γ * y) / (1 - γ)))) (Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  dsimp only
  rw [amh_R_eq (by linarith [hγ.2]) hy₁, amh_R_eq (by linarith [hγ.2]) hy₂, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by linarith [hγ.2]) (by nlinarith [hy₂.1, hy₂.2, hγ.2])
    (by nlinarith [hγ.2])

private lemma neg_one_le_of_clayton_bound {d : ℕ} (hd : 3 ≤ d) {γ : ℝ}
    (hγ_ge : -(1 / ((d : ℝ) - 1)) ≤ γ) : -1 ≤ γ := by
  have hd_sub : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : 1 / ((d : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hd_sub (by linarith)
  linarith

end Helpers

/-! ### 3. Section 4.1: The PHR Model (`phr.tex:1-114`) -/

section PHRModel

/-- **Proposition (`phr.tex:14-16`)**: coordinatewise stochastic ordering for parallel systems
under the PHR model `T_e`: if `0 < α i ≤ β i` and `φ₂ ∘ ψ₁` is super-additive, then
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem phr_parallel_stochDom_of_le {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hαβ : ∀ i, α i ≤ β i) (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) :=
  parallel_stochDom_of_le_of_monotone hψ₁ hψ₂ hα hβ hαβ
    (fun i x ↦ cdf_phrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_phrLaw (β i) (hβ i) μ₀ x)
    (fun x ↦ monotoneOn_phrTransform ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩) hsup

/-- **Proposition `prop:exp-parallel`, part 1 (`phr.tex:23-38`, full `d`-monotone Clayton range)**:
for `ψ₂ = claytonMultivariateGen γ₂` with `-(1 / (d - 1)) ≤ γ₂`, `γ₂ ≠ 0`, `3 ≤ d`, `n ≤ d`,
`φ₂ ∘ ψ₁` super-additive on `{x, y ≥ 0 | 0 < ψ₁ (x + y)}`, and `β ≺ α` (`α ⪰^m β`), we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem phr_parallel_clayton_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hd : 3 ≤ d) (hnd : n ≤ d)
    {γ₂ : ℝ} (hγ₂_ne : γ₂ ≠ 0) (hγ₂_ge : -(1 / ((d : ℝ) - 1)) ≤ γ₂)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) →
      archimedeanInv (claytonMultivariateGen γ₂) (ψ₁ x) +
        archimedeanInv (claytonMultivariateGen γ₂) (ψ₁ y) ≤
        archimedeanInv (claytonMultivariateGen γ₂) (ψ₁ (x + y)))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (claytonMultivariateGen γ₂)
        ((isArchimedeanGenerator_claytonMultivariateGen (by omega) hγ₂_ne hγ₂_ge).mono_order
          hψ₁.two_le hnd)
        (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) := by
  have hγ₂_neg1 : -1 ≤ γ₂ := neg_one_le_of_clayton_bound hd hγ₂_ge
  refine phr_parallel_of_monotoneOn_Se hψ₁
    ((isArchimedeanGenerator_claytonMultivariateGen (by omega) hγ₂_ne hγ₂_ge).mono_order
      hψ₁.two_le hnd)
    hd (isDMonotoneOn_claytonMultivariateGen (by omega) hγ₂_ne hγ₂_ge) hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_clayton_Se hγ₂_neg1).congr fun u hu ↦ by
    rw [deriv_claytonMultivariateGen_archimedeanInv hγ₂_ne hγ₂_neg1 hu]

/-- **Proposition `prop:exp-parallel`, part 1 (`phr.tex:23-38`, positive Clayton `claytonGen γ₂`)**:
for `ψ₂ = claytonGen γ₂` with `γ₂ > 0`, `φ₂ ∘ ψ₁` super-additive, and `β ≺ α` (`α ⪰^m β`), we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem phr_parallel_claytonGen_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (claytonGen γ₂) (isArchimedeanGenerator_claytonGen hψ₁.two_le hγ₂)
        (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) := by
  refine phr_parallel_of_monotoneOn_Se hψ₁ (isArchimedeanGenerator_claytonGen hψ₁.two_le hγ₂)
    (d := 3) (by omega)
    (isArchimedeanGenerator_claytonGen (d := 3) (by omega) hγ₂).isDMonotoneOn
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_clayton_Se (by linarith)).congr fun u hu ↦ by
    rw [deriv_claytonGen_archimedeanInv hγ₂ hu]

/-- **Proposition `prop:exp-parallel`, part 2 (`phr.tex:23-38`, Gumbel copula)**:
for `ψ₂ = gumbelGen γ₂` with `γ₂ ≥ 1`, `φ₂ ∘ ψ₁` super-additive, and `β ≺ α` (`α ⪰^m β`), we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem phr_parallel_gumbel_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : 1 ≤ γ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ₂) ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (gumbelGen γ₂) (isArchimedeanGenerator_gumbelGen hψ₁.two_le hγ₂)
        (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) := by
  refine phr_parallel_of_monotoneOn_Se hψ₁ (isArchimedeanGenerator_gumbelGen hψ₁.two_le hγ₂)
    (d := 3) (by omega) (isDMonotoneOn_gumbelGen (by omega) hγ₂)
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_gumbel_Se hγ₂).congr fun u hu ↦ by
    rw [deriv_gumbelGen_archimedeanInv hγ₂ hu]

/-- **Proposition `prop:exp-parallel`, part 3 (`phr.tex:23-38`, full AMH range `γ₂ ∈ (-1, 1)`)**:
for `ψ₂ = amhGen γ₂` with `γ₂ ∈ (-1, 1)` an `n`-generator and `d`-monotone (`3 ≤ d`), `φ₂ ∘ ψ₁`
super-additive, and `β ≺ α` (`α ⪰^m β`), we have `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem phr_parallel_amh_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : γ₂ ∈ Ioo (-1 : ℝ) 1)
    (hψ₂ : IsArchimedeanGenerator n (amhGen γ₂)) (hd : 3 ≤ d)
    (hψ₂_d : IsDMonotoneOn d (Ioi 0) (amhGen γ₂))
    (hsup : IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (amhGen γ₂) hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) := by
  refine phr_parallel_of_monotoneOn_Se hψ₁ hψ₂ hd hψ₂_d
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_amh_Se hγ₂).congr fun u hu ↦ by
    rw [deriv_amhGen_archimedeanInv hγ₂ hψ₂ hu]

/-- **Proposition `prop:exp-parallel`, part 3 (`phr.tex:23-38`, nonnegative AMH `γ₂ ∈ [0, 1)`)**:
completely monotone specialization of `phr_parallel_amh_stochDom_of_majorizedBy`. -/
theorem phr_parallel_amh_nonneg_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : γ₂ ∈ Ico (0 : ℝ) 1)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (amhGen γ₂) (isArchimedeanGenerator_amhGen hψ₁.two_le hγ₂.1 hγ₂.2)
        (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) :=
  phr_parallel_amh_stochDom_of_majorizedBy hψ₁ ⟨by linarith [hγ₂.1], hγ₂.2⟩
    (isArchimedeanGenerator_amhGen hψ₁.two_le hγ₂.1 hγ₂.2) (d := 3) (by omega)
    (isDMonotoneOn_amhGen (by omega) hγ₂.1 hγ₂.2) hsup μ₀ hα hβ hmaj

/-- **Proposition (`phr.tex:66-68`)**: coordinatewise stochastic ordering for series systems under
the PHR model `T_e`: if `0 < α i ≤ β i` and `φ₁ ∘ ψ₂` is super-additive, then
`Y_{1:n}(β) ≤_{st} X_{1:n}(α)`. -/
theorem phr_series_stochDom_of_le {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hαβ : ∀ i, α i ≤ β i) (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₁ ∘ ψ₂)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (seriesSystemLaw ψ₁ hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀)) :=
  series_stochDom_of_le_of_monotone hψ₁ hψ₂ hα hβ hαβ
    (fun i x ↦ cdf_phrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_phrLaw (β i) (hβ i) μ₀ x)
    (fun x ↦ monotoneOn_phrTransform ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩) hsup

/-- **Repaired Proposition `prop:seriesPHR`, part 1 (`phr.tex:70-84`, Clayton `γ₁ > 0`)**:
for `ψ₁ = claytonGen γ₁` (`γ₁ > 0`), `φ₂ ∘ ψ₁` super-additive, and the repaired majorization
`β ≺ α` (`α ⪰^m β`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_clayton_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ claytonGen γ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (claytonGen γ₁) (isArchimedeanGenerator_claytonGen hψ₂.two_le hγ₁)
        (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  refine phr_series_of_monotoneOn_R (isArchimedeanGenerator_claytonGen hψ₂.two_le hγ₁) hψ₂
    (d := 3) (by omega)
    (isArchimedeanGenerator_claytonGen (d := 3) (by omega) hγ₁).isDMonotoneOn hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_clayton_R hγ₁).congr fun y hy ↦ by
    rw [deriv_claytonGen_archimedeanInv hγ₁ hy]

/-- **Repaired Proposition `prop:seriesPHR`, part 2 (`phr.tex:70-84`, Frank `γ₁ > 0`)**:
for `ψ₁ = frankGen γ₁` (`γ₁ > 0`), `φ₂ ∘ ψ₁` super-additive, and the repaired majorization
`β ≺ α` (`α ⪰^m β`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_frank_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ frankGen γ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (frankGen γ₁) (isArchimedeanGenerator_frankGen hψ₂.two_le hγ₁)
        (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  have hgen₁ := isArchimedeanGenerator_frankGen hψ₂.two_le hγ₁
  refine phr_series_of_monotoneOn_R hgen₁ hψ₂ (d := 3) (by omega)
    (isDMonotoneOn_frankGen (by omega) hγ₁) hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_frank_R hγ₁).congr fun y hy ↦ by
    rw [deriv_frankGen_archimedeanInv hγ₁.ne' hgen₁ hy]

/-- **Repaired Proposition `prop:seriesPHR`, part 3 (`phr.tex:70-84`, Gumbel `γ₁ ≥ 1`)**:
for `ψ₁ = gumbelGen γ₁` (`γ₁ ≥ 1`), `φ₂ ∘ ψ₁` super-additive, and the repaired majorization
`β ≺ α` (`α ⪰^m β`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_gumbel_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) {γ₁ : ℝ} (hγ₁ : 1 ≤ γ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ gumbelGen γ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (gumbelGen γ₁) (isArchimedeanGenerator_gumbelGen hψ₂.two_le hγ₁)
        (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  refine phr_series_of_monotoneOn_R (isArchimedeanGenerator_gumbelGen hψ₂.two_le hγ₁) hψ₂
    (d := 3) (by omega) (isDMonotoneOn_gumbelGen (by omega) hγ₁) hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_gumbel_R hγ₁).congr fun y hy ↦ by
    rw [deriv_gumbelGen_archimedeanInv hγ₁ hy]

/-- **Repaired Proposition `prop:seriesPHR`, part 4 (`phr.tex:70-84`, AMH `γ₁ ∈ [0, 1)`)**:
for `ψ₁ = amhGen γ₁` (`0 ≤ γ₁ < 1`), `φ₂ ∘ ψ₁` super-additive, and the repaired majorization
`β ≺ α` (`α ⪰^m β`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_amh_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) {γ₁ : ℝ} (hγ₁ : γ₁ ∈ Ico (0 : ℝ) 1)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ amhGen γ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (amhGen γ₁) (isArchimedeanGenerator_amhGen hψ₂.two_le hγ₁.1 hγ₁.2)
        (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  have hgen₁ := isArchimedeanGenerator_amhGen hψ₂.two_le hγ₁.1 hγ₁.2
  refine phr_series_of_monotoneOn_R hgen₁ hψ₂ (d := 3) (by omega)
    (isDMonotoneOn_amhGen (by omega) hγ₁.1 hγ₁.2) hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_amh_R hγ₁).congr fun y hy ↦ by
    rw [deriv_amhGen_archimedeanInv ⟨by linarith [hγ₁.1], hγ₁.2⟩ hgen₁ hy]

/-- **Proposition `prop:seriesPHR` negative-parameter dual (`phr.tex:70-84`, Clayton `γ₁ < 0`)**:
for `-(1 / (d - 1)) ≤ γ₁ < 0` (`3 ≤ d`, `n ≤ d`), `V̄` is nonincreasing, so positive-support
super-additivity of `φ₂ ∘ ψ₁` and `α ≺ β` (`β ⪰^m α`) yield `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_clayton_neg_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) (hd : 3 ≤ d) (hnd : n ≤ d)
    {γ₁ : ℝ} (hγ₁_neg : γ₁ < 0) (hγ₁_ge : -(1 / ((d : ℝ) - 1)) ≤ γ₁)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < claytonMultivariateGen γ₁ (x + y) →
      archimedeanInv ψ₂ (claytonMultivariateGen γ₁ x) +
        archimedeanInv ψ₂ (claytonMultivariateGen γ₁ y) ≤
        archimedeanInv ψ₂ (claytonMultivariateGen γ₁ (x + y)))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (claytonMultivariateGen γ₁)
        ((isArchimedeanGenerator_claytonMultivariateGen_of_neg (by omega) hγ₁_neg hγ₁_ge).mono_order
          hψ₂.two_le hnd)
        (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  have hγ₁_neg1 : -1 ≤ γ₁ := neg_one_le_of_clayton_bound hd hγ₁_ge
  refine phr_series_of_antitoneOn_R
    ((isArchimedeanGenerator_claytonMultivariateGen_of_neg (by omega) hγ₁_neg hγ₁_ge).mono_order
      hψ₂.two_le hnd)
    hψ₂ hd (isDMonotoneOn_claytonMultivariateGen_of_neg (by omega) hγ₁_neg hγ₁_ge)
    hsup ?_ μ₀ hα hβ hmaj
  exact (antitoneOn_clayton_R hγ₁_neg).congr fun y hy ↦ by
    rw [deriv_claytonMultivariateGen_archimedeanInv hγ₁_neg.ne hγ₁_neg1 hy]

/-- **Proposition `prop:seriesPHR` negative-parameter dual (`phr.tex:70-84`, Frank `γ₁ < 0`)**:
for negative `d`-monotone Frank generators (`γ₁ < 0`, `3 ≤ d`), `V̄` is nonincreasing, so `α ≺ β`
(`β ⪰^m α`) yields `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_frank_neg_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) {γ₁ : ℝ} (hγ₁ : γ₁ < 0)
    (hψ₁ : IsArchimedeanGenerator n (frankGen γ₁)) (hd : 3 ≤ d)
    (hψ₁_d : IsDMonotoneOn d (Ioi 0) (frankGen γ₁))
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ frankGen γ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (frankGen γ₁) hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  refine phr_series_of_antitoneOn_R hψ₁ hψ₂ hd hψ₁_d
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) ?_ μ₀ hα hβ hmaj
  exact (antitoneOn_frank_R hγ₁).congr fun y hy ↦ by
    rw [deriv_frankGen_archimedeanInv hγ₁.ne hψ₁ hy]

/-- **Proposition `prop:seriesPHR` negative-parameter dual (`phr.tex:70-84`, AMH `γ₁ ∈ (-1, 0)`)**:
for negative `d`-monotone AMH generators (`γ₁ ∈ (-1, 0)`, `3 ≤ d`), `V̄` is nonincreasing, so
`α ≺ β` (`β ⪰^m α`) yields `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem phr_series_amh_neg_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂) {γ₁ : ℝ} (hγ₁ : γ₁ ∈ Ioo (-1 : ℝ) 0)
    (hψ₁ : IsArchimedeanGenerator n (amhGen γ₁)) (hd : 3 ≤ d)
    (hψ₁_d : IsDMonotoneOn d (Ioi 0) (amhGen γ₁))
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ amhGen γ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (amhGen γ₁) hψ₁ (fun i ↦ phrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ phrLaw (β i) (hβ i) μ₀)) := by
  refine phr_series_of_antitoneOn_R hψ₁ hψ₂ hd hψ₁_d
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) ?_ μ₀ hα hβ hmaj
  exact (antitoneOn_amh_R hγ₁).congr fun y hy ↦ by
    rw [deriv_amhGen_archimedeanInv ⟨hγ₁.1, by linarith [hγ₁.2]⟩ hψ₁ hy]

/-- **Proposition (`phr.tex:111-113`)**: coordinatewise stochastic ordering for `(n - k)`-out-of-`n`
systems under the PHR model `T_e`: if `1 ≤ k ≤ n - 1`, `0 < α i ≤ β i`, and `ψ` is `d`-monotone
with `k + 3 ≤ d`, then `X_{n-k:n}(β) ≤_{st} X_{n-k:n}(α)`. -/
theorem phr_kOutOfN_stochDom_of_le {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) (μ₀ : Measure ℝ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hαβ : ∀ i, α i ≤ β i) :
    ProbabilityTheory.IsStochasticallyDominated
      (kOutOfNSystemLaw k hk1 hkn ψ hψ (fun i ↦ phrLaw (β i) (hβ i) μ₀))
      (kOutOfNSystemLaw k hk1 hkn ψ hψ (fun i ↦ phrLaw (α i) (hα i) μ₀)) := by
  refine kOutOfN_stochDom_of_le_of_monotone hk1 hkn hψ hd hψ_d (convex_Ioi (0 : ℝ)) hα hβ hαβ
    (fun i x ↦ cdf_phrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_phrLaw (β i) (hβ i) μ₀ x)
    (fun x ↦ monotoneOn_phrTransform ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩) fun x ↦ ?_
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hF
  · exact Or.inl fun a _ ↦ phrTransform_zero h0
  · exact Or.inr (Or.inl fun a ha ↦ phrTransform_one (mem_Ioi.mp ha) h1)
  · exact Or.inr (Or.inr ⟨fun a ha ↦ phrTransform_mem_Ioo (mem_Ioi.mp ha) hF,
      fun a _ ↦ (hasDerivAt_phrTransform hF a).differentiableAt⟩)

end PHRModel

/-! ### 4. Section 4.2: The PRHR Model (`phr.tex:115-192`) -/

section PRHRModel

/-- **Proposition (`phr.tex:124-126`)**: coordinatewise stochastic ordering for parallel systems
under the PRHR model `T_c`: if `0 < α i ≤ β i` and `φ₁ ∘ ψ₂` is super-additive, then
`X_{n:n}(α) ≤_{st} Y_{n:n}(β)`. -/
theorem prhr_parallel_stochDom_of_le {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hαβ : ∀ i, α i ≤ β i) (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₁ ∘ ψ₂)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ prhrLaw (α i) (hα i) μ₀))
      (parallelSystemLaw ψ₂ hψ₂ (fun i ↦ prhrLaw (β i) (hβ i) μ₀)) :=
  parallel_stochDom_of_le_of_antitone hψ₁ hψ₂ hα hβ hαβ
    (fun i x ↦ cdf_prhrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_prhrLaw (β i) (hβ i) μ₀ x)
    (fun x ↦ antitoneOn_prhrTransform ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩) hsup

/-- **Proposition `prop:exp-parallel-c`, part 1 (`phr.tex:128-142`, Clayton `γ₂ > 0`)**:
for `ψ₂ = claytonGen γ₂` (`γ₂ > 0`), `φ₂ ∘ ψ₁` super-additive, and `β ≺ α` (`α ⪰^m β`), we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem prhr_parallel_clayton_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (claytonGen γ₂) (isArchimedeanGenerator_claytonGen hψ₁.two_le hγ₂)
        (fun i ↦ prhrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ prhrLaw (α i) (hα i) μ₀)) := by
  refine prhr_parallel_of_monotoneOn_R hψ₁ (isArchimedeanGenerator_claytonGen hψ₁.two_le hγ₂)
    (d := 3) (by omega)
    (isArchimedeanGenerator_claytonGen (d := 3) (by omega) hγ₂).isDMonotoneOn hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_clayton_R hγ₂).congr fun y hy ↦ by
    rw [deriv_claytonGen_archimedeanInv hγ₂ hy]

/-- **Proposition `prop:exp-parallel-c`, part 1 (`phr.tex:128-142`, independence limit `γ₂ = 0`)**:
for `ψ₂ = expLaplaceGen`, `φ₂ ∘ ψ₁` super-additive, and `β ≺ α` (`α ⪰^m β`), we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem prhr_parallel_indep_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv expLaplaceGen ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hψ₁.two_le)
        (fun i ↦ prhrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ prhrLaw (α i) (hα i) μ₀)) := by
  refine prhr_parallel_of_monotoneOn_R hψ₁ (isArchimedeanGenerator_expLaplaceGen hψ₁.two_le)
    (d := 3) (by omega) (isArchimedeanGenerator_expLaplaceGen (d := 3) (by omega)).isDMonotoneOn
    hsup ?_ μ₀ hα hβ hmaj
  intro y₁ hy₁ y₂ hy₂ _
  dsimp only
  rw [deriv_expLaplaceGen_archimedeanInv hy₁, deriv_expLaplaceGen_archimedeanInv hy₂,
    div_neg, div_self hy₁.1.ne', div_neg, div_self hy₂.1.ne']

/-- **Proposition `prop:exp-parallel-c`, part 2 (`phr.tex:128-142`, AMH `γ₂ ∈ [0, 1)`)**:
for `ψ₂ = amhGen γ₂` (`0 ≤ γ₂ < 1`), `φ₂ ∘ ψ₁` super-additive, and `β ≺ α` (`α ⪰^m β`), we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem prhr_parallel_amh_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : γ₂ ∈ Ico (0 : ℝ) 1)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ ψ₁))
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (amhGen γ₂) (isArchimedeanGenerator_amhGen hψ₁.two_le hγ₂.1 hγ₂.2)
        (fun i ↦ prhrLaw (β i) (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ prhrLaw (α i) (hα i) μ₀)) := by
  have hgen₂ := isArchimedeanGenerator_amhGen hψ₁.two_le hγ₂.1 hγ₂.2
  refine prhr_parallel_of_monotoneOn_R hψ₁ hgen₂ (d := 3) (by omega)
    (isDMonotoneOn_amhGen (by omega) hγ₂.1 hγ₂.2) hsup ?_ μ₀ hα hβ hmaj
  exact (monotoneOn_amh_R hγ₂).congr fun y hy ↦ by
    rw [deriv_amhGen_archimedeanInv ⟨by linarith [hγ₂.1], hγ₂.2⟩ hgen₂ hy]

/-- **Proposition (`phr.tex:182-184`)**: coordinatewise stochastic ordering for series systems under
the PRHR model `T_c`: if `0 < α i ≤ β i` and `φ₂ ∘ ψ₁` is super-additive, then
`X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem prhr_series_stochDom_of_le {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (μ₀ : Measure ℝ) {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hαβ : ∀ i, α i ≤ β i) (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ (fun i ↦ prhrLaw (α i) (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ prhrLaw (β i) (hβ i) μ₀)) :=
  series_stochDom_of_le_of_antitone hψ₁ hψ₂ hα hβ hαβ
    (fun i x ↦ cdf_prhrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_prhrLaw (β i) (hβ i) μ₀ x)
    (fun x ↦ antitoneOn_prhrTransform ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩) hsup

/-- **Proposition (`phr.tex:189-191`)**: coordinatewise stochastic ordering for `(n - k)`-out-of-`n`
systems under the PRHR model `T_c`: if `1 ≤ k ≤ n - 1`, `0 < α i ≤ β i`, and `ψ` is `d`-monotone
with `k + 3 ≤ d`, then `X_{n-k:n}(α) ≤_{st} X_{n-k:n}(β)`. -/
theorem prhr_kOutOfN_stochDom_of_le {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) (μ₀ : Measure ℝ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hαβ : ∀ i, α i ≤ β i) :
    ProbabilityTheory.IsStochasticallyDominated
      (kOutOfNSystemLaw k hk1 hkn ψ hψ (fun i ↦ prhrLaw (α i) (hα i) μ₀))
      (kOutOfNSystemLaw k hk1 hkn ψ hψ (fun i ↦ prhrLaw (β i) (hβ i) μ₀)) := by
  refine kOutOfN_stochDom_of_le_of_antitone hk1 hkn hψ hd hψ_d (convex_Ioi (0 : ℝ)) hα hβ hαβ
    (fun i x ↦ cdf_prhrLaw (α i) (hα i) μ₀ x) (fun i x ↦ cdf_prhrLaw (β i) (hβ i) μ₀ x)
    (fun x ↦ antitoneOn_prhrTransform ⟨cdf_nonneg μ₀ x, cdf_le_one μ₀ x⟩) fun x ↦ ?_
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hF
  · exact Or.inl fun a ha ↦ prhrTransform_zero (mem_Ioi.mp ha) h0
  · exact Or.inr (Or.inl fun a _ ↦ prhrTransform_one h1)
  · exact Or.inr (Or.inr ⟨fun a ha ↦ prhrTransform_mem_Ioo (mem_Ioi.mp ha) hF,
      fun a _ ↦ (hasDerivAt_prhrTransform hF a).differentiableAt⟩)

end PRHRModel

end Papers.arxiv_2604_26026
