module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Method
import all Papers.arxiv_2608_18391.Method
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Gaussian and Poisson Examples for AQuTe-CUSUM

This module formalizes Section `sec:Examples` (`exp:normal` / `sec:Gaussian` and
`exp:poisson` / `sec:Poisson`) from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`),
verifying `(A2)`–`(A5)` and optimal 1-bit thresholds for the unit-variance Gaussian location
family `N(θ, 1)` and the Poisson family `Poi(θ)`. (The concrete joint `(A1)`–`(A6)` witness for
`N(θ, 1)` lives in `GaussianCdfBounds.lean` and `GaussianWitness.lean`.)

## Main declarations

- Gaussian location family (`sec:Gaussian`, `eq:KLGaussian`):
  `Papers.arxiv_2608_18391.gaussian_bitProb_one`,
  `Papers.arxiv_2608_18391.gaussian_oneBitKL_eq`,
  `Papers.arxiv_2608_18391.gaussian_contDiff_cdf`,
  `Papers.arxiv_2608_18391.gaussian_satisfies_A2`,
  `Papers.arxiv_2608_18391.gaussian_satisfies_A3`,
  `Papers.arxiv_2608_18391.gaussian_satisfies_A4`,
  `Papers.arxiv_2608_18391.gaussian_satisfies_A5`,
  `Papers.arxiv_2608_18391.gaussian_exists_maxOneBitKL`.
- Poisson family (`sec:Poisson`, `exp:poisson`):
  `Papers.arxiv_2608_18391.poissonRealFamily`,
  `Papers.arxiv_2608_18391.poisson_bitProb_one`,
  `Papers.arxiv_2608_18391.poisson_oneBitKL_eq_floor`,
  `Papers.arxiv_2608_18391.poisson_exists_int_opt_thresh`,
  `Papers.arxiv_2608_18391.poisson_satisfies_A3`,
  `Papers.arxiv_2608_18391.poisson_satisfies_A4`,
  `Papers.arxiv_2608_18391.poisson_satisfies_A4_on_int`,
  `Papers.arxiv_2608_18391.poisson_satisfies_A5`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:Gaussian` (`eq:KLGaussian`): `gaussian_bitProb_one`, `gaussian_oneBitKL_eq`,
  `gaussian_contDiff_cdf`, `gaussian_satisfies_A2`–`gaussian_satisfies_A5`,
  `gaussian_exists_maxOneBitKL`.
- Section `sec:Poisson` (`exp:poisson`): `poissonRealFamily`, `poisson_bitProb_one`,
  `poisson_oneBitKL_eq_floor`, `poisson_exists_int_opt_thresh`, `poisson_satisfies_A3`,
  `poisson_satisfies_A4`, `poisson_satisfies_A4_on_int`, `poisson_satisfies_A5`.

## Formalization notes

None in this module; all claims in Section `sec:Examples` hold under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Nat NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Gaussian Location Model `N(θ, 1)` (`sec:Gaussian`, `eq:KLGaussian`) -/

private lemma gaussian_cdf_eq_zero_one (θ τ : ℝ) :
    cdf (gaussianReal θ 1) τ = cdf (gaussianReal 0 1) (τ - θ) := by
  simpa using TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one θ one_ne_zero τ

/-- For the Gaussian location model `N(θ, 1)`, the 1-bit observation probability is
`p_B(1; θ, τ) = Φ(τ - θ)`. -/
theorem gaussian_bitProb_one (θ τ : ℝ) :
    bitProb (fun θ : ℝ ↦ gaussianReal θ 1) 1 θ τ = cdf (gaussianReal 0 1) (τ - θ) := by
  rw [bitProb_one, gaussian_cdf_eq_zero_one]

/-- Equation `eq:KLGaussian`: explicit 1-bit KL divergence for the Gaussian location model
`N(θ, 1)`. -/
theorem gaussian_oneBitKL_eq (θ₀ θ₁ τ : ℝ) :
    oneBitKL (fun θ : ℝ ↦ gaussianReal θ 1) θ₀ θ₁ τ =
      cdf (gaussianReal 0 1) (τ - θ₁) *
          Real.log (cdf (gaussianReal 0 1) (τ - θ₁) / cdf (gaussianReal 0 1) (τ - θ₀)) +
        (1 - cdf (gaussianReal 0 1) (τ - θ₁)) *
          Real.log ((1 - cdf (gaussianReal 0 1) (τ - θ₁)) /
            (1 - cdf (gaussianReal 0 1) (τ - θ₀))) := by
  rw [oneBitKL_def, klDistance_def, binaryKLDiv_def, gaussian_cdf_eq_zero_one θ₁ τ,
    gaussian_cdf_eq_zero_one θ₀ τ]

/-- Joint `C^∞` smoothness of `(θ, τ) ↦ cdf (gaussianReal θ 1) τ` for all `n : ℕ∞`. -/
theorem gaussian_contDiff_cdf :
    ∀ n : ℕ∞, ContDiff ℝ n (fun p : ℝ × ℝ ↦ cdf (gaussianReal p.1 1) p.2) := by
  intro n
  have heq : (fun p : ℝ × ℝ ↦ cdf (gaussianReal p.1 1) p.2) =
      fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) (p.2 - p.1) := by
    ext p; exact gaussian_cdf_eq_zero_one p.1 p.2
  rw [heq]
  exact (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero).comp
    (contDiff_snd.sub contDiff_fst)

/-- Assumption `(A2)` holds for the Gaussian location model `N(θ, 1)` on arbitrary `Θ₁` and
`[τ_min, τ_max]`. -/
theorem gaussian_satisfies_A2 (Θ₁ : Set ℝ) (τ_min τ_max : ℝ) :
    AssumptionA2 (fun θ : ℝ ↦ gaussianReal θ 1) Θ₁ τ_min τ_max := by
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
  rw [contDiffOn_univ]
  exact gaussian_contDiff_cdf 3

/-- Assumption `(A3)` holds for the Gaussian location model `N(θ, 1)` whenever `Θ₁` is compact
and `τ_min ≤ τ_max`. -/
theorem gaussian_satisfies_A3 {Θ₁ : Set ℝ} (hΘ₁ : IsCompact Θ₁) {τ_min τ_max : ℝ}
    (hτ : τ_min ≤ τ_max) :
    AssumptionA3 (fun θ : ℝ ↦ gaussianReal θ 1) Θ₁ τ_min τ_max := by
  rcases Θ₁.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 4, by norm_num, fun _ h ↦ h.elim⟩
  · let K : Set (ℝ × ℝ) := Θ₁ ×ˢ Set.Icc τ_min τ_max
    have hK_comp : IsCompact K := hΘ₁.prod isCompact_Icc
    have hK_ne : K.Nonempty := hne.prod ⟨τ_min, le_rfl, hτ⟩
    let g : ℝ × ℝ → ℝ := fun p ↦
      min (cdf (gaussianReal p.1 1) p.2) (1 - cdf (gaussianReal p.1 1) p.2)
    have hcdf_cont : Continuous (fun p : ℝ × ℝ ↦ cdf (gaussianReal p.1 1) p.2) :=
      (gaussian_contDiff_cdf 0).continuous
    have hg_cont : Continuous g := hcdf_cont.min (continuous_const.sub hcdf_cont)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
    have hm_pos : 0 < g p₀ := lt_min
      (TauCeti.Probability.cdf_gaussianReal_pos p₀.1 one_ne_zero p₀.2)
      (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one p₀.1 one_ne_zero p₀.2))
    refine ⟨min (g p₀) (1 / 4),
      ⟨lt_min hm_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun θ hθ τ hτ_mem ↦ ?_⟩
    have hle : min (g p₀) (1 / 4) ≤ g (θ, τ) :=
      (min_le_left _ _).trans (hp₀_min ⟨hθ, hτ_mem⟩)
    exact ⟨hle.trans (min_le_left _ _),
      by linarith [hle.trans (min_le_right _ _)]⟩

private lemma continuous_binaryKLDiv_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hg1 : ∀ x, g x < 1) :
    Continuous (fun x ↦ binaryKLDiv (f x) (g x)) :=
  continuousOn_binaryKLDiv_prod.comp_continuous (hf.prodMk hg) fun x ↦ ⟨trivial, hg0 x, hg1 x⟩

/-- Assumption `(A4)` (uniform identifiability) holds for the Gaussian location model `N(θ, 1)`
whenever `Θ₁` is compact. -/
theorem gaussian_satisfies_A4 {Θ₁ : Set ℝ} (hΘ₁ : IsCompact Θ₁) (τ_min τ_max : ℝ) :
    AssumptionA4 (fun θ : ℝ ↦ gaussianReal θ 1) Θ₁ τ_min τ_max := by
  intro ε hε
  let K₀ : Set ((ℝ × ℝ) × ℝ) := (Θ₁ ×ˢ Θ₁) ×ˢ Set.Icc τ_min τ_max
  let S : Set ((ℝ × ℝ) × ℝ) := K₀ ∩ {q | ε ≤ |q.1.2 - q.1.1|}
  have hK₀_comp : IsCompact K₀ := (hΘ₁.prod hΘ₁).prod isCompact_Icc
  have hsep_closed : IsClosed {q : (ℝ × ℝ) × ℝ | ε ≤ |q.1.2 - q.1.1|} :=
    isClosed_Ici.preimage ((continuous_snd.comp continuous_fst).sub
      (continuous_fst.comp continuous_fst)).abs
  have hS_comp : IsCompact S := hK₀_comp.inter_right hsep_closed
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨1, zero_lt_one, fun θ hθ u hu τ hτ_mem hsep ↦ ?_⟩
    exfalso
    have hmem : ((θ, u), τ) ∈ S := ⟨⟨⟨hθ, hu⟩, hτ_mem⟩, hsep⟩
    rw [hS_emp] at hmem
    exact hmem
  · let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      klDistance (fun θ : ℝ ↦ gaussianReal θ 1) q.1.1 q.1.2 q.2
    have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) :=
      (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (0 : ℕ∞))).continuous
    have hf1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cdf (gaussianReal 0 1) (q.2 - q.1.1)) :=
      hΦ_cont.comp (continuous_snd.sub (continuous_fst.comp continuous_fst))
    have hf2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cdf (gaussianReal 0 1) (q.2 - q.1.2)) :=
      hΦ_cont.comp (continuous_snd.sub (continuous_snd.comp continuous_fst))
    have hF_cont : Continuous F := by
      have hFeq : F = fun q : (ℝ × ℝ) × ℝ ↦
          binaryKLDiv (cdf (gaussianReal 0 1) (q.2 - q.1.1))
            (cdf (gaussianReal 0 1) (q.2 - q.1.2)) := by
        ext r
        dsimp only [F]
        rw [klDistance_def, gaussian_cdf_eq_zero_one r.1.1 r.2,
          gaussian_cdf_eq_zero_one r.1.2 r.2]
      rw [hFeq]
      exact continuous_binaryKLDiv_comp hf1 hf2
        (fun q ↦ TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
        (fun q ↦ TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)
    obtain ⟨q₀, hq₀, hq₀_min⟩ := hS_comp.exists_isMinOn hS_ne hF_cont.continuousOn
    have hne_par : q₀.1.1 ≠ q₀.1.2 := by
      intro heq
      have h0 : ε ≤ |(0 : ℝ)| := by simpa [heq] using hq₀.2
      rw [abs_zero] at h0
      linarith
    have hne_cdf : cdf (gaussianReal q₀.1.1 1) q₀.2 ≠ cdf (gaussianReal q₀.1.2 1) q₀.2 := by
      rw [gaussian_cdf_eq_zero_one q₀.1.1 q₀.2, gaussian_cdf_eq_zero_one q₀.1.2 q₀.2]
      intro heq
      have hinj := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective heq
      exact hne_par (by linarith)
    have hc_pos : 0 < F q₀ := by
      rw [show F q₀ = binaryKLDiv (cdf (gaussianReal q₀.1.1 1) q₀.2)
          (cdf (gaussianReal q₀.1.2 1) q₀.2) from klDistance_def _ _ _ _]
      exact (binaryKLDiv_pos_iff
        ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
        ⟨TauCeti.Probability.cdf_gaussianReal_pos _ one_ne_zero _,
          TauCeti.Probability.cdf_gaussianReal_lt_one _ one_ne_zero _⟩).mpr hne_cdf
    refine ⟨F q₀, hc_pos, fun θ hθ u hu τ hτ_mem hsep ↦ ?_⟩
    exact show F q₀ ≤ F ((θ, u), τ) from hq₀_min ⟨⟨⟨hθ, hu⟩, hτ_mem⟩, hsep⟩

private lemma gaussian_hasDerivAt_cdf_theta (θ τ : ℝ) :
    HasDerivAt (fun t ↦ cdf (gaussianReal t 1) τ) (-gaussianPDFReal 0 1 (τ - θ)) θ := by
  have heq : (fun t ↦ cdf (gaussianReal t 1) τ) =
      fun t ↦ cdf (gaussianReal 0 1) (τ - t) := by
    ext t; exact gaussian_cdf_eq_zero_one t τ
  rw [heq]
  have h := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (τ - θ)).comp θ
    ((hasDerivAt_id' θ).const_sub τ)
  simpa [Function.comp_def] using h

/-- Assumption `(A5)` (uniform 1-bit Fisher information lower bound at `θ₁`) holds for the
Gaussian location model `N(θ, 1)` on every closed interval `[τ_min, τ_max]`. -/
theorem gaussian_satisfies_A5 (θ₁ : ℝ) {τ_min τ_max : ℝ} (hτ : τ_min ≤ τ_max) :
    AssumptionA5 (fun θ : ℝ ↦ gaussianReal θ 1) θ₁ τ_min τ_max := by
  let I : ℝ → ℝ := fun τ ↦
    (gaussianPDFReal 0 1 (τ - θ₁)) ^ 2 /
      (cdf (gaussianReal 0 1) (τ - θ₁) * (1 - cdf (gaussianReal 0 1) (τ - θ₁)))
  have hpdf_cont : Continuous (fun τ : ℝ ↦ gaussianPDFReal 0 1 (τ - θ₁)) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (0 : ℕ∞))).continuous.comp
      (continuous_id.sub continuous_const)
  have hcdf_cont : Continuous (fun τ : ℝ ↦ cdf (gaussianReal 0 1) (τ - θ₁)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (0 : ℕ∞))).continuous.comp
      (continuous_id.sub continuous_const)
  have hI_cont : Continuous I := by
    refine (hpdf_cont.pow 2).div (hcdf_cont.mul (continuous_const.sub hcdf_cont)) fun τ ↦ ?_
    exact (mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
      (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _))).ne'
  obtain ⟨τ₀, _, hτ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨τ_min, le_rfl, hτ⟩ hI_cont.continuousOn
  have hI₀_pos : 0 < I τ₀ := div_pos
    (sq_pos_of_pos (gaussianPDFReal_pos 0 1 (τ₀ - θ₁) one_ne_zero))
    (mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
      (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)))
  refine ⟨I τ₀, hI₀_pos, fun τ hτ_mem ↦ ?_⟩
  have hderiv : deriv (fun θ ↦ cdf (gaussianReal θ 1) τ) θ₁ = -gaussianPDFReal 0 1 (τ - θ₁) :=
    (gaussian_hasDerivAt_cdf_theta θ₁ τ).deriv
  have hsq : (deriv (fun θ ↦ cdf (gaussianReal θ 1) τ) θ₁) ^ 2 =
      (gaussianPDFReal 0 1 (τ - θ₁)) ^ 2 := by
    rw [hderiv, neg_sq]
  rw [hsq, gaussian_cdf_eq_zero_one]
  exact hτ₀_min hτ_mem

/-- Existence of a KL-optimal 1-bit threshold in `[τ_min, τ_max]` for `N(θ, 1)`. -/
theorem gaussian_exists_maxOneBitKL (θ₀ θ₁ : ℝ) {τ_min τ_max : ℝ} (hτ : τ_min ≤ τ_max) :
    ∃ τ ∈ Set.Icc τ_min τ_max,
      oneBitKL (fun θ : ℝ ↦ gaussianReal θ 1) θ₀ θ₁ τ =
        maxOneBitKL (fun θ : ℝ ↦ gaussianReal θ 1) θ₀ θ₁ τ_min τ_max := by
  refine exists_maxOneBitKL_eq hτ ?_
  have hcdf_cont : Continuous (fun τ : ℝ ↦ cdf (gaussianReal 0 1) (τ - θ₁)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (0 : ℕ∞))).continuous.comp
      (continuous_id.sub continuous_const)
  have hcdf0_cont : Continuous (fun τ : ℝ ↦ cdf (gaussianReal 0 1) (τ - θ₀)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (0 : ℕ∞))).continuous.comp
      (continuous_id.sub continuous_const)
  have hcomp_cont : Continuous (fun τ : ℝ ↦
      binaryKLDiv (cdf (gaussianReal 0 1) (τ - θ₁)) (cdf (gaussianReal 0 1) (τ - θ₀))) :=
    continuous_binaryKLDiv_comp hcdf_cont hcdf0_cont
      (fun τ ↦ TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)
      (fun τ ↦ TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _)
  have heq : oneBitKL (fun θ : ℝ ↦ gaussianReal θ 1) θ₀ θ₁ = fun τ : ℝ ↦
      binaryKLDiv (cdf (gaussianReal 0 1) (τ - θ₁)) (cdf (gaussianReal 0 1) (τ - θ₀)) := by
    ext τ
    rw [oneBitKL_def, klDistance_def, gaussian_cdf_eq_zero_one θ₁ τ,
      gaussian_cdf_eq_zero_one θ₀ τ]
  rw [heq]
  exact hcomp_cont.continuousOn

/-! ### 2. Poisson Model `Poi(θ)` (`sec:Poisson`, `exp:poisson`) -/

/-- The real-valued Poisson parametric family `θ ↦ Poi(max θ 0)` realized as the pushforward of
`poissonMeasure θ.toNNReal` along `Nat.cast : ℕ → ℝ`. -/
noncomputable def poissonRealFamily (θ : ℝ) : Measure ℝ :=
  (poissonMeasure θ.toNNReal).map Nat.cast

theorem poissonRealFamily_def (θ : ℝ) :
    poissonRealFamily θ = (poissonMeasure θ.toNNReal).map Nat.cast := (rfl)

instance isProbabilityMeasure_poissonRealFamily (θ : ℝ) :
    IsProbabilityMeasure (poissonRealFamily θ) := by
  rw [poissonRealFamily_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mpr inferInstance

private lemma poisson_cdf_eq (θ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    cdf (poissonRealFamily θ) τ =
      1 - TauCeti.regularizedGamma ((⌊τ⌋₊ : ℝ) + 1) (θ.toNNReal : ℝ) := by
  rw [poissonRealFamily_def]
  exact TauCeti.Probability.cdf_map_cast_poissonMeasure θ.toNNReal hτ

/-- For the Poisson model `Poi(θ)` with `0 ≤ θ` and `0 ≤ τ`, the 1-bit observation probability is
`∑ k ≤ ⌊τ⌋₊, exp(-θ) * θ ^ k / k!`. -/
theorem poisson_bitProb_one {θ τ : ℝ} (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) :
    bitProb poissonRealFamily 1 θ τ =
      ∑ k ∈ Finset.range (⌊τ⌋₊ + 1), Real.exp (-θ) * θ ^ k / (k ! : ℝ) := by
  rw [bitProb_one, poisson_cdf_eq θ hτ,
    ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton θ.toNNReal ⌊τ⌋₊]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal θ hθ]

/-- The 1-bit KL divergence for the Poisson family depends on `τ ≥ 0` only through `⌊τ⌋₊`. -/
theorem poisson_oneBitKL_eq_floor (θ₀ θ₁ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    oneBitKL poissonRealFamily θ₀ θ₁ τ = oneBitKL poissonRealFamily θ₀ θ₁ (⌊τ⌋₊ : ℝ) := by
  rw [oneBitKL_def, klDistance_def, oneBitKL_def, klDistance_def,
    poisson_cdf_eq θ₁ hτ, poisson_cdf_eq θ₀ hτ,
    poisson_cdf_eq θ₁ (Nat.cast_nonneg _), poisson_cdf_eq θ₀ (Nat.cast_nonneg _),
    Nat.floor_natCast]

private lemma poisson_oneBitKL_image_eq (θ₀ θ₁ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) :
    oneBitKL poissonRealFamily θ₀ θ₁ '' Set.Icc τ_min τ_max =
      (fun k : ℕ ↦ oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ)) ''
        ↑(Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊) := by
  ext y
  constructor
  · rintro ⟨τ, hτ_mem, rfl⟩
    have hτ_nn : 0 ≤ τ := hτ₀.trans hτ_mem.1
    refine ⟨⌊τ⌋₊, ?_, (poisson_oneBitKL_eq_floor θ₀ θ₁ hτ_nn).symm⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.floor_mono hτ_mem.1, Nat.floor_mono hτ_mem.2⟩
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hlt
    · exact ⟨τ_min, ⟨le_rfl, hτ⟩, poisson_oneBitKL_eq_floor θ₀ θ₁ hτ₀⟩
    · have hk_ge : τ_min ≤ (k : ℝ) := by
        have h1 : τ_min < (⌊τ_min⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one τ_min
        have h2 : (⌊τ_min⌋₊ + 1 : ℕ) ≤ k := hlt
        have h3 : ((⌊τ_min⌋₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h2
        linarith
      have hk_le : (k : ℝ) ≤ τ_max := by
        have h1 : ((k : ℕ) : ℝ) ≤ (⌊τ_max⌋₊ : ℝ) := by exact_mod_cast hk.2
        exact h1.trans (Nat.floor_le (hτ₀.trans hτ))
      exact ⟨(k : ℝ), ⟨hk_ge, hk_le⟩, rfl⟩

/-- On `[τ_min, τ_max]` with `0 ≤ τ_min ≤ τ_max`, the Poisson 1-bit KL maximization reduces to a
finite maximum over integer cutoffs `k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊`. -/
theorem poisson_exists_int_opt_thresh_general (θ₀ θ₁ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) :
    ∃ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊,
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) =
        maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max := by
  have hne : (Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊).Nonempty :=
    ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hτ⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)
    (fun j : ℕ ↦ oneBitKL poissonRealFamily θ₀ θ₁ (j : ℝ)) hne
  refine ⟨k, hk, ?_⟩
  rw [maxOneBitKL_def, poisson_oneBitKL_image_eq θ₀ θ₁ hτ₀ hτ]
  have him_ne : ((fun j : ℕ ↦ oneBitKL poissonRealFamily θ₀ θ₁ (j : ℝ)) ''
      ↑(Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨_, j, hj, rfl⟩
  have him_bdd : BddAbove ((fun j : ℕ ↦ oneBitKL poissonRealFamily θ₀ θ₁ (j : ℝ)) ''
      ↑(Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)) := by
    refine ⟨oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ), ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact hmax j hj
  refine le_antisymm (le_csSup him_bdd ⟨k, hk, rfl⟩) (csSup_le him_ne ?_)
  rintro _ ⟨j, hj, rfl⟩
  exact hmax j hj

/-- When `τ_min` is a nonnegative integer (as in `exp:poisson`), the optimal Poisson threshold is
attained at an integer cutoff `k ∈ {⌈τ_min⌉, …, ⌊τ_max⌋}` inside `[τ_min, τ_max]`. -/
theorem poisson_exists_int_opt_thresh (θ₀ θ₁ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) (h_int : ∃ n : ℕ, τ_min = n) :
    ∃ k ∈ Finset.Icc ⌈τ_min⌉₊ ⌊τ_max⌋₊,
      (k : ℝ) ∈ Set.Icc τ_min τ_max ∧
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) =
        maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max := by
  obtain ⟨n, rfl⟩ := h_int
  obtain ⟨k, hk, hmax⟩ := poisson_exists_int_opt_thresh_general θ₀ θ₁ hτ₀ hτ
  rw [Nat.floor_natCast] at hk
  have hk' : k ∈ Finset.Icc ⌈(n : ℝ)⌉₊ ⌊τ_max⌋₊ := by
    rwa [Nat.ceil_natCast]
  have hmem : (k : ℝ) ∈ Set.Icc (n : ℝ) τ_max := by
    simp only [Finset.mem_Icc] at hk
    refine ⟨by exact_mod_cast hk.1, ?_⟩
    exact (show (k : ℝ) ≤ (⌊τ_max⌋₊ : ℝ) by exact_mod_cast hk.2).trans
      (Nat.floor_le (hτ₀.trans hτ))
  exact ⟨k, hk', hmem, hmax⟩

/-- The AQuTe optimal threshold `aquteOptThresh` attains `maxOneBitKL` for the Poisson family
whenever `0 ≤ τ_min ≤ τ_max`. -/
theorem poisson_aquteOptThresh_eq_max (θ₀ θ₁ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) :
    oneBitKL poissonRealFamily θ₀ θ₁
        (aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ₁) =
      maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max := by
  obtain ⟨k, hk, hmax⟩ := poisson_exists_int_opt_thresh_general θ₀ θ₁ hτ₀ hτ
  have him : oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) ∈
      oneBitKL poissonRealFamily θ₀ θ₁ '' Set.Icc τ_min τ_max := by
    rw [poisson_oneBitKL_image_eq θ₀ θ₁ hτ₀ hτ]
    exact ⟨k, hk, rfl⟩
  obtain ⟨τ_star, hτ_star, hτ_eq⟩ := him
  have hbdd : BddAbove (oneBitKL poissonRealFamily θ₀ θ₁ '' Set.Icc τ_min τ_max) := by
    rw [poisson_oneBitKL_image_eq θ₀ θ₁ hτ₀ hτ]
    exact ((Finset.finite_toSet _).image _).bddAbove
  have hex : ∃ τ ∈ Set.Icc τ_min τ_max, ∀ τ' ∈ Set.Icc τ_min τ_max,
      oneBitKL poissonRealFamily θ₀ θ₁ τ' ≤ oneBitKL poissonRealFamily θ₀ θ₁ τ := by
    refine ⟨τ_star, hτ_star, fun τ' hτ' ↦ ?_⟩
    have hle := oneBitKL_le_maxOneBitKL hbdd hτ'
    rwa [← hmax, ← hτ_eq] at hle
  have h1 : oneBitKL poissonRealFamily θ₀ θ₁ τ_star ≤
      oneBitKL poissonRealFamily θ₀ θ₁
        (aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ₁) :=
    aquteOptThresh_max hex hτ_star
  have h2 : oneBitKL poissonRealFamily θ₀ θ₁
      (aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ₁) ≤
      oneBitKL poissonRealFamily θ₀ θ₁ τ_star := by
    have hmem_opt : aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ₁ ∈ Set.Icc τ_min τ_max :=
      aquteOptThresh_mem (P_X := poissonRealFamily) (θ₀ := θ₀) (θ := θ₁) hτ
    have hle := oneBitKL_le_maxOneBitKL hbdd hmem_opt
    rwa [← hmax, ← hτ_eq] at hle
  linarith

/-- Assumption `(A3)` holds for the Poisson family `Poi(θ)` on any compact `Θ₁ ⊆ (0, ∞)` and
interval `[τ_min, τ_max]` with `0 ≤ τ_min ≤ τ_max`. -/
theorem poisson_satisfies_A3 {Θ₁ : Set ℝ} (hΘ₁ : IsCompact Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    {τ_min τ_max : ℝ} (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) :
    AssumptionA3 poissonRealFamily Θ₁ τ_min τ_max := by
  rcases Θ₁.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 4, by norm_num, fun _ h ↦ h.elim⟩
  · let g : ℝ → ℝ := fun θ ↦
      min (1 - TauCeti.regularizedGamma ((⌊τ_min⌋₊ : ℝ) + 1) θ)
        (TauCeti.regularizedGamma ((⌊τ_max⌋₊ : ℝ) + 1) θ)
    have hg_cont : Continuous g :=
      (continuous_const.sub (TauCeti.continuous_regularizedGamma _)).min
        (TauCeti.continuous_regularizedGamma _)
    obtain ⟨θ₀, hθ₀, hθ₀_min⟩ := hΘ₁.exists_isMinOn hne hg_cont.continuousOn
    have hm_pos : 0 < g θ₀ := lt_min
      (sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _))
      (TauCeti.regularizedGamma_pos (by positivity) (hΘ₁_pos hθ₀))
    refine ⟨min (g θ₀) (1 / 4),
      ⟨lt_min hm_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun θ hθ τ hτ_mem ↦ ?_⟩
    have hθ_pos : 0 < θ := hΘ₁_pos hθ
    have hδ_le : min (g θ₀) (1 / 4) ≤ g θ := (min_le_left _ _).trans (hθ₀_min hθ)
    have hcdf_min : cdf (poissonRealFamily θ) τ_min =
        1 - TauCeti.regularizedGamma ((⌊τ_min⌋₊ : ℝ) + 1) θ := by
      rw [poisson_cdf_eq θ hτ₀, Real.coe_toNNReal θ hθ_pos.le]
    have hcdf_max : 1 - cdf (poissonRealFamily θ) τ_max =
        TauCeti.regularizedGamma ((⌊τ_max⌋₊ : ℝ) + 1) θ := by
      rw [poisson_cdf_eq θ (hτ₀.trans hτ), Real.coe_toNNReal θ hθ_pos.le]; ring
    have hmono_min : cdf (poissonRealFamily θ) τ_min ≤ cdf (poissonRealFamily θ) τ :=
      (monotone_cdf (poissonRealFamily θ)) hτ_mem.1
    have hmono_max : cdf (poissonRealFamily θ) τ ≤ cdf (poissonRealFamily θ) τ_max :=
      (monotone_cdf (poissonRealFamily θ)) hτ_mem.2
    refine ⟨?_, ?_⟩
    · calc min (g θ₀) (1 / 4)
          ≤ g θ := hδ_le
        _ ≤ 1 - TauCeti.regularizedGamma ((⌊τ_min⌋₊ : ℝ) + 1) θ := min_le_left _ _
        _ = cdf (poissonRealFamily θ) τ_min := hcdf_min.symm
        _ ≤ cdf (poissonRealFamily θ) τ := hmono_min
    · have h1 : min (g θ₀) (1 / 4) ≤ 1 - cdf (poissonRealFamily θ) τ_max := by
        calc min (g θ₀) (1 / 4)
            ≤ g θ := hδ_le
          _ ≤ TauCeti.regularizedGamma ((⌊τ_max⌋₊ : ℝ) + 1) θ := min_le_right _ _
          _ = 1 - cdf (poissonRealFamily θ) τ_max := hcdf_max.symm
      linarith

/-- Derivative of `θ ↦ cdf (poissonRealFamily θ) τ` at any `θ > 0` for `τ ≥ 0`:
`-(θ ^ ⌊τ⌋₊ * exp(-θ) / ⌊τ⌋₊!)`. -/
theorem poisson_hasDerivAt_cdf_theta {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    HasDerivAt (fun t ↦ cdf (poissonRealFamily t) τ)
      (-(θ ^ ⌊τ⌋₊ * Real.exp (-θ) / (⌊τ⌋₊ ! : ℝ))) θ := by
  have hs : (0 : ℝ) < (⌊τ⌋₊ : ℝ) + 1 := by positivity
  have hgam := TauCeti.hasDerivAt_regularizedGamma hs hθ
  have hsub := (hasDerivAt_const θ (1 : ℝ)).sub hgam
  rw [zero_sub] at hsub
  have hpow : θ ^ (((⌊τ⌋₊ : ℝ) + 1) - 1) = θ ^ ⌊τ⌋₊ := by
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hG : Real.Gamma ((⌊τ⌋₊ : ℝ) + 1) = (⌊τ⌋₊ ! : ℝ) := Real.Gamma_nat_eq_factorial ⌊τ⌋₊
  rw [hpow, hG] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hθ] with t ht
  simp only [Pi.sub_apply]
  rw [poisson_cdf_eq t hτ, Real.coe_toNNReal t ht.le]

/-- For every `τ ≥ 0`, `θ ↦ cdf (poissonRealFamily θ) τ` is strictly decreasing on `[0, ∞)`. -/
theorem poisson_strictAntiOn_cdf_theta {τ : ℝ} (hτ : 0 ≤ τ) :
    StrictAntiOn (fun θ ↦ cdf (poissonRealFamily θ) τ) (Set.Ici 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [poisson_cdf_eq θ₁ hτ, poisson_cdf_eq θ₂ hτ, Real.coe_toNNReal θ₁ hθ₁,
    Real.coe_toNNReal θ₂ hθ₂]
  have hmono := TauCeti.strictMonoOn_regularizedGamma
    (by positivity : (0 : ℝ) < (⌊τ⌋₊ : ℝ) + 1) hθ₁ hθ₂ hlt
  linarith

/-- Assumption `(A4)` (uniform identifiability) holds for the Poisson family `Poi(θ)` on any
compact `Θ₁ ⊆ (0, ∞)` and `[τ_min, τ_max]` with `0 ≤ τ_min ≤ τ_max`. -/
theorem poisson_satisfies_A4 {Θ₁ : Set ℝ} (hΘ₁ : IsCompact Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    {τ_min τ_max : ℝ} (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) :
    AssumptionA4 poissonRealFamily Θ₁ τ_min τ_max := by
  intro ε hε
  let K : Set (ℝ × ℝ) := (Θ₁ ×ˢ Θ₁) ∩ {p | ε ≤ |p.2 - p.1|}
  have hK_comp : IsCompact K :=
    (hΘ₁.prod hΘ₁).inter_right (isClosed_Ici.preimage (continuous_snd.sub continuous_fst).abs)
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun θ hθ u hu τ _ hsep ↦ ?_⟩
    exfalso
    have hmem : (θ, u) ∈ K := ⟨⟨hθ, hu⟩, hsep⟩
    rw [hK_emp] at hmem
    exact hmem
  · have hc_pos : ∀ k : ℕ, ∃ c > 0, ∀ θ ∈ Θ₁, ∀ u ∈ Θ₁, ε ≤ |u - θ| →
        c ≤ klDistance poissonRealFamily θ u (k : ℝ) := by
      intro k
      let g : ℝ → ℝ := fun θ ↦ 1 - TauCeti.regularizedGamma ((k : ℝ) + 1) θ
      have hg_cont : Continuous g :=
        continuous_const.sub (TauCeti.continuous_regularizedGamma ((k : ℝ) + 1))
      let F : ℝ × ℝ → ℝ := fun p ↦ klDistance poissonRealFamily p.1 p.2 (k : ℝ)
      have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ binaryKLDiv (g p.1) (g p.2)) K := by
        have hcomp : ContinuousOn ((Function.uncurry binaryKLDiv) ∘
            fun p : ℝ × ℝ ↦ (g p.1, g p.2)) K := by
          refine continuousOn_binaryKLDiv_prod.comp
            ((hg_cont.comp continuous_fst).prodMk (hg_cont.comp continuous_snd)).continuousOn
            fun p hp ↦ ?_
          exact ⟨trivial, sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _),
            sub_lt_self _ (TauCeti.regularizedGamma_pos (by positivity) (hΘ₁_pos hp.1.2))⟩
        exact hcomp
      have hF_cont : ContinuousOn F K := by
        refine hG_cont.congr fun p hp ↦ ?_
        rw [show F p = binaryKLDiv (cdf (poissonRealFamily p.1) (k : ℝ))
            (cdf (poissonRealFamily p.2) (k : ℝ)) from klDistance_def _ _ _ _,
          poisson_cdf_eq p.1 (Nat.cast_nonneg k), poisson_cdf_eq p.2 (Nat.cast_nonneg k),
          Real.coe_toNNReal p.1 (hΘ₁_pos hp.1.1).le,
          Real.coe_toNNReal p.2 (hΘ₁_pos hp.1.2).le, Nat.floor_natCast]
      obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont
      have hne_par : p₀.1 ≠ p₀.2 := by
        intro heq
        have h0 : ε ≤ |(0 : ℝ)| := by simpa [heq] using hp₀.2
        rw [abs_zero] at h0
        linarith
      have hne_cdf : cdf (poissonRealFamily p₀.1) (k : ℝ) ≠
          cdf (poissonRealFamily p₀.2) (k : ℝ) := by
        intro heq
        exact hne_par ((poisson_strictAntiOn_cdf_theta (Nat.cast_nonneg k)).injOn
          (hΘ₁_pos hp₀.1.1).le (hΘ₁_pos hp₀.1.2).le heq)
      have hpos_val : 0 < F p₀ := by
        rw [show F p₀ = binaryKLDiv (cdf (poissonRealFamily p₀.1) (k : ℝ))
            (cdf (poissonRealFamily p₀.2) (k : ℝ)) from klDistance_def _ _ _ _]
        refine (binaryKLDiv_pos_iff ⟨cdf_nonneg _ _, cdf_le_one _ _⟩ ?_).mpr hne_cdf
        have hp2 : 0 < p₀.2 := hΘ₁_pos hp₀.1.2
        rw [poisson_cdf_eq p₀.2 (Nat.cast_nonneg k), Real.coe_toNNReal p₀.2 hp2.le,
          Nat.floor_natCast]
        exact ⟨sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _),
          sub_lt_self _ (TauCeti.regularizedGamma_pos (by positivity) hp2)⟩
      refine ⟨F p₀, hpos_val, fun θ hθ u hu hsep ↦ ?_⟩
      exact show F p₀ ≤ F (θ, u) from hp₀_min ⟨⟨hθ, hu⟩, hsep⟩
    choose c hc_pos hc_le using hc_pos
    let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
    have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hτ⟩⟩
    obtain ⟨k₀, _, hk₀_min⟩ := S_idx.exists_min_image c hS_ne
    refine ⟨c k₀, hc_pos k₀, fun θ hθ u hu τ hτ_mem hsep ↦ ?_⟩
    have hk_mem : ⌊τ⌋₊ ∈ S_idx :=
      Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ_mem.1, Nat.floor_mono hτ_mem.2⟩
    have hkeq : klDistance poissonRealFamily θ u τ =
        klDistance poissonRealFamily θ u (⌊τ⌋₊ : ℝ) := by
      have hτ_nn : 0 ≤ τ := hτ₀.trans hτ_mem.1
      rw [klDistance_def, klDistance_def, poisson_cdf_eq θ hτ_nn, poisson_cdf_eq u hτ_nn,
        poisson_cdf_eq θ (Nat.cast_nonneg _), poisson_cdf_eq u (Nat.cast_nonneg _),
        Nat.floor_natCast]
    rw [hkeq]
    exact (hk₀_min ⌊τ⌋₊ hk_mem).trans (hc_le ⌊τ⌋₊ θ hθ u hu hsep)

/-- Assumption `(A4)` holds for the Poisson family `Poi(θ)` at every integer cutoff `k : ℕ`. -/
theorem poisson_satisfies_A4_on_int {Θ₁ : Set ℝ} (hΘ₁ : IsCompact Θ₁)
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (k : ℕ) :
    AssumptionA4 poissonRealFamily Θ₁ (k : ℝ) (k : ℝ) :=
  poisson_satisfies_A4 hΘ₁ hΘ₁_pos (Nat.cast_nonneg k) le_rfl

/-- Assumption `(A5)` holds for the Poisson family `Poi(θ)` on `[τ_min, τ_max]` whenever `0 < θ₁`
and `0 ≤ τ_min ≤ τ_max`. -/
theorem poisson_satisfies_A5_Icc {θ₁ : ℝ} (hθ₁ : 0 < θ₁) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hτ : τ_min ≤ τ_max) :
    AssumptionA5 poissonRealFamily θ₁ τ_min τ_max := by
  let I : ℕ → ℝ := fun k ↦
    (θ₁ ^ k * Real.exp (-θ₁) / (k ! : ℝ)) ^ 2 /
      (cdf (poissonRealFamily θ₁) (k : ℝ) * (1 - cdf (poissonRealFamily θ₁) (k : ℝ)))
  have hI_pos : ∀ k : ℕ, 0 < I k := fun k ↦ by
    have hcdf_pos : 0 < cdf (poissonRealFamily θ₁) (k : ℝ) := by
      rw [poisson_cdf_eq θ₁ (Nat.cast_nonneg k), Real.coe_toNNReal θ₁ hθ₁.le, Nat.floor_natCast]
      exact sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)
    have hcdf_lt : cdf (poissonRealFamily θ₁) (k : ℝ) < 1 := by
      rw [poisson_cdf_eq θ₁ (Nat.cast_nonneg k), Real.coe_toNNReal θ₁ hθ₁.le, Nat.floor_natCast]
      exact sub_lt_self _ (TauCeti.regularizedGamma_pos (by positivity) hθ₁)
    refine div_pos (sq_pos_of_pos ?_) (mul_pos hcdf_pos (sub_pos.mpr hcdf_lt))
    positivity
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hτ⟩⟩
  obtain ⟨k₀, _, hk₀_min⟩ := S_idx.exists_min_image I hS_ne
  refine ⟨I k₀, hI_pos k₀, fun τ hτ_mem ↦ ?_⟩
  have hτ_nn : 0 ≤ τ := hτ₀.trans hτ_mem.1
  have hderiv : deriv (fun θ ↦ cdf (poissonRealFamily θ) τ) θ₁ =
      -(θ₁ ^ ⌊τ⌋₊ * Real.exp (-θ₁) / (⌊τ⌋₊ ! : ℝ)) :=
    (poisson_hasDerivAt_cdf_theta hθ₁ hτ_nn).deriv
  have hcdf_eq : cdf (poissonRealFamily θ₁) τ = cdf (poissonRealFamily θ₁) (⌊τ⌋₊ : ℝ) := by
    rw [poisson_cdf_eq θ₁ hτ_nn, poisson_cdf_eq θ₁ (Nat.cast_nonneg _), Nat.floor_natCast]
  have hfloor_mem : ⌊τ⌋₊ ∈ S_idx :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ_mem.1, Nat.floor_mono hτ_mem.2⟩
  calc I k₀
      ≤ I ⌊τ⌋₊ := hk₀_min ⌊τ⌋₊ hfloor_mem
    _ = (deriv (fun θ ↦ cdf (poissonRealFamily θ) τ) θ₁) ^ 2 /
          (cdf (poissonRealFamily θ₁) τ * (1 - cdf (poissonRealFamily θ₁) τ)) := by
        simp only [I, hderiv, neg_sq, hcdf_eq]

/-- Assumption `(A5)` holds for the Poisson family `Poi(θ)` on `[0, τ_max]` whenever `0 < θ₁` and
`0 ≤ τ_max`. -/
theorem poisson_satisfies_A5 {θ₁ : ℝ} (hθ₁ : 0 < θ₁) {τ_max : ℝ} (hτ : 0 ≤ τ_max) :
    AssumptionA5 poissonRealFamily θ₁ 0 τ_max :=
  poisson_satisfies_A5_Icc hθ₁ le_rfl hτ

end Papers.arxiv_2608_18391
