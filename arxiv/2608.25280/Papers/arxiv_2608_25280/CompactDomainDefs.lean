module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.GaussianAndAuxKernel
public import PaperLib.Probability.Coupling.DriftDoeblinErgodicity

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact-Domain Algorithm 1 Box Carriers, Truncated Posterior, and Kernels

This module introduces the compact parameter-and-scale box carriers (`BoxTheta`, `BoxLatent`,
`BoxChainState`), the truncated augmented ERGM posterior with its two-way Gibbs disintegration,
and the truncated Algorithm 1 population exchange–Gibbs transition kernels used in
`CompactDomainContraction.lean` to establish uniform Doeblin minorization, $\tau(P) < 1$, and the
sharp $H$-chain stationary perturbation bound from Section 3 of Han, Modisette, Li, and Haque
(`arXiv:2608.25280v1`).

## Main declarations

* `boxTheta`, `boxLatent`, `BoxTheta`, `BoxLatent`, `BoxChainState`, `boxThetaVol`,
  `boxLatentVol`, `unifBoxTheta`, `unifBoxLatent`: compact parameter-and-scale boxes, Lebesgue
  subspace measures, and normalized uniform probability measures.
* `truncErgmAugPosteriorMeasure`, `truncCondThetaKernel`, `truncCondLatentKernel`,
  `truncThetaMarginal`, `truncLatentMarginal`, `truncErgmAugPosteriorMeasure_eq_compProd`,
  `truncErgmAugPosteriorMeasure_eq_swap_compProd`: truncated augmented posterior propriety and
  two-way Gibbs disintegrations.
* `truncBoxProposalKernel`, `truncStageOneCondKernel`, `isReversible_truncStageOneCondKernel`,
  `truncPopChainSliceKernel`, `idealTruncPopChainSliceKernel`, `truncPopExchangeGibbsKernel`,
  `idealTruncPopExchangeGibbsKernel`, `theorem_ideal_truncPop_invariance`,
  `prop_auxiliary_perturbation_one_step_trunc`: truncated Algorithm 1 Markov kernels, detailed
  balance, product invariance, and sharp $H$-chain one-step perturbation bound.

## Source correspondence

* `main.tex` (`\label{sec:algorithms}`, Section 3):
  compact-domain Algorithm 1, Theorem 3, and Proposition 2: see `Papers/arxiv_2608_25280/README.md`
  (`## Formalization Notes`) and `CompactDomainContraction.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25280

/-- Parameter box $[-R, R]^p$ as a subset of $\mathbb{R}^p$. -/
def boxTheta (p : ℕ) (R : ℝ) : Set (Fin p → ℝ) := {θ | ∀ j, |θ j| ≤ R}

/-- Latent-scale box $[1 + \delta, T]^p$ as a subset of $\mathbb{R}^p$. -/
def boxLatent (p : ℕ) (δ T : ℝ) : Set (Fin p → ℝ) :=
  {t | ∀ j, 1 + δ ≤ t j ∧ t j ≤ T}

/-- Compact parameter box $\Theta_R = [-R, R]^p \subseteq \mathbb{R}^p$. -/
abbrev BoxTheta (p : ℕ) (R : ℝ) := {θ : Fin p → ℝ // θ ∈ boxTheta p R}

/-- Compact latent-scale box $T_{\delta, T} = [1 + \delta, T]^p \subseteq (1, \infty)^p$. -/
abbrev BoxLatent (p : ℕ) (δ T : ℝ) := {t : Fin p → ℝ // t ∈ boxLatent p δ T}

/-- Single-chain truncated augmented state space $\Theta_R \times T_{\delta, T}$. -/
abbrev BoxChainState (p : ℕ) (R δ T : ℝ) := BoxTheta p R × BoxLatent p δ T

end Papers.arxiv_2608_25280

end

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Compact Parameter-and-Scale Box Carriers and Reference Measures -/

theorem boxTheta_def (p : ℕ) (R : ℝ) : boxTheta p R = {θ | ∀ j, |θ j| ≤ R} := by rfl

@[simp]
theorem mem_boxTheta {p : ℕ} {R : ℝ} {θ : Fin p → ℝ} :
    θ ∈ boxTheta p R ↔ ∀ j, |θ j| ≤ R := Iff.rfl

theorem boxTheta_eq_pi (p : ℕ) (R : ℝ) :
    boxTheta p R = Set.pi Set.univ fun _ : Fin p ↦ Icc (-R) R := by
  ext θ; simp only [mem_boxTheta, mem_univ_pi, mem_Icc, abs_le]

theorem measurableSet_boxTheta (p : ℕ) (R : ℝ) : MeasurableSet (boxTheta p R) := by
  rw [boxTheta_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem isCompact_boxTheta (p : ℕ) (R : ℝ) : IsCompact (boxTheta p R) := by
  rw [boxTheta_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem boxLatent_def (p : ℕ) (δ T : ℝ) :
    boxLatent p δ T = {t | ∀ j, 1 + δ ≤ t j ∧ t j ≤ T} := by rfl

@[simp]
theorem mem_boxLatent {p : ℕ} {δ T : ℝ} {t : Fin p → ℝ} :
    t ∈ boxLatent p δ T ↔ ∀ j, 1 + δ ≤ t j ∧ t j ≤ T := Iff.rfl

theorem boxLatent_eq_pi (p : ℕ) (δ T : ℝ) :
    boxLatent p δ T = Set.pi Set.univ fun _ : Fin p ↦ Icc (1 + δ) T := by
  ext t; simp only [mem_boxLatent, mem_univ_pi, mem_Icc]

theorem measurableSet_boxLatent (p : ℕ) (δ T : ℝ) : MeasurableSet (boxLatent p δ T) := by
  rw [boxLatent_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem isCompact_boxLatent (p : ℕ) (δ T : ℝ) : IsCompact (boxLatent p δ T) := by
  rw [boxLatent_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem boxTheta_nonempty {p : ℕ} {R : ℝ} (hR : 0 ≤ R) : Nonempty (BoxTheta p R) :=
  ⟨⟨0, fun _ ↦ by simpa using hR⟩⟩

theorem boxLatent_nonempty {p : ℕ} {δ T : ℝ} (hδT : 1 + δ ≤ T) : Nonempty (BoxLatent p δ T) :=
  ⟨⟨fun _ ↦ 1 + δ, fun _ ↦ ⟨le_rfl, hδT⟩⟩⟩

theorem boxChainState_nonempty {p : ℕ} {R δ T : ℝ} (hR : 0 ≤ R) (hδT : 1 + δ ≤ T) :
    Nonempty (BoxChainState p R δ T) :=
  have := boxTheta_nonempty (p := p) hR
  have := boxLatent_nonempty (p := p) hδT
  inferInstance

/-- Lebesgue volume restricted to the parameter box `BoxTheta p R`. -/
def boxThetaVol (p : ℕ) (R : ℝ) : Measure (BoxTheta p R) :=
  (volume : Measure (Fin p → ℝ)).comap Subtype.val

theorem boxThetaVol_def (p : ℕ) (R : ℝ) :
    boxThetaVol p R = (volume : Measure (Fin p → ℝ)).comap Subtype.val := by rfl

theorem boxThetaVol_univ (p : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    boxThetaVol p R Set.univ = ENNReal.ofReal ((2 * R) ^ p) := by
  rw [boxThetaVol_def, comap_subtype_coe_apply (measurableSet_boxTheta p R),
    Subtype.coe_image_univ, boxTheta_eq_pi, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) p).symm

theorem boxThetaVol_univ_pos (p : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < boxThetaVol p R Set.univ := by
  rw [boxThetaVol_univ p hR.le, ENNReal.ofReal_pos]
  positivity

instance isFiniteMeasure_boxThetaVol (p : ℕ) (R : ℝ) :
    IsFiniteMeasure (boxThetaVol p R) := by
  refine ⟨?_⟩
  rw [boxThetaVol_def, comap_subtype_coe_apply (measurableSet_boxTheta p R),
    Subtype.coe_image_univ, boxTheta_eq_pi, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- Lebesgue volume restricted to the latent-scale box `BoxLatent p δ T`. -/
def boxLatentVol (p : ℕ) (δ T : ℝ) : Measure (BoxLatent p δ T) :=
  (volume : Measure (Fin p → ℝ)).comap Subtype.val

theorem boxLatentVol_def (p : ℕ) (δ T : ℝ) :
    boxLatentVol p δ T = (volume : Measure (Fin p → ℝ)).comap Subtype.val := by rfl

theorem boxLatentVol_univ (p : ℕ) {δ T : ℝ} (hδT : 1 + δ ≤ T) :
    boxLatentVol p δ T Set.univ = ENNReal.ofReal ((T - (1 + δ)) ^ p) := by
  rw [boxLatentVol_def, comap_subtype_coe_apply (measurableSet_boxLatent p δ T),
    Subtype.coe_image_univ, boxLatent_eq_pi, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (sub_nonneg.mpr hδT) p).symm

theorem boxLatentVol_univ_pos (p : ℕ) {δ T : ℝ} (hδT : 1 + δ < T) :
    0 < boxLatentVol p δ T Set.univ := by
  rw [boxLatentVol_univ p hδT.le, ENNReal.ofReal_pos]
  exact pow_pos (sub_pos.mpr hδT) p

instance isFiniteMeasure_boxLatentVol (p : ℕ) (δ T : ℝ) :
    IsFiniteMeasure (boxLatentVol p δ T) := by
  refine ⟨?_⟩
  rw [boxLatentVol_def, comap_subtype_coe_apply (measurableSet_boxLatent p δ T),
    Subtype.coe_image_univ, boxLatent_eq_pi, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- Uniform probability measure on `BoxTheta p R`. -/
def unifBoxTheta (p : ℕ) (R : ℝ) : Measure (BoxTheta p R) :=
  (boxThetaVol p R Set.univ)⁻¹ • boxThetaVol p R

theorem unifBoxTheta_def (p : ℕ) (R : ℝ) :
    unifBoxTheta p R = (boxThetaVol p R Set.univ)⁻¹ • boxThetaVol p R := by rfl

theorem isProbabilityMeasure_unifBoxTheta (p : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (unifBoxTheta p R) :=
  ⟨by
    rw [unifBoxTheta_def, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (boxThetaVol_univ_pos p hR).ne' (measure_ne_top _ _)]⟩

/-- Uniform probability measure on `BoxLatent p δ T`. -/
def unifBoxLatent (p : ℕ) (δ T : ℝ) : Measure (BoxLatent p δ T) :=
  (boxLatentVol p δ T Set.univ)⁻¹ • boxLatentVol p δ T

theorem unifBoxLatent_def (p : ℕ) (δ T : ℝ) :
    unifBoxLatent p δ T = (boxLatentVol p δ T Set.univ)⁻¹ • boxLatentVol p δ T := by rfl

theorem isProbabilityMeasure_unifBoxLatent (p : ℕ) {δ T : ℝ} (hδT : 1 + δ < T) :
    IsProbabilityMeasure (unifBoxLatent p δ T) :=
  ⟨by
    rw [unifBoxLatent_def, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (boxLatentVol_univ_pos p hδT).ne' (measure_ne_top _ _)]⟩

/-! ### 2. Truncated Augmented Posterior and Two-Way Disintegration -/

private lemma measurable_inv_ennreal {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun x ↦ (f x)⁻¹) := by
  have hinv : Measurable (Inv.inv : ℝ≥0∞ → ℝ≥0∞) := by
    refine ENNReal.measurable_of_measurable_nnreal ?_
    have heq : (fun x : ℝ≥0 ↦ ((x : ℝ≥0∞))⁻¹) =
        fun x : ℝ≥0 ↦ if x = 0 then (⊤ : ℝ≥0∞) else ((x⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx, ENNReal.coe_inv hx]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_coe_nnreal_ennreal.comp measurable_inv)
  exact hinv.comp hf

private lemma condGaussPrior1D_le_box {lam2 δ T : ℝ} (hlam2 : 0 < lam2) (hδ : 0 < δ)
    {t_j : ℝ} (ht : 1 + δ ≤ t_j ∧ t_j ≤ T) (θ_j : ℝ) :
    condGaussPrior1D lam2 t_j θ_j ≤ Real.sqrt ((T * lam2) / (Real.pi * δ)) := by
  have ht1 : 1 < t_j := by linarith
  have ht_pos : 0 < t_j := by linarith
  have hsub_ge : δ ≤ t_j - 1 := by linarith
  have hsub_pos : 0 < t_j - 1 := by linarith
  have hT_pos : 0 < T := by linarith
  rw [condGaussPrior1D_of_one_lt lam2 ht1 θ_j]
  have hexp : Real.exp (-((t_j * lam2) / (t_j - 1)) * θ_j ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  have hfrac : (t_j * lam2) / (Real.pi * (t_j - 1)) ≤ (T * lam2) / (Real.pi * δ) := by
    have hpi := Real.pi_pos
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ht.2 hlam2.le)
      (by positivity) (mul_le_mul_of_nonneg_left hsub_ge hpi.le)
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp).trans (Real.sqrt_le_sqrt hfrac)

private lemma truncGammaLatentPrior1D_pos_of_one_lt {lam1 lam2 t_j : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (ht : 1 < t_j) :
    0 < truncGammaLatentPrior1D lam1 lam2 t_j := by
  rw [truncGammaLatentPrior1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  have ht0 : 0 < t_j := by linarith
  positivity

private lemma truncGammaLatentPrior1D_le_box {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (t_j : ℝ) :
    truncGammaLatentPrior1D lam1 lam2 t_j ≤
      (lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) := by
  have hgamma : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
    Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
  rw [truncGammaLatentPrior1D_def]
  split_ifs with ht
  · have ht1 : 1 ≤ t_j := ht.le
    have hrpow : t_j ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht1 (by norm_num))
    have hexp : Real.exp (-(lam1 ^ 2 / (4 * lam2)) * t_j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (by linarith))
    have h1 : ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
          Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) *
          t_j ^ (-(1 / 2 : ℝ)) ≤
        (lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
          Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
      mul_le_of_le_one_right (by positivity) hrpow
    exact (mul_le_of_le_one_right (by positivity) hexp).trans h1
  · positivity

private lemma completeDataUnnormDensity_pos_box {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hδ : 0 < δ)
    (z : BoxChainState p R δ T) :
    0 < completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1) := by
  rw [completeDataUnnormDensity_def]
  refine mul_pos (mul_pos (ergmProb_pos s z.1.1 y) (condGaussPrior_pos hlam2 z.2.1 z.1.1)) ?_
  exact Finset.prod_pos fun j _ ↦
    truncGammaLatentPrior1D_pos_of_one_lt hlam1 hlam2 (by linarith [(z.2.2 j).1])

private lemma completeDataUnnormDensity_le_box {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hδ : 0 < δ)
    (z : BoxChainState p R δ T) :
    completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1) ≤
      (Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p *
        ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
          Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) ^ p := by
  rw [completeDataUnnormDensity_def]
  have h1 : ergmProb s z.1.1 y ≤ 1 := ergmProb_le_one s z.1.1 y
  have h2 : condGaussPrior lam2 z.2.1 z.1.1 ≤
      (Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p := by
    rw [condGaussPrior_def]
    calc ∏ j : Fin p, condGaussPrior1D lam2 (z.2.1 j) (z.1.1 j)
      _ ≤ ∏ _j : Fin p, Real.sqrt ((T * lam2) / (Real.pi * δ)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (condGaussPrior1D_pos hlam2 _ _).le)
            (fun j _ ↦ condGaussPrior1D_le_box hlam2 hδ (z.2.2 j) (z.1.1 j))
      _ = (Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p := by
          simp [Finset.prod_const]
  have h3 : truncGammaLatentPrior lam1 lam2 z.2.1 ≤
      ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) ^ p := by
    rw [truncGammaLatentPrior_def]
    calc ∏ j : Fin p, truncGammaLatentPrior1D lam1 lam2 (z.2.1 j)
      _ ≤ ∏ _j : Fin p, ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
            Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ truncGammaLatentPrior1D_nonneg hlam1 hlam2 _)
            (fun j _ ↦ truncGammaLatentPrior1D_le_box hlam1 hlam2 _)
      _ = _ := by simp [Finset.prod_const, ← div_pow]
  have h12 : ergmProb s z.1.1 y * condGaussPrior lam2 z.2.1 z.1.1 ≤
      (Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p :=
    (mul_le_of_le_one_left (condGaussPrior_pos hlam2 _ _).le h1).trans h2
  exact mul_le_mul h12 h3 (truncGammaLatentPrior_nonneg hlam1 hlam2 _)
    (pow_nonneg (Real.sqrt_nonneg _) p)

private lemma measurable_completeDataUnnormDensity_box {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) :
    Measurable fun z : BoxChainState p R δ T ↦
      ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  simp_rw [completeDataUnnormDensity_def]
  have hθ : Measurable (fun z : BoxChainState p R δ T ↦ z.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have ht : Measurable (fun z : BoxChainState p R δ T ↦ z.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  exact (((continuous_ergmProb s y).measurable.comp hθ).mul
    ((measurable_condGaussPrior lam2).comp (ht.prodMk hθ))).mul
    ((measurable_truncGammaLatentPrior lam1 lam2).comp ht)

/-- Truncated single-chain augmented posterior measure $\pi_{R, \delta, T}(\theta, t \mid y,
\lambda_1, \lambda_2)$ on `BoxChainState p R δ T`. -/
def truncErgmAugPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) :
    Measure (BoxChainState p R δ T) :=
  ProbabilityTheory.normalizedDensityMeasure ((boxThetaVol p R).prod (boxLatentVol p δ T))
    (fun z ↦ ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1)))

theorem truncErgmAugPosteriorMeasure_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) :
    truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T =
      ProbabilityTheory.normalizedDensityMeasure ((boxThetaVol p R).prod (boxLatentVol p δ T))
        (fun z ↦ ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1))) := by
  rfl

private lemma truncAugNorm_pos_ne_top {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    0 < (∫⁻ z : BoxChainState p R δ T,
        ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1))
        ∂((boxThetaVol p R).prod (boxLatentVol p δ T))) ∧
      (∫⁻ z : BoxChainState p R δ T,
        ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1))
        ∂((boxThetaVol p R).prod (boxLatentVol p δ T))) ≠ ⊤ := by
  let μ₀ := (boxThetaVol p R).prod (boxLatentVol p δ T)
  have hμ₀_pos : 0 < μ₀ Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_pos (boxThetaVol_univ_pos p hR).ne' (boxLatentVol_univ_pos p hδT).ne'
  have hmeas := measurable_completeDataUnnormDensity_box (R := R) (δ := δ) (T := T) s y lam1 lam2
  have hpos : 0 < ∫⁻ z : BoxChainState p R δ T,
      ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1)) ∂μ₀ := by
    rw [lintegral_pos_iff_support hmeas]
    have hsupp : Function.support (fun z : BoxChainState p R δ T ↦
        ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1))) = Set.univ := by
      ext z
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
        not_le]
      exact completeDataUnnormDensity_pos_box s y hlam1 hlam2 hδ z
    rwa [hsupp]
  let M : ℝ := (Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p *
    ((lam1 ^ 2 / (4 * lam2)) ^ (1 / 2 : ℝ) /
      Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) ^ p
  have htop : ∫⁻ z : BoxChainState p R δ T,
      ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1)) ∂μ₀ ≠ ⊤ := by
    have hle : ∫⁻ z : BoxChainState p R δ T,
        ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1)) ∂μ₀ ≤
        ENNReal.ofReal M * μ₀ Set.univ := by
      calc ∫⁻ z : BoxChainState p R δ T,
            ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1)) ∂μ₀
        _ ≤ ∫⁻ _z : BoxChainState p R δ T, ENNReal.ofReal M ∂μ₀ :=
            lintegral_mono fun z ↦
              ENNReal.ofReal_le_ofReal (completeDataUnnormDensity_le_box s y hlam1 hlam2 hδ z)
        _ = ENNReal.ofReal M * μ₀ Set.univ := lintegral_const _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₀ _)) hle
  exact ⟨hpos, htop⟩

theorem isProbabilityMeasure_truncErgmAugPosteriorMeasure {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    IsProbabilityMeasure (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) := by
  have ⟨hpos, htop⟩ := truncAugNorm_pos_ne_top s y hlam1 hlam2 hR hδ hδT
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- Exact conditional posterior kernel for $\theta \in \Theta_R$ given $t \in T_{\delta, T}$ on the
compact box. -/
def truncCondThetaKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 R δ T : ℝ) :
    Kernel (BoxLatent p δ T) (BoxTheta p R) where
  toFun t := ProbabilityTheory.normalizedDensityMeasure (boxThetaVol p R)
    (fun θ ↦ ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let w : BoxLatent p δ T → BoxTheta p R → ℝ≥0∞ :=
      fun t θ ↦ ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)
    have hw : Measurable (Function.uncurry w) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hθ : Measurable (fun q : BoxLatent p δ T × BoxTheta p R ↦ q.2.1) :=
        measurable_subtype_coe.comp measurable_snd
      have ht : Measurable (fun q : BoxLatent p δ T × BoxTheta p R ↦ q.1.1) :=
        measurable_subtype_coe.comp measurable_fst
      exact ((continuous_ergmProb s y).measurable.comp hθ).mul
        ((measurable_condGaussPrior lam2).comp (ht.prodMk hθ))
    have hZ : Measurable (fun t : BoxLatent p δ T ↦ ∫⁻ θ, w t θ ∂(boxThetaVol p R)) :=
      hw.lintegral_prod_right'
    have hnum : Measurable (fun t : BoxLatent p δ T ↦ ∫⁻ θ in A, w t θ ∂(boxThetaVol p R)) :=
      hw.lintegral_prod_right' (ν := (boxThetaVol p R).restrict A)
    have heq : (fun t : BoxLatent p δ T ↦
          ProbabilityTheory.normalizedDensityMeasure (boxThetaVol p R) (w t) A) =
        fun t ↦ (∫⁻ θ, w t θ ∂(boxThetaVol p R))⁻¹ * ∫⁻ θ in A, w t θ ∂(boxThetaVol p R) := by
      ext t
      exact ProbabilityTheory.normalizedDensityMeasure_apply (boxThetaVol p R) (w t) hA
    rw [heq]
    exact (measurable_inv_ennreal hZ).mul hnum

theorem truncCondThetaKernel_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 R δ T : ℝ) :
    (truncCondThetaKernel s y lam2 R δ T : BoxLatent p δ T → Measure (BoxTheta p R)) =
      fun t ↦ ProbabilityTheory.normalizedDensityMeasure (boxThetaVol p R)
        (fun θ ↦ ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)) := by rfl

@[simp]
theorem truncCondThetaKernel_apply {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 R δ T : ℝ) (t : BoxLatent p δ T) :
    truncCondThetaKernel s y lam2 R δ T t =
      ProbabilityTheory.normalizedDensityMeasure (boxThetaVol p R)
        (fun θ ↦ ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)) := by rfl

private lemma truncCondThetaNorm_pos_ne_top {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 R δ T : ℝ} (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ)
    (t : BoxLatent p δ T) :
    0 < (∫⁻ θ : BoxTheta p R,
        ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R)) ∧
      (∫⁻ θ : BoxTheta p R, ENNReal.ofReal
        (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R)) ≠ ⊤ := by
  have hm : Measurable (fun θ : BoxTheta p R ↦
      ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_ergmProb s y).measurable.comp measurable_subtype_coe).mul
        ((continuous_condGaussPrior lam2 t.1).measurable.comp measurable_subtype_coe))
  have hpos : 0 < ∫⁻ θ : BoxTheta p R,
      ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R) := by
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun θ : BoxTheta p R ↦
        ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)) = Set.univ := by
      ext θ
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
        not_le]
      exact mul_pos (ergmProb_pos s θ.1 y) (condGaussPrior_pos hlam2 t.1 θ.1)
    rw [hsupp]
    exact boxThetaVol_univ_pos p hR
  have hle : ∫⁻ θ : BoxTheta p R,
      ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R) ≤
      ENNReal.ofReal ((Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p) * boxThetaVol p R Set.univ := by
    calc ∫⁻ θ : BoxTheta p R,
          ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R)
      _ ≤ ∫⁻ _θ : BoxTheta p R,
            ENNReal.ofReal ((Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p) ∂(boxThetaVol p R) := by
          refine lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : ergmProb s θ.1 y ≤ 1 := ergmProb_le_one s θ.1 y
          have h2 : condGaussPrior lam2 t.1 θ.1 ≤
              (Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p := by
            rw [condGaussPrior_def]
            calc ∏ j : Fin p, condGaussPrior1D lam2 (t.1 j) (θ.1 j)
              _ ≤ ∏ _j : Fin p, Real.sqrt ((T * lam2) / (Real.pi * δ)) :=
                  Finset.prod_le_prod₀ (fun j _ ↦ (condGaussPrior1D_pos hlam2 _ _).le)
                    (fun j _ ↦ condGaussPrior1D_le_box hlam2 hδ (t.2 j) (θ.1 j))
              _ = _ := by simp [Finset.prod_const]
          exact (mul_le_of_le_one_left (condGaussPrior_pos hlam2 _ _).le h1).trans h2
      _ = ENNReal.ofReal ((Real.sqrt ((T * lam2) / (Real.pi * δ))) ^ p) *
            boxThetaVol p R Set.univ := lintegral_const _
  exact ⟨hpos, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (boxThetaVol p R) _)) hle⟩

theorem isMarkovKernel_truncCondThetaKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 R δ T : ℝ} (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) :
    IsMarkovKernel (truncCondThetaKernel (p := p) s y lam2 R δ T) := by
  refine ⟨fun t ↦ ?_⟩
  rw [truncCondThetaKernel_apply]
  have ⟨hpos, htop⟩ := truncCondThetaNorm_pos_ne_top s y hlam2 hR hδ t
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- Exact conditional latent-scale kernel on `BoxLatent p δ T` given $\theta \in \Theta_R$. -/
def truncCondLatentKernel {p : ℕ} (lam1 lam2 R δ T : ℝ) :
    Kernel (BoxTheta p R) (BoxLatent p δ T) where
  toFun θ := ProbabilityTheory.normalizedDensityMeasure (boxLatentVol p δ T)
    (fun t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    let w : BoxTheta p R → BoxLatent p δ T → ℝ≥0∞ :=
      fun θ t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)
    have hw : Measurable (Function.uncurry w) :=
      ENNReal.measurable_ofReal.comp ((measurable_condLatentScaleDensity lam1 lam2).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd)))
    have hZ : Measurable (fun θ : BoxTheta p R ↦ ∫⁻ t, w θ t ∂(boxLatentVol p δ T)) :=
      hw.lintegral_prod_right'
    have hnum : Measurable (fun θ : BoxTheta p R ↦ ∫⁻ t in B, w θ t ∂(boxLatentVol p δ T)) :=
      hw.lintegral_prod_right' (ν := (boxLatentVol p δ T).restrict B)
    have heq : (fun θ : BoxTheta p R ↦
          ProbabilityTheory.normalizedDensityMeasure (boxLatentVol p δ T) (w θ) B) =
        fun θ ↦ (∫⁻ t, w θ t ∂(boxLatentVol p δ T))⁻¹ * ∫⁻ t in B, w θ t ∂(boxLatentVol p δ T) := by
      ext θ
      exact ProbabilityTheory.normalizedDensityMeasure_apply (boxLatentVol p δ T) (w θ) hB
    rw [heq]
    exact (measurable_inv_ennreal hZ).mul hnum

theorem truncCondLatentKernel_def {p : ℕ} (lam1 lam2 R δ T : ℝ) :
    (truncCondLatentKernel (p := p) lam1 lam2 R δ T : BoxTheta p R → Measure (BoxLatent p δ T)) =
      fun θ ↦ ProbabilityTheory.normalizedDensityMeasure (boxLatentVol p δ T)
        (fun t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)) := by rfl

@[simp]
theorem truncCondLatentKernel_apply {p : ℕ} (lam1 lam2 R δ T : ℝ) (θ : BoxTheta p R) :
    truncCondLatentKernel (p := p) lam1 lam2 R δ T θ =
      ProbabilityTheory.normalizedDensityMeasure (boxLatentVol p δ T)
        (fun t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)) := by rfl

private lemma condLatentScaleDensity1D_pos_box {lam1 lam2 δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hδ : 0 < δ) {t_j : ℝ} (ht : 1 + δ ≤ t_j ∧ t_j ≤ T)
    (θ_j : ℝ) : 0 < condLatentScaleDensity1D lam1 lam2 θ_j t_j := by
  rw [condLatentScaleDensity1D_def, condLatentWeight1D_def]
  have ht1 : 1 < t_j := by linarith
  simp only [ht1, ↓reduceIte]
  have hsub : 0 < t_j - 1 := sub_pos.mpr ht1
  have hden := condLatentNorm1D_pos hlam1 hlam2 θ_j
  positivity

private lemma condLatentScaleDensity1D_le_box {lam1 lam2 R δ : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hδ : 0 < δ) {t_j θ_j : ℝ}
    (ht : 1 + δ ≤ t_j) (hθ : |θ_j| ≤ R) :
    condLatentScaleDensity1D lam1 lam2 θ_j t_j ≤
      (δ ^ (-(1 / 2 : ℝ))) /
        (((2 * Real.sqrt Real.pi *
          Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
          (elasticNetNormConst lam1 lam2 * Real.exp (-lam1 * R - lam2 * R ^ 2))) := by
  have ht1 : 1 < t_j := by linarith
  have ht0 : 0 < t_j := by linarith
  have hsub_ge : δ ≤ t_j - 1 := by linarith
  have hsub_pos : 0 < t_j - 1 := by linarith
  have hw_le : condLatentWeight1D lam1 lam2 θ_j t_j ≤ δ ^ (-(1 / 2 : ℝ)) := by
    rw [condLatentWeight1D_def]
    simp only [ht1, ↓reduceIte]
    have hpow : (t_j - 1) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hsub_pos.le, Real.rpow_neg hδ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ _) (Real.rpow_le_rpow hδ.le hsub_ge (by norm_num))
    have hexp : Real.exp (-((lam2 * t_j / (t_j - 1)) * θ_j ^ 2) -
        (lam1 ^ 2 / (4 * lam2)) * t_j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have ha : 0 ≤ (lam2 * t_j / (t_j - 1)) * θ_j ^ 2 := by positivity
        have hb : 0 ≤ (lam1 ^ 2 / (4 * lam2)) * t_j := by positivity
        linarith)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hsub_pos.le _) hexp).trans hpow
  have hden_ge : ((2 * Real.sqrt Real.pi *
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
        (elasticNetNormConst lam1 lam2 * Real.exp (-lam1 * R - lam2 * R ^ 2)) ≤
      condLatentNorm1D lam1 lam2 θ_j := by
    rw [condLatentNorm1D_def, elasticNetPrior1D_def]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
      Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
    have hsq : θ_j ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs θ_j]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (elasticNetNormConst_pos hlam1 hlam2).le) (by positivity)
    nlinarith [abs_nonneg θ_j]
  have hden_pos : 0 < ((2 * Real.sqrt Real.pi *
        Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
        (elasticNetNormConst lam1 lam2 * Real.exp (-lam1 * R - lam2 * R ^ 2)) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2)) :=
      Real.upperIncompleteGamma_pos_of_pos_right (by positivity)
    have hc := elasticNetNormConst_pos hlam1 hlam2
    positivity
  rw [condLatentScaleDensity1D_def]
  exact div_le_div₀ (Real.rpow_nonneg hδ.le _) hw_le hden_pos hden_ge

private lemma truncCondLatentNorm_pos_ne_top {p : ℕ} {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hδ : 0 < δ) (hδT : 1 + δ < T)
    (θ : BoxTheta p R) :
    0 < (∫⁻ t : BoxLatent p δ T,
        ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)) ∧
      (∫⁻ t : BoxLatent p δ T,
        ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)) ≠ ⊤ := by
  have hm : Measurable (fun t : BoxLatent p δ T ↦
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_condLatentScaleDensity lam1 lam2).of_uncurry_left.comp measurable_subtype_coe)
  have hpos : 0 < ∫⁻ t : BoxLatent p δ T,
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T) := by
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun t : BoxLatent p δ T ↦
        ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)) = Set.univ := by
      ext t
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
        not_le]
      rw [condLatentScaleDensity_def]
      exact Finset.prod_pos fun j _ ↦
        condLatentScaleDensity1D_pos_box hlam1 hlam2 hδ (t.2 j) (θ.1 j)
    rw [hsupp]
    exact boxLatentVol_univ_pos p hδT
  let M1 : ℝ := (δ ^ (-(1 / 2 : ℝ))) /
    (((2 * Real.sqrt Real.pi *
      Real.upperIncompleteGamma (1 / 2) (lam1 ^ 2 / (4 * lam2))) / lam1) *
      (elasticNetNormConst lam1 lam2 * Real.exp (-lam1 * R - lam2 * R ^ 2)))
  have hle : ∫⁻ t : BoxLatent p δ T,
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T) ≤
      ENNReal.ofReal (M1 ^ p) * boxLatentVol p δ T Set.univ := by
    calc ∫⁻ t : BoxLatent p δ T,
          ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)
      _ ≤ ∫⁻ _t : BoxLatent p δ T, ENNReal.ofReal (M1 ^ p) ∂(boxLatentVol p δ T) := by
          refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
          rw [condLatentScaleDensity_def]
          calc ∏ j : Fin p, condLatentScaleDensity1D lam1 lam2 (θ.1 j) (t.1 j)
            _ ≤ ∏ _j : Fin p, M1 := Finset.prod_le_prod₀
                (fun j _ ↦ condLatentScaleDensity1D_nonneg hlam1 hlam2 _ _)
                (fun j _ ↦ condLatentScaleDensity1D_le_box hlam1 hlam2 hδ (t.2 j).1 (θ.2 j))
            _ = M1 ^ p := by simp [Finset.prod_const]
      _ = ENNReal.ofReal (M1 ^ p) * boxLatentVol p δ T Set.univ := lintegral_const _
  exact ⟨hpos, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (boxLatentVol p δ T) _)) hle⟩

theorem isMarkovKernel_truncCondLatentKernel {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    IsMarkovKernel (truncCondLatentKernel (p := p) lam1 lam2 R δ T) := by
  refine ⟨fun θ ↦ ?_⟩
  rw [truncCondLatentKernel_apply]
  have ⟨hpos, htop⟩ := truncCondLatentNorm_pos_ne_top hlam1 hlam2 hδ hδT θ
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- $\theta$-marginal of `truncErgmAugPosteriorMeasure` on `BoxTheta p R`. -/
def truncThetaMarginal {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) : Measure (BoxTheta p R) :=
  (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T).map Prod.fst

theorem truncThetaMarginal_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) :
    truncThetaMarginal s y lam1 lam2 R δ T =
      (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T).map Prod.fst := by rfl

theorem isProbabilityMeasure_truncThetaMarginal {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    IsProbabilityMeasure (truncThetaMarginal s y lam1 lam2 R δ T) := by
  have : IsProbabilityMeasure (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncErgmAugPosteriorMeasure s y hlam1 hlam2 hR hδ hδT
  rw [truncThetaMarginal_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr this

/-- Latent-scale $t$-marginal of `truncErgmAugPosteriorMeasure` on `BoxLatent p δ T`. -/
def truncLatentMarginal {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) : Measure (BoxLatent p δ T) :=
  (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T).map Prod.snd

theorem truncLatentMarginal_def {𝒴 : Type*} [Fintype 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam1 lam2 R δ T : ℝ) :
    truncLatentMarginal s y lam1 lam2 R δ T =
      (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T).map Prod.snd := by rfl

theorem isProbabilityMeasure_truncLatentMarginal {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    IsProbabilityMeasure (truncLatentMarginal s y lam1 lam2 R δ T) := by
  have : IsProbabilityMeasure (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncErgmAugPosteriorMeasure s y hlam1 hlam2 hR hδ hδT
  rw [truncLatentMarginal_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr this

/-- Forward Gibbs disintegration of `truncErgmAugPosteriorMeasure` as
`truncThetaMarginal ⊗ₘ truncCondLatentKernel`. -/
theorem truncErgmAugPosteriorMeasure_eq_compProd {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T =
      truncThetaMarginal s y lam1 lam2 R δ T ⊗ₘ truncCondLatentKernel lam1 lam2 R δ T := by
  have : IsProbabilityMeasure (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncErgmAugPosteriorMeasure s y hlam1 hlam2 hR hδ hδT
  have : IsProbabilityMeasure (truncThetaMarginal s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncThetaMarginal s y hlam1 hlam2 hR hδ hδT
  have : IsMarkovKernel (truncCondLatentKernel (p := p) lam1 lam2 R δ T) :=
    isMarkovKernel_truncCondLatentKernel hlam1 hlam2 R hδ hδT
  let μ_prod := truncThetaMarginal s y lam1 lam2 R δ T ⊗ₘ truncCondLatentKernel lam1 lam2 R δ T
  have hF : μ_prod.FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set (BoxTheta p R) | MeasurableSet s}
        {t : Set (BoxLatent p δ T) | MeasurableSet t}) :=
    ⟨fun _ ↦ Set.univ ×ˢ Set.univ, fun _ ↦ ⟨Set.univ, by simp, Set.univ, by simp, rfl⟩,
      fun _ ↦ measure_lt_top _ _, by ext ⟨x, t⟩; simp⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA : MeasurableSet A, B, hB : MeasurableSet B, rfl⟩
  symm
  let w : BoxChainState p R δ T → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1))
  let Z : ℝ≥0∞ := ∫⁻ z, w z ∂((boxThetaVol p R).prod (boxLatentVol p δ T))
  have hw_meas : Measurable w :=
    measurable_completeDataUnnormDensity_box (R := R) (δ := δ) (T := T) s y lam1 lam2
  have hfact : ∀ θ : BoxTheta p R, ∀ t : BoxLatent p δ T,
      w (θ, t) = ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) *
        ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) := fun θ t ↦ by
    dsimp only [w]
    rw [completeDataUnnormDensity_eq_marginal s y hlam1 hlam2 θ.1 t.1,
      ENNReal.ofReal_mul (ergmUnnormPosterior_pos s y hlam1 hlam2 θ.1).le]
  have hm_lat : Measurable (Function.uncurry fun θ : BoxTheta p R ↦ fun t : BoxLatent p δ T ↦
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)) :=
    ENNReal.measurable_ofReal.comp ((measurable_condLatentScaleDensity lam1 lam2).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)))
  have hm_θ : Measurable (fun θ : BoxTheta p R ↦
      ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1)) :=
    ENNReal.measurable_ofReal.comp (((continuous_ergmProb s y).mul
      (continuous_elasticNetPrior lam1 lam2)).measurable.comp measurable_subtype_coe)
  have hinner : ∀ S : Set (BoxLatent p δ T), MeasurableSet S → ∀ θ : BoxTheta p R,
      (∫⁻ t in S, w (θ, t) ∂(boxLatentVol p δ T)) =
        ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) *
          (∫⁻ t, ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)
            ∂(boxLatentVol p δ T)) * truncCondLatentKernel lam1 lam2 R δ T θ S := fun S hS θ ↦ by
    have ⟨hZp, hZt⟩ := truncCondLatentNorm_pos_ne_top hlam1 hlam2 hδ hδT θ
    set Zt := ∫⁻ t : BoxLatent p δ T,
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)
    set num := ∫⁻ t in S,
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)
    calc ∫⁻ t in S, w (θ, t) ∂(boxLatentVol p δ T)
      _ = ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) * num := by
          rw [setLIntegral_congr_fun hS (fun t _ ↦ hfact θ t),
            lintegral_const_mul _ hm_lat.of_uncurry_left]
      _ = ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) * ((Zt * Zt⁻¹) * num) := by
          rw [ENNReal.mul_inv_cancel hZp.ne' hZt, one_mul]
      _ = ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) * Zt *
            truncCondLatentKernel lam1 lam2 R δ T θ S := by
          rw [truncCondLatentKernel_apply,
            ProbabilityTheory.normalizedDensityMeasure_apply _ _ hS]
          ring
  have hLHS : truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T (A ×ˢ B) =
      Z⁻¹ * ∫⁻ θ in A, ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) *
        (∫⁻ t, ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)) *
          truncCondLatentKernel lam1 lam2 R δ T θ B ∂(boxThetaVol p R) := by
    rw [truncErgmAugPosteriorMeasure_def,
      ProbabilityTheory.normalizedDensityMeasure_apply _ _ (hA.prod hB),
      setLIntegral_prod _ hw_meas.aemeasurable]
    exact congrArg (Z⁻¹ * ·) (setLIntegral_congr_fun hA fun θ _ ↦ hinner B hB θ)
  have hm_f : Measurable (fun θ : BoxTheta p R ↦
      ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) *
        ∫⁻ t, ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)) :=
    hm_θ.mul hm_lat.lintegral_prod_right'
  have hmarg : ∀ C : Set (BoxTheta p R), MeasurableSet C →
      truncThetaMarginal s y lam1 lam2 R δ T C =
        Z⁻¹ * ∫⁻ θ in C, ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) *
          ∫⁻ t, ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)
            ∂(boxLatentVol p δ T) ∂(boxThetaVol p R) := fun C hC ↦ by
    rw [truncThetaMarginal_def, Measure.map_apply measurable_fst hC,
      show Prod.fst ⁻¹' C = C ×ˢ Set.univ by ext ⟨θ, t⟩; simp,
      truncErgmAugPosteriorMeasure_def,
      ProbabilityTheory.normalizedDensityMeasure_apply _ _ (hC.prod MeasurableSet.univ),
      setLIntegral_prod _ hw_meas.aemeasurable]
    refine congrArg (Z⁻¹ * ·) (setLIntegral_congr_fun hC fun θ _ ↦ ?_)
    have := hinner Set.univ MeasurableSet.univ θ
    simp only [measure_univ, mul_one] at this
    exact this
  have htm_eq : truncThetaMarginal s y lam1 lam2 R δ T =
      Z⁻¹ • (boxThetaVol p R).withDensity (fun θ ↦
        ENNReal.ofReal (ergmUnnormPosterior s y lam1 lam2 θ.1) *
          ∫⁻ t, ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1)
            ∂(boxLatentVol p δ T)) := by
    ext C hC
    rw [hmarg C hC, smul_apply, withDensity_apply _ hC, smul_eq_mul]
  rw [hLHS]
  dsimp only [μ_prod]
  rw [Measure.compProd_apply_prod hA hB, htm_eq, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul (boxThetaVol p R) hm_f
      ((truncCondLatentKernel lam1 lam2 R δ T).measurable_coe hB) hA]
  simp only [Pi.mul_apply, smul_eq_mul]

/-- Reverse Gibbs disintegration of `truncErgmAugPosteriorMeasure` as
`(truncLatentMarginal ⊗ₘ truncCondThetaKernel).map Prod.swap`. -/
theorem truncErgmAugPosteriorMeasure_eq_swap_compProd {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T =
      (truncLatentMarginal s y lam1 lam2 R δ T ⊗ₘ truncCondThetaKernel s y lam2 R δ T).map
        Prod.swap := by
  have : IsProbabilityMeasure (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncErgmAugPosteriorMeasure s y hlam1 hlam2 hR hδ hδT
  have : IsProbabilityMeasure (truncLatentMarginal s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncLatentMarginal s y hlam1 hlam2 hR hδ hδT
  have : IsMarkovKernel (truncCondThetaKernel (p := p) s y lam2 R δ T) :=
    isMarkovKernel_truncCondThetaKernel s y hlam2 hR hδ
  let μ_swap :=
    (truncLatentMarginal s y lam1 lam2 R δ T ⊗ₘ truncCondThetaKernel s y lam2 R δ T).map Prod.swap
  have : IsProbabilityMeasure μ_swap :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hF : μ_swap.FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set (BoxTheta p R) | MeasurableSet s}
        {t : Set (BoxLatent p δ T) | MeasurableSet t}) :=
    ⟨fun _ ↦ Set.univ ×ˢ Set.univ, fun _ ↦ ⟨Set.univ, by simp, Set.univ, by simp, rfl⟩,
      fun _ ↦ measure_lt_top _ _, by ext ⟨x, t⟩; simp⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA : MeasurableSet A, B, hB : MeasurableSet B, rfl⟩
  symm
  let w : BoxChainState p R δ T → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (completeDataUnnormDensity s y lam1 lam2 (z.1.1, z.2.1))
  let Z : ℝ≥0∞ := ∫⁻ z, w z ∂((boxThetaVol p R).prod (boxLatentVol p δ T))
  have hw_meas : Measurable w :=
    measurable_completeDataUnnormDensity_box (R := R) (δ := δ) (T := T) s y lam1 lam2
  have hfact : ∀ θ : BoxTheta p R, ∀ t : BoxLatent p δ T,
      w (θ, t) = ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) *
        ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) := fun θ t ↦ by
    dsimp only [w]
    rw [completeDataUnnormDensity_def, mul_comm (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1),
      ENNReal.ofReal_mul (truncGammaLatentPrior_nonneg hlam1 hlam2 t.1)]
  have hm_θ : Measurable (Function.uncurry fun t : BoxLatent p δ T ↦ fun θ : BoxTheta p R ↦
      ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_ergmProb s y).measurable.comp (measurable_subtype_coe.comp measurable_snd)).mul
        ((measurable_condGaussPrior lam2).comp
          ((measurable_subtype_coe.comp measurable_fst).prodMk
            (measurable_subtype_coe.comp measurable_snd))))
  have hm_t : Measurable (fun t : BoxLatent p δ T ↦
      ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_truncGammaLatentPrior lam1 lam2).comp measurable_subtype_coe)
  have hinner : ∀ S : Set (BoxTheta p R), MeasurableSet S → ∀ t : BoxLatent p δ T,
      (∫⁻ θ in S, w (θ, t) ∂(boxThetaVol p R)) =
        ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) *
          (∫⁻ θ, ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)
            ∂(boxThetaVol p R)) * truncCondThetaKernel s y lam2 R δ T t S := fun S hS t ↦ by
    have ⟨hZp, hZt⟩ := truncCondThetaNorm_pos_ne_top s y hlam2 hR hδ t
    set Zθ := ∫⁻ θ : BoxTheta p R,
      ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R)
    set num := ∫⁻ θ in S,
      ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R)
    calc ∫⁻ θ in S, w (θ, t) ∂(boxThetaVol p R)
      _ = ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) * num := by
          rw [setLIntegral_congr_fun hS (fun θ _ ↦ hfact θ t),
            lintegral_const_mul _ hm_θ.of_uncurry_left]
      _ = ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) * ((Zθ * Zθ⁻¹) * num) := by
          rw [ENNReal.mul_inv_cancel hZp.ne' hZt, one_mul]
      _ = ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) * Zθ *
            truncCondThetaKernel s y lam2 R δ T t S := by
          rw [truncCondThetaKernel_apply,
            ProbabilityTheory.normalizedDensityMeasure_apply _ _ hS]
          ring
  have hLHS : truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T (A ×ˢ B) =
      Z⁻¹ * ∫⁻ t in B, ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) *
        (∫⁻ θ, ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1) ∂(boxThetaVol p R)) *
          truncCondThetaKernel s y lam2 R δ T t A ∂(boxLatentVol p δ T) := by
    rw [truncErgmAugPosteriorMeasure_def,
      ProbabilityTheory.normalizedDensityMeasure_apply _ _ (hA.prod hB),
      setLIntegral_prod_symm _ hw_meas.aemeasurable]
    exact congrArg (Z⁻¹ * ·) (setLIntegral_congr_fun hB fun t _ ↦ hinner A hA t)
  have hm_g : Measurable (fun t : BoxLatent p δ T ↦
      ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) *
        ∫⁻ θ, ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)
          ∂(boxThetaVol p R)) :=
    hm_t.mul hm_θ.lintegral_prod_right'
  have hmarg : ∀ C : Set (BoxLatent p δ T), MeasurableSet C →
      truncLatentMarginal s y lam1 lam2 R δ T C =
        Z⁻¹ * ∫⁻ t in C, ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) *
          ∫⁻ θ, ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)
            ∂(boxThetaVol p R) ∂(boxLatentVol p δ T) := fun C hC ↦ by
    rw [truncLatentMarginal_def, Measure.map_apply measurable_snd hC,
      show Prod.snd ⁻¹' C = Set.univ ×ˢ C by ext ⟨θ, t⟩; simp,
      truncErgmAugPosteriorMeasure_def,
      ProbabilityTheory.normalizedDensityMeasure_apply _ _ (MeasurableSet.univ.prod hC),
      setLIntegral_prod_symm _ hw_meas.aemeasurable]
    refine congrArg (Z⁻¹ * ·) (setLIntegral_congr_fun hC fun t _ ↦ ?_)
    have := hinner Set.univ MeasurableSet.univ t
    simp only [measure_univ, mul_one] at this
    exact this
  have hlm_eq : truncLatentMarginal s y lam1 lam2 R δ T =
      Z⁻¹ • (boxLatentVol p δ T).withDensity (fun t ↦
        ENNReal.ofReal (truncGammaLatentPrior lam1 lam2 t.1) *
          ∫⁻ θ, ENNReal.ofReal (ergmProb s θ.1 y * condGaussPrior lam2 t.1 θ.1)
            ∂(boxThetaVol p R)) := by
    ext C hC
    rw [hmarg C hC, smul_apply, withDensity_apply _ hC, smul_eq_mul]
  rw [hLHS]
  dsimp only [μ_swap]
  rw [Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, hlm_eq, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul (boxLatentVol p δ T) hm_g
      ((truncCondThetaKernel s y lam2 R δ T).measurable_coe hA) hB]
  simp only [Pi.mul_apply, smul_eq_mul]

/-! ### 4. Truncated Algorithm 1 Proposal and Stage-1 Conditional Kernels -/

theorem measurable_popDEProposalDensity_box {H p : ℕ} (γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) :
    Measurable (Function.uncurry (popDEProposalDensity γ φ θpop h)) := by
  change Measurable fun r : (Fin p → ℝ) × (Fin p → ℝ) ↦ popDEProposalDensity γ φ θpop h r.1 r.2
  simp_rw [popDEProposalDensity_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
    hφ.comp ((measurable_snd.sub measurable_fst).sub measurable_const))

theorem integrable_popDEProposalDensity_box {H p : ℕ} (γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ_int : Integrable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θ : Fin p → ℝ) :
    Integrable (popDEProposalDensity γ φ θpop h θ) := by
  change Integrable fun θ' : Fin p → ℝ ↦ popDEProposalDensity γ φ θpop h θ θ'
  simp_rw [popDEProposalDensity_def]
  exact (MeasureTheory.integrable_finsetSum _ fun q _ ↦
    (hφ_int.comp_sub_right (γ • (θpop q.1 - θpop q.2))).comp_sub_right θ).const_mul _

/-- Truncated differential-evolution proposal kernel on `BoxTheta p R`: restricts
`popDEProposalDensity` to `boxThetaVol p R` and places the boundary rejection mass
`1 - ∫⁻ θ', qE θ θ' ∂(boxThetaVol p R)` at `Measure.dirac θ`. -/
def truncBoxProposalKernel {p H : ℕ} (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) :
    Kernel (BoxTheta p R) (BoxTheta p R) where
  toFun θ :=
    let qE : BoxTheta p R → ℝ≥0∞ :=
      fun θ' ↦ ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
    (boxThetaVol p R).withDensity qE +
      (1 - ∫⁻ θ', qE θ' ∂(boxThetaVol p R)) • Measure.dirac θ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let qE : BoxTheta p R → BoxTheta p R → ℝ≥0∞ :=
      fun θ θ' ↦ ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
    have hqE : Measurable (Function.uncurry qE) :=
      ENNReal.measurable_ofReal.comp ((measurable_popDEProposalDensity_box γ hφ_meas θpop h).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd)))
    have h1 : Measurable fun θ : BoxTheta p R ↦ ∫⁻ θ' in A, qE θ θ' ∂(boxThetaVol p R) :=
      hqE.lintegral_prod_right' (ν := (boxThetaVol p R).restrict A)
    have h2 : Measurable fun θ : BoxTheta p R ↦
        (1 - ∫⁻ θ', qE θ θ' ∂(boxThetaVol p R)) * Measure.dirac θ A := by
      have hid := (Kernel.id : Kernel (BoxTheta p R) _).measurable_coe hA
      simp only [Kernel.id_apply] at hid
      exact (measurable_const.sub hqE.lintegral_prod_right').mul hid
    have heq : (fun θ : BoxTheta p R ↦
          ((boxThetaVol p R).withDensity (qE θ) +
            (1 - ∫⁻ θ', qE θ θ' ∂(boxThetaVol p R)) • Measure.dirac θ) A) =
        fun θ ↦ (∫⁻ θ' in A, qE θ θ' ∂(boxThetaVol p R)) +
          (1 - ∫⁻ θ', qE θ θ' ∂(boxThetaVol p R)) * Measure.dirac θ A := by
      ext θ
      rw [add_apply, withDensity_apply _ hA, smul_apply, smul_eq_mul]
    rw [heq]
    exact h1.add h2

theorem truncBoxProposalKernel_def {p H : ℕ} (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) :
    (truncBoxProposalKernel R γ hφ_meas θpop h : BoxTheta p R → Measure (BoxTheta p R)) =
      fun θ ↦ (boxThetaVol p R).withDensity
        (fun θ' ↦ ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)) +
        (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
          ∂(boxThetaVol p R)) • Measure.dirac θ := by rfl

@[simp]
theorem truncBoxProposalKernel_apply {p H : ℕ} (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θ : BoxTheta p R) :
    truncBoxProposalKernel R γ hφ_meas θpop h θ =
      (boxThetaVol p R).withDensity
        (fun θ' ↦ ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)) +
        (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
          ∂(boxThetaVol p R)) • Measure.dirac θ := by rfl

theorem isMarkovKernel_truncBoxProposalKernel {p H : ℕ} (R : ℝ) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (θpop : Fin H → Fin p → ℝ) (h : Fin H) :
    IsMarkovKernel (truncBoxProposalKernel R γ hφ_meas θpop h) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  let qE : BoxTheta p R → ℝ≥0∞ :=
    fun θ' ↦ ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
  have hle : ∫⁻ θ', qE θ' ∂(boxThetaVol p R) ≤ 1 := by
    calc ∫⁻ θ' : BoxTheta p R, qE θ' ∂(boxThetaVol p R)
      _ = ∫⁻ θ' in boxTheta p R,
            ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ') ∂volume := by
          dsimp only [qE]
          rw [boxThetaVol_def, lintegral_subtype_comap (measurableSet_boxTheta p R)
            (f := fun θ' : Fin p → ℝ ↦ ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'))]
      _ ≤ ∫⁻ θ' : Fin p → ℝ,
            ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ') ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ θ' : Fin p → ℝ, popDEProposalDensity γ φ θpop h θ.1 θ') :=
          (ofReal_integral_eq_lintegral_ofReal
            (integrable_popDEProposalDensity_box γ hφ_int θpop h θ.1)
            (Eventually.of_forall (popDEProposalDensity_nonneg γ hφ_nn θpop h θ.1))).symm
      _ = 1 := by
          rw [integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one θpop h θ.1,
            ENNReal.ofReal_one]
  rw [truncBoxProposalKernel_apply, add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact add_tsub_cancel_of_le hle

/-- Truncated Stage-1 conditional exchange kernel on `BoxTheta p R` for chain `h` given population
state `z` and latent scales `t_h`. -/
def truncStageOneCondKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) (R δ T : ℝ) (h : Fin H)
    (z : Fin H → BoxChainState p R δ T) (t_h : BoxLatent p δ T) :
    Kernel (BoxTheta p R) (BoxTheta p R) :=
  acceptRejectKernel (truncBoxProposalKernel R γ hφ_meas (fun i ↦ (z i).1.1) h)
    (fun θ θ' ↦ ENNReal.ofReal
      (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t_h.1)
        (popDEProposalDensity γ φ (fun i ↦ (z i).1.1) h) μ_aux θ.1 θ'.1))

theorem truncStageOneCondKernel_def {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (μ_aux : (Fin p → ℝ) → 𝒴 → ℝ) (R δ T : ℝ) (h : Fin H)
    (z : Fin H → BoxChainState p R δ T) (t_h : BoxLatent p δ T) :
    truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z t_h =
      acceptRejectKernel (truncBoxProposalKernel R γ hφ_meas (fun i ↦ (z i).1.1) h)
        (fun θ θ' ↦ ENNReal.ofReal
          (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t_h.1)
            (popDEProposalDensity γ φ (fun i ↦ (z i).1.1) h) μ_aux θ.1 θ'.1)) := by rfl

theorem measurable_truncExchangeAccept_param {Ω 𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    [MeasurableSpace Ω] (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ : Measurable φ) {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ}
    (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (R : ℝ) (t_fn : Ω → Fin p → ℝ) (ht : Measurable t_fn)
    (θpop_fn : Ω → Fin H → Fin p → ℝ) (hθpop : ∀ i, Measurable fun ω ↦ θpop_fn ω i) (h : Fin H) :
    Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦
      genAuxExpectedAcceptProb s y (condGaussPrior lam2 (t_fn r.1.1))
        (popDEProposalDensity γ φ (θpop_fn r.1.1) h) μ_aux r.1.2.1 r.2.1 := by
  have hθ1 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ r.1.2.1 :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have hθ2 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ r.2.1 :=
    measurable_subtype_coe.comp measurable_snd
  have ht1 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ t_fn r.1.1 :=
    ht.comp (measurable_fst.comp measurable_fst)
  have hq : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦
      popDEProposalDensity γ φ (θpop_fn r.1.1) h r.1.2.1 r.2.1 := by
    simp_rw [popDEProposalDensity_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun q _ ↦ hφ.comp ?_)
    have hq1 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ θpop_fn r.1.1 q.1 :=
      (hθpop q.1).comp (measurable_fst.comp measurable_fst)
    have hq2 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ θpop_fn r.1.1 q.2 :=
      (hθpop q.2).comp (measurable_fst.comp measurable_fst)
    exact (hθ2.sub hθ1).sub ((hq1.sub hq2).const_smul γ)
  have hq_rev : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦
      popDEProposalDensity γ φ (θpop_fn r.1.1) h r.2.1 r.1.2.1 := by
    simp_rw [popDEProposalDensity_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun q _ ↦ hφ.comp ?_)
    have hq1 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ θpop_fn r.1.1 q.1 :=
      (hθpop q.1).comp (measurable_fst.comp measurable_fst)
    have hq2 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ θpop_fn r.1.1 q.2 :=
      (hθpop q.2).comp (measurable_fst.comp measurable_fst)
    exact (hθ1.sub hθ2).sub ((hq1.sub hq2).const_smul γ)
  simp_rw [genAuxExpectedAcceptProb_def, exchangeAcceptProb_def, exchangeRatio_def]
  refine Finset.measurable_sum Finset.univ fun y' _ ↦ ((hμ y').comp hθ2).mul ?_
  have hdot : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦
      Real.exp (dotProduct (r.1.2.1 - r.2.1) (s y' - s y)) :=
    Real.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).mul measurable_const).comp (hθ1.sub hθ2))
  have hπ1 := (measurable_condGaussPrior lam2).comp (ht1.prodMk hθ1)
  have hπ2 := (measurable_condGaussPrior lam2).comp (ht1.prodMk hθ2)
  exact measurable_const.min ((hdot.mul (hπ2.div hπ1)).mul (hq_rev.div hq))

theorem setLIntegral_truncBoxProposal {p H : ℕ} (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θ : BoxTheta p R)
    {S : Set (BoxTheta p R)} (hS : MeasurableSet S) {f : BoxTheta p R → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ θ' in S, f θ' ∂(truncBoxProposalKernel R γ hφ θpop h θ)) =
      (∫⁻ θ' in S, ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1) * f θ'
          ∂(boxThetaVol p R)) +
        (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
          ∂(boxThetaVol p R)) * S.indicator f θ := by
  have hq : Measurable fun θ' : BoxTheta p R ↦
      ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1) :=
    ((measurable_popDEProposalDensity_box γ hφ θpop h).comp
      (measurable_const.prodMk measurable_subtype_coe)).ennreal_ofReal
  rw [truncBoxProposalKernel_apply, Measure.restrict_add, lintegral_add_measure,
    Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hq hf hS,
    ← lintegral_indicator (μ := Measure.dirac θ) hS,
    lintegral_dirac' _ (hf.indicator hS), smul_eq_mul]
  rfl

theorem lintegral_truncBoxProposal {p H : ℕ} (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ}
    (hφ : Measurable φ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) (θ : BoxTheta p R)
    {f : BoxTheta p R → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ', f θ' ∂(truncBoxProposalKernel R γ hφ θpop h θ)) =
      (∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1) * f θ'
          ∂(boxThetaVol p R)) +
        (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ θpop h θ.1 θ'.1)
          ∂(boxThetaVol p R)) * f θ := by
  simpa only [Measure.restrict_univ, Set.indicator_univ] using
    setLIntegral_truncBoxProposal R γ hφ θpop h θ MeasurableSet.univ hf

private lemma measurable_qE_box {Ω : Type*} [MeasurableSpace Ω] {p H : ℕ}
    (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ : Measurable φ) (h : Fin H)
    (θpop_fn : Ω → Fin H → Fin p → ℝ) (hθpop : ∀ i, Measurable fun ω ↦ θpop_fn ω i) :
    Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦
      ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn r.1.1) h r.1.2.1 r.2.1) := by
  refine ENNReal.measurable_ofReal.comp ?_
  simp_rw [popDEProposalDensity_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun q _ ↦ hφ.comp ?_)
  have hθ1 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ r.1.2.1 :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have hθ2 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ r.2.1 :=
    measurable_subtype_coe.comp measurable_snd
  have hq1 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ θpop_fn r.1.1 q.1 :=
    (hθpop q.1).comp (measurable_fst.comp measurable_fst)
  have hq2 : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ θpop_fn r.1.1 q.2 :=
    (hθpop q.2).comp (measurable_fst.comp measurable_fst)
  exact (hθ2.sub hθ1).sub ((hq1.sub hq2).const_smul γ)

private lemma measurable_acceptRejectKernel_truncBox {Ω : Type*} [MeasurableSpace Ω] {p H : ℕ}
    (R γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ : Measurable φ) (h : Fin H)
    (θpop_fn : Ω → Fin H → Fin p → ℝ) (hθpop : ∀ i, Measurable fun ω ↦ θpop_fn ω i)
    (α : Ω → BoxTheta p R → BoxTheta p R → ℝ≥0∞)
    (hα : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ α r.1.1 r.1.2 r.2)
    (hmark : ∀ ω, IsMarkovKernel (truncBoxProposalKernel R γ hφ (θpop_fn ω) h)) :
    Measurable fun u : Ω × BoxTheta p R ↦
      acceptRejectKernel (truncBoxProposalKernel R γ hφ (θpop_fn u.1) h) (α u.1) u.2 := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hqE := measurable_qE_box R γ hφ h θpop_fn hθpop
  have hr : Measurable fun u : Ω × BoxTheta p R ↦
      1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1)
        ∂(boxThetaVol p R) :=
    measurable_const.sub (hqE.lintegral_prod_right' (ν := boxThetaVol p R))
  have hα_diag : Measurable fun u : Ω × BoxTheta p R ↦ α u.1 u.2 u.2 :=
    hα.comp (measurable_id.prodMk measurable_snd)
  have hS_ind : Measurable fun u : Ω × BoxTheta p R ↦
      S.indicator (1 : BoxTheta p R → ℝ≥0∞) u.2 :=
    ((measurable_const : Measurable (1 : BoxTheta p R → ℝ≥0∞)).indicator hS).comp measurable_snd
  have hpart1 : Measurable fun u : Ω × BoxTheta p R ↦
      (∫⁻ θ' in S, ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1) *
          α u.1 u.2 θ' ∂(boxThetaVol p R)) +
        (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1)
            ∂(boxThetaVol p R)) *
          S.indicator (α u.1 u.2) u.2 := by
    refine ((hqE.mul hα).lintegral_prod_right' (ν := (boxThetaVol p R).restrict S)).add ?_
    have hsi : Measurable fun u : Ω × BoxTheta p R ↦ S.indicator (α u.1 u.2) u.2 := by
      have : (fun u : Ω × BoxTheta p R ↦ S.indicator (α u.1 u.2) u.2) =
          fun u ↦ S.indicator (1 : BoxTheta p R → ℝ≥0∞) u.2 * α u.1 u.2 u.2 := by
        ext u; by_cases hu : u.2 ∈ S <;> simp [hu]
      rw [this]
      exact hS_ind.mul hα_diag
    exact hr.mul hsi
  have hpart2 : Measurable fun u : Ω × BoxTheta p R ↦
      S.indicator (1 : BoxTheta p R → ℝ≥0∞) u.2 *
        ((∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1) *
            (1 - α u.1 u.2 θ') ∂(boxThetaVol p R)) +
          (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1)
              ∂(boxThetaVol p R)) * (1 - α u.1 u.2 u.2)) :=
    hS_ind.mul (((hqE.mul (measurable_const.sub hα)).lintegral_prod_right'
      (ν := boxThetaVol p R)).add (hr.mul (measurable_const.sub hα_diag)))
  have heq : (fun u : Ω × BoxTheta p R ↦
        acceptRejectKernel (truncBoxProposalKernel R γ hφ (θpop_fn u.1) h) (α u.1) u.2 S) =
      fun u ↦ ((∫⁻ θ' in S, ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1) *
            α u.1 u.2 θ' ∂(boxThetaVol p R)) +
          (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1)
              ∂(boxThetaVol p R)) *
            S.indicator (α u.1 u.2) u.2) +
        S.indicator (1 : BoxTheta p R → ℝ≥0∞) u.2 *
          ((∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1) *
              (1 - α u.1 u.2 θ') ∂(boxThetaVol p R)) +
            (1 - ∫⁻ θ', ENNReal.ofReal (popDEProposalDensity γ φ (θpop_fn u.1) h u.2.1 θ'.1)
                ∂(boxThetaVol p R)) * (1 - α u.1 u.2 u.2)) := by
    ext u
    have : IsMarkovKernel (truncBoxProposalKernel R γ hφ (θpop_fn u.1) h) := hmark u.1
    have hα_p : Measurable (Function.uncurry (α u.1)) :=
      hα.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hα_l : Measurable (α u.1 u.2) := hα_p.of_uncurry_left
    have h1_α_l : Measurable (fun θ' ↦ 1 - α u.1 u.2 θ') := measurable_const.sub hα_l
    rw [acceptRejectKernel_apply' _ hα_p u.2 hS,
      setLIntegral_truncBoxProposal R γ hφ (θpop_fn u.1) h u.2 hS hα_l,
      lintegral_truncBoxProposal R γ hφ (θpop_fn u.1) h u.2 h1_α_l]
  rw [heq]
  exact hpart1.add hpart2

theorem isMarkovKernel_truncStageOneCondKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R δ T : ℝ) (h : Fin H) (z : Fin H → BoxChainState p R δ T) (t_h : BoxLatent p δ T) :
    IsMarkovKernel (truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z t_h) := by
  have : IsMarkovKernel (truncBoxProposalKernel R γ hφ_meas (fun i ↦ (z i).1.1) h) :=
    isMarkovKernel_truncBoxProposalKernel R hH γ hφ_meas hφ_nn hφ_int hφ_one _ h
  have hα := ENNReal.measurable_ofReal.comp
    ((measurable_truncExchangeAccept_param (Ω := Unit) s y lam2 γ hφ_meas hμ_meas R
      (fun _ ↦ t_h.1) measurable_const (fun _ i ↦ (z i).1.1) (fun _ ↦ measurable_const) h).comp
      (((measurable_const (a := ())).prodMk measurable_fst).prodMk measurable_snd))
  refine isMarkovKernel_acceptRejectKernel _ hα fun θ θ' ↦ ENNReal.ofReal_le_one.mpr ?_
  exact genAuxExpectedAcceptProb_le_one s y (condGaussPrior lam2 t_h.1)
    (popDEProposalDensity γ φ (fun i ↦ (z i).1.1) h) hμ_nn hμ_sum θ.1 θ'.1

theorem measurable_truncStageOneCondKernel_uncurry {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (R δ T : ℝ) (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    Measurable (Function.uncurry fun t_h θ_h ↦
      truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z t_h θ_h) := by
  let θpop : Fin H → Fin p → ℝ := fun i ↦ (z i).1.1
  have hmk : ∀ _ : BoxLatent p δ T,
      IsMarkovKernel (truncBoxProposalKernel R γ hφ_meas θpop h) :=
    fun _ ↦ isMarkovKernel_truncBoxProposalKernel R hH γ hφ_meas hφ_nn hφ_int hφ_one θpop h
  let α : BoxLatent p δ T → BoxTheta p R → BoxTheta p R → ℝ≥0∞ := fun t_h θ θ' ↦
    ENNReal.ofReal (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t_h.1)
      (popDEProposalDensity γ φ θpop h) μ_aux θ.1 θ'.1)
  have hacc : Measurable fun r : (BoxLatent p δ T × BoxTheta p R) × BoxTheta p R ↦
      α r.1.1 r.1.2 r.2 :=
    (measurable_truncExchangeAccept_param (Ω := BoxLatent p δ T) s y lam2 γ hφ_meas hμ_meas R
      Subtype.val measurable_subtype_coe (fun _ ↦ θpop) (fun _ ↦ measurable_const) h).ennreal_ofReal
  change Measurable fun u : BoxLatent p δ T × BoxTheta p R ↦
    acceptRejectKernel (truncBoxProposalKernel R γ hφ_meas θpop h) (α u.1) u.2
  exact measurable_acceptRejectKernel_truncBox R γ hφ_meas h (fun _ ↦ θpop)
    (fun _ ↦ measurable_const) α hacc hmk

theorem measurable_truncStageOneCondKernel_joint {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 : ℝ) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (R δ T : ℝ) (h : Fin H) :
    Measurable fun r : ((Fin H → BoxChainState p R δ T) × BoxLatent p δ T) × BoxTheta p R ↦
      truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h r.1.1 r.1.2 r.2 := by
  let Ω := (Fin H → BoxChainState p R δ T) × BoxLatent p δ T
  let θpop_fn : Ω → Fin H → Fin p → ℝ := fun ω i ↦ (ω.1 i).1.1
  have hθpop : ∀ i, Measurable fun ω : Ω ↦ θpop_fn ω i := fun i ↦
    measurable_subtype_coe.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hmk : ∀ ω : Ω, IsMarkovKernel (truncBoxProposalKernel R γ hφ_meas (θpop_fn ω) h) :=
    fun ω ↦ isMarkovKernel_truncBoxProposalKernel R hH γ hφ_meas hφ_nn hφ_int hφ_one (θpop_fn ω) h
  let α : Ω → BoxTheta p R → BoxTheta p R → ℝ≥0∞ := fun ω θ θ' ↦
    ENNReal.ofReal (genAuxExpectedAcceptProb s y (condGaussPrior lam2 ω.2.1)
      (popDEProposalDensity γ φ (θpop_fn ω) h) μ_aux θ.1 θ'.1)
  have hacc : Measurable fun r : (Ω × BoxTheta p R) × BoxTheta p R ↦ α r.1.1 r.1.2 r.2 :=
    (measurable_truncExchangeAccept_param (Ω := Ω) s y lam2 γ hφ_meas hμ_meas R
      (fun ω ↦ ω.2.1) (measurable_subtype_coe.comp measurable_snd) θpop_fn hθpop h).ennreal_ofReal
  change Measurable fun r : Ω × BoxTheta p R ↦
    acceptRejectKernel (truncBoxProposalKernel R γ hφ_meas (θpop_fn r.1) h) (α r.1) r.2
  exact measurable_acceptRejectKernel_truncBox R γ hφ_meas h θpop_fn hθpop α hacc hmk

theorem measurable_uncurry_truncCondLatentKernel {p : ℕ} (lam1 lam2 R δ T : ℝ) :
    Measurable (Function.uncurry fun (θ : BoxTheta p R) (_t : BoxLatent p δ T) ↦
      Kernel.const (BoxLatent p δ T) (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ) _t) := by
  simp only [Function.uncurry_def, Kernel.const_apply]
  exact (truncCondLatentKernel lam1 lam2 R δ T).measurable.comp measurable_fst

theorem isMarkovKernel_const_truncCondLatentKernel {p : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam2 : 0 < lam2) (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) (θ : BoxTheta p R) :
    IsMarkovKernel (Kernel.const (BoxLatent p δ T)
      (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ)) :=
  have : IsMarkovKernel (truncCondLatentKernel (p := p) lam1 lam2 R δ T) :=
    isMarkovKernel_truncCondLatentKernel hlam1 hlam2 R hδ hδT
  ⟨fun _ ↦ by rw [Kernel.const_apply]; infer_instance⟩

/-- Single-chain truncated Algorithm 1 conditional slice kernel on `BoxChainState p R δ T`. -/
def truncPopChainSliceKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    Kernel (BoxChainState p R δ T) (BoxChainState p R δ T) :=
  have : ∀ t_h, IsMarkovKernel (truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z t_h) :=
    isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum R δ T h z
  have : ∀ θ, IsMarkovKernel (Kernel.const (BoxLatent p δ T)
      (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ)) :=
    isMarkovKernel_const_truncCondLatentKernel hlam1 hlam2 R hδ hδT
  singleChainGibbsKernel
    (truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z)
    (measurable_truncStageOneCondKernel_uncurry s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas R δ T h z)
    (fun θ ↦ Kernel.const (BoxLatent p δ T) (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))
    (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T)

theorem truncPopChainSliceKernel_def {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) (h : Fin H)
    (z : Fin H → BoxChainState p R δ T) :
    truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμ_meas hμ_nn
        hμ_sum R hδ hδT h z =
      @singleChainGibbsKernel (BoxTheta p R) (BoxLatent p δ T) _ _
        (truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z)
        (isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum R δ T h z)
        (measurable_truncStageOneCondKernel_uncurry s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas R δ T h z)
        (fun θ ↦ Kernel.const (BoxLatent p δ T) (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))
        (isMarkovKernel_const_truncCondLatentKernel hlam1 hlam2 R hδ hδT)
        (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T) := by rfl

/-- Ideal single-chain truncated Algorithm 1 conditional slice kernel. -/
def idealTruncPopChainSliceKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    Kernel (BoxChainState p R δ T) (BoxChainState p R δ T) :=
  truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') R hδ hδT h z

theorem idealTruncPopChainSliceKernel_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) (R : ℝ) {δ T : ℝ} (hδ : 0 < δ)
    (hδT : 1 + δ < T) (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    idealTruncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one R hδ hδT h z =
      truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        (fun y' ↦ (continuous_ergmProb s y').measurable)
        (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') R hδ hδT h z := by
  rfl

private lemma truncPopChainSliceKernel_stage_markov {𝒴 : Type*} [Fintype 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1) {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ}
    (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y')) (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y')
    (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1) (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (h : Fin H) :
    (∀ z t_h, IsMarkovKernel (truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z t_h)) ∧
      (∀ θ, IsMarkovKernel (Kernel.const (BoxLatent p δ T)
        (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))) :=
  ⟨fun z ↦ isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum R δ T h z,
    isMarkovKernel_const_truncCondLatentKernel hlam1 hlam2 R hδ hδT⟩

theorem isMarkovKernel_truncPopChainSliceKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    IsMarkovKernel (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum R hδ hδT h z) := by
  have hmk := truncPopChainSliceKernel_stage_markov s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT h
  have := hmk.1 z; have := hmk.2
  rw [truncPopChainSliceKernel_def]; exact isMarkovKernel_singleChainGibbsKernel _ _ _ _

theorem truncPopChainSliceKernel_map_fst {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R hδ hδT h z (z h)).map Prod.fst =
      truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z (z h).2 (z h).1 := by
  have hmk := truncPopChainSliceKernel_stage_markov s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT h
  have := hmk.1 z; have := hmk.2
  have : IsMarkovKernel (truncCondLatentKernel (p := p) lam1 lam2 R δ T) :=
    isMarkovKernel_truncCondLatentKernel hlam1 hlam2 R hδ hδT
  let K1 := stageOneThetaKernel (truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z)
    (measurable_truncStageOneCondKernel_uncurry s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas R δ T h z)
  let K2 := stageTwoLatentKernel
    (fun θ ↦ Kernel.const (BoxLatent p δ T) (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))
    (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T)
  have : IsMarkovKernel K2 := isMarkovKernel_stageTwoLatentKernel _ _
  have hK2 : ∀ q : BoxChainState p R δ T, (K2 q).map Prod.fst = Measure.dirac q.1 := fun q ↦ by
    dsimp only [K2]
    rw [stageTwoLatentKernel_apply, Kernel.const_apply,
      Measure.map_map measurable_fst measurable_prodMk_left]
    change Measure.map (fun _ : BoxLatent p δ T ↦ q.1) _ = _
    rw [Measure.map_const, measure_univ, one_smul]
  rw [truncPopChainSliceKernel_def, singleChainGibbsKernel_def, Kernel.comp_apply]
  change (K2 ∘ₘ (K1 (z h))).map Prod.fst = _
  rw [Measure.map_bind K2.aemeasurable measurable_fst.aemeasurable]; simp_rw [hK2]
  have hbind_fst : (K1 (z h)).bind (fun q : BoxChainState p R δ T ↦ Measure.dirac q.1) =
      (K1 (z h)).map Prod.fst := by
    ext S hS
    change ((Measure.dirac ∘ Prod.fst) ∘ₘ K1 (z h)) S = (Measure.map Prod.fst (K1 (z h))) S
    rw [Measure.bind_apply hS (Measure.measurable_dirac.comp measurable_fst).aemeasurable,
      Measure.map_apply measurable_fst hS, ← one_mul ((K1 (z h)) (Prod.fst ⁻¹' S)),
      ← lintegral_indicator_const (measurable_fst hS) 1]
    refine lintegral_congr fun q ↦ ?_
    dsimp only [Function.comp_def]; rw [Measure.dirac_apply' _ hS]
    by_cases hq : q.1 ∈ S <;> simp [hq]
  rw [hbind_fst]; dsimp only [K1]
  rw [stageOneThetaKernel_apply, Measure.map_map measurable_fst measurable_prodMk_right,
    show Prod.fst ∘ (fun θ' : BoxTheta p R ↦ (θ', (z h).2)) = id from rfl, Measure.map_id]

private lemma measurable_truncPopChainSlice_eval {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) (h : Fin H)
    (hM_meas : Measurable fun z : Fin H → BoxChainState p R δ T ↦
      truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z (z h).2 (z h).1) :
    Measurable fun z : Fin H → BoxChainState p R δ T ↦
      truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R hδ hδT h z (z h) := by
  have hmk := truncPopChainSliceKernel_stage_markov s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT h
  have := hmk.2
  let M : Kernel (Fin H → BoxChainState p R δ T) (BoxTheta p R) := Kernel.mk _ hM_meas
  have : IsMarkovKernel M := ⟨fun z ↦ (hmk.1 z (z h).2).isProbabilityMeasure (z h).1⟩
  have h1_diag : Measurable fun z : Fin H → BoxChainState p R δ T ↦
      (M z).map (fun θ' ↦ (θ', (z h).2)) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have hpre : ∀ z : Fin H → BoxChainState p R δ T,
        ((M z).map (fun θ' ↦ (θ', (z h).2))) S =
        ∫⁻ θ' : BoxTheta p R, S.indicator (1 : BoxChainState p R δ T → ℝ≥0∞) (θ', (z h).2)
          ∂(M z) := fun z ↦ by
      rw [← setLIntegral_one, ← lintegral_indicator hS,
        lintegral_map (measurable_const.indicator hS) measurable_prodMk_right]; rfl
    simp_rw [hpre]
    have hF : Measurable fun q : (Fin H → BoxChainState p R δ T) × BoxTheta p R ↦
        S.indicator (1 : BoxChainState p R δ T → ℝ≥0∞) (q.2, (q.1 h).2) :=
      (measurable_const.indicator hS).comp
        (measurable_snd.prodMk (measurable_snd.comp ((measurable_pi_apply h).comp measurable_fst)))
    exact hF.lintegral_kernel_prod_right' (κ := M)
  let K2 := stageTwoLatentKernel
    (fun θ ↦ Kernel.const (BoxLatent p δ T) (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))
    (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T)
  let M1 : Kernel (Fin H → BoxChainState p R δ T) (BoxChainState p R δ T) := Kernel.mk _ h1_diag
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq : (fun z : Fin H → BoxChainState p R δ T ↦
        truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum R hδ hδT h z (z h) S) =
      fun z ↦ ∫⁻ q : BoxChainState p R δ T, K2 q S ∂(M1 z) := by
    ext z
    rw [truncPopChainSliceKernel_def, singleChainGibbsKernel_def, Kernel.comp_apply' _ _ _ hS,
      stageOneThetaKernel_apply]
    simp only [M1, M, K2, Kernel.coe_mk]
  rw [heq]; exact (K2.measurable_coe hS).lintegral_kernel (κ := M1)

theorem measurable_truncPopChainSliceKernel_diag {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) (h : Fin H) :
    Measurable fun z : Fin H → BoxChainState p R δ T ↦
      truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R hδ hδT h z (z h) := by
  have hjoint := measurable_truncStageOneCondKernel_joint s y lam2 hH γ hφ_meas hφ_nn
    hφ_int hφ_one hμ_meas R δ T h
  have harg : Measurable fun z : Fin H → BoxChainState p R δ T ↦ ((z, (z h).2), (z h).1) :=
    ((measurable_id (α := Fin H → BoxChainState p R δ T)).prodMk
      ((measurable_snd (α := BoxTheta p R) (β := BoxLatent p δ T)).comp
        (measurable_pi_apply h))).prodMk
      ((measurable_fst (α := BoxTheta p R) (β := BoxLatent p δ T)).comp (measurable_pi_apply h))
  have hM : Measurable fun z : Fin H → BoxChainState p R δ T ↦
      truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T h z (z h).2 (z h).1 :=
    by simpa only [Function.comp_def] using hjoint.comp harg
  exact measurable_truncPopChainSlice_eval s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    hμ_meas hμ_nn hμ_sum R hδ hδT h hM

end Papers.arxiv_2608_25280

end
