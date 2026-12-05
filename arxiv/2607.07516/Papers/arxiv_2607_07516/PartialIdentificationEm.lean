module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07516.CompleteCaseAndUniqueness

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Partial Identification Intervals, Profile Log-Likelihood, EM M-Step, and Table 1

Formalization of Section 4.5 (`\label{sec:CI}`, `\label{alg:em}`) and Example 10 (`\label{ex:sim}`,
Table 1 `\label{tab:sim}`) of Greenshtein and Ritov (`arXiv:2607.07516`).

## Main declarations

- **Identified SPMLE set & linear constraints (`\label{sec:CI}`, lines 695–718)**:
  `Papers.«arxiv-2607.07516».spmleSet`, `Papers.«arxiv-2607.07516».convex_spmleSet`,
  `Papers.«arxiv-2607.07516».mem_spmleSet_iff_mixtureDensity_eq`,
  `Papers.«arxiv-2607.07516».identifiedFunctionalImage`,
  `Papers.«arxiv-2607.07516».convex_identifiedFunctionalImage`,
  `Papers.«arxiv-2607.07516».identifiedLower`, `Papers.«arxiv-2607.07516».identifiedUpper`.
- **Profile log-likelihood & Wilks confidence set (lines 712–725)**:
  `Papers.«arxiv-2607.07516».profileFeasibleSet`, `Papers.«arxiv-2607.07516».profileLogLik`,
  `Papers.«arxiv-2607.07516».concaveOn_profileLogLik`,
  `Papers.«arxiv-2607.07516».wilksConfidenceSet`,
  `Papers.«arxiv-2607.07516».convex_wilksConfidenceSet`,
  `Papers.«arxiv-2607.07516».identifiedFunctionalImage_subset_wilksConfidenceSet`.
- **Discrete grid EM & constrained M-step (`\label{alg:em}`, lines 730–766)**:
  `Papers.«arxiv-2607.07516».gridLogLik`, `Papers.«arxiv-2607.07516».emPseudoCounts`,
  `Papers.«arxiv-2607.07516».sum_emPseudoCounts_eq`,
  `Papers.«arxiv-2607.07516».unconstrainedMStep`,
  `Papers.«arxiv-2607.07516».unconstrainedMStep_optimal`,
  `Papers.«arxiv-2607.07516».constrainedMStep`,
  `Papers.«arxiv-2607.07516».sum_constrainedMStep_eq_one`,
  `Papers.«arxiv-2607.07516».constrainedMStep_optimal`,
  `Papers.«arxiv-2607.07516».em_unconstrained_step_logLik_ge`,
  `Papers.«arxiv-2607.07516».EmPartiallyIdentifiedState`,
  `Papers.«arxiv-2607.07516».emPartiallyIdentifiedStep`,
  `Papers.«arxiv-2607.07516».emPartiallyIdentifiedStep_fixed_logLik_diff`.
- **Simulation study Table 1 (`\label{tab:sim}`, lines 786–800)**:
  `Papers.«arxiv-2607.07516».betaBinomialZeroProb` and exact rational evaluations for all four
  parameter rows `(κ, α, β) ∈ {(2, 1, 4), (5, 1, 4), (5, 4, 1), (10, 3, 12)}`.

## Formalization notes

- **Multiplier shift and threshold scaling in constrained M-step / Algorithm 1 (lines 740, 760,
  763)**: Lines 740 and 760 write $n + \gamma \eta(\theta_a)$ without displaying the normalization
  shift $-\gamma \eta$; `constrainedMStep_eq_shifted_denom` records
  $n + \gamma(\eta_a - v) = (n - \gamma v) + \gamma \eta_a$. Line 763 writes
  $\ell(0) - \ell(\alpha) - \chi^2_{1,\alpha_0}$ in the exponent, whereas lines 721 and 742 target
  $\ell(0) - \ell(\alpha) = \frac{1}{2}\chi^2_\alpha$; `emPartiallyIdentifiedStep` parameterizes
  the target log-likelihood drop by `crit : ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_07516

/-! ### Section 4.5 (lines 695–718): Identified SPMLE set and linear-constraint characterization -/

section IdentifiedSpmleSet

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ]

/-- Set of all semiparametric maximum likelihood estimators (SPMLEs) over `𝒢` for `Y`. -/
def spmleSet {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) :
    Set (Measure Θ) := {G | IsSPMLE 𝒢 f Y G}

/-- Explicit equational unfolding of `spmleSet`. -/
lemma spmleSet_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) :
    spmleSet 𝒢 f Y = {G | IsSPMLE 𝒢 f Y G} := by simp only [spmleSet]

@[simp, grind =]
lemma mem_spmleSet_iff {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (G : Measure Θ) : G ∈ spmleSet 𝒢 f Y ↔ IsSPMLE 𝒢 f Y G := by
  simp only [spmleSet, Set.mem_ofPred_eq]

/-- Over a measure-convex class `𝒢` admitting a positive-likelihood SPMLE, the set of
integrable SPMLEs is closed under binary convex combinations. -/
theorem convex_spmleSet {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    (h𝒢 : IsMeasureConvex 𝒢)
    (hG₀ : ∃ G₀ ∈ spmleSet 𝒢 f Y,
      0 < sampleLik f Y G₀ ∧ ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀)
    {G₁ G₂ : Measure Θ} (hG₁ : G₁ ∈ spmleSet 𝒢 f Y) (hG₂ : G₂ ∈ spmleSet 𝒢 f Y)
    (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    (h₂ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (ENNReal.ofReal (1 - t) • G₁ + ENNReal.ofReal t • G₂) ∈ spmleSet 𝒢 f Y := by
  rcases hG₀ with ⟨G₀, hG₀_mem, hpos₀, _⟩
  have hpos₁ : 0 < sampleLik f Y G₁ := lt_of_lt_of_le hpos₀ (hG₁.2.2 G₀ hG₀_mem.1 hG₀_mem.2.1)
  exact isSPMLE_convexComb h𝒢 hG₁ hG₂ hpos₁ h₁ h₂ ht.1 ht.2

/-- **Linear-constraint characterization of the SPMLE set (`\eqref{706}`)**: given one
positive-likelihood SPMLE `Ghat ∈ spmleSet 𝒢 f Y`, `G ∈ 𝒢` belongs to `spmleSet 𝒢 f Y` iff its
fitted mixture density matches `mixtureDensity f Ghat` at every sample point `Y i`. -/
theorem mem_spmleSet_iff_mixtureDensity_eq {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {Ghat G : Measure Θ} (h𝒢 : IsMeasureConvex 𝒢)
    (hGhat : Ghat ∈ spmleSet 𝒢 f Y) (hpos : 0 < sampleLik f Y Ghat)
    (hhat_int : ∀ i, Integrable (fun θ ↦ f θ (Y i)) Ghat)
    (hG_mem : G ∈ 𝒢) (hG_int : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G) :
    G ∈ spmleSet 𝒢 f Y ↔ ∀ i, mixtureDensity f G (Y i) = mixtureDensity f Ghat (Y i) := by
  refine ⟨fun hG i ↦ (mixtureDensity_eq_of_isSPMLE h𝒢 hGhat hG hpos hhat_int hG_int i).symm,
    fun heq ↦ ⟨hG_mem, fun i ↦ by rw [heq i]; exact hGhat.2.1 i, fun G' hG' hG'nn ↦ ?_⟩⟩
  have hlik : sampleLik f Y G = sampleLik f Y Ghat := by simp only [sampleLik_apply, heq]
  rw [hlik]; exact hGhat.2.2 G' hG' hG'nn

/-- Partially identified range of `latentMean η G` over all `η`-integrable SPMLEs. -/
def identifiedFunctionalImage {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) : Set ℝ :=
  latentMean η '' {G ∈ spmleSet 𝒢 f Y | Integrable η G}

/-- Explicit equational unfolding of `identifiedFunctionalImage`. -/
lemma identifiedFunctionalImage_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ)
    (Y : Fin n → 𝒴) (η : Θ → ℝ) :
    identifiedFunctionalImage 𝒢 f Y η =
      latentMean η '' {G ∈ spmleSet 𝒢 f Y | Integrable η G} := by
  simp only [identifiedFunctionalImage]

@[simp, grind =]
lemma mem_identifiedFunctionalImage_iff {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ)
    (Y : Fin n → 𝒴) (η : Θ → ℝ) (v : ℝ) :
    v ∈ identifiedFunctionalImage 𝒢 f Y η ↔
      ∃ G ∈ spmleSet 𝒢 f Y, Integrable η G ∧ latentMean η G = v := by
  simp only [identifiedFunctionalImage, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- The partial-identification image `identifiedFunctionalImage 𝒢 f Y η` is convex (hence an
interval in `ℝ`) whenever `𝒢` is measure-convex and admits a positive-likelihood SPMLE. -/
theorem convex_identifiedFunctionalImage {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} (h𝒢 : IsMeasureConvex 𝒢)
    (hG₀ : ∃ G₀ ∈ spmleSet 𝒢 f Y, 0 < sampleLik f Y G₀)
    (hf_int : ∀ G ∈ 𝒢, ∀ i, Integrable (fun θ ↦ f θ (Y i)) G) (η : Θ → ℝ) :
    Convex ℝ (identifiedFunctionalImage 𝒢 f Y η) := by
  rintro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases (mem_identifiedFunctionalImage_iff 𝒢 f Y η v₁).mp hv₁ with ⟨G₁, hG₁, hη₁, rfl⟩
  rcases (mem_identifiedFunctionalImage_iff 𝒢 f Y η v₂).mp hv₂ with ⟨G₂, hG₂, hη₂, rfl⟩
  have ha_eq : a = 1 - b := by linarith
  have hb_le : b ≤ 1 := by linarith
  let Gb : Measure Θ := ENNReal.ofReal (1 - b) • G₁ + ENNReal.ofReal b • G₂
  have hG₀' : ∃ G₀ ∈ spmleSet 𝒢 f Y,
      0 < sampleLik f Y G₀ ∧ ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀ := by
    rcases hG₀ with ⟨G₀, hG₀_mem, hpos₀⟩; exact ⟨G₀, hG₀_mem, hpos₀, hf_int G₀ hG₀_mem.1⟩
  refine (mem_identifiedFunctionalImage_iff 𝒢 f Y η _).mpr ⟨Gb,
    convex_spmleSet h𝒢 hG₀' hG₁ hG₂ (hf_int G₁ hG₁.1) (hf_int G₂ hG₂.1) ⟨hb, hb_le⟩,
    (hη₁.smul_measure ENNReal.ofReal_ne_top).add_measure (hη₂.smul_measure ENNReal.ofReal_ne_top),
    ?_⟩
  rw [latentMean_convex_comb hb hb_le hη₁ hη₂, ha_eq]

/-- Lower endpoint $\eta_G^- = \inf\{\eta_{\hat G} : \hat G \text{ is SPMLE}\}$ (`\eqref{717}`). -/
def identifiedLower {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) : ℝ := sInf (identifiedFunctionalImage 𝒢 f Y η)

/-- Explicit equational unfolding of `identifiedLower`. -/
lemma identifiedLower_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) : identifiedLower 𝒢 f Y η = sInf (identifiedFunctionalImage 𝒢 f Y η) := by
  simp only [identifiedLower]

/-- Upper endpoint $\eta_G^+ = \sup\{\eta_{\hat G} : \hat G \text{ is SPMLE}\}$ (`\eqref{716}`). -/
def identifiedUpper {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) : ℝ := sSup (identifiedFunctionalImage 𝒢 f Y η)

/-- Explicit equational unfolding of `identifiedUpper`. -/
lemma identifiedUpper_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) : identifiedUpper 𝒢 f Y η = sSup (identifiedFunctionalImage 𝒢 f Y η) := by
  simp only [identifiedUpper]

/-- Every element of `identifiedFunctionalImage 𝒢 f Y η` lies in
`[identifiedLower, identifiedUpper]` when bounded below and above. -/
lemma identifiedLower_le_and_le_identifiedUpper {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {η : Θ → ℝ} {v : ℝ}
    (hbdd_lo : BddBelow (identifiedFunctionalImage 𝒢 f Y η))
    (hbdd_hi : BddAbove (identifiedFunctionalImage 𝒢 f Y η))
    (hv : v ∈ identifiedFunctionalImage 𝒢 f Y η) :
    identifiedLower 𝒢 f Y η ≤ v ∧ v ≤ identifiedUpper 𝒢 f Y η :=
  ⟨csInf_le hbdd_lo hv, le_csSup hbdd_hi hv⟩

end IdentifiedSpmleSet

/-! ### Section 4.5 (lines 712–725): Constrained profile log-likelihood & Wilks confidence set -/

section ProfileLikelihood

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ]

/-- Feasible target-mean values realized by strictly positive-density, `η`-integrable `G ∈ 𝒢`. -/
def profileFeasibleSet {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ G ∈ 𝒢, (∀ i, 0 < mixtureDensity f G (Y i)) ∧ Integrable η G ∧ latentMean η G = v}

/-- Explicit equational unfolding of `profileFeasibleSet`. -/
lemma profileFeasibleSet_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) :
    profileFeasibleSet 𝒢 f Y η =
      {v : ℝ | ∃ G ∈ 𝒢,
        (∀ i, 0 < mixtureDensity f G (Y i)) ∧ Integrable η G ∧ latentMean η G = v} := by
  simp only [profileFeasibleSet]

@[simp, grind =]
lemma mem_profileFeasibleSet_iff {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (v : ℝ) :
    v ∈ profileFeasibleSet 𝒢 f Y η ↔
      ∃ G ∈ 𝒢, (∀ i, 0 < mixtureDensity f G (Y i)) ∧ Integrable η G ∧ latentMean η G = v := by
  simp only [profileFeasibleSet, Set.mem_ofPred_eq]

/-- Constrained profile log-likelihood
$\ell(\hat G_\eta) = \sup\{\ell(G) : G \in \mathcal{G},\; f_G(Y_i) > 0,\; \eta_G = v\}$
(`\eqref{714}`). -/
def profileLogLik {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (v : ℝ) : ℝ :=
  sSup {sampleLogLik f Y G | (G : Measure Θ) (_ : G ∈ 𝒢)
    (_ : ∀ i, 0 < mixtureDensity f G (Y i)) (_ : Integrable η G) (_ : latentMean η G = v)}

/-- Explicit equational unfolding of `profileLogLik`. -/
lemma profileLogLik_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (v : ℝ) :
    profileLogLik 𝒢 f Y η v =
      sSup {sampleLogLik f Y G | (G : Measure Θ) (_ : G ∈ 𝒢)
        (_ : ∀ i, 0 < mixtureDensity f G (Y i)) (_ : Integrable η G) (_ : latentMean η G = v)} := by
  simp only [profileLogLik]

private def profileLogLikFiber {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (v : ℝ) : Set ℝ :=
  {sampleLogLik f Y G | (G : Measure Θ) (_ : G ∈ 𝒢)
    (_ : ∀ i, 0 < mixtureDensity f G (Y i)) (_ : Integrable η G) (_ : latentMean η G = v)}

private lemma bddAbove_profileLogLikFiber {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} (hbdd : ∃ M : ℝ, ∀ G ∈ 𝒢, (∀ i, 0 < mixtureDensity f G (Y i)) →
      sampleLogLik f Y G ≤ M) (η : Θ → ℝ) (v : ℝ) :
    BddAbove (profileLogLikFiber 𝒢 f Y η v) := by
  rcases hbdd with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨G, hG, hpos, _, _, rfl⟩; exact hM G hG hpos⟩

private lemma nonempty_profileLogLikFiber_of_mem {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {η : Θ → ℝ} {v : ℝ} (hv : v ∈ profileFeasibleSet 𝒢 f Y η) :
    (profileLogLikFiber 𝒢 f Y η v).Nonempty := by
  rcases (mem_profileFeasibleSet_iff 𝒢 f Y η v).mp hv with ⟨G, hG, hpos, hη, hmean⟩
  exact ⟨sampleLogLik f Y G, G, hG, hpos, hη, hmean, rfl⟩

/-- Concavity of the constrained profile log-likelihood `v ↦ profileLogLik 𝒢 f Y η v` on the
feasible set `profileFeasibleSet 𝒢 f Y η` over any measure-convex class `𝒢`. -/
theorem concaveOn_profileLogLik {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    (h𝒢 : IsMeasureConvex 𝒢)
    (hf_int : ∀ G ∈ 𝒢, ∀ i, Integrable (fun θ ↦ f θ (Y i)) G)
    (hbdd : ∃ M : ℝ, ∀ G ∈ 𝒢, (∀ i, 0 < mixtureDensity f G (Y i)) → sampleLogLik f Y G ≤ M)
    (η : Θ → ℝ) :
    ConcaveOn ℝ (profileFeasibleSet 𝒢 f Y η) (profileLogLik 𝒢 f Y η) := by
  have hconv_feas : Convex ℝ (profileFeasibleSet 𝒢 f Y η) := by
    rintro v₁ hv₁ v₂ hv₂ a b ha hb hab
    rcases (mem_profileFeasibleSet_iff 𝒢 f Y η v₁).mp hv₁ with ⟨G₁, hG₁, hpos₁, hη₁, hmean₁⟩
    rcases (mem_profileFeasibleSet_iff 𝒢 f Y η v₂).mp hv₂ with ⟨G₂, hG₂, hpos₂, hη₂, hmean₂⟩
    have ha_eq : a = 1 - b := by linarith
    have hb_le : b ≤ 1 := by linarith
    refine (mem_profileFeasibleSet_iff 𝒢 f Y η _).mpr
      ⟨ENNReal.ofReal (1 - b) • G₁ + ENNReal.ofReal b • G₂,
        h𝒢.ofReal_convexComb_mem hG₁ hG₂ hb hb_le, fun i ↦ ?_,
        (hη₁.smul_measure ENNReal.ofReal_ne_top).add_measure
          (hη₂.smul_measure ENNReal.ofReal_ne_top), ?_⟩
    · rw [mixtureDensity_convex_comb hb hb_le (hf_int G₁ hG₁ i) (hf_int G₂ hG₂ i), ← ha_eq]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]; exact hpos₂ i
      · linarith [mul_pos ha_pos (hpos₁ i), mul_nonneg hb (hpos₂ i).le]
    · rw [latentMean_convex_comb hb hb_le hη₁ hη₂, ← ha_eq, hmean₁, hmean₂]
  refine ⟨hconv_feas, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := (by linarith); simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := (by linarith); simp [ha1]
  have ha_eq : a = 1 - b := by linarith
  have hb_le : b ≤ 1 := by linarith
  have h_step1 : profileLogLik 𝒢 f Y η v₁ ≤
      (profileLogLik 𝒢 f Y η (a * v₁ + b * v₂) - b * profileLogLik 𝒢 f Y η v₂) / a := by
    rw [profileLogLik_def]
    refine csSup_le (nonempty_profileLogLikFiber_of_mem hv₁) ?_
    rintro _ ⟨G₁, hG₁, hpos₁, hη₁, hmean₁, rfl⟩
    rw [le_div_iff₀ ha_pos, mul_comm _ a, le_sub_iff_add_le, ← le_sub_iff_add_le',
      mul_comm b _, ← le_div_iff₀ hb_pos, profileLogLik_def]
    refine csSup_le (nonempty_profileLogLikFiber_of_mem hv₂) ?_
    rintro _ ⟨G₂, hG₂, hpos₂, hη₂, hmean₂, rfl⟩
    rw [le_div_iff₀ hb_pos, mul_comm _ b, le_sub_iff_add_le']
    let Gb : Measure Θ := ENNReal.ofReal (1 - b) • G₁ + ENNReal.ofReal b • G₂
    have hGb_pos : ∀ i, 0 < mixtureDensity f Gb (Y i) := fun i ↦ by
      rw [mixtureDensity_convex_comb hb hb_le (hf_int G₁ hG₁ i) (hf_int G₂ hG₂ i), ← ha_eq]
      linarith [mul_pos ha_pos (hpos₁ i), mul_pos hb_pos (hpos₂ i)]
    have hGb_mean : latentMean η Gb = a * v₁ + b * v₂ := by
      rw [latentMean_convex_comb hb hb_le hη₁ hη₂, ← ha_eq, hmean₁, hmean₂]; simp only [smul_eq_mul]
    have hconc_log : a * sampleLogLik f Y G₁ + b * sampleLogLik f Y G₂ ≤ sampleLogLik f Y Gb := by
      simp only [sampleLogLik_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mixtureDensity_convex_comb hb hb_le (hf_int G₁ hG₁ i) (hf_int G₂ hG₂ i), ← ha_eq]
      simpa only [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ i) (hpos₂ i) ha hb hab
    exact hconc_log.trans (le_csSup (bddAbove_profileLogLikFiber hbdd η (a * v₁ + b * v₂))
      ⟨Gb, h𝒢.ofReal_convexComb_mem hG₁ hG₂ hb hb_le, hGb_pos,
        (hη₁.smul_measure ENNReal.ofReal_ne_top).add_measure
          (hη₂.smul_measure ENNReal.ofReal_ne_top), hGb_mean, rfl⟩)
  rw [le_div_iff₀ ha_pos, mul_comm _ a] at h_step1; linarith

/-- Wilks profile-likelihood confidence set
$\{\eta : \ell(\hat G_\eta) > \ell_{\max} - \frac{1}{2}\chi^2_\alpha\}$
(`\eqref{721}`–`\eqref{723}`). -/
def wilksConfidenceSet {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (ℓ_max crit : ℝ) : Set ℝ :=
  {v : ℝ | ℓ_max - crit / 2 < profileLogLik 𝒢 f Y η v}

/-- Explicit equational unfolding of `wilksConfidenceSet`. -/
lemma wilksConfidenceSet_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (ℓ_max crit : ℝ) :
    wilksConfidenceSet 𝒢 f Y η ℓ_max crit =
      {v : ℝ | ℓ_max - crit / 2 < profileLogLik 𝒢 f Y η v} := by
  simp only [wilksConfidenceSet]

@[simp, grind =]
lemma mem_wilksConfidenceSet_iff {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (η : Θ → ℝ) (ℓ_max crit v : ℝ) :
    v ∈ wilksConfidenceSet 𝒢 f Y η ℓ_max crit ↔
      ℓ_max - crit / 2 < profileLogLik 𝒢 f Y η v := by
  simp only [wilksConfidenceSet, Set.mem_ofPred_eq]

/-- Any superlevel set of a concave profile log-likelihood restricted to `S` is convex (hence an
interval in `ℝ`). -/
theorem convex_wilksConfidenceSet {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {η : Θ → ℝ} {S : Set ℝ}
    (hconc : ConcaveOn ℝ S (profileLogLik 𝒢 f Y η)) (ℓ_max crit : ℝ) :
    Convex ℝ (S ∩ wilksConfidenceSet 𝒢 f Y η ℓ_max crit) := by
  rintro v₁ ⟨hv₁S, hv₁W⟩ v₂ ⟨hv₂S, hv₂W⟩ a b ha hb hab
  refine ⟨hconc.1 hv₁S hv₂S ha hb hab, ?_⟩
  rw [mem_wilksConfidenceSet_iff] at hv₁W hv₂W ⊢
  have hconc_pt := hconc.2 hv₁S hv₂S ha hb hab
  simp only [smul_eq_mul] at hconc_pt
  have hlt : ℓ_max - crit / 2 < a * profileLogLik 𝒢 f Y η v₁ + b * profileLogLik 𝒢 f Y η v₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := (by linarith); simpa [hb1] using hv₂W
    · linarith [mul_lt_mul_of_pos_left hv₁W ha_pos, mul_le_mul_of_nonneg_left hv₂W.le hb,
        show a * (ℓ_max - crit / 2) + b * (ℓ_max - crit / 2) = ℓ_max - crit / 2 by
          calc a * (ℓ_max - crit / 2) + b * (ℓ_max - crit / 2)
              = (a + b) * (ℓ_max - crit / 2) := by ring
            _ = ℓ_max - crit / 2 := by rw [hab, one_mul]]
  exact hlt.trans_le hconc_pt

/-- Every value in `identifiedFunctionalImage 𝒢 f Y η` lies in
`wilksConfidenceSet 𝒢 f Y η ℓ_max crit` whenever `0 < crit` and `ℓ_max` is the SPMLE
log-likelihood. -/
theorem identifiedFunctionalImage_subset_wilksConfidenceSet {n : ℕ} {𝒢 : Set (Measure Θ)}
    {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {η : Θ → ℝ} {Ghat : Measure Θ} {ℓ_max crit : ℝ}
    (hGhat : Ghat ∈ spmleSet 𝒢 f Y) (hpos : ∀ i, 0 < mixtureDensity f Ghat (Y i))
    (hℓ : ℓ_max = sampleLogLik f Y Ghat) (hcrit : 0 < crit) :
    identifiedFunctionalImage 𝒢 f Y η ⊆ wilksConfidenceSet 𝒢 f Y η ℓ_max crit := by
  intro v hv
  rcases (mem_identifiedFunctionalImage_iff 𝒢 f Y η v).mp hv with ⟨G, hG, hη, hmean⟩
  have hmax_log := (isSPMLE_iff_sampleLogLik hpos).mp hGhat |>.2
  have hlik_eq : sampleLik f Y G = sampleLik f Y Ghat :=
    le_antisymm (hGhat.2.2 G hG.1 hG.2.1) (hG.2.2 Ghat hGhat.1 hGhat.2.1)
  have hGpos : ∀ i, 0 < mixtureDensity f G (Y i) :=
    forall_pos_of_pos_sampleLik hG.2.1 (hlik_eq ▸ sampleLik_pos hpos)
  have hGlog : sampleLogLik f Y G = sampleLogLik f Y Ghat := by
    rw [← log_sampleLik_eq_sampleLogLik hGpos, ← log_sampleLik_eq_sampleLogLik hpos, hlik_eq]
  have hprof_eq : profileLogLik 𝒢 f Y η v = sampleLogLik f Y Ghat := by
    apply le_antisymm
    · rw [profileLogLik_def]
      refine csSup_le ⟨sampleLogLik f Y G, G, hG.1, hGpos, hη, hmean, rfl⟩ ?_
      rintro _ ⟨G', hG', hG'pos, _, _, rfl⟩; exact hmax_log G' hG' hG'pos
    · rw [← hGlog, profileLogLik_def]
      refine le_csSup ⟨sampleLogLik f Y Ghat, ?_⟩ ⟨G, hG.1, hGpos, hη, hmean, rfl⟩
      rintro _ ⟨G', hG', hG'pos, _, _, rfl⟩; exact hmax_log G' hG' hG'pos
  rw [mem_wilksConfidenceSet_iff, hprof_eq, hℓ]; linarith

end ProfileLikelihood

/-! ### Section 4.5 (lines 730–766, Algorithm 1): Discrete grid EM & constrained M-step -/

section DiscreteGridEm

/-- Log-likelihood $\ell(g) = \sum_{i=1}^n \log(\sum_{a=1}^m g_a f(Y_i \mid \theta_a))$ on a grid
of size `m` (`\eqref{761}`). -/
def gridLogLik {n m : ℕ} (F : Fin n → Fin m → ℝ) (g : Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (∑ a : Fin m, g a * F i a)

/-- Explicit equational unfolding of `gridLogLik`. -/
lemma gridLogLik_def {n m : ℕ} (F : Fin n → Fin m → ℝ) (g : Fin m → ℝ) :
    gridLogLik F g = ∑ i : Fin n, Real.log (∑ a : Fin m, g a * F i a) := by simp only [gridLogLik]

@[simp, grind =]
lemma gridLogLik_apply {n m : ℕ} (F : Fin n → Fin m → ℝ) (g : Fin m → ℝ) :
    gridLogLik F g = ∑ i : Fin n, Real.log (∑ a : Fin m, g a * F i a) := by simp only [gridLogLik]

/-- E-step pseudo-sample counts
$M_a(g) = \sum_{i=1}^n \frac{f(Y_i \mid \theta_a) g_a}{\sum_{b=1}^m f(Y_i \mid \theta_b) g_b}$
(`\eqref{758}`). -/
def emPseudoCounts {n m : ℕ} (F : Fin n → Fin m → ℝ) (g : Fin m → ℝ) (a : Fin m) : ℝ :=
  ∑ i : Fin n, F i a * g a / (∑ b : Fin m, F i b * g b)

/-- Explicit equational unfolding of `emPseudoCounts`. -/
lemma emPseudoCounts_def {n m : ℕ} (F : Fin n → Fin m → ℝ) (g : Fin m → ℝ) (a : Fin m) :
    emPseudoCounts F g a = ∑ i : Fin n, F i a * g a / (∑ b : Fin m, F i b * g b) := by
  simp only [emPseudoCounts]

@[simp, grind =]
lemma emPseudoCounts_apply {n m : ℕ} (F : Fin n → Fin m → ℝ) (g : Fin m → ℝ) (a : Fin m) :
    emPseudoCounts F g a = ∑ i : Fin n, F i a * g a / (∑ b : Fin m, F i b * g b) := by
  simp only [emPseudoCounts]

/-- E-step pseudo-counts sum to `n` when every observation has positive mixture denominator. -/
theorem sum_emPseudoCounts_eq {n m : ℕ} {F : Fin n → Fin m → ℝ} {g : Fin m → ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ b : Fin m, F i b * g b) :
    ∑ a : Fin m, emPseudoCounts F g a = (n : ℝ) := by
  simp only [emPseudoCounts_apply]; rw [Finset.sum_comm]
  have hi : ∀ i : Fin n, (∑ a : Fin m, F i a * g a / (∑ b : Fin m, F i b * g b)) = 1 :=
    fun i ↦ by rw [← Finset.sum_div, div_self (hpos i).ne']
  simp [hi]

/-- Unconstrained M-step update $g'_a = M_a / n$ (`\eqref{732}`). -/
def unconstrainedMStep {n m : ℕ} (M : Fin m → ℝ) (a : Fin m) : ℝ := M a / (n : ℝ)

/-- Explicit equational unfolding of `unconstrainedMStep`. -/
lemma unconstrainedMStep_def {n m : ℕ} (M : Fin m → ℝ) (a : Fin m) :
    unconstrainedMStep (n := n) M a = M a / (n : ℝ) := by simp only [unconstrainedMStep]

@[simp, grind =]
lemma unconstrainedMStep_apply {n m : ℕ} (M : Fin m → ℝ) (a : Fin m) :
    unconstrainedMStep (n := n) M a = M a / (n : ℝ) := by simp only [unconstrainedMStep]

/-- The unconstrained M-step weights sum to `1` when `0 < n` and `∑ a, M a = n`. -/
lemma sum_unconstrainedMStep_eq_one {n m : ℕ} (hn : 0 < n) {M : Fin m → ℝ}
    (hM_sum : ∑ a : Fin m, M a = (n : ℝ)) :
    ∑ a : Fin m, unconstrainedMStep (n := n) M a = 1 := by
  simp only [unconstrainedMStep_apply, ← Finset.sum_div, hM_sum,
    div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne')]

/-- **Unconstrained M-step optimality (`\eqref{732}`)**: `g_a = M_a / n` maximizes
`∑ a, M_a * log g'_a` over all strictly positive probability vectors `g'`. -/
theorem unconstrainedMStep_optimal {n m : ℕ} (hn : 0 < n) {M g' : Fin m → ℝ}
    (hM_pos : ∀ a : Fin m, 0 < M a) (hM_sum : ∑ a : Fin m, M a = (n : ℝ))
    (hg'_pos : ∀ a : Fin m, 0 < g' a) (hg'_sum : ∑ a : Fin m, g' a = 1) :
    ∑ a : Fin m, M a * Real.log (g' a) ≤
      ∑ a : Fin m, M a * Real.log (unconstrainedMStep (n := n) M a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ by
    have hg_pos : 0 < unconstrainedMStep (n := n) M a := div_pos (hM_pos a) hn_pos
    have hlog : Real.log (g' a) - Real.log (unconstrainedMStep (n := n) M a) ≤
        g' a / unconstrainedMStep (n := n) M a - 1 := by
      rw [← Real.log_div (hg'_pos a).ne' hg_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hg'_pos a) hg_pos)
    calc M a * (Real.log (g' a) - Real.log (unconstrainedMStep (n := n) M a))
        ≤ M a * (g' a / unconstrainedMStep (n := n) M a - 1) :=
          mul_le_mul_of_nonneg_left hlog (hM_pos a).le
      _ = (n : ℝ) * g' a - M a := by
          simp only [unconstrainedMStep_apply]; field_simp [(hM_pos a).ne', hn_pos.ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hg'_sum, mul_one, hM_sum,
    sub_self] at hsum; linarith

/-- Constrained M-step update $g_a = M_a / (n + \gamma(\eta_a - v))$
(`\eqref{736}`–`\eqref{740}`). -/
def constrainedMStep {n m : ℕ} (M η : Fin m → ℝ) (v γ : ℝ) (a : Fin m) : ℝ :=
  M a / ((n : ℝ) + γ * (η a - v))

/-- Explicit equational unfolding of `constrainedMStep`. -/
lemma constrainedMStep_def {n m : ℕ} (M η : Fin m → ℝ) (v γ : ℝ) (a : Fin m) :
    constrainedMStep (n := n) M η v γ a = M a / ((n : ℝ) + γ * (η a - v)) := by
  simp only [constrainedMStep]

@[simp, grind =]
lemma constrainedMStep_apply {n m : ℕ} (M η : Fin m → ℝ) (v γ : ℝ) (a : Fin m) :
    constrainedMStep (n := n) M η v γ a = M a / ((n : ℝ) + γ * (η a - v)) := by
  simp only [constrainedMStep]

/-- Reparameterizing `(n : ℝ) + γ * (η a - v)` as `((n : ℝ) - γ * v) + γ * η a` connects the
centered multiplier `γ` to the uncentered denominator `n + γ * η a` in `\eqref{740}` and
Algorithm 1 (`\label{alg:em}`, line 760). -/
lemma constrainedMStep_eq_shifted_denom {n m : ℕ} (M η : Fin m → ℝ) (v γ : ℝ) (a : Fin m) :
    constrainedMStep (n := n) M η v γ a = M a / (((n : ℝ) - γ * v) + γ * η a) := by
  simp only [constrainedMStep_apply]; ring

/-- When `γ` satisfies `∑ a, η a * constrainedMStep M η v γ a = v` and `(n : ℝ) - γ * v ≠ 0`,
the constrained M-step weights sum to `1`. -/
theorem sum_constrainedMStep_eq_one {n m : ℕ} {M η : Fin m → ℝ} {v γ : ℝ}
    (hM_sum : ∑ a : Fin m, M a = (n : ℝ))
    (hden_pos : ∀ a : Fin m, 0 < (n : ℝ) + γ * (η a - v))
    (hmean : ∑ a : Fin m, η a * constrainedMStep (n := n) M η v γ a = v)
    (hreg : (n : ℝ) - γ * v ≠ 0) :
    ∑ a : Fin m, constrainedMStep (n := n) M η v γ a = 1 := by
  let g : Fin m → ℝ := constrainedMStep (n := n) M η v γ
  have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ show
      (n : ℝ) * g a + γ * (η a * g a) - (γ * v) * g a = M a by
    have hmul : g a * ((n : ℝ) + γ * (η a - v)) = M a := div_mul_cancel₀ (M a) (hden_pos a).ne'
    linarith [show g a * ((n : ℝ) + γ * (η a - v)) =
      (n : ℝ) * g a + γ * (η a * g a) - (γ * v) * g a by ring]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hM_sum,
    show ∑ a : Fin m, η a * g a = v from hmean] at hsum
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((n : ℝ) - γ * v) * ((∑ a, g a) - 1) = 0 by
    linarith)).resolve_left hreg)

/-- **Constrained M-step optimality (`\eqref{736}`–`\eqref{740}`)**: `g_a = M_a / (n + γ(η_a - v))`
maximizes `∑ a, M_a * log g'_a` over ALL strictly positive probability vectors `g'` with
`∑ a, η_a * g'_a = v`. -/
theorem constrainedMStep_optimal {n m : ℕ} {M η g' : Fin m → ℝ} {v γ : ℝ}
    (hM_pos : ∀ a : Fin m, 0 < M a) (hM_sum : ∑ a : Fin m, M a = (n : ℝ))
    (hden_pos : ∀ a : Fin m, 0 < (n : ℝ) + γ * (η a - v))
    (hg'_pos : ∀ a : Fin m, 0 < g' a) (hg'_sum : ∑ a : Fin m, g' a = 1)
    (hg'_mean : ∑ a : Fin m, η a * g' a = v) :
    ∑ a : Fin m, M a * Real.log (g' a) ≤
      ∑ a : Fin m, M a * Real.log (constrainedMStep (n := n) M η v γ a) := by
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ by
    have hg_pos : 0 < constrainedMStep (n := n) M η v γ a := div_pos (hM_pos a) (hden_pos a)
    have hlog : Real.log (g' a) - Real.log (constrainedMStep (n := n) M η v γ a) ≤
        g' a / constrainedMStep (n := n) M η v γ a - 1 := by
      rw [← Real.log_div (hg'_pos a).ne' hg_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hg'_pos a) hg_pos)
    calc M a * (Real.log (g' a) - Real.log (constrainedMStep (n := n) M η v γ a))
        ≤ M a * (g' a / constrainedMStep (n := n) M η v γ a - 1) :=
          mul_le_mul_of_nonneg_left hlog (hM_pos a).le
      _ = (n : ℝ) * g' a + γ * (η a * g' a) - (γ * v) * g' a - M a := by
          simp only [constrainedMStep_apply]; field_simp [(hM_pos a).ne', (hden_pos a).ne']; ring
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hg'_sum, hg'_mean, mul_one, hM_sum] at hsum; linarith

private lemma finset_sum_filter_pos_eq {m : ℕ} {q φ : Fin m → ℝ} (hq_nn : ∀ a, 0 ≤ q a)
    (hzero : ∀ a, q a = 0 → φ a = 0) :
    ∑ a ∈ Finset.univ.filter fun a : Fin m ↦ 0 < q a, φ a = ∑ a : Fin m, φ a :=
  Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ hzero a <|
    le_antisymm (not_lt.mp fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)) (hq_nn a)

/-- **EM log-likelihood monotonicity**: updating `g` via one E-step (`emPseudoCounts`) followed by
the unconstrained M-step `g' a = emPseudoCounts F g a / n` never decreases `gridLogLik F g`. -/
theorem em_unconstrained_step_logLik_ge {n m : ℕ} (hn : 0 < n) {F : Fin n → Fin m → ℝ}
    {g : Fin m → ℝ} (hF_nn : ∀ i : Fin n, ∀ a : Fin m, 0 ≤ F i a)
    (hg_pos : ∀ a : Fin m, 0 < g a) (hg_sum : ∑ a : Fin m, g a = 1)
    (hden_pos : ∀ i : Fin n, 0 < ∑ a : Fin m, g a * F i a) :
    gridLogLik F g ≤ gridLogLik F (unconstrainedMStep (n := n) (emPseudoCounts F g)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let D : Fin n → ℝ := fun i ↦ ∑ a : Fin m, g a * F i a
  have hD_eq : ∀ i : Fin n, ∑ b : Fin m, F i b * g b = D i := fun i ↦
    Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  let w : Fin n → Fin m → ℝ := fun i a ↦ (g a * F i a) / D i
  let g' : Fin m → ℝ := unconstrainedMStep (n := n) (emPseudoCounts F g)
  have hw_nn : ∀ i a, 0 ≤ w i a := fun i a ↦
    div_nonneg (mul_nonneg (hg_pos a).le (hF_nn i a)) (hden_pos i).le
  have hw_sum : ∀ i, ∑ a : Fin m, w i a = 1 := fun i ↦ by
    simp only [w, ← Finset.sum_div, D, div_self (hden_pos i).ne']
  have hM_eq_w : ∀ a : Fin m, emPseudoCounts F g a = ∑ i : Fin n, w i a := fun a ↦ by
    simp only [emPseudoCounts_apply, w, hD_eq, mul_comm (F _ a) (g a)]
  have hM_nn : ∀ a : Fin m, 0 ≤ emPseudoCounts F g a := fun a ↦ by
    rw [hM_eq_w a]; exact Finset.sum_nonneg fun i _ ↦ hw_nn i a
  let A : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ 0 < emPseudoCounts F g a
  have hg'_A_pos : ∀ a ∈ A, 0 < g' a := fun a ha ↦ div_pos (Finset.mem_filter.mp ha).2 hn_pos
  have hjensen_i : ∀ i : Fin n,
      ∑ a ∈ A, w i a * (Real.log (g' a) - Real.log (g a)) ≤
        Real.log (∑ a : Fin m, g' a * F i a) - Real.log (D i) := by
    intro i
    let Si : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ 0 < F i a
    have hSi_sub : Si ⊆ A := fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, by
      rw [hM_eq_w a]; exact lt_of_lt_of_le
        (div_pos (mul_pos (hg_pos a) (Finset.mem_filter.mp ha).2) (hden_pos i))
        (Finset.single_le_sum (fun j _ ↦ hw_nn j a) (Finset.mem_univ i))⟩
    have hw_Si_sum : ∑ a ∈ Si, w i a = 1 :=
      (finset_sum_filter_pos_eq (hF_nn i) fun a h0 ↦ by simp [w, h0]).trans (hw_sum i)
    have hA_to_Si : ∑ a ∈ A, w i a * (Real.log (g' a) - Real.log (g a)) =
        ∑ a ∈ Si, w i a * (Real.log (g' a) - Real.log (g a)) :=
      (Finset.sum_subset hSi_sub fun a _ haSi ↦ by
        have hFa0 : F i a = 0 := le_antisymm (not_lt.mp fun h ↦
          haSi (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)) (hF_nn i a)
        simp [w, hFa0]).symm
    have hmap_le := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun a _ ↦ hw_nn i a) hw_Si_sum
      fun a ha ↦ mul_pos (div_pos (hg'_A_pos a (hSi_sub ha)) (hg_pos a)) (hden_pos i)
    simp only [smul_eq_mul] at hmap_le
    have hinner : ∑ a ∈ Si, w i a * ((g' a / g a) * D i) = ∑ a : Fin m, g' a * F i a := by
      have hD_ne : D i ≠ 0 := (hden_pos i).ne'
      have hterm_eq : ∀ a ∈ Si, w i a * ((g' a / g a) * D i) = g' a * F i a := fun a _ ↦ by
        simp only [w]; field_simp [(hg_pos a).ne', hD_ne]
      rw [Finset.sum_congr rfl hterm_eq]
      exact finset_sum_filter_pos_eq (hF_nn i) fun a h0 ↦ by simp [h0]
    have hlhs : ∑ a ∈ Si, w i a * Real.log ((g' a / g a) * D i) =
        (∑ a ∈ Si, w i a * (Real.log (g' a) - Real.log (g a))) + Real.log (D i) := by
      have hlog_eq : ∀ a ∈ Si,
          w i a * Real.log ((g' a / g a) * D i) =
            w i a * (Real.log (g' a) - Real.log (g a)) + w i a * Real.log (D i) := fun a ha ↦ by
        have haA : a ∈ A := hSi_sub ha
        rw [Real.log_mul (div_pos (hg'_A_pos a haA) (hg_pos a)).ne' (hden_pos i).ne',
          Real.log_div (hg'_A_pos a haA).ne' (hg_pos a).ne', mul_add]
      rw [Finset.sum_congr rfl hlog_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
        hw_Si_sum, one_mul]
    rw [hA_to_Si]; linarith [hinner ▸ hlhs ▸ hmap_le]
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hjensen_i i
  rw [Finset.sum_comm] at hsum_i
  have hlhs_swap : ∑ a ∈ A, ∑ i : Fin n, w i a * (Real.log (g' a) - Real.log (g a)) =
      (n : ℝ) * ∑ a ∈ A, g' a * (Real.log (g' a) - Real.log (g a)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, ← hM_eq_w a]; simp only [g', unconstrainedMStep_apply]
    field_simp [hn_pos.ne']
  have hg'_A_sum : ∑ a ∈ A, g' a = 1 :=
    (finset_sum_filter_pos_eq hM_nn fun a h0 ↦ by
      simp only [g', unconstrainedMStep_apply, h0, zero_div]).trans
      (sum_unconstrainedMStep_eq_one hn (sum_emPseudoCounts_eq fun i ↦ by
        rw [hD_eq i]; exact hden_pos i))
  have hkl_nonneg : 0 ≤ ∑ a ∈ A, g' a * (Real.log (g' a) - Real.log (g a)) := by
    have hsum_kl := Finset.sum_le_sum fun a (ha : a ∈ A) ↦ by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hg_pos a) (hg'_A_pos a ha))
      rw [Real.log_div (hg_pos a).ne' (hg'_A_pos a ha).ne'] at hlog
      calc g' a * (Real.log (g a) - Real.log (g' a))
          ≤ g' a * (g a / g' a - 1) := mul_le_mul_of_nonneg_left hlog (hg'_A_pos a ha).le
        _ = g a - g' a := by field_simp [(hg'_A_pos a ha).ne']
    simp only [mul_sub, Finset.sum_sub_distrib, hg'_A_sum] at hsum_kl ⊢
    have hgA_le : ∑ a ∈ A, g a ≤ 1 := by
      rw [← hg_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun a _ _ ↦ (hg_pos a).le
    linarith
  simp only [Finset.sum_sub_distrib, D] at hsum_i; simp only [gridLogLik_apply]
  linarith [mul_nonneg hn_pos.le hkl_nonneg]

/-- Three-branch state `(g(0, ·), g(-α₀, ·), g(α₀, ·), γ(-α₀), γ(α₀))` of Algorithm 1
(`\label{alg:em}`, lines 745–766). -/
@[ext]
structure EmPartiallyIdentifiedState (m : ℕ) where
  /-- Unconstrained mixing weight vector `g(0, ·)`. -/
  g₀ : Fin m → ℝ
  /-- Lower-endpoint constrained mixing weight vector `g(-α₀, ·)`. -/
  gNeg : Fin m → ℝ
  /-- Upper-endpoint constrained mixing weight vector `g(α₀, ·)`. -/
  gPos : Fin m → ℝ
  /-- Lagrange multiplier `γ(-α₀)` for the lower profile branch. -/
  γNeg : ℝ
  /-- Lagrange multiplier `γ(α₀)` for the upper profile branch. -/
  γPos : ℝ

/-- One outer iteration of Algorithm 1 (`\label{alg:em}`, lines 755–764): updates the three
branches `α = 0, -α₀, α₀` in parallel and adapts `γ(±α₀)` toward log-likelihood drop `crit`. -/
def emPartiallyIdentifiedStep {n m : ℕ} (F : Fin n → Fin m → ℝ) (η : Fin m → ℝ) (crit : ℝ)
    (st : EmPartiallyIdentifiedState m) : EmPartiallyIdentifiedState m :=
  let g₀' : Fin m → ℝ := unconstrainedMStep (n := n) (emPseudoCounts F st.g₀)
  let gNeg' : Fin m → ℝ := fun a ↦ emPseudoCounts F st.gNeg a / ((n : ℝ) + st.γNeg * η a)
  let gPos' : Fin m → ℝ := fun a ↦ emPseudoCounts F st.gPos a / ((n : ℝ) + st.γPos * η a)
  { g₀ := g₀', gNeg := gNeg', gPos := gPos'
    γNeg := st.γNeg * Real.exp (gridLogLik F g₀' - gridLogLik F gNeg' - crit)
    γPos := st.γPos * Real.exp (gridLogLik F g₀' - gridLogLik F gPos' - crit) }

/-- Explicit equational unfolding of `emPartiallyIdentifiedStep`. -/
lemma emPartiallyIdentifiedStep_def {n m : ℕ} (F : Fin n → Fin m → ℝ) (η : Fin m → ℝ)
    (crit : ℝ) (st : EmPartiallyIdentifiedState m) :
    emPartiallyIdentifiedStep F η crit st =
      { g₀ := unconstrainedMStep (n := n) (emPseudoCounts F st.g₀)
        gNeg := fun a ↦ emPseudoCounts F st.gNeg a / ((n : ℝ) + st.γNeg * η a)
        gPos := fun a ↦ emPseudoCounts F st.gPos a / ((n : ℝ) + st.γPos * η a)
        γNeg := st.γNeg * Real.exp
          (gridLogLik F (unconstrainedMStep (n := n) (emPseudoCounts F st.g₀)) -
            gridLogLik F (fun a ↦ emPseudoCounts F st.gNeg a / ((n : ℝ) + st.γNeg * η a)) -
            crit)
        γPos := st.γPos * Real.exp
          (gridLogLik F (unconstrainedMStep (n := n) (emPseudoCounts F st.g₀)) -
            gridLogLik F (fun a ↦ emPseudoCounts F st.gPos a / ((n : ℝ) + st.γPos * η a)) -
            crit) } := by
  simp only [emPartiallyIdentifiedStep]

@[simp, grind =]
lemma emPartiallyIdentifiedStep_g₀ {n m : ℕ} (F : Fin n → Fin m → ℝ) (η : Fin m → ℝ)
    (crit : ℝ) (st : EmPartiallyIdentifiedState m) :
    (emPartiallyIdentifiedStep F η crit st).g₀ =
      unconstrainedMStep (n := n) (emPseudoCounts F st.g₀) := by
  simp only [emPartiallyIdentifiedStep]

@[simp, grind =]
lemma emPartiallyIdentifiedStep_γNeg {n m : ℕ} (F : Fin n → Fin m → ℝ) (η : Fin m → ℝ)
    (crit : ℝ) (st : EmPartiallyIdentifiedState m) :
    (emPartiallyIdentifiedStep F η crit st).γNeg =
      st.γNeg * Real.exp
        (gridLogLik F (emPartiallyIdentifiedStep F η crit st).g₀ -
          gridLogLik F (emPartiallyIdentifiedStep F η crit st).gNeg - crit) := by
  simp only [emPartiallyIdentifiedStep]

@[simp, grind =]
lemma emPartiallyIdentifiedStep_γPos {n m : ℕ} (F : Fin n → Fin m → ℝ) (η : Fin m → ℝ)
    (crit : ℝ) (st : EmPartiallyIdentifiedState m) :
    (emPartiallyIdentifiedStep F η crit st).γPos =
      st.γPos * Real.exp
        (gridLogLik F (emPartiallyIdentifiedStep F η crit st).g₀ -
          gridLogLik F (emPartiallyIdentifiedStep F η crit st).gPos - crit) := by
  simp only [emPartiallyIdentifiedStep]

/-- At any fixed point of `emPartiallyIdentifiedStep` with nonzero multipliers `γNeg` and `γPos`,
the unconstrained and constrained grid log-likelihoods differ by `crit` on both branches. -/
theorem emPartiallyIdentifiedStep_fixed_logLik_diff {n m : ℕ} {F : Fin n → Fin m → ℝ}
    {η : Fin m → ℝ} {crit : ℝ} {st : EmPartiallyIdentifiedState m}
    (hfix : emPartiallyIdentifiedStep F η crit st = st)
    (hγNeg : st.γNeg ≠ 0) (hγPos : st.γPos ≠ 0) :
    gridLogLik F st.g₀ - gridLogLik F st.gNeg = crit ∧
      gridLogLik F st.g₀ - gridLogLik F st.gPos = crit := by
  have hg₀ : (emPartiallyIdentifiedStep F η crit st).g₀ = st.g₀ := congrArg (·.g₀) hfix
  have hgNeg : (emPartiallyIdentifiedStep F η crit st).gNeg = st.gNeg := congrArg (·.gNeg) hfix
  have hgPos : (emPartiallyIdentifiedStep F η crit st).gPos = st.gPos := congrArg (·.gPos) hfix
  have hγN_eq := congrArg (·.γNeg) hfix
  have hγP_eq := congrArg (·.γPos) hfix
  rw [emPartiallyIdentifiedStep_γNeg, hg₀, hgNeg] at hγN_eq
  rw [emPartiallyIdentifiedStep_γPos, hg₀, hgPos] at hγP_eq
  have hexpN : Real.exp (gridLogLik F st.g₀ - gridLogLik F st.gNeg - crit) = 1 :=
    mul_left_cancel₀ hγNeg (hγN_eq.trans (mul_one _).symm)
  have hexpP : Real.exp (gridLogLik F st.g₀ - gridLogLik F st.gPos - crit) = 1 :=
    mul_left_cancel₀ hγPos (hγP_eq.trans (mul_one _).symm)
  exact ⟨sub_eq_zero.mp (Real.exp_injective (hexpN.trans Real.exp_zero.symm)),
    sub_eq_zero.mp (Real.exp_injective (hexpP.trans Real.exp_zero.symm))⟩

end DiscreteGridEm

/-! ### Example 10, Table 1 (`\label{tab:sim}`, lines 786–800): Beta–Binomial nonresponse -/

section TableOneBetaBinomial

/-- Exact Beta–Binomial zero-response probability
$P(K = 0) = \mathbb{E}[\pi^\kappa] = \frac{\prod_{j=0}^{\kappa-1} (\beta + j)}
{\prod_{j=0}^{\kappa-1} (\alpha + \beta + j)}$ for $\pi \sim \mathrm{Beta}(\alpha, \beta)$
and $K \mid \pi \sim \mathrm{Binomial}(\kappa, 1 - \pi)$ (`\label{tab:sim}`). -/
def betaBinomialZeroProb (α β κ : ℕ) : ℚ :=
  (∏ j ∈ Finset.range κ, ((β + j : ℕ) : ℚ)) /
    (∏ j ∈ Finset.range κ, ((α + β + j : ℕ) : ℚ))

/-- Explicit equational unfolding of `betaBinomialZeroProb`. -/
lemma betaBinomialZeroProb_def (α β κ : ℕ) :
    betaBinomialZeroProb α β κ =
      (∏ j ∈ Finset.range κ, ((β + j : ℕ) : ℚ)) /
        (∏ j ∈ Finset.range κ, ((α + β + j : ℕ) : ℚ)) := by
  simp only [betaBinomialZeroProb]

@[simp, grind =]
lemma betaBinomialZeroProb_zero (α β : ℕ) : betaBinomialZeroProb α β 0 = 1 := by
  simp [betaBinomialZeroProb]

/-- One-step Pochhammer recurrence for `betaBinomialZeroProb`. -/
lemma betaBinomialZeroProb_succ (α β κ : ℕ) :
    betaBinomialZeroProb α β (κ + 1) =
      betaBinomialZeroProb α β κ * (((β + κ : ℕ) : ℚ) / ((α + β + κ : ℕ) : ℚ)) := by
  simp only [betaBinomialZeroProb, Finset.prod_range_succ]; ring

/-- Table 1 (`\label{tab:sim}`), Row 1: `(κ, α, β) = (2, 1, 4)` gives `P(K = 0) = 2 / 3`
(`0.667`). -/
theorem table1_row1_betaBinomialZeroProb : betaBinomialZeroProb 1 4 2 = 2 / 3 := by
  norm_num [betaBinomialZeroProb, Finset.prod_range_succ]

/-- Table 1 (`\label{tab:sim}`), Row 2: `(κ, α, β) = (5, 1, 4)` gives `P(K = 0) = 4 / 9`
(`0.444`). -/
theorem table1_row2_betaBinomialZeroProb : betaBinomialZeroProb 1 4 5 = 4 / 9 := by
  norm_num [betaBinomialZeroProb, Finset.prod_range_succ]

/-- Table 1 (`\label{tab:sim}`), Row 3: `(κ, α, β) = (5, 4, 1)` gives `P(K = 0) = 1 / 126`
(`0.008`). -/
theorem table1_row3_betaBinomialZeroProb : betaBinomialZeroProb 4 1 5 = 1 / 126 := by
  norm_num [betaBinomialZeroProb, Finset.prod_range_succ]

/-- Table 1 (`\label{tab:sim}`), Row 4: `(κ, α, β) = (10, 3, 12)` gives `P(K = 0) = 91 / 506`
(`0.179`). -/
theorem table1_row4_betaBinomialZeroProb : betaBinomialZeroProb 3 12 10 = 91 / 506 := by
  norm_num [betaBinomialZeroProb, Finset.prod_range_succ]

end TableOneBetaBinomial

end Papers.arxiv_2607_07516
