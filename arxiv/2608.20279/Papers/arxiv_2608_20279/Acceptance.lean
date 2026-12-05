module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Power, "Robustness of random-walk
   Metropolis for steep potentials", arXiv:2608.20279, https://arxiv.org/abs/2608.20279v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20279.TaylorFlow
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.MonteCarlo.GaussianAcceptance
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Projection

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Random-Walk Metropolis Acceptance Bounds, Antipodal Proposals, and Localization

Formalization of Sections 2.2, 2.5, and 2.6 of Sam Power,
*Robustness of random-walk Metropolis for steep potentials* (`arXiv:2608.20279`):

- Random-walk Metropolis energy increments (`rwmEnergyIncrement`), pointwise acceptance
  (`rwmPointAccept`), state-dependent average acceptance (`rwmMeanAccept`), and worst-case
  acceptance (`rwmWorstCaseAccept`).
- Preferred antipodal energy increment (`antipodalEnergyIncrement`), one-sided Taylor control
  (`antipodalEnergyIncrement_le`), and symmetry-based acceptance
  lower bounds (`antipodal_acceptance_bound`, `antipodal_acceptance_bound_of_symm_event`).
- Localization functional (`localizationConst`, $\mathcal{K}_{r,\sigma}(G)$), affine envelope
  finiteness (`localizationConst_le_of_affine`), and localized energy control.
- Chi-squared Chernoff (`one_sub_chiSqTailProb_le_chernoff`) and Laurent–Massart
  (`one_sub_chiSqTailProb_le_laurentMassart`) tail bounds.
- Tunable uniform acceptance bound (`tunable_acceptance_bound`),
  Laurent–Massart acceptance corollary (`laurentMassart_acceptance_bound`), and the numerical
  $K \le 1/4$ lower bound $\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$
  (`acceptance_gt_one_sixth_of_le_quarter`).

## Main declarations

- `Papers.arxiv_2608_20279.rwmEnergyIncrement`,
  `Papers.arxiv_2608_20279.rwmPointAccept`,
  `Papers.arxiv_2608_20279.rwmMeanAccept`,
  `Papers.arxiv_2608_20279.rwmWorstCaseAccept`.
- `Papers.arxiv_2608_20279.antipodalEnergyIncrement`,
  `Papers.arxiv_2608_20279.antipodalEnergyIncrement_le`,
  `Papers.arxiv_2608_20279.antipodal_acceptance_bound`,
  `Papers.arxiv_2608_20279.antipodal_acceptance_bound_of_symm_event`.
- `Papers.arxiv_2608_20279.localizationConst`,
  `Papers.arxiv_2608_20279.localizationConst_le_of_affine`,
  `Papers.arxiv_2608_20279.chiSqTailProb`,
  `Papers.arxiv_2608_20279.one_sub_chiSqTailProb_le_chernoff`,
  `Papers.arxiv_2608_20279.one_sub_chiSqTailProb_le_laurentMassart`,
  `Papers.arxiv_2608_20279.tunable_acceptance_bound`,
  `Papers.arxiv_2608_20279.laurentMassart_acceptance_bound`,
  `Papers.arxiv_2608_20279.acceptance_gt_one_sixth_of_le_quarter`.

## Source correspondence

- `steep_rwm_arxiv.tex`:
  - Section 2.2: `rwmEnergyIncrement`, `rwmPointAccept`, `rwmMeanAccept`, `rwmWorstCaseAccept`.
  - `\label{lem:antipodal-energy}`: `antipodalEnergyIncrement`, `antipodalEnergyIncrement_le`.
  - `\label{lem:antipodal-acceptance}`: `antipodal_acceptance_bound`,
    `antipodal_acceptance_bound_of_symm_event`.
  - Section 2.6 & `\label{prop:tunable-acceptance}`: `localizationConst`,
    `localizationConst_le_of_affine`, `chiSqTailProb`, `one_sub_chiSqTailProb_le_chernoff`,
    `one_sub_chiSqTailProb_le_laurentMassart`, `tunable_acceptance_bound`,
    `laurentMassart_acceptance_bound`, `acceptance_gt_one_sixth_of_le_quarter`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology intervalIntegral

namespace Papers.arxiv_2608_20279

/-! ### Random-walk Metropolis energy increments and acceptance probabilities (§2.2) -/

/-- Energy increment $\Delta_\sigma(x, z) := U(x + \sigma z) - U(x)$ of a random-walk Metropolis
proposal $x + \sigma z$. -/
def rwmEnergyIncrement {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) : ℝ :=
  U (x + σ • z) - U x

theorem rwmEnergyIncrement_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) :
    rwmEnergyIncrement U σ x z = U (x + σ • z) - U x := rfl

/-- Pointwise Metropolis acceptance probability
$\alpha_\sigma(x, z) := \min\{1, \exp(-\Delta_\sigma(x, z))\}$. -/
def rwmPointAccept {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) : ℝ :=
  mhLogAccept (-rwmEnergyIncrement U σ x z)

theorem rwmPointAccept_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) :
    rwmPointAccept U σ x z = mhLogAccept (-rwmEnergyIncrement U σ x z) := rfl

/-- State-dependent average acceptance probability
$\alpha_\sigma(x) := \mathbf{E}[\alpha_\sigma(x, Z)]$ for $Z \sim \mathcal{N}(0, I)$. -/
def rwmMeanAccept {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (U : E → ℝ) (σ : ℝ) (x : E) : ℝ :=
  ∫ z, rwmPointAccept U σ x z ∂stdGaussian E

theorem rwmMeanAccept_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (U : E → ℝ) (σ : ℝ) (x : E) :
    rwmMeanAccept U σ x = ∫ z, rwmPointAccept U σ x z ∂stdGaussian E := rfl

/-- Worst-case acceptance probability
$\underline{\alpha}_\sigma := \inf_{x \in E} \alpha_\sigma(x)$. -/
def rwmWorstCaseAccept {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (U : E → ℝ) (σ : ℝ) : ℝ :=
  sInf (range (rwmMeanAccept U σ))

theorem rwmPointAccept_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) :
    0 ≤ rwmPointAccept U σ x z :=
  mhLogAccept_nonneg _

theorem rwmPointAccept_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) :
    rwmPointAccept U σ x z ≤ 1 :=
  mhLogAccept_le_one _

theorem rwmMeanAccept_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (U : E → ℝ) (σ : ℝ) (x : E) :
    0 ≤ rwmMeanAccept U σ x :=
  integral_nonneg fun z ↦ rwmPointAccept_nonneg U σ x z

theorem rwmMeanAccept_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} (hU : Continuous U) (σ : ℝ) (x : E) :
    rwmMeanAccept U σ x ≤ 1 := by
  have hint : Integrable (rwmPointAccept U σ x) (stdGaussian E) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_mhLogAccept.comp
        ((hU.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
          continuous_const).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (rwmPointAccept_nonneg U σ x z)]
      exact rwmPointAccept_le_one U σ x z
  calc rwmMeanAccept U σ x
      ≤ ∫ _, (1 : ℝ) ∂stdGaussian E := integral_mono hint (integrable_const 1)
          fun z ↦ rwmPointAccept_le_one U σ x z
    _ = 1 := by simp

theorem rwmWorstCaseAccept_bddBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (U : E → ℝ) (σ : ℝ) :
    BddBelow (range (rwmMeanAccept U σ)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact rwmMeanAccept_nonneg U σ x⟩

theorem le_rwmWorstCaseAccept {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [Nonempty E]
    {U : E → ℝ} {σ c : ℝ} (hc : ∀ x : E, c ≤ rwmMeanAccept U σ x) :
    c ≤ rwmWorstCaseAccept U σ :=
  le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hc x)

/-! ### Antipodal proposals (§2.5, Lemmas 6–7) -/

/-- Preferred antipodal energy increment
$\underline{\Delta}_\sigma(x, z) := \min\{\Delta_\sigma(x, z), \Delta_\sigma(x, -z)\}$. -/
def antipodalEnergyIncrement {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) : ℝ :=
  min (rwmEnergyIncrement U σ x z) (rwmEnergyIncrement U σ x (-z))

theorem antipodalEnergyIncrement_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) :
    antipodalEnergyIncrement U σ x z =
      min (rwmEnergyIncrement U σ x z) (rwmEnergyIncrement U σ x (-z)) := rfl

/-- **Antipodal energy estimate**: if $U$ is $G$-smooth on a real
Hilbert space $E$ and $\sigma \ge 0$, then for every $x, z \in E$,
$$\underline{\Delta}_\sigma(x, z) \le -\sigma\,|\langle \nabla U(x), z \rangle| +
  \frac{\sigma^2 \|z\|^2}{2}\,\overline{G}(\sigma \|z\|, \|\nabla U(x)\|).$$ -/
theorem antipodalEnergyIncrement_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {U : E → ℝ}
    (hU : IsCurvatureForceSmooth G U) {σ : ℝ} (hσ : 0 ≤ σ) (x z : E) :
    antipodalEnergyIncrement U σ x z ≤
      -σ * |⟪gradient U x, z⟫| +
        σ ^ 2 * ‖z‖ ^ 2 / 2 * averagedProfile G (σ * ‖z‖) ‖gradient U x‖ := by
  have hpos := abs_taylor_remainder_le hG hU x (σ • z)
  have hneg := abs_taylor_remainder_le hG hU x (-(σ • z))
  have hnorm : ‖σ • z‖ = σ * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
  have hnorm_neg : ‖-(σ • z)‖ = σ * ‖z‖ := by rw [norm_neg, hnorm]
  have hquad : ‖σ • z‖ ^ 2 / 2 * averagedProfile G ‖σ • z‖ ‖gradient U x‖ =
      σ ^ 2 * ‖z‖ ^ 2 / 2 * averagedProfile G (σ * ‖z‖) ‖gradient U x‖ := by
    rw [hnorm]; ring
  rw [hquad] at hpos
  rw [hnorm_neg] at hneg
  have h1 : rwmEnergyIncrement U σ x z ≤
      σ * ⟪gradient U x, z⟫ +
        σ ^ 2 * ‖z‖ ^ 2 / 2 * averagedProfile G (σ * ‖z‖) ‖gradient U x‖ := by
    have ha := (abs_le.mp hpos).2
    rw [inner_smul_right] at ha
    dsimp only [rwmEnergyIncrement]
    linarith
  have h2 : rwmEnergyIncrement U σ x (-z) ≤
      -σ * ⟪gradient U x, z⟫ +
        σ ^ 2 * ‖z‖ ^ 2 / 2 * averagedProfile G (σ * ‖z‖) ‖gradient U x‖ := by
    have ha := (abs_le.mp hneg).2
    rw [inner_neg_right, inner_smul_right] at ha
    dsimp only [rwmEnergyIncrement]
    rw [smul_neg]
    linarith
  dsimp only [antipodalEnergyIncrement]
  rcases le_total 0 ⟪gradient U x, z⟫ with hge | hlt
  · rw [abs_of_nonneg hge]
    exact (min_le_right _ _).trans h2
  · rw [abs_of_nonpos hlt]
    exact (min_le_left _ _).trans (by linarith)

private lemma half_exp_neg_posPart_antipodal_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : E → ℝ) (σ : ℝ) (x z : E) :
    1 / 2 * Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ≤
      1 / 2 * (rwmPointAccept U σ x z + rwmPointAccept U σ x (-z)) := by
  have hm_eq : ∀ d : ℝ, mhLogAccept (-d) = Real.exp (-max d 0) := fun d ↦ by
    rcases le_total d 0 with hd | hd
    · rw [mhLogAccept_of_nonneg (neg_nonneg.mpr hd), max_eq_right hd, neg_zero, Real.exp_zero]
    · rw [mhLogAccept_of_nonpos (neg_nonpos.mpr hd), max_eq_left hd]
  dsimp only [rwmPointAccept, antipodalEnergyIncrement]
  rw [hm_eq, hm_eq]
  rcases le_total (rwmEnergyIncrement U σ x z) (rwmEnergyIncrement U σ x (-z)) with hle | hge
  · rw [min_eq_left hle]
    linarith [Real.exp_pos (-max (rwmEnergyIncrement U σ x (-z)) 0)]
  · rw [min_eq_right hge]
    linarith [Real.exp_pos (-max (rwmEnergyIncrement U σ x z) 0)]

/-- **Antipodal acceptance bound (`\label{lem:antipodal-acceptance}`, Part 1)**: for any continuous
potential $U$,
$$\alpha_\sigma(x) \ge
  \frac{1}{2}\,\mathbf{E}\bigl[\exp(-[\underline{\Delta}_\sigma(x, Z)]_+)\bigr].$$ -/
theorem antipodal_acceptance_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} (hU : Continuous U) (σ : ℝ) (x : E) :
    1 / 2 * ∫ z, Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E ≤
      rwmMeanAccept U σ x := by
  have hcont_inc : Continuous (fun z : E ↦ rwmEnergyIncrement U σ x z) :=
    (hU.comp (continuous_const.add (continuous_const.smul continuous_id))).sub continuous_const
  have hint_pos : Integrable (rwmPointAccept U σ x) (stdGaussian E) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_mhLogAccept.comp hcont_inc.neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (rwmPointAccept_nonneg U σ x z)]
      exact rwmPointAccept_le_one U σ x z
  have hneg_map : (stdGaussian E).map (fun z : E ↦ -z) = stdGaussian E :=
    IsGaussian.map_neg_eq_self (stdGaussian E) (by simp)
  have hneg_mp : MeasurePreserving (fun z : E ↦ -z) (stdGaussian E) (stdGaussian E) :=
    ⟨measurable_neg, hneg_map⟩
  have hint_neg : ∫ z, rwmPointAccept U σ x (-z) ∂stdGaussian E = rwmMeanAccept U σ x := by
    have hlaw : HasLaw (fun z : E ↦ -z) (stdGaussian E) (stdGaussian E) :=
      ⟨measurable_neg.aemeasurable, hneg_map⟩
    exact hlaw.integral_comp hint_pos.aestronglyMeasurable
  have hint_ant : Integrable
      (fun z : E ↦ 1 / 2 * Real.exp (-max (antipodalEnergyIncrement U σ x z) 0))
      (stdGaussian E) := by
    refine (integrable_const (1 / 2 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_const.mul (Real.continuous_exp.comp
        ((hcont_inc.min (hcont_inc.comp continuous_neg)).max
          continuous_const).neg)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle1 : Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [le_max_right (antipodalEnergyIncrement U σ x z) 0])
      linarith
  have hint_neg_int : Integrable (fun z : E ↦ rwmPointAccept U σ x (-z)) (stdGaussian E) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_mhLogAccept.comp
        (hcont_inc.comp continuous_neg).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (rwmPointAccept_nonneg U σ x (-z))]
      exact rwmPointAccept_le_one U σ x (-z)
  have hmono : ∫ z, 1 / 2 * Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E ≤
      ∫ z, 1 / 2 * (rwmPointAccept U σ x z + rwmPointAccept U σ x (-z)) ∂stdGaussian E :=
    integral_mono hint_ant ((hint_pos.add hint_neg_int).const_mul (1 / 2))
      (half_exp_neg_posPart_antipodal_le U σ x)
  calc 1 / 2 * ∫ z, Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E
      = ∫ z, 1 / 2 * Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ z, 1 / 2 * (rwmPointAccept U σ x z + rwmPointAccept U σ x (-z)) ∂stdGaussian E := hmono
    _ = 1 / 2 * ∫ z, (rwmPointAccept U σ x z + rwmPointAccept U σ x (-z)) ∂stdGaussian E :=
        integral_const_mul _ _
    _ = 1 / 2 * ((∫ z, rwmPointAccept U σ x z ∂stdGaussian E) +
          ∫ z, rwmPointAccept U σ x (-z) ∂stdGaussian E) := by
        rw [integral_add hint_pos hint_neg_int]
    _ = rwmMeanAccept U σ x := by rw [hint_neg, ← rwmMeanAccept]; ring

/-- **Antipodal acceptance bound (`\label{lem:antipodal-acceptance}`, Part 2)**: if $A$ is a
measurable event on which $\underline{\Delta}_\sigma(x, z) \le b$, then
$$\alpha_\sigma(x) \ge \frac{1}{2}\,\exp(-b_+)\,\mathbf{P}(A).$$ -/
theorem antipodal_acceptance_bound_of_event {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} (hU : Continuous U) {σ b : ℝ} (x : E) {A : Set E} (hA : MeasurableSet A)
    (hb : ∀ z ∈ A, antipodalEnergyIncrement U σ x z ≤ b) :
    1 / 2 * Real.exp (-max b 0) * (stdGaussian E).real A ≤ rwmMeanAccept U σ x := by
  have hcont_inc : Continuous (fun z : E ↦ rwmEnergyIncrement U σ x z) :=
    (hU.comp (continuous_const.add (continuous_const.smul continuous_id))).sub continuous_const
  have hint_ant : Integrable
      (fun z : E ↦ Real.exp (-max (antipodalEnergyIncrement U σ x z) 0)) (stdGaussian E) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (Real.continuous_exp.comp
        ((hcont_inc.min (hcont_inc.comp continuous_neg)).max continuous_const).neg
        ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr
        (by linarith [le_max_right (antipodalEnergyIncrement U σ x z) 0])
  have hset : Real.exp (-max b 0) * (stdGaussian E).real A ≤
      ∫ z, Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E := by
    calc Real.exp (-max b 0) * (stdGaussian E).real A
        = ∫ _ in A, Real.exp (-max b 0) ∂stdGaussian E := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in A, Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ A))
            hint_ant.integrableOn hA fun z hz ↦ Real.exp_le_exp.mpr ?_
          linarith [max_le_max_right (0 : ℝ) (hb z hz)]
      _ ≤ ∫ z, Real.exp (-max (antipodalEnergyIncrement U σ x z) 0) ∂stdGaussian E :=
          setIntegral_le_integral hint_ant (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have h1 := antipodal_acceptance_bound hU σ x
  linarith

/-! ### Localization constant $\mathcal{K}_{r,\sigma}(G)$ (§2.6) -/

/-- Localization functional
$\mathcal{K}_{r, \sigma}(G) := \frac{r^2}{2} \sup_{s \ge 0}
\frac{\overline{G}(r, s)}{1 + \sigma s}$. -/
def localizationConst (G : ℝ → ℝ) (r σ : ℝ) : ℝ :=
  r ^ 2 / 2 * sSup ((fun s : ℝ ↦ averagedProfile G r s / (1 + σ * s)) '' Ici 0)

/-- Definitional unfolding of `localizationConst`. -/
theorem localizationConst_def (G : ℝ → ℝ) (r σ : ℝ) :
    localizationConst G r σ =
      r ^ 2 / 2 * sSup ((fun s : ℝ ↦ averagedProfile G r s / (1 + σ * s)) '' Ici 0) := rfl

/-- Upper envelope bound for `localizationConst` under an affine majorant $G(s) \le A + B s$
($A \ge 0, B > 0$):
$$\mathcal{K}_{r, \sigma}(G) \le \exp(B r) \max\{A, B / \sigma\} \frac{r^2}{2}.$$ -/
theorem localizationConst_le_of_affine {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {A B r σ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hAB : ∀ u, 0 ≤ u → G u ≤ A + B * u)
    (hr : 0 ≤ r) (hσ : 0 < σ) :
    localizationConst G r σ ≤ Real.exp (B * r) * max A (B / σ) * (r ^ 2 / 2) := by
  rw [localizationConst]
  have hpoint : ∀ s ≥ 0,
      averagedProfile G r s / (1 + σ * s) ≤ Real.exp (B * r) * max A (B / σ) := fun s hs ↦ by
    have h1 : averagedProfile G r s ≤ G (comparisonFlow G r s) := averagedProfile_le hG hr hs
    have h2 : G (comparisonFlow G r s) ≤ A + B * comparisonFlow G r s :=
      hAB _ (comparisonFlow_nonneg hG hr hs)
    have h3 : comparisonFlow G r s ≤ (s + A / B) * Real.exp (B * r) - A / B :=
      comparisonFlow_le_affine hG hA hB hAB hr hs
    have h4 : A + B * ((s + A / B) * Real.exp (B * r) - A / B) =
        Real.exp (B * r) * (A + B * s) := by
      field_simp [hB.ne']; ring
    have hnum : averagedProfile G r s ≤ Real.exp (B * r) * (A + B * s) := by nlinarith
    have hlin : A + B * s ≤ max A (B / σ) * (1 + σ * s) := by
      have hA_le : A ≤ max A (B / σ) := le_max_left _ _
      have hB_le : B ≤ max A (B / σ) * σ := by
        rw [← div_le_iff₀ hσ]; exact le_max_right _ _
      nlinarith
    have hden : 0 < 1 + σ * s := by positivity
    rw [div_le_iff₀ hden]
    nlinarith [Real.exp_pos (B * r)]
  have hsup : sSup ((fun s : ℝ ↦ averagedProfile G r s / (1 + σ * s)) '' Ici 0) ≤
      Real.exp (B * r) * max A (B / σ) := by
    refine csSup_le ⟨averagedProfile G r 0 / (1 + σ * 0), 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨s, (hs : 0 ≤ s), rfl⟩
    exact hpoint s hs
  nlinarith [sq_nonneg r]

/-- If $\overline{G}(r, s) / (1 + \sigma s) \le M$ for all $s \ge 0$, then
$\mathcal{K}_{r, \sigma}(G) \le \frac{r^2}{2} M$. -/
theorem localizationConst_le_of_forall {G : ℝ → ℝ} {r σ M : ℝ}
    (hbound : ∀ s ≥ 0, averagedProfile G r s / (1 + σ * s) ≤ M) :
    localizationConst G r σ ≤ r ^ 2 / 2 * M := by
  rw [localizationConst]
  have hsup : sSup ((fun s : ℝ ↦ averagedProfile G r s / (1 + σ * s)) '' Ici 0) ≤ M := by
    refine csSup_le ⟨averagedProfile G r 0 / (1 + σ * 0), 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨s, (hs : 0 ≤ s), rfl⟩
    exact hbound s hs
  exact mul_le_mul_of_nonneg_left hsup (by positivity)

/-- Localized Taylor remainder bound: for $\|h\| \le r$ and $\sigma > 0$,
$$\frac{\|h\|^2}{2}\,\overline{G}(\|h\|, s) \le \mathcal{K}_{r, \sigma}(G)\,(1 + \sigma s).$$ -/
theorem half_sq_mul_averagedProfile_le_localizationConst {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {A B r σ u s : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hAB : ∀ v, 0 ≤ v → G v ≤ A + B * v)
    (hu0 : 0 ≤ u) (hur : u ≤ r) (hσ : 0 < σ) (hs : 0 ≤ s) :
    u ^ 2 / 2 * averagedProfile G u s ≤ localizationConst G r σ * (1 + σ * s) := by
  have hr : 0 ≤ r := hu0.trans hur
  have hbdd : BddAbove ((fun v : ℝ ↦ averagedProfile G r v / (1 + σ * v)) '' Ici 0) := by
    refine ⟨Real.exp (B * r) * max A (B / σ), ?_⟩
    rintro _ ⟨v, (hv : 0 ≤ v), rfl⟩
    have h1 : averagedProfile G r v ≤ G (comparisonFlow G r v) := averagedProfile_le hG hr hv
    have h2 : G (comparisonFlow G r v) ≤ A + B * comparisonFlow G r v :=
      hAB _ (comparisonFlow_nonneg hG hr hv)
    have h3 : comparisonFlow G r v ≤ (v + A / B) * Real.exp (B * r) - A / B :=
      comparisonFlow_le_affine hG hA hB hAB hr hv
    have h4 : A + B * ((v + A / B) * Real.exp (B * r) - A / B) =
        Real.exp (B * r) * (A + B * v) := by field_simp [hB.ne']; ring
    have h5 : averagedProfile G r v ≤ Real.exp (B * r) * (A + B * v) := by
      calc averagedProfile G r v ≤ G (comparisonFlow G r v) := h1
        _ ≤ A + B * comparisonFlow G r v := h2
        _ ≤ A + B * ((v + A / B) * Real.exp (B * r) - A / B) := by gcongr
        _ = Real.exp (B * r) * (A + B * v) := h4
    have hA_le : A ≤ max A (B / σ) := le_max_left _ _
    have hB_le : B ≤ max A (B / σ) * σ := (div_le_iff₀ hσ).mp (le_max_right _ _)
    have h6 : A + B * v ≤ max A (B / σ) * (1 + σ * v) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc averagedProfile G r v ≤ Real.exp (B * r) * (A + B * v) := h5
      _ ≤ Real.exp (B * r) * (max A (B / σ) * (1 + σ * v)) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos (B * r)).le
      _ = Real.exp (B * r) * max A (B / σ) * (1 + σ * v) := by ring
  have hmem : averagedProfile G r s / (1 + σ * s) ≤
      sSup ((fun v : ℝ ↦ averagedProfile G r v / (1 + σ * v)) '' Ici 0) :=
    le_csSup hbdd ⟨s, hs, rfl⟩
  have hden : 0 < 1 + σ * s := by positivity
  have havg_s : averagedProfile G r s ≤
      sSup ((fun v : ℝ ↦ averagedProfile G r v / (1 + σ * v)) '' Ici 0) * (1 + σ * s) :=
    (div_le_iff₀ hden).mp hmem
  have hmono_u : averagedProfile G u s ≤ averagedProfile G r s :=
    averagedProfile_mono hG hu0 hur hs le_rfl
  have hsq : u ^ 2 / 2 ≤ r ^ 2 / 2 := by nlinarith
  have havg_nn : 0 ≤ averagedProfile G u s := averagedProfile_nonneg hG hu0 hs
  rw [localizationConst]
  calc u ^ 2 / 2 * averagedProfile G u s
      ≤ (r ^ 2 / 2) * averagedProfile G r s :=
        mul_le_mul hsq hmono_u havg_nn (by positivity)
    _ ≤ (r ^ 2 / 2) * (sSup ((fun v : ℝ ↦ averagedProfile G r v / (1 + σ * v)) '' Ici 0) *
          (1 + σ * s)) :=
        mul_le_mul_of_nonneg_left havg_s (by positivity)
    _ = localizationConst G r σ * (1 + σ * s) := by rw [localizationConst]; ring

/-! ### Chi-squared tail probabilities: Chernoff & Laurent–Massart (§2.6) -/

/-- Upper-tail complementary probability $p_k(c) := \mathbf{P}(\chi^2_k \le c k)$ for $k \ge 1$,
and $p_0(c) := 1$. -/
def chiSqTailProb (k : ℕ) (c : ℝ) : ℝ :=
  if k = 0 then 1 else (TauCeti.Probability.chiSquaredMeasure k).real (Iic (c * k))

@[simp]
theorem chiSqTailProb_zero (c : ℝ) : chiSqTailProb 0 c = 1 := by simp [chiSqTailProb]

theorem chiSqTailProb_of_ne_zero {k : ℕ} (hk : k ≠ 0) (c : ℝ) :
    chiSqTailProb k c = (TauCeti.Probability.chiSquaredMeasure k).real (Iic (c * k)) := by
  simp [chiSqTailProb, hk]

theorem chiSqTailProb_nonneg (k : ℕ) (c : ℝ) : 0 ≤ chiSqTailProb k c := by
  rw [chiSqTailProb]; split_ifs
  · exact zero_le_one
  · exact measureReal_nonneg

theorem chiSqTailProb_le_one (k : ℕ) (c : ℝ) : chiSqTailProb k c ≤ 1 := by
  rw [chiSqTailProb]; split_ifs with hk
  · exact le_rfl
  · have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    exact measureReal_le_one

/-- **Chi-squared Chernoff bound**: for every $k \ge 1$ and $c > 1$,
$$1 - p_k(c) \le \exp\Bigl(-k \cdot \frac{1}{2}(c - 1 - \log c)\Bigr).$$ -/
theorem one_sub_chiSqTailProb_le_chernoff {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c) :
    1 - chiSqTailProb k c ≤ Real.exp (-(k : ℝ) * ((c - 1 - Real.log c) / 2)) := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hprob := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  rw [chiSqTailProb_of_ne_zero hk_ne]
  have hcompl : 1 - (TauCeti.Probability.chiSquaredMeasure k).real (Iic (c * k)) =
      (TauCeti.Probability.chiSquaredMeasure k).real (Ioi (c * k)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]; simp
  rw [hcompl]
  have hsub : Ioi ((c : ℝ) * k) ⊆ {x : ℝ | c * k ≤ x} := fun _ hx ↦ (Set.mem_Ioi.mp hx).le
  refine (measureReal_mono hsub).trans ?_
  let t : ℝ := (1 - c⁻¹) / 2
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    have : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc.le
    linarith
  have ht_lt : t < 1 / 2 := by
    dsimp only [t]
    have : 0 < c⁻¹ := inv_pos.mpr hc_pos
    linarith
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * id x))
      (TauCeti.Probability.chiSquaredMeasure k) := by
    change t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k)
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
    exact ht_lt
  refine (measure_ge_le_exp_mul_mgf (c * k) ht0 hint).trans_eq ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk_pos.le (by simpa [one_div] using ht_lt)]
  have hbase : 1 - 2 * t = c⁻¹ := by dsimp only [t]; ring
  rw [hbase, Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le, neg_neg,
    Real.rpow_def_of_pos hc_pos, ← Real.exp_add]
  congr 1
  dsimp only [t]
  field_simp [hc_pos.ne']
  ring

/-- **Laurent–Massart chi-squared quantile bound**: for every $k \ge 1$ and $u \ge 0$,
$$1 - p_k\Bigl(1 + 2\sqrt{u / k} + 2 u / k\Bigr) \le \exp(-u).$$ -/
theorem one_sub_chiSqTailProb_le_laurentMassart {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    1 - chiSqTailProb k (1 + 2 * Real.sqrt (u / k) + 2 * u / k) ≤ Real.exp (-u) := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hprob := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  rw [chiSqTailProb_of_ne_zero hk_ne]
  have hcompl : 1 - (TauCeti.Probability.chiSquaredMeasure k).real
        (Iic ((1 + 2 * Real.sqrt (u / k) + 2 * u / k) * k)) =
      (TauCeti.Probability.chiSquaredMeasure k).real
        (Ioi ((1 + 2 * Real.sqrt (u / k) + 2 * u / k) * k)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]; simp
  rw [hcompl]
  let k_nn : ℝ≥0 := (k : ℝ≥0)
  have hsg := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure k_nn
  have hq := hsg.right.measureReal_ge_quantile_le (Or.inr (by norm_num)) hu
  have hsub : Ioi ((1 + 2 * Real.sqrt (u / k) + 2 * u / k) * k) ⊆
      {x : ℝ | Real.sqrt (2 * ((2 * k_nn : ℝ≥0) : ℝ) * u) + ((2 : ℝ≥0) : ℝ) * u ≤ x - k} := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    simp only [Set.mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_ofNat, k_nn, NNReal.coe_natCast]
    have hsqrt : Real.sqrt (2 * (2 * (k : ℝ)) * u) = 2 * Real.sqrt (u / k) * k := by
      calc Real.sqrt (2 * (2 * (k : ℝ)) * u)
          = Real.sqrt (4 * (u / k) * (k : ℝ) ^ 2) := by
            congr 1; field_simp [hk_pos.ne']; ring
        _ = Real.sqrt 4 * Real.sqrt (u / k) * Real.sqrt ((k : ℝ) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        _ = 2 * Real.sqrt (u / k) * k := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_sq hk_pos.le]
    rw [hsqrt]
    have heq : (1 + 2 * Real.sqrt (u / k) + 2 * u / k) * k =
        (k : ℝ) + 2 * Real.sqrt (u / k) * k + 2 * u := by
      field_simp [hk_pos.ne']
    linarith
  exact (measureReal_mono hsub).trans hq

/-- Explicit Laurent–Massart threshold
$c_{d, \delta} := 1 + 2 \sqrt{\log(1/\delta) / (d - 1)} + 2 \log(1/\delta) / (d - 1)$. -/
def laurentMassartThreshold (d : ℕ) (δ : ℝ) : ℝ :=
  1 + 2 * Real.sqrt (Real.log (1 / δ) / (d - 1 : ℕ)) + 2 * Real.log (1 / δ) / (d - 1 : ℕ)

theorem one_lt_laurentMassartThreshold {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < laurentMassartThreshold d δ := by
  have hd1 : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  dsimp only [laurentMassartThreshold]
  have h1 : 0 < Real.sqrt (Real.log (1 / δ) / (d - 1 : ℕ)) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < 2 * Real.log (1 / δ) / (d - 1 : ℕ) := by positivity
  linarith

theorem one_sub_delta_le_chiSqTailProb_laurentMassartThreshold {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ chiSqTailProb (d - 1) (laurentMassartThreshold d δ) := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_lt_div hδ0).mpr hδ1).le
  have hlm := one_sub_chiSqTailProb_le_laurentMassart (k := d - 1) (by omega) hlog
  rw [Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub, neg_neg,
    Real.exp_log hδ0] at hlm
  dsimp only [laurentMassartThreshold]
  rw [Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub]
  linarith

/-! ### Tunable uniform acceptance bound -/

/-- Any unit-norm linear functional $z \mapsto \langle u, z \rangle$ under $\mathcal{N}(0, I_E)$
has the standard 1D normal law $\mathcal{N}(0, 1)$. -/
theorem hasLaw_inner_unit_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    HasLaw (fun z : E ↦ ⟪u, z⟫) (gaussianReal 0 1) (stdGaussian E) := by
  refine ⟨(continuous_const.inner continuous_id).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have heq : (∫ z : E, Complex.exp (↑⟪⟪u, z⟫, t⟫ * Complex.I) ∂stdGaussian E) =
      charFun (stdGaussian E) (t • u) := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, inner_smul_right, real_inner_comm z u]
  rw [heq, charFun_stdGaussian, norm_smul, hu, mul_one, Real.norm_eq_abs,
    ← Complex.ofReal_pow, sq_abs]
  simp only [Complex.ofReal_zero, NNReal.coe_one]
  congr 1; push_cast; ring

/-- **Tunable uniform acceptance bound**:
let $U$ be $G$-smooth on $\mathbb{R}^d$ ($d \ge 1$) with curvature-force profile $G$, fix $c > 1$,
and set $r = \sigma \sqrt{c d}$ and $K = \mathcal{K}_{r, \sigma}(G)$. If $K < \sqrt{c}$, then
$$\underline{\alpha}_\sigma \ge \exp(-K)\,p_{d-1}(c)\,\bigl(\Phi(\sqrt{c}) - \Phi(K)\bigr).$$ -/
theorem tunable_acceptance_bound {d : ℕ} (hd : 1 ≤ d) {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsCurvatureForceSmooth G U)
    {c σ : ℝ} (hc : 1 < c) (hσ : 0 < σ)
    (hK : localizationConst G (σ * Real.sqrt (c * d)) σ < Real.sqrt c) :
    Real.exp (-localizationConst G (σ * Real.sqrt (c * d)) σ) * chiSqTailProb (d - 1) c *
      (cdf (gaussianReal 0 1) (Real.sqrt c) -
        cdf (gaussianReal 0 1) (localizationConst G (σ * Real.sqrt (c * d)) σ)) ≤
      rwmWorstCaseAccept U σ := by
  let E := EuclideanSpace ℝ (Fin d)
  set r : ℝ := σ * Real.sqrt (c * d)
  set K : ℝ := localizationConst G r σ
  have hr_nonneg : 0 ≤ r := by positivity
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K, localizationConst]
    have hsup_nn : 0 ≤ sSup ((fun s : ℝ ↦ averagedProfile G r s / (1 + σ * s)) '' Ici 0) := by
      refine le_csSup_of_le ?_ ⟨0, le_rfl, rfl⟩
        (div_nonneg (averagedProfile_nonneg hG hr_nonneg le_rfl) (by positivity))
      obtain ⟨A, B, hA, hB_nn, hAB⟩ := hG.exists_affine_majorant
      let B' := max B 1
      have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨Real.exp (B' * r) * max A (B' / σ), ?_⟩
      rintro _ ⟨v, (hv : 0 ≤ v), rfl⟩
      have hAB' : ∀ u, 0 ≤ u → G u ≤ A + B' * u := fun u hu ↦ by
        nlinarith [hAB u hu, le_max_left B 1]
      have h1 : averagedProfile G r v ≤ G (comparisonFlow G r v) :=
        averagedProfile_le hG hr_nonneg hv
      have h2 : G (comparisonFlow G r v) ≤ A + B' * comparisonFlow G r v :=
        hAB' _ (comparisonFlow_nonneg hG hr_nonneg hv)
      have h3 : comparisonFlow G r v ≤ (v + A / B') * Real.exp (B' * r) - A / B' :=
        comparisonFlow_le_affine hG hA hB' hAB' hr_nonneg hv
      have h4 : A + B' * ((v + A / B') * Real.exp (B' * r) - A / B') =
          Real.exp (B' * r) * (A + B' * v) := by field_simp [hB'.ne']; ring
      have h5 : averagedProfile G r v ≤ Real.exp (B' * r) * (A + B' * v) := by
        calc averagedProfile G r v ≤ G (comparisonFlow G r v) := h1
          _ ≤ A + B' * comparisonFlow G r v := h2
          _ ≤ A + B' * ((v + A / B') * Real.exp (B' * r) - A / B') := by gcongr
          _ = Real.exp (B' * r) * (A + B' * v) := h4
      have hA_le : A ≤ max A (B' / σ) := le_max_left _ _
      have hB_le : B' ≤ max A (B' / σ) * σ := (div_le_iff₀ hσ).mp (le_max_right _ _)
      have h6 : A + B' * v ≤ max A (B' / σ) * (1 + σ * v) := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      calc averagedProfile G r v ≤ Real.exp (B' * r) * (A + B' * v) := h5
        _ ≤ Real.exp (B' * r) * (max A (B' / σ) * (1 + σ * v)) :=
            mul_le_mul_of_nonneg_left h6 (Real.exp_pos (B' * r)).le
        _ = Real.exp (B' * r) * max A (B' / σ) * (1 + σ * v) := by ring
    exact mul_nonneg (by positivity) hsup_nn
  obtain ⟨A, B, hA, hB_nn, hAB⟩ := hG.exists_affine_majorant
  let B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAB' : ∀ u, 0 ≤ u → G u ≤ A + B' * u := fun u hu ↦ by
    nlinarith [hAB u hu, le_max_left B 1]
  have hU_cont : Continuous U := (hU.1.differentiable (by norm_num)).continuous
  refine le_rwmWorstCaseAccept fun x ↦ ?_
  let u : E := if hgx : gradient U x = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1
    else ‖gradient U x‖⁻¹ • gradient U x
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; split_ifs with hgx
    · rw [PiLp.norm_single, norm_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgx)]
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  let L : Submodule ℝ E := Submodule.span ℝ ({u} : Set E)
  have hL_finrank : Module.finrank ℝ L = 1 := finrank_span_singleton hu_ne
  have hLperp_finrank : Module.finrank ℝ Lᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [hL_finrank, finrank_euclideanSpace_fin] at hsum
    omega
  let W : E → ℝ := fun z ↦ ⟪u, z⟫
  let Rperp : E → ℝ := fun z ↦ ‖Lᗮ.orthogonalProjectionOnto z‖ ^ 2
  have hW_law : HasLaw W (gaussianReal 0 1) (stdGaussian E) := hasLaw_inner_unit_stdGaussian hu_norm
  have hR_law : HasLaw Rperp (TauCeti.Probability.chiSquaredMeasure (d - 1)) (stdGaussian E) := by
    have h := (HasLaw.mk measurable_id.aemeasurable Measure.map_id :
      HasLaw id (stdGaussian E) (stdGaussian E)).norm_sq_orthogonalProjectionOnto_stdGaussian Lᗮ
    rw [hLperp_finrank, Nat.cast_sub hd] at h
    simpa [Rperp] using h
  have hWR_indep : IndepFun W Rperp (stdGaussian E) := by
    let Kpair : Fin 2 → Submodule ℝ E := ![L, Lᗮ]
    have horth : Pairwise fun i j : Fin 2 ↦ Kpair i ⟂ Kpair j := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Submodule.isOrtho_orthogonal_right L
      · exact Submodule.isOrtho_orthogonal_left L
      · exact absurd rfl hij
    have hind := TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian Kpair horth
    have h01 : IndepFun (fun z : E ↦ (Kpair 0).orthogonalProjectionOnto z)
        (fun z : E ↦ (Kpair 1).orthogonalProjectionOnto z) (stdGaussian E) :=
      hind.indepFun (by decide : (0 : Fin 2) ≠ 1)
    let uL : Kpair 0 := ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩
    have hW_eq : W = (fun y : Kpair 0 ↦ ⟪u, (y : E)⟫) ∘
        (fun z : E ↦ (Kpair 0).orthogonalProjectionOnto z) := by
      funext z
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left uL z).symm
    have hR_eq : Rperp = (fun y : Kpair 1 ↦ ‖(y : E)‖ ^ 2) ∘
        (fun z : E ↦ (Kpair 1).orthogonalProjectionOnto z) := rfl
    rw [hW_eq, hR_eq]
    exact h01.comp (continuous_const.inner continuous_subtype_val).measurable
      (continuous_subtype_val.norm.pow 2).measurable
  let A_W : Set ℝ := {w : ℝ | K ≤ |w| ∧ |w| ≤ Real.sqrt c}
  let A_R : Set ℝ := Iic (c * (d - 1 : ℕ))
  let A : Set E := (W ⁻¹' A_W) ∩ (Rperp ⁻¹' A_R)
  have hAW_meas : MeasurableSet A_W :=
    (measurableSet_Ici.preimage measurable_norm).inter (measurableSet_Iic.preimage measurable_norm)
  have hAR_meas : MeasurableSet A_R := measurableSet_Iic
  have hA_meas : MeasurableSet A :=
    ((continuous_const.inner continuous_id).measurable hAW_meas).inter
      ((Lᗮ.orthogonalProjectionOnto.continuous.norm.pow 2).measurable hAR_meas)
  have hA_bound : ∀ z ∈ A, antipodalEnergyIncrement U σ x z ≤ K := by
    intro z ⟨⟨hW_lo, hW_hi⟩, hR_hi⟩
    dsimp only [W, Rperp, A_W, A_R, mem_preimage, mem_Iic, mem_ofPred_eq] at hW_lo hW_hi hR_hi
    have hproj_L : ‖L.orthogonalProjectionOnto z‖ ^ 2 = ⟪u, z⟫ ^ 2 := by
      have hspan : (L.orthogonalProjectionOnto z : E) = ⟪u, z⟫ • u := by
        have hdiff_mem : z - ⟪u, z⟫ • u ∈ Lᗮ := by
          rw [Submodule.mem_orthogonal']
          intro v hv
          rw [Submodule.mem_span_singleton] at hv
          obtain ⟨a, rfl⟩ := hv
          rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu_norm, real_inner_comm z u]
          ring
        have hmemL : ⟪u, z⟫ • u ∈ L := Submodule.smul_mem L _ (Submodule.subset_span rfl)
        have huniq := L.starProjection_add_starProjection_orthogonal z
        have hsub : L.starProjection z - ⟪u, z⟫ • u =
            (z - ⟪u, z⟫ • u) - Lᗮ.starProjection z := by
          calc L.starProjection z - ⟪u, z⟫ • u
              = (L.starProjection z + Lᗮ.starProjection z) - ⟪u, z⟫ • u - Lᗮ.starProjection z := by
                abel
            _ = (z - ⟪u, z⟫ • u) - Lᗮ.starProjection z := by rw [huniq]
        have hmem_projL : L.starProjection z ∈ L := by
          rw [Submodule.starProjection_apply]; exact (L.orthogonalProjectionOnto z).2
        have hmem_projLperp : Lᗮ.starProjection z ∈ Lᗮ := by
          rw [Submodule.starProjection_apply]; exact (Lᗮ.orthogonalProjectionOnto z).2
        have hmem_inter : L.starProjection z - ⟪u, z⟫ • u ∈ L ⊓ Lᗮ := by
          refine ⟨L.sub_mem hmem_projL hmemL, ?_⟩
          rw [hsub]
          exact Lᗮ.sub_mem hdiff_mem hmem_projLperp
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem_inter
        exact hmem_inter
      rw [← Submodule.norm_coe, hspan, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hpyth : ‖z‖ ^ 2 = ⟪u, z⟫ ^ 2 + ‖Lᗮ.orthogonalProjectionOnto z‖ ^ 2 := by
      have hadd := L.starProjection_add_starProjection_orthogonal z
      have hmem_projL : L.starProjection z ∈ L := by
        rw [Submodule.starProjection_apply]; exact (L.orthogonalProjectionOnto z).2
      have hmem_projLperp : Lᗮ.starProjection z ∈ Lᗮ := by
        rw [Submodule.starProjection_apply]; exact (Lᗮ.orthogonalProjectionOnto z).2
      have horth_inner : ⟪L.starProjection z, Lᗮ.starProjection z⟫ = 0 :=
        L.inner_right_of_mem_orthogonal hmem_projL hmem_projLperp
      calc ‖z‖ ^ 2
          = ‖L.starProjection z + Lᗮ.starProjection z‖ ^ 2 := by rw [hadd]
        _ = ‖L.starProjection z‖ ^ 2 + ‖Lᗮ.starProjection z‖ ^ 2 := by
            rw [norm_add_sq_real, horth_inner]; ring
        _ = ⟪u, z⟫ ^ 2 + ‖Lᗮ.orthogonalProjectionOnto z‖ ^ 2 := by
            rw [Submodule.starProjection_apply, Submodule.norm_coe, hproj_L]; rfl
    have hz_sq : ‖z‖ ^ 2 ≤ c * d := by
      have hW_sq : ⟪u, z⟫ ^ 2 ≤ c := by
        calc ⟪u, z⟫ ^ 2 = |⟪u, z⟫| ^ 2 := (sq_abs _).symm
          _ ≤ Real.sqrt c ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]; exact hW_hi)
          _ = c := Real.sq_sqrt hc_pos.le
      have hR_bound : ‖Lᗮ.orthogonalProjectionOnto z‖ ^ 2 ≤ c * ((d - 1 : ℕ) : ℝ) := hR_hi
      have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub hd, Nat.cast_one]; ring
      have hcd : c * ((d - 1 : ℕ) : ℝ) + c = c * (d : ℝ) := by
        linear_combination c * hd_cast
      linarith
    have hσz_le_r : σ * ‖z‖ ≤ r := by
      have hz_le : ‖z‖ ≤ Real.sqrt (c * d) := by
        rw [Real.le_sqrt (norm_nonneg z) (by positivity)]
        exact hz_sq
      dsimp only [r]
      exact mul_le_mul_of_nonneg_left hz_le hσ.le
    have hrem := half_sq_mul_averagedProfile_le_localizationConst hG hA hB' hAB'
      (by positivity : 0 ≤ σ * ‖z‖) hσz_le_r hσ (norm_nonneg (gradient U x))
    have hant := antipodalEnergyIncrement_le hG hU hσ.le x z
    have hgrad_inner : ⟪gradient U x, z⟫ = ‖gradient U x‖ * ⟪u, z⟫ := by
      dsimp only [u]; split_ifs with hgx
      · simp [hgx]
      · rw [inner_smul_left, RCLike.conj_to_real,
          mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hgx)]
    have habs_grad : |⟪gradient U x, z⟫| = ‖gradient U x‖ * |⟪u, z⟫| := by
      rw [hgrad_inner, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hnonpos : σ * ‖gradient U x‖ * (K - |⟪u, z⟫|) ≤ 0 := by
      have hdiff : K - |⟪u, z⟫| ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    calc antipodalEnergyIncrement U σ x z
        ≤ -σ * |⟪gradient U x, z⟫| +
            (σ * ‖z‖) ^ 2 / 2 * averagedProfile G (σ * ‖z‖) ‖gradient U x‖ := by
          convert hant using 2; ring
      _ ≤ -σ * (‖gradient U x‖ * |⟪u, z⟫|) + K * (1 + σ * ‖gradient U x‖) := by
          rw [habs_grad]; linarith
      _ = K + σ * ‖gradient U x‖ * (K - |⟪u, z⟫|) := by ring
      _ ≤ K := by linarith
  have hprob_A : (stdGaussian E).real A =
      (gaussianReal 0 1).real A_W *
        (TauCeti.Probability.chiSquaredMeasure (d - 1)).real A_R := by
    have hind_meas := hWR_indep.measure_inter_preimage_eq_mul A_W A_R hAW_meas hAR_meas
    rw [← Measure.map_apply (f := W) (continuous_const.inner continuous_id).measurable hAW_meas,
      ← Measure.map_apply (f := Rperp)
        (Lᗮ.orthogonalProjectionOnto.continuous.norm.pow 2).measurable hAR_meas,
      hW_law.map_eq, hR_law.map_eq] at hind_meas
    simp only [A, measureReal_def, hind_meas, ENNReal.toReal_mul]
  have hprob_AW : (gaussianReal 0 1).real A_W =
      2 * (cdf (gaussianReal 0 1) (Real.sqrt c) - cdf (gaussianReal 0 1) K) := by
    rcases lt_or_eq_of_le hK_nonneg with hKp | hK0
    · have hsplit : A_W = Icc K (Real.sqrt c) ∪ Icc (-Real.sqrt c) (-K) := by
        ext w
        simp only [A_W, mem_ofPred_eq, mem_union, mem_Icc, le_abs, abs_le]
        constructor
        · rintro ⟨hlo, hhi1, hhi2⟩
          rcases hlo with h1 | h2
          · exact Or.inl ⟨h1, hhi2⟩
          · exact Or.inr ⟨hhi1, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, by linarith, h2⟩
          · exact ⟨Or.inr (by linarith), h1, by linarith⟩
      have hdisj : Disjoint (Icc K (Real.sqrt c)) (Icc (-Real.sqrt c) (-K)) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        linarith [hw1.1, hw2.2]
      rw [hsplit, measureReal_union hdisj measurableSet_Icc,
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
          hK.le Ioo_subset_Icc_self Subset.rfl,
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
          (neg_le_neg hK.le) Ioo_subset_Icc_self Subset.rfl]
      simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      ring
    · rw [← hK0]
      have hAW_eq : A_W = Icc (-Real.sqrt c) (Real.sqrt c) := by
        ext w
        simp only [A_W, ← hK0, abs_nonneg, true_and, mem_ofPred_eq, mem_Icc, abs_le]
      rw [hAW_eq,
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
          (by linarith [Real.sqrt_nonneg c]) Ioo_subset_Icc_self Subset.rfl]
      simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      ring
  have hprob_AR : (TauCeti.Probability.chiSquaredMeasure (d - 1)).real A_R =
      chiSqTailProb (d - 1) c := by
    by_cases hd1 : d - 1 = 0
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      dsimp only [A_R]
      simp [chiSqTailProb, TauCeti.Probability.chiSquaredMeasure_zero,
        Measure.real, Measure.dirac_apply_of_mem (mem_Iic.mpr le_rfl)]
    · dsimp only [A_R]
      rw [chiSqTailProb_of_ne_zero hd1, Nat.cast_sub hd, Nat.cast_one]
  have haccept := antipodal_acceptance_bound_of_event hU_cont x hA_meas hA_bound
  rw [max_eq_left hK_nonneg, hprob_A, hprob_AW, hprob_AR] at haccept
  linarith

/-- **Laurent–Massart uniform acceptance bound**: for $d \ge 2$ and $\delta \in (0, 1)$, with
$c_{d, \delta} := 1 + 2\sqrt{\log(1/\delta)/(d-1)} + 2\log(1/\delta)/(d-1)$ and
$K = \mathcal{K}_{\sigma \sqrt{c_{d,\delta} d}, \sigma}(G) < \sqrt{c_{d,\delta}}$,
$$\underline{\alpha}_\sigma \ge (1 - \delta)\,\exp(-K)\,
  \bigl(\Phi(\sqrt{c_{d,\delta}}) - \Phi(K)\bigr).$$ -/
theorem laurentMassart_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {G : ℝ → ℝ} (hG : IsCurvatureProfile G)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsCurvatureForceSmooth G U)
    {δ σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ)
    (hK : localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ <
      Real.sqrt (laurentMassartThreshold d δ)) :
    (1 - δ) * Real.exp (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) *
      (cdf (gaussianReal 0 1) (Real.sqrt (laurentMassartThreshold d δ)) -
        cdf (gaussianReal 0 1)
          (localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ)) ≤
      rwmWorstCaseAccept U σ := by
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  have hb := tunable_acceptance_bound (by omega) hG hU hc hσ hK
  have hp := one_sub_delta_le_chiSqTailProb_laurentMassartThreshold hd hδ0 hδ1
  have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) (Real.sqrt (laurentMassartThreshold d δ)) -
      cdf (gaussianReal 0 1)
        (localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) :=
    sub_nonneg.mpr ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hK.le)
  have hexp_pos : 0 < Real.exp
      (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) := Real.exp_pos _
  have hmul : (1 - δ) * Real.exp
      (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) ≤
      Real.exp (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) *
        chiSqTailProb (d - 1) (laurentMassartThreshold d δ) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right hmul hcdf_nn).trans hb

private lemma one_sub_add_half_sq_sub_sixth_cube_le_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have hb := Real.exp_bound (x := u) (n := 4) (by rwa [abs_of_nonneg hu0]) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one] at hb
  rw [abs_of_nonneg hu0, abs_le] at hb
  have hexp_up : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 5 * u ^ 4 / 96 := by
    linarith [hb.2]
  have hpoly : (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 5 * u ^ 4 / 96) ≤
      1 := by
    have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
    have hu6 : 0 ≤ u ^ 6 := pow_nonneg hu0 6
    have hu7 : 0 ≤ u ^ 7 := pow_nonneg hu0 7
    nlinarith
  have h1 : (1 - u + u ^ 2 / 2 - u ^ 3 / 6) * Real.exp u ≤ 1 := by
    have hnn : 0 ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by nlinarith [pow_nonneg hu0 3]
    exact (mul_le_mul_of_nonneg_left hexp_up hnn).trans hpoly
  calc 1 - u + u ^ 2 / 2 - u ^ 3 / 6
      = ((1 - u + u ^ 2 / 2 - u ^ 3 / 6) * Real.exp u) * Real.exp (-u) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (-u) := one_mul _

private lemma numerical_quarter_constant_gt_one_sixth :
    1 / 6 < Real.exp (-(1 / 4 : ℝ)) *
      (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4)) := by
  have hexp_quarter : (7 / 9 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := one_sub_add_half_sq_sub_sixth_cube_le_exp_neg (u := 1 / 4) (by norm_num) (by norm_num)
    linarith
  have hcdf_diff : cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4) =
      ∫ t in (1 / 4 : ℝ)..1, gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) (1 / 4) 1,
      TauCeti.Probability.cdf_gaussianReal_zero_one 1,
      TauCeti.Probability.cdf_gaussianReal_zero_one (1 / 4)]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    ring
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (b - a) * gaussianPDFReal 0 1 b ≤ ∫ t in a..b, gaussianPDFReal 0 1 t :=
    fun a b ha0 hab ↦ by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable fun t ht ↦ ?_
      exact (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1)
        (ha0.trans ht.1) (ha0.trans hab) ht.2
  have hint_full : ∫ t in (1 / 4 : ℝ)..1, gaussianPDFReal 0 1 t =
      (∫ t in (1 / 4 : ℝ)..(7 / 16), gaussianPDFReal 0 1 t) +
      (∫ t in (7 / 16 : ℝ)..(10 / 16), gaussianPDFReal 0 1 t) +
      (∫ t in (10 / 16 : ℝ)..(13 / 16), gaussianPDFReal 0 1 t) +
      (∫ t in (13 / 16 : ℝ)..1, gaussianPDFReal 0 1 t) := by
    have hi := fun a b : ℝ ↦
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
        (μ := volume) (a := a) (b := b)
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hi (1 / 4) (7 / 16))
      (hi (7 / 16) (10 / 16))
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hi (1 / 4) (10 / 16))
      (hi (10 / 16) (13 / 16))
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hi (1 / 4) (13 / 16))
      (hi (13 / 16) 1)
    linarith
  have hp1 : (908 / 1000 : ℝ) ≤ Real.exp (-((7 / 16 : ℝ) ^ 2 / 2)) := by
    have h := one_sub_add_half_sq_sub_sixth_cube_le_exp_neg
      (u := (7 / 16 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
    linarith
  have hp2 : (822 / 1000 : ℝ) ≤ Real.exp (-((10 / 16 : ℝ) ^ 2 / 2)) := by
    have h := one_sub_add_half_sq_sub_sixth_cube_le_exp_neg
      (u := (10 / 16 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
    linarith
  have hp3 : (718 / 1000 : ℝ) ≤ Real.exp (-((13 / 16 : ℝ) ^ 2 / 2)) := by
    have h := one_sub_add_half_sq_sub_sixth_cube_le_exp_neg
      (u := (13 / 16 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
    linarith
  have hp4 : (604 / 1000 : ℝ) ≤ Real.exp (-((1 : ℝ) ^ 2 / 2)) := by
    have h := one_sub_add_half_sq_sub_sixth_cube_le_exp_neg
      (u := (1 : ℝ) ^ 2 / 2) (by norm_num) (by norm_num)
    linarith
  have hsqrt_pi : Real.sqrt (2 * Real.pi) < 251 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsum_phi : (3 / 16 : ℝ) * (3052 / 1000) / (251 / 100) ≤
      ∫ t in (1 / 4 : ℝ)..1, gaussianPDFReal 0 1 t := by
    have b1 := hstep (1 / 4) (7 / 16) (by norm_num) (by norm_num)
    have b2 := hstep (7 / 16) (10 / 16) (by norm_num) (by norm_num)
    have b3 := hstep (10 / 16) (13 / 16) (by norm_num) (by norm_num)
    have b4 := hstep (13 / 16) 1 (by norm_num) (by norm_num)
    rw [TauCeti.Probability.gaussianPDFReal_zero_one] at b1 b2 b3 b4
    have hlow_num : (3 / 16 : ℝ) * (3052 / 1000) * (Real.sqrt (2 * Real.pi))⁻¹ ≤
        (7 / 16 - 1 / 4) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((7 / 16 : ℝ) ^ 2 / 2))) +
        (10 / 16 - 7 / 16) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((10 / 16 : ℝ) ^ 2 / 2))) +
        (13 / 16 - 10 / 16) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((13 / 16 : ℝ) ^ 2 / 2))) +
        (1 - 13 / 16) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2 / 2))) := by
      have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr hsqrt_pos.le
      nlinarith
    have hdiv_le : (3 / 16 : ℝ) * (3052 / 1000) / (251 / 100) ≤
        (3 / 16 : ℝ) * (3052 / 1000) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_pos hsqrt_pi.le) (by norm_num)
    linarith
  rw [hcdf_diff]
  nlinarith

/-- **Dimension-uniform $1/6$ acceptance threshold**: for $d \ge 2$ and $\delta \in (0, 1)$, if
$\mathcal{K}_{\sigma \sqrt{c_{d,\delta} d}, \sigma}(G) \le 1/4$, then
$$\underline{\alpha}_\sigma \ge (1 - \delta)\,\exp(-1/4)\,(\Phi(1) - \Phi(1/4)) >
  \frac{1}{6}(1 - \delta).$$ -/
theorem acceptance_gt_one_sixth_of_le_quarter {d : ℕ} (hd : 2 ≤ d) {G : ℝ → ℝ}
    (hG : IsCurvatureProfile G) {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : IsCurvatureForceSmooth G U) {δ σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 < σ)
    (hK : localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ ≤ 1 / 4) :
    1 / 6 * (1 - δ) <
        (1 - δ) * Real.exp (-(1 / 4 : ℝ)) *
          (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4)) ∧
      (1 - δ) * Real.exp (-(1 / 4 : ℝ)) *
        (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4)) ≤
        rwmWorstCaseAccept U σ := by
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  have hsqrt_c : 1 < Real.sqrt (laurentMassartThreshold d δ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc
  have hK_lt : localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ <
      Real.sqrt (laurentMassartThreshold d δ) := by linarith
  refine ⟨?_, ?_⟩
  · have hnum := numerical_quarter_constant_gt_one_sixth
    nlinarith
  · have hlm := laurentMassart_acceptance_bound hd hG hU hδ0 hδ1 hσ hK_lt
    have hcdf_mono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    have hcdf1 : cdf (gaussianReal 0 1) 1 ≤
        cdf (gaussianReal 0 1) (Real.sqrt (laurentMassartThreshold d δ)) := hcdf_mono hsqrt_c.le
    have hcdfK : cdf (gaussianReal 0 1)
        (localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) ≤
        cdf (gaussianReal 0 1) (1 / 4) := hcdf_mono hK
    have hexp_le : Real.exp (-(1 / 4 : ℝ)) ≤
        Real.exp (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hcdf_nn : 0 ≤ cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4) :=
      sub_nonneg.mpr (hcdf_mono (by norm_num))
    have hδ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have h1 : (1 - δ) * Real.exp (-(1 / 4 : ℝ)) ≤
        (1 - δ) *
          Real.exp (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) :=
      mul_le_mul_of_nonneg_left hexp_le hδ_pos.le
    have h2 : cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4) ≤
        cdf (gaussianReal 0 1) (Real.sqrt (laurentMassartThreshold d δ)) -
          cdf (gaussianReal 0 1)
            (localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ) := by
      linarith
    calc (1 - δ) * Real.exp (-(1 / 4 : ℝ)) *
            (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 4))
        ≤ ((1 - δ) * Real.exp
              (-localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ)) *
            (cdf (gaussianReal 0 1) (Real.sqrt (laurentMassartThreshold d δ)) -
              cdf (gaussianReal 0 1)
                (localizationConst G (σ * Real.sqrt (laurentMassartThreshold d δ * d)) σ)) :=
          mul_le_mul h1 h2 hcdf_nn (by positivity)
      _ ≤ rwmWorstCaseAccept U σ := hlm

end Papers.arxiv_2608_20279

end
