module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramírez-González J. H., Prates Machado
   Fabio, "The Frog Model on $\mathbb Z$ with Random Discrete Weibull Lifetimes and Biased
   Nearest-Neighbour Random Walks", arXiv:2606.11068, https://arxiv.org/abs/2606.11068. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased
Nearest-Neighbour Random Walks.
Authors: J. H. Ramírez-González and Fabio Prates Machado.
Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (arXiv:2606.11068,
2026-06-09, https://arxiv.org/abs/2606.11068).
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: The source material is provided "as is" without warranties (see
Section 5 of the CC BY 4.0 license).
Modifications / adaptation notice: These Lean 4 modules and accompanying documentation are an
AI-generated formalization adapted from the source preprint.
Non-endorsement: Neither the authors nor the licensors endorse this formalization.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes: Core Definitions

This module sets up the canonical probability spaces, the random discrete Weibull lifetime
mechanism, biased nearest-neighbour random walks, and one-particle maximal displacements and
hitting times for the frog model on $\mathbb{Z}$.

## Main declarations

- `Papers.«arxiv-2606.11068».ParticleEnv`, `Papers.«arxiv-2606.11068».SiteEnv`:
  per-particle and per-site sample spaces.
- `Papers.«arxiv-2606.11068».unitUniform`, `Papers.«arxiv-2606.11068».piMeasure`,
  `Papers.«arxiv-2606.11068».stepLaw`, `Papers.«arxiv-2606.11068».lifeLaw`,
  `Papers.«arxiv-2606.11068».walkLaw`, `Papers.«arxiv-2606.11068».particleLaw`,
  `Papers.«arxiv-2606.11068».siteLaw`, `Papers.«arxiv-2606.11068».frogMeasure`:
  canonical product probability measures on the lifetime, walk, site, and configuration spaces.
- `Papers.«arxiv-2606.11068».expectedEta`: extended expected initial particle count per
  site $\mathbb{E}[\eta] \in [0, \infty]$.
- `Papers.«arxiv-2606.11068».weibullLife`, `Papers.«arxiv-2606.11068».tailG`,
  `Papers.«arxiv-2606.11068».tailGExt`: conditional discrete Weibull lifetime with tail
  $p^{k^\gamma}$ and its marginal survival tail $G(k) = \int_0^1 u^{k^\gamma} f_\pi(u)\,du$.
- `Papers.«arxiv-2606.11068».walkOfSteps`, `Papers.«arxiv-2606.11068».dispRight`,
  `Papers.«arxiv-2606.11068».dispLeft`, `Papers.«arxiv-2606.11068».dispStar`,
  `Papers.«arxiv-2606.11068».hitTimeStar`, `Papers.«arxiv-2606.11068».hitTimePos`,
  `Papers.«arxiv-2606.11068».hitTimeNeg`: nearest-neighbour walks, displacements, and
  first hitting times.
- `Papers.«arxiv-2606.11068».probDispStar`,
  `Papers.«arxiv-2606.11068».probDispRight`,
  `Papers.«arxiv-2606.11068».probDispLeft`: single-particle displacement tail
  probabilities $\mathbb{P}(D^* \ge n)$, $\mathbb{P}(D^\to \ge n)$, and
  $\mathbb{P}(D^\leftarrow \ge n)$.

## Source correspondence

Corresponds to Section `\ref{sec:model}` of `drift_frog.tex` (`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Configuration Spaces and Product Probability Measures -/

/-- Sample space of a single particle at a site: survival parameter $\pi \in \mathbb{R}$,
auxiliary uniform seed $U \in \mathbb{R}$ generating the conditional discrete Weibull lifetime, and
the sequence of nearest-neighbour walk increments $X : \mathbb{N} \to \mathbb{Z}$. -/
abbrev ParticleEnv : Type := (ℝ × ℝ) × (ℕ → ℤ)

/-- Sample space of a single site $x \in \mathbb{Z}$: initial occupation number
$\eta_x \in \mathbb{N}$ and an independent sequence of particle environments. -/
abbrev SiteEnv : Type := ℕ × (ℕ → ParticleEnv)

/-- Lebesgue measure restricted to $(0, 1) \subset \mathbb{R}$, modeling $\mathrm{Unif}(0, 1)$. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `unitUniform`. -/
lemma unitUniform_def : unitUniform = volume.restrict (Ioo (0 : ℝ) 1) := rfl

/-- `unitUniform` is a probability measure on $\mathbb{R}$. -/
@[instance]
lemma isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform where
  measure_univ := by
    rw [unitUniform_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num

/-- Law of the random survival parameter $\pi \in (0, 1)$ with density $f_\pi$ on $(0, 1)$. -/
noncomputable def piMeasure (f_π : ℝ → ℝ) : Measure ℝ :=
  unitUniform.withDensity (fun u ↦ ENNReal.ofReal (f_π u))

/-- Definitional unfolding of `piMeasure`. -/
lemma piMeasure_def (f_π : ℝ → ℝ) :
    piMeasure f_π = unitUniform.withDensity (fun u ↦ ENNReal.ofReal (f_π u)) := rfl

/-- Integrability of $f_\pi$ on $(0, 1)$ whenever $\int_0^1 f_\pi(u)\,du = 1$. -/
lemma integrableOn_of_integral_eq_one {f_π : ℝ → ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    IntegrableOn f_π (Ioo (0 : ℝ) 1) volume := by
  by_contra hnot
  rw [integral_undef hnot] at hf_int
  norm_num at hf_int

/-- Under nonnegativity on $(0, 1)$ and total integral $1$ on $(0, 1)$,
`piMeasure f_π` is a probability measure. -/
lemma isProbabilityMeasure_piMeasure {f_π : ℝ → ℝ}
    (hf_nonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    IsProbabilityMeasure (piMeasure f_π) := by
  refine ⟨?_⟩
  rw [piMeasure_def, unitUniform_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hf_nn_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f_π :=
    ae_restrict_of_forall_mem measurableSet_Ioo hf_nonneg
  have hf_lint : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (f_π u) =
      ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, f_π u) :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_of_integral_eq_one hf_int) hf_nn_ae).symm
  rw [hf_lint, hf_int, ENNReal.ofReal_one]

/-- Support property of `piMeasure f_π`: $\pi \in (0, 1)$ almost surely. -/
lemma ae_mem_Ioo_piMeasure (f_π : ℝ → ℝ) :
    ∀ᵐ p ∂(piMeasure f_π), p ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff, piMeasure_def]
  change (unitUniform.withDensity fun u ↦ ENNReal.ofReal (f_π u)) (Ioo (0 : ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  have hzero : unitUniform (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unitUniform_def, Measure.restrict_apply measurableSet_Ioo.compl,
      Set.compl_inter_self, measure_empty]
  exact setLIntegral_measure_zero _ _ hzero

/-- Increment law of a biased nearest-neighbour walk step with $\mathbb{P}(X_1 = 1) = r$ and
$\mathbb{P}(X_1 = -1) = 1 - r$. -/
noncomputable def stepLaw (r : ℝ) : Measure ℤ :=
  ENNReal.ofReal r • Measure.dirac 1 + ENNReal.ofReal (1 - r) • Measure.dirac (-1)

/-- Definitional unfolding of `stepLaw`. -/
lemma stepLaw_def (r : ℝ) :
    stepLaw r =
      ENNReal.ofReal r • Measure.dirac 1 + ENNReal.ofReal (1 - r) • Measure.dirac (-1) := rfl

/-- Mass of `{1}` under `stepLaw r`. -/
@[simp]
lemma stepLaw_singleton_one (r : ℝ) : stepLaw r {1} = ENNReal.ofReal r := by
  rw [stepLaw_def]
  simp [Measure.dirac_apply']

/-- Mass of `{-1}` under `stepLaw r`. -/
@[simp]
lemma stepLaw_singleton_neg_one (r : ℝ) : stepLaw r {-1} = ENNReal.ofReal (1 - r) := by
  rw [stepLaw_def]
  simp [Measure.dirac_apply']

/-- `stepLaw r` is a probability measure whenever $0 \le r \le 1$. -/
lemma isProbabilityMeasure_stepLaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (stepLaw r) where
  measure_univ := by
    rw [stepLaw_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1), add_sub_cancel, ENNReal.ofReal_one]

/-- Almost surely under `stepLaw r`, increments take values in `{1, -1}`. -/
lemma ae_eq_one_or_neg_one_stepLaw (r : ℝ) :
    ∀ᵐ x ∂(stepLaw r), x = 1 ∨ x = -1 := by
  rw [ae_iff, stepLaw_def]
  have hs : MeasurableSet ({x : ℤ | ¬(x = 1 ∨ x = -1)}) := MeasurableSet.of_discrete
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]
  simp

/-- Sign negation maps `stepLaw r` to `stepLaw (1 - r)`. -/
lemma stepLaw_map_neg (r : ℝ) : (stepLaw r).map (Neg.neg : ℤ → ℤ) = stepLaw (1 - r) := by
  ext s _
  rw [Measure.map_apply measurable_neg .of_discrete, stepLaw_def, stepLaw_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ .of_discrete, sub_sub_cancel]
  rw [add_comm]
  rfl

/-- Real step values are integrable under `stepLaw r`. -/
lemma integrable_id_stepLaw (r : ℝ) :
    Integrable (fun x : ℤ ↦ (x : ℝ)) (stepLaw r) := by
  have : IsFiniteMeasure (stepLaw r) := by
    refine ⟨?_⟩
    rw [stepLaw_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_from_top : Measurable (fun x : ℤ ↦ (x : ℝ))).aestronglyMeasurable) ?_
  filter_upwards [ae_eq_one_or_neg_one_stepLaw r] with x hx
  rcases hx with rfl | rfl <;> norm_num

/-- Mean step increment $\mathbb{E}[X_1] = 2r - 1$ for $0 \le r \le 1$. -/
@[simp]
lemma integral_stepLaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x : ℤ, (x : ℝ) ∂(stepLaw r) = 2 * r - 1 := by
  have h1 : Integrable (fun x : ℤ ↦ (x : ℝ)) (ENNReal.ofReal r • Measure.dirac 1) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℤ ↦ (x : ℝ)) (ENNReal.ofReal (1 - r) • Measure.dirac (-1)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [stepLaw_def, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hr0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]
  norm_num; ring

/-- Joint law of the lifetime seed pair $(\pi, U)$. -/
noncomputable def lifeLaw (f_π : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (piMeasure f_π).prod unitUniform

/-- Definitional unfolding of `lifeLaw`. -/
lemma lifeLaw_def (f_π : ℝ → ℝ) : lifeLaw f_π = (piMeasure f_π).prod unitUniform := rfl

/-- `lifeLaw f_π` is a probability measure whenever $f_\pi \ge 0$ on $(0, 1)$ with integral $1$. -/
lemma isProbabilityMeasure_lifeLaw {f_π : ℝ → ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    IsProbabilityMeasure (lifeLaw f_π) := by
  have : IsProbabilityMeasure (piMeasure f_π) := isProbabilityMeasure_piMeasure hf_nn hf_int
  rw [lifeLaw_def]; infer_instance

/-- Law of an infinite nearest-neighbour step sequence $(X_j)_{j \ge 0}$. -/
noncomputable def walkLaw (r : ℝ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepLaw r)

/-- Definitional unfolding of `walkLaw`. -/
lemma walkLaw_def (r : ℝ) : walkLaw r = Measure.infinitePi (fun _ : ℕ ↦ stepLaw r) := rfl

/-- `walkLaw r` is a probability measure whenever $0 \le r \le 1$. -/
lemma isProbabilityMeasure_walkLaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (walkLaw r) := by
  have : IsProbabilityMeasure (stepLaw r) := isProbabilityMeasure_stepLaw hr0 hr1
  rw [walkLaw_def]; infer_instance

/-- Almost surely under `walkLaw r`, every step equals $1$ or $-1$. -/
lemma ae_step_walkLaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ᵐ X ∂(walkLaw r), ∀ j : ℕ, X j = 1 ∨ X j = -1 := by
  have : IsProbabilityMeasure (stepLaw r) := isProbabilityMeasure_stepLaw hr0 hr1
  rw [ae_all_iff]
  intro j
  have hmp : MeasurePreserving (fun X : ℕ → ℤ ↦ X j) (walkLaw r) (stepLaw r) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepLaw r) j
  exact hmp.quasiMeasurePreserving.ae (ae_eq_one_or_neg_one_stepLaw r)

/-- Pointwise sign negation is measure-preserving from `walkLaw r` to `walkLaw (1 - r)`. -/
lemma measurePreserving_neg_walkLaw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MeasurePreserving (fun X (j : ℕ) ↦ -X j) (walkLaw r) (walkLaw (1 - r)) where
  measurable := Measurable.of_eval fun j ↦ (measurable_pi_apply j).neg
  map_eq := by
    have : IsProbabilityMeasure (stepLaw r) := isProbabilityMeasure_stepLaw hr0 hr1
    rw [walkLaw_def, walkLaw_def, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_neg)]
    refine congrArg Measure.infinitePi (funext fun _ ↦ stepLaw_map_neg r)

/-- Joint law of a single particle environment $(\pi, U, (X_m)_{m \ge 0})$. -/
noncomputable def particleLaw (f_π : ℝ → ℝ) (r : ℝ) : Measure ParticleEnv :=
  ((piMeasure f_π).prod unitUniform).prod (Measure.infinitePi (fun _ : ℕ ↦ stepLaw r))

/-- Definitional unfolding of `particleLaw`. -/
lemma particleLaw_def (f_π : ℝ → ℝ) (r : ℝ) :
    particleLaw f_π r =
      ((piMeasure f_π).prod unitUniform).prod (Measure.infinitePi (fun _ : ℕ ↦ stepLaw r)) := rfl

/-- `particleLaw f_π r` factors as the product `(lifeLaw f_π).prod (walkLaw r)`. -/
lemma particleLaw_eq_prod (f_π : ℝ → ℝ) (r : ℝ) :
    particleLaw f_π r = (lifeLaw f_π).prod (walkLaw r) := rfl

/-- `particleLaw f_π r` is a probability measure whenever $f_\pi$ is a probability density on
$(0, 1)$ and $0 \le r \le 1$. -/
lemma isProbabilityMeasure_particleLaw {f_π : ℝ → ℝ} {r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (particleLaw f_π r) := by
  have : IsProbabilityMeasure (piMeasure f_π) := isProbabilityMeasure_piMeasure hf_nn hf_int
  have : IsProbabilityMeasure (stepLaw r) := isProbabilityMeasure_stepLaw hr0 hr1
  rw [particleLaw_def]
  infer_instance

/-- Joint law of a site environment $(\eta_x, (\pi_{x,i}, U_{x,i}, X^{x,i})_{i \ge 0})$. -/
noncomputable def siteLaw (μ_η : Measure ℕ) (f_π : ℝ → ℝ) (r : ℝ) : Measure SiteEnv :=
  μ_η.prod (Measure.infinitePi (fun _ : ℕ ↦ particleLaw f_π r))

/-- Definitional unfolding of `siteLaw`. -/
lemma siteLaw_def (μ_η : Measure ℕ) (f_π : ℝ → ℝ) (r : ℝ) :
    siteLaw μ_η f_π r = μ_η.prod (Measure.infinitePi (fun _ : ℕ ↦ particleLaw f_π r)) := rfl

/-- `siteLaw μ_η f_π r` is a probability measure whenever its marginals are. -/
lemma isProbabilityMeasure_siteLaw {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (siteLaw μ_η f_π r) := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  rw [siteLaw_def]
  infer_instance

/-- Canonical product probability law for the frog model on $\mathbb{Z}$. -/
noncomputable def frogMeasure (μ_η : Measure ℕ) (f_π : ℝ → ℝ) (r : ℝ) : Measure (ℤ → SiteEnv) :=
  Measure.infinitePi (fun _ : ℤ ↦ siteLaw μ_η f_π r)

/-- Definitional unfolding of `frogMeasure`. -/
lemma frogMeasure_def (μ_η : Measure ℕ) (f_π : ℝ → ℝ) (r : ℝ) :
    frogMeasure μ_η f_π r = Measure.infinitePi (fun _ : ℤ ↦ siteLaw μ_η f_π r) := rfl

/-- `frogMeasure μ_η f_π r` is a probability measure whenever site laws are probability
measures. -/
lemma isProbabilityMeasure_frogMeasure {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (frogMeasure μ_η f_π r) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  rw [frogMeasure_def]
  infer_instance

/-- Extended expected initial number of particles per site $\mathbb{E}[\eta] \in [0, \infty]$. -/
noncomputable def expectedEta (μ_η : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ_η

/-- Definitional unfolding of `expectedEta`. -/
lemma expectedEta_def (μ_η : Measure ℕ) : expectedEta μ_η = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ_η := rfl

/-- Series formula $\mathbb{E}[\eta] = \sum_{k=0}^\infty k \,\mu_\eta(\{k\})$. -/
lemma expectedEta_eq_tsum (μ_η : Measure ℕ) :
    expectedEta μ_η = ∑' k : ℕ, (k : ℝ≥0∞) * μ_η {k} := by
  rw [expectedEta_def, lintegral_countable']

/-- `expectedEta μ_η = 0` iff every positive integer has `μ_η`-measure `0`. -/
lemma expectedEta_eq_zero_iff (μ_η : Measure ℕ) :
    expectedEta μ_η = 0 ↔ ∀ k : ℕ, 1 ≤ k → μ_η {k} = 0 := by
  rw [expectedEta_eq_tsum, tsum_eq_zero_iff]
  refine forall_congr' fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k => simp [Nat.cast_add, Nat.cast_one, add_eq_zero]

/-- If $\mathbb{P}(\eta = 0) < 1$ for a probability measure `μ_η`, then $\mathbb{E}[\eta] > 0$. -/
lemma expectedEta_pos_of_singleton_zero_lt_one {μ_η : Measure ℕ} [IsProbabilityMeasure μ_η]
    (h0 : μ_η {0} < 1) : 0 < expectedEta μ_η := by
  by_contra! hle
  have hz : expectedEta μ_η = 0 := nonpos_iff_eq_zero.mp hle
  have hpos_zero := (expectedEta_eq_zero_iff μ_η).mp hz
  have hsum : ∑' k : ℕ, μ_η {k} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      fun _ ↦ MeasurableSet.singleton _]
    convert measure_univ (μ := μ_η)
    ext k; simp
  have htsum_eq : ∑' k : ℕ, μ_η {k} = μ_η {0} := by
    rw [tsum_eq_single 0]
    intro k hk
    exact hpos_zero k (Nat.pos_of_ne_zero hk)
  rw [htsum_eq] at hsum
  exact h0.ne hsum

/-- Integrability of `(k : ℝ)` under `μ_η` when `expectedEta μ_η < ⊤`. -/
lemma integrable_natCast_of_expectedEta_lt_top {μ_η : Measure ℕ}
    (hfin : expectedEta μ_η < ⊤) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ_η := by
  refine ⟨(measurable_from_top : Measurable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have heq : ∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂μ_η = expectedEta μ_η := by
    rw [expectedEta_def]
    refine lintegral_congr fun k ↦ ?_
    simp
  rwa [heq]

/-- When `expectedEta μ_η < ⊤`, the real expectation $\mathbb{E}[\eta]$ agrees with
`(expectedEta μ_η).toReal`. -/
lemma integral_natCast_eq_toReal_expectedEta {μ_η : Measure ℕ}
    (hfin : expectedEta μ_η < ⊤) :
    ∫ k : ℕ, (k : ℝ) ∂μ_η = (expectedEta μ_η).toReal := by
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal
    (integrable_natCast_of_expectedEta_lt_top hfin)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
  have h_lint : (∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂μ_η) = expectedEta μ_η := by
    rw [expectedEta_def]
    exact lintegral_congr fun k ↦ ENNReal.ofReal_natCast k
  rw [← h_lint, ← h_ofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

/-! ### 2. Conditional Discrete Weibull Lifetime and Survival Tail `G` -/

/-- For $\gamma > 0$, $p \in (0, 1)$, and $u > 0$, $p^{(k+1)^\gamma} \le u$ eventually in $k$. -/
lemma exists_rpow_le_of_lt_one {γ p u : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1)
    (hu : 0 < u) : ∃ k : ℕ, p ^ (((k + 1 : ℕ) : ℝ) ^ γ) ≤ u := by
  have hpow : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlog : Real.log p < 0 := Real.log_neg hp0 hp1
  have hlim : Tendsto (fun k : ℕ ↦ p ^ (((k + 1 : ℕ) : ℝ) ^ γ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ Real.log p * ((k + 1 : ℕ) : ℝ) ^ γ) atTop atBot :=
      hpow.const_mul_atTop_of_neg hlog
    refine (Real.tendsto_exp_atBot.comp hmul).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hp0]
  exact (hlim.eventually_le_const hu).exists

/-- Discrete Weibull lifetime $\Xi \in \mathbb{N}$ realized from survival parameter $p \in (0, 1)$
and uniform seed $u \in (0, 1)$, so that $\mathbb{P}(\Xi \ge k \mid \pi = p) = p^{k^\gamma}$ for all
$k \in \mathbb{N}$. -/
noncomputable def weibullLife (γ p u : ℝ) : ℕ := by
  classical
  exact if h : 0 < γ ∧ 0 < p ∧ p < 1 ∧ 0 < u ∧ u < 1 then
    Nat.find (exists_rpow_le_of_lt_one h.1 h.2.1 h.2.2.1 h.2.2.2.1)
  else 0

/-- Definitional unfolding of `weibullLife`. -/
lemma weibullLife_def (γ p u : ℝ) :
    weibullLife γ p u = by
      classical
      exact if h : 0 < γ ∧ 0 < p ∧ p < 1 ∧ 0 < u ∧ u < 1 then
        Nat.find (exists_rpow_le_of_lt_one h.1 h.2.1 h.2.2.1 h.2.2.2.1)
      else 0 := rfl

/-- Characterization of `{k + 1 ≤ weibullLife γ p u}` in terms of $u < p^{(k+1)^\gamma}$. -/
lemma succ_le_weibullLife_iff {γ p u : ℝ} {k : ℕ} :
    k + 1 ≤ weibullLife γ p u ↔
      0 < γ ∧ 0 < p ∧ p < 1 ∧ 0 < u ∧ u < 1 ∧ u < p ^ (((k + 1 : ℕ) : ℝ) ^ γ) := by
  classical
  rw [weibullLife_def]
  split_ifs with h
  · refine ⟨fun hk ↦ ?_, fun hu ↦ ?_⟩
    · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
      exact lt_of_not_ge (Nat.find_min (exists_rpow_le_of_lt_one h.1 h.2.1 h.2.2.1 h.2.2.2.1) hk)
    · by_contra! hlt
      have hmin := Nat.find_spec (exists_rpow_le_of_lt_one h.1 h.2.1 h.2.2.1 h.2.2.2.1)
      set m := Nat.find (exists_rpow_le_of_lt_one h.1 h.2.1 h.2.2.1 h.2.2.2.1)
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hpow_le : (((m + 1 : ℕ) : ℝ) ^ γ) ≤ (((k + 1 : ℕ) : ℝ) ^ γ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_succ hm_le) h.1.le
      have hrpow_le : p ^ (((k + 1 : ℕ) : ℝ) ^ γ) ≤ p ^ (((m + 1 : ℕ) : ℝ) ^ γ) :=
        Real.rpow_le_rpow_of_exponent_ge h.2.1 h.2.2.1.le hpow_le
      linarith [hu.2.2.2.2.2]
  · refine ⟨fun hk ↦ by omega, fun hu ↦ ?_⟩
    exact False.elim (h ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1⟩)

/-- For valid parameters $\gamma > 0$, $p \in (0, 1)$, and $u \in (0, 1)$,
$k \le \mathrm{weibullLife}(\gamma, p, u) \iff u < p^{k^\gamma}$ for every $k \in \mathbb{N}$. -/
lemma le_weibullLife_iff {γ p u : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (k : ℕ) :
    k ≤ weibullLife γ p u ↔ u < p ^ ((k : ℝ) ^ γ) := by
  cases k with
  | zero =>
    simp [Real.zero_rpow hγ.ne', hu1]
  | succ m =>
    rw [succ_le_weibullLife_iff]
    exact ⟨fun h ↦ h.2.2.2.2.2, fun hu ↦ ⟨hγ, hp0, hp1, hu0, hu1, hu⟩⟩

/-- Joint Borel measurability of `(p, u) ↦ weibullLife γ p u`. -/
lemma measurable_weibullLife (γ : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ weibullLife γ q.1 q.2) := by
  refine measurable_to_countable' fun k ↦ ?_
  have heq : (fun q : ℝ × ℝ ↦ weibullLife γ q.1 q.2) ⁻¹' {k} =
      {q : ℝ × ℝ | k ≤ weibullLife γ q.1 q.2} \
        {q : ℝ × ℝ | k + 1 ≤ weibullLife γ q.1 q.2} := by
    ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]; omega
  rw [heq]
  have hge : ∀ m : ℕ, MeasurableSet {q : ℝ × ℝ | m ≤ weibullLife γ q.1 q.2} := by
    intro m
    cases m with
    | zero => simp [MeasurableSet.univ]
    | succ m =>
      have hset : {q : ℝ × ℝ | m + 1 ≤ weibullLife γ q.1 q.2} =
          ({q : ℝ × ℝ | 0 < γ} ∩ {q : ℝ × ℝ | q.1 ∈ Ioo 0 1} ∩
            {q : ℝ × ℝ | q.2 ∈ Ioo 0 1}) ∩
            {q : ℝ × ℝ | q.2 < q.1 ^ (((m + 1 : ℕ) : ℝ) ^ γ)} := by
        ext q
        simp only [Set.mem_ofPred_eq, succ_le_weibullLife_iff, Set.mem_inter_iff, Set.mem_Ioo]
        tauto
      rw [hset]
      have hc : MeasurableSet ({q : ℝ × ℝ | 0 < γ}) := by
        by_cases hγ : 0 < γ <;> simp [hγ]
      exact ((hc.inter (measurableSet_Ioo.preimage measurable_fst)).inter
        (measurableSet_Ioo.preimage measurable_snd)).inter
        (measurableSet_lt measurable_snd (measurable_fst.pow_const _))
  exact (hge k).diff (hge (k + 1))

/-- Conditional tail probability $\mathbb{P}(\Xi \ge k \mid \pi = p) = p^{k^\gamma}$ for
$p \in (0, 1)$, $\gamma > 0$, and $k \in \mathbb{N}$. -/
lemma unitUniform_weibullLife_ge {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    unitUniform {u : ℝ | k ≤ weibullLife γ p u} = ENNReal.ofReal (p ^ ((k : ℝ) ^ γ)) := by
  have hp_le_one : p ^ ((k : ℝ) ^ γ) ≤ 1 :=
    Real.rpow_le_one hp0.le hp1.le (Real.rpow_nonneg (Nat.cast_nonneg k) γ)
  rw [unitUniform_def, Measure.restrict_apply']
  · have hset : {u : ℝ | k ≤ weibullLife γ p u} ∩ Ioo (0 : ℝ) 1 =
        Ioo (0 : ℝ) (p ^ ((k : ℝ) ^ γ)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨hk, hu0, hu1⟩
        exact ⟨hu0, (le_weibullLife_iff hγ hp0 hp1 hu0 hu1 k).mp hk⟩
      · rintro ⟨hu0, hu_lt⟩
        have hu1 : u < 1 := hu_lt.trans_le hp_le_one
        exact ⟨(le_weibullLife_iff hγ hp0 hp1 hu0 hu1 k).mpr hu_lt, hu0, hu1⟩
    rw [hset, Real.volume_Ioo, sub_zero]
  · exact measurableSet_Ioo

/-- Marginal lifetime tail $G(k) := \mathbb{P}(\Xi \ge k) = \int_0^1 u^{k^\gamma} f_\pi(u)\,du$
for $k \in \mathbb{N}$. -/
noncomputable def tailG (f_π : ℝ → ℝ) (γ : ℝ) (k : ℕ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, u ^ ((k : ℝ) ^ γ) * f_π u

/-- Definitional unfolding of `tailG`. -/
lemma tailG_def (f_π : ℝ → ℝ) (γ : ℝ) (k : ℕ) :
    tailG f_π γ k = ∫ u in Ioo (0 : ℝ) 1, u ^ ((k : ℝ) ^ γ) * f_π u := rfl

/-- Extended-index lifetime tail on `WithTop ℕ` with the paper's convention $G(\infty) := 0$. -/
noncomputable def tailGExt (f_π : ℝ → ℝ) (γ : ℝ) : WithTop ℕ → ℝ
  | (k : ℕ) => tailG f_π γ k
  | ⊤ => 0

/-- Evaluation of `tailGExt` on finite indices. -/
@[simp]
lemma tailGExt_coe (f_π : ℝ → ℝ) (γ : ℝ) (k : ℕ) : tailGExt f_π γ (k : WithTop ℕ) = tailG f_π γ k :=
  rfl

/-- Evaluation of `tailGExt` at $\infty$. -/
@[simp]
lemma tailGExt_top (f_π : ℝ → ℝ) (γ : ℝ) : tailGExt f_π γ ⊤ = 0 := rfl

/-- At $k = 0$, $G(0) = 1$ for any probability density $f_\pi$ on $(0, 1)$ when $\gamma > 0$. -/
lemma tailG_zero {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    tailG f_π γ 0 = 1 := by
  rw [tailG_def]
  simp only [Nat.cast_zero, Real.zero_rpow hγ.ne', Real.rpow_zero, one_mul, hf_int]

/-- Boundedness and integrability of $u \mapsto u^c f_\pi(u)$ on $(0, 1)$ for $c \ge 0$. -/
lemma integrableOn_rpow_mul {f_π : ℝ → ℝ} (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun u ↦ u ^ c * f_π u) (Ioo (0 : ℝ) 1) volume := by
  have hf_int_on : IntegrableOn f_π (Ioo (0 : ℝ) 1) volume := integrableOn_of_integral_eq_one hf_int
  refine hf_int_on.norm.mono'
    ((measurable_id.pow_const c).aestronglyMeasurable.mul hf_int_on.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le c)]
  exact mul_le_of_le_one_left (abs_nonneg (f_π u)) (Real.rpow_le_one hu.1.le hu.2.le hc)

/-- $G$ is antitone (nonincreasing) on $\mathbb{N}$ when $f_\pi \ge 0$ on $(0, 1)$ with integral
$1$. -/
lemma tailG_antitone {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    Antitone (tailG f_π γ) := by
  intro j k hjk
  rw [tailG_def, tailG_def]
  refine setIntegral_mono_on
    (integrableOn_rpow_mul hf_int (Real.rpow_nonneg (Nat.cast_nonneg k) γ))
    (integrableOn_rpow_mul hf_int (Real.rpow_nonneg (Nat.cast_nonneg j) γ))
    measurableSet_Ioo fun u hu ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf_nn u hu)
  exact Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le
    (Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hjk) hγ.le)

/-- Nonnegativity $0 \le G(k)$ for all $k \in \mathbb{N}$. -/
lemma tailG_nonneg {f_π : ℝ → ℝ} (γ : ℝ) (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (k : ℕ) :
    0 ≤ tailG f_π γ k := by
  rw [tailG_def]
  exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.1.le _) (hf_nn u hu)

/-- `tailGExt` is antitone on `WithTop ℕ`. -/
lemma tailGExt_antitone {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    Antitone (tailGExt f_π γ) := by
  intro a b hab
  cases b with
  | top =>
    cases a with
    | top => rfl
    | coe k => exact tailG_nonneg γ hf_nn k
  | coe m =>
    cases a with
    | top => exact absurd hab (by simp)
    | coe k => exact tailG_antitone hγ hf_nn hf_int (WithTop.coe_le_coe.mp hab)

/-- Positivity $0 < G(k)$ for every $k \in \mathbb{N}$ under probability density hypotheses. -/
lemma tailG_pos {f_π : ℝ → ℝ} (γ : ℝ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (k : ℕ) : 0 < tailG f_π γ k := by
  refine lt_of_le_of_ne (tailG_nonneg γ hf_nn k) (Ne.symm fun hzero ↦ ?_)
  rw [tailG_def] at hzero
  have hint := integrableOn_rpow_mul hf_int (Real.rpow_nonneg (Nat.cast_nonneg k) γ)
  have hae : (fun u ↦ u ^ ((k : ℝ) ^ γ) * f_π u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint).mp hzero
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (hf_nn u hu)
  have hf_ae : f_π =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
    exact (mul_eq_zero.mp hu).resolve_left (Real.rpow_pos_of_pos hu_mem.1 _).ne'
  have hzero_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 0 := by
    simpa using integral_congr_ae hf_ae
  linarith [hf_int]

/-- Strict inequality $G(1) < 1$ under probability density hypotheses. -/
lemma tailG_one_lt_one {f_π : ℝ → ℝ} (γ : ℝ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    tailG f_π γ 1 < 1 := by
  rw [tailG_def]
  simp only [Nat.cast_one, Real.one_rpow, Real.rpow_one]
  have hf_on : IntegrableOn f_π (Ioo (0 : ℝ) 1) volume := integrableOn_of_integral_eq_one hf_int
  have huf_on : IntegrableOn (fun u ↦ u * f_π u) (Ioo (0 : ℝ) 1) volume := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul hf_int zero_le_one
  have hdiff_nn : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, (f_π u - u * f_π u) := by
    refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
    nlinarith [hf_nn u hu, hu.2]
  have hne : (∫ u in Ioo (0 : ℝ) 1, (f_π u - u * f_π u)) ≠ 0 := by
    intro hz
    have hae : (fun u ↦ f_π u - u * f_π u) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hf_on.sub huf_on)).mp hz
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
        change 0 ≤ f_π u - u * f_π u; nlinarith [hf_nn u hu, hu.2]
    have hf_ae : f_π =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
      have hfactor : (1 - u) * f_π u = 0 := by linarith [show f_π u - u * f_π u = 0 from hu]
      exact (mul_eq_zero.mp hfactor).resolve_left (by linarith [hu_mem.2])
    have hzero_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 0 := by
      simpa using integral_congr_ae hf_ae
    linarith [hf_int]
  have hpos : 0 < ∫ u in Ioo (0 : ℝ) 1, (f_π u - u * f_π u) := lt_of_le_of_ne hdiff_nn (Ne.symm hne)
  rw [integral_sub hf_on huf_on, hf_int] at hpos
  linarith

/-- Marginal lifetime tail under `lifeLaw f_π`: $\mathbb{P}(\Xi \ge k) = G(k)$. -/
lemma lifeLaw_weibullLife_ge {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (k : ℕ) :
    lifeLaw f_π {q : ℝ × ℝ | k ≤ weibullLife γ q.1 q.2} = ENNReal.ofReal (tailG f_π γ k) := by
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | k ≤ weibullLife γ q.1 q.2}
  have hm : MeasurableSet A := (measurable_weibullLife γ) measurableSet_Ici
  have hlint_ae : ∫⁻ p, unitUniform (Prod.mk p ⁻¹' A) ∂(piMeasure f_π) =
      ∫⁻ p, ENNReal.ofReal (p ^ ((k : ℝ) ^ γ)) ∂(piMeasure f_π) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_piMeasure f_π] with p hp
    exact unitUniform_weibullLife_ge hγ hp.1 hp.2 k
  rw [lifeLaw_def, Measure.prod_apply hm, hlint_ae, piMeasure_def, unitUniform_def]
  have hf_ae : AEMeasurable f_π (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrableOn_of_integral_eq_one hf_int).aemeasurable
  have hlint : ∫⁻ p, ENNReal.ofReal (p ^ ((k : ℝ) ^ γ))
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u ↦ ENNReal.ofReal (f_π u)) =
      ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (p ^ ((k : ℝ) ^ γ) * f_π p) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf_ae.ennreal_ofReal
      ((measurable_id'.pow_const _).ennreal_ofReal).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf_nn p hp), mul_comm]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_rpow_mul hf_int (Real.rpow_nonneg (Nat.cast_nonneg k) γ))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun p hp ↦
      mul_nonneg (Real.rpow_nonneg hp.1.le _) (hf_nn p hp)), tailG_def]

/-- Extended-index lifetime tail under `lifeLaw f_π`: $\mathbb{P}(\Xi \ge t) = G(t)$ for
$t \in \mathbb{N} \cup \{\infty\}$. -/
lemma lifeLaw_weibullLife_ge_withTop {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (t : WithTop ℕ) :
    lifeLaw f_π {q : ℝ × ℝ | t ≤ (weibullLife γ q.1 q.2 : WithTop ℕ)} =
      ENNReal.ofReal (tailGExt f_π γ t) := by
  cases t with
  | top =>
    have hset : {q : ℝ × ℝ | ⊤ ≤ (weibullLife γ q.1 q.2 : WithTop ℕ)} = ∅ := by
      ext q; simp
    rw [hset, measure_empty, tailGExt_top, ENNReal.ofReal_zero]
  | coe k =>
    change lifeLaw f_π {q : ℝ × ℝ | (k : WithTop ℕ) ≤ (weibullLife γ q.1 q.2 : WithTop ℕ)} =
      ENNReal.ofReal (tailGExt f_π γ (k : WithTop ℕ))
    have hset : {q : ℝ × ℝ | (k : WithTop ℕ) ≤ (weibullLife γ q.1 q.2 : WithTop ℕ)} =
        {q : ℝ × ℝ | k ≤ weibullLife γ q.1 q.2} := by
      ext q; simp
    rw [hset, tailGExt_coe]
    exact lifeLaw_weibullLife_ge hγ hf_nn hf_int k

/-- Marginal lifetime tail under `particleLaw f_π r`: $\mathbb{P}(\Xi \ge k) = G(k)$. -/
lemma particleLaw_weibullLife_ge {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    particleLaw f_π r {q : ParticleEnv | k ≤ weibullLife γ q.1.1 q.1.2} =
      ENNReal.ofReal (tailG f_π γ k) := by
  have : IsProbabilityMeasure (piMeasure f_π) := isProbabilityMeasure_piMeasure hf_nn hf_int
  have : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  have hset_eq : {q : ParticleEnv | k ≤ weibullLife γ q.1.1 q.1.2} =
      {q : ℝ × ℝ | k ≤ weibullLife γ q.1 q.2} ×ˢ univ := by
    ext q; simp
  rw [hset_eq, particleLaw_eq_prod, Measure.prod_prod, measure_univ, mul_one]
  exact lifeLaw_weibullLife_ge hγ hf_nn hf_int k

/-- Real probability form of `particleLaw_weibullLife_ge`. -/
lemma particleLaw_real_weibullLife_ge {f_π : ℝ → ℝ} {γ r : ℝ} (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    (particleLaw f_π r).real {q : ParticleEnv | k ≤ weibullLife γ q.1.1 q.1.2} =
      tailG f_π γ k := by
  rw [measureReal_def, particleLaw_weibullLife_ge hγ hf_nn hf_int hr0 hr1 k,
    ENNReal.toReal_ofReal (tailG_nonneg γ hf_nn k)]

/-! ### 3. Random Walks, Maximal Displacements, and First Hitting Times -/

/-- Position at step $m$ of the walk started at $x \in \mathbb{Z}$ with step increments
$X : \mathbb{N} \to \mathbb{Z}$. -/
def walkOfSteps (x : ℤ) (X : ℕ → ℤ) (m : ℕ) : ℤ :=
  x + ∑ j ∈ Finset.range m, X j

/-- Definitional unfolding of `walkOfSteps`. -/
lemma walkOfSteps_def (x : ℤ) (X : ℕ → ℤ) (m : ℕ) :
    walkOfSteps x X m = x + ∑ j ∈ Finset.range m, X j := rfl

/-- Initial position of `walkOfSteps`. -/
@[simp]
lemma walkOfSteps_zero (x : ℤ) (X : ℕ → ℤ) : walkOfSteps x X 0 = x := by
  simp [walkOfSteps_def]

/-- Step recurrence of `walkOfSteps`. -/
lemma walkOfSteps_succ (x : ℤ) (X : ℕ → ℤ) (m : ℕ) :
    walkOfSteps x X (m + 1) = walkOfSteps x X m + X m := by
  simp [walkOfSteps_def, Finset.sum_range_succ, add_assoc]

/-- Centered increment representation of `walkOfSteps`. -/
lemma walkOfSteps_sub_start (x : ℤ) (X : ℕ → ℤ) (m : ℕ) :
    walkOfSteps x X m - x = walkOfSteps 0 X m := by
  simp [walkOfSteps_def]

/-- Translation form `walkOfSteps x X m = x + walkOfSteps 0 X m`. -/
lemma walkOfSteps_eq_add (x : ℤ) (X : ℕ → ℤ) (m : ℕ) :
    walkOfSteps x X m = x + walkOfSteps 0 X m := by
  simp [walkOfSteps_def]

/-- Negating step increments negates `walkOfSteps 0`. -/
@[simp]
lemma walkOfSteps_zero_neg (X : ℕ → ℤ) (m : ℕ) :
    walkOfSteps 0 (fun j ↦ -X j) m = -walkOfSteps 0 X m := by
  simp [walkOfSteps_def, Finset.sum_neg_distrib]

/-- Measurability of `walkOfSteps x · m` on `ℕ → ℤ`. -/
lemma measurable_walkOfSteps (x : ℤ) (m : ℕ) :
    Measurable (fun X : ℕ → ℤ ↦ walkOfSteps x X m) := by
  simp_rw [walkOfSteps_def]
  exact measurable_const.add (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

/-- Unit-step pathwise intermediate value theorem to the right: if $n \ge 0$ and
`walkOfSteps 0 X k ≥ n`, there exists $m \le k$ with `walkOfSteps 0 X m = n`. -/
lemma exists_walkOfSteps_eq_nat_of_ge {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1)
    {k n : ℕ} (hk : (n : ℤ) ≤ walkOfSteps 0 X k) :
    ∃ m ≤ k, walkOfSteps 0 X m = (n : ℤ) := by
  induction k with
  | zero =>
    rw [walkOfSteps_zero] at hk
    exact ⟨0, le_rfl, by rw [walkOfSteps_zero]; omega⟩
  | succ k ih =>
    by_cases hk' : (n : ℤ) ≤ walkOfSteps 0 X k
    · obtain ⟨m, hmk, hm⟩ := ih hk'
      exact ⟨m, hmk.trans (Nat.le_succ k), hm⟩
    · rw [walkOfSteps_succ] at hk
      rcases hstep k with h1 | h1
      · exact ⟨k + 1, le_rfl, by rw [walkOfSteps_succ]; omega⟩
      · exact False.elim (by omega)

/-- Unit-step pathwise intermediate value theorem to the left: if `walkOfSteps 0 X k ≤ -n`,
there exists $m \le k$ with `walkOfSteps 0 X m = -n`. -/
lemma exists_walkOfSteps_eq_neg_nat_of_le {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1)
    {k n : ℕ} (hk : walkOfSteps 0 X k ≤ -(n : ℤ)) :
    ∃ m ≤ k, walkOfSteps 0 X m = -(n : ℤ) := by
  have hneg : (n : ℤ) ≤ walkOfSteps 0 (fun j ↦ -X j) k := by
    rw [walkOfSteps_zero_neg]; omega
  have hstep' : ∀ j, (-X j) = 1 ∨ (-X j) = -1 := fun j ↦ by
    rcases hstep j with h | h <;> [right; left] <;> omega
  obtain ⟨m, hmk, hm⟩ := exists_walkOfSteps_eq_nat_of_ge hstep' hneg
  refine ⟨m, hmk, ?_⟩
  rw [walkOfSteps_zero_neg] at hm
  omega

/-- Distance bound $|S_m| \le m$ for nearest-neighbour steps. -/
lemma natAbs_walkOfSteps_le {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (m : ℕ) :
    (walkOfSteps 0 X m).natAbs ≤ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [walkOfSteps_succ]
    rcases hstep k with h1 | h1 <;> rw [h1] <;> omega

/-- One-sided maximal rightward displacement $D^\to := \max_{0 \le k \le \Xi} (S_k - x)$. -/
def dispRight (X : ℕ → ℤ) (life : ℕ) : ℕ :=
  Finset.sup (Finset.range (life + 1)) fun k ↦ (walkOfSteps 0 X k).toNat

/-- Definitional unfolding of `dispRight`. -/
lemma dispRight_def (X : ℕ → ℤ) (life : ℕ) :
    dispRight X life = Finset.sup (Finset.range (life + 1)) fun k ↦ (walkOfSteps 0 X k).toNat :=
  rfl

/-- One-sided maximal leftward displacement $D^\leftarrow := \max_{0 \le k \le \Xi} (x - S_k)$. -/
def dispLeft (X : ℕ → ℤ) (life : ℕ) : ℕ :=
  Finset.sup (Finset.range (life + 1)) fun k ↦ (-walkOfSteps 0 X k).toNat

/-- Definitional unfolding of `dispLeft`. -/
lemma dispLeft_def (X : ℕ → ℤ) (life : ℕ) :
    dispLeft X life = Finset.sup (Finset.range (life + 1)) fun k ↦ (-walkOfSteps 0 X k).toNat :=
  rfl

/-- Negation duality between `dispLeft` and `dispRight`. -/
lemma dispLeft_eq_dispRight_neg (X : ℕ → ℤ) (life : ℕ) :
    dispLeft X life = dispRight (fun j ↦ -X j) life := by
  simp [dispLeft_def, dispRight_def]

/-- Two-sided maximal displacement
$D^* := \max_{0 \le k \le \Xi} |S_k - x| = D^\to \vee D^\leftarrow$. -/
def dispStar (X : ℕ → ℤ) (life : ℕ) : ℕ :=
  max (dispRight X life) (dispLeft X life)

/-- Definitional unfolding of `dispStar`. -/
lemma dispStar_def (X : ℕ → ℤ) (life : ℕ) :
    dispStar X life = max (dispRight X life) (dispLeft X life) := rfl

/-- `dispStar` is unchanged by negating steps. -/
@[simp]
lemma dispStar_neg (X : ℕ → ℤ) (life : ℕ) :
    dispStar (fun j ↦ -X j) life = dispStar X life := by
  have h1 : dispRight (fun j ↦ -X j) life = dispLeft X life :=
    (dispLeft_eq_dispRight_neg X life).symm
  have h2 : dispLeft (fun j ↦ -X j) life = dispRight X life := by
    simp [dispLeft_def, dispRight_def]
  rw [dispStar_def, dispStar_def, h1, h2, max_comm]

/-- `dispStar X life` equals
`Finset.sup (Finset.range (life + 1)) fun k ↦ (walkOfSteps 0 X k).natAbs`. -/
lemma dispStar_eq_sup_natAbs (X : ℕ → ℤ) (life : ℕ) :
    dispStar X life = Finset.sup (Finset.range (life + 1)) fun k ↦ (walkOfSteps 0 X k).natAbs := by
  apply le_antisymm
  · refine max_le ?_ ?_ <;> refine Finset.sup_le fun k hk ↦ ?_
    · have hle : (walkOfSteps 0 X k).toNat ≤ (walkOfSteps 0 X k).natAbs := by omega
      exact hle.trans (Finset.le_sup (f := fun j ↦ (walkOfSteps 0 X j).natAbs) hk)
    · have hle : (-walkOfSteps 0 X k).toNat ≤ (walkOfSteps 0 X k).natAbs := by omega
      exact hle.trans (Finset.le_sup (f := fun j ↦ (walkOfSteps 0 X j).natAbs) hk)
  · refine Finset.sup_le fun k hk ↦ ?_
    have hr : (walkOfSteps 0 X k).toNat ≤ dispRight X life :=
      Finset.le_sup (f := fun j ↦ (walkOfSteps 0 X j).toNat) hk
    have hl : (-walkOfSteps 0 X k).toNat ≤ dispLeft X life :=
      Finset.le_sup (f := fun j ↦ (-walkOfSteps 0 X j).toNat) hk
    rw [dispStar_def, le_max_iff]
    rcases le_or_gt 0 (walkOfSteps 0 X k) with h0 | h0
    · left; omega
    · right; omega

/-- For nearest-neighbour steps, `dispRight X life ≤ life`. -/
lemma dispRight_le_life {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (life : ℕ) :
    dispRight X life ≤ life := by
  refine Finset.sup_le fun k hk ↦ ?_
  have hkle : k ≤ life := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have habs := natAbs_walkOfSteps_le hstep k
  omega

/-- For nearest-neighbour steps, `dispLeft X life ≤ life`. -/
lemma dispLeft_le_life {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (life : ℕ) :
    dispLeft X life ≤ life := by
  have hstep' : ∀ j, -X j = 1 ∨ -X j = -1 := fun j ↦ by
    rcases hstep j with h | h <;> [right; left] <;> omega
  rw [dispLeft_eq_dispRight_neg]
  exact dispRight_le_life hstep' life

/-- For nearest-neighbour steps, `dispStar X life ≤ life`. -/
lemma dispStar_le_life {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (life : ℕ) :
    dispStar X life ≤ life :=
  max_le (dispRight_le_life hstep life) (dispLeft_le_life hstep life)

/-- Characterization of `n ≤ dispRight X life` for $n \ge 1$. -/
lemma le_dispRight_iff {X : ℕ → ℤ} (n life : ℕ) (hn : 1 ≤ n) :
    n ≤ dispRight X life ↔ ∃ k ≤ life, (n : ℤ) ≤ walkOfSteps 0 X k := by
  constructor
  · intro h
    by_contra! hlt
    have hsup : dispRight X life ≤ n - 1 := Finset.sup_le fun k hk ↦ by
      have := hlt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      omega
    omega
  · rintro ⟨k, hk, hge⟩
    refine le_trans (by omega : n ≤ (walkOfSteps 0 X k).toNat) ?_
    exact Finset.le_sup (f := fun j ↦ (walkOfSteps 0 X j).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Characterization of `n ≤ dispLeft X life` for $n \ge 1$. -/
lemma le_dispLeft_iff {X : ℕ → ℤ} (n life : ℕ) (hn : 1 ≤ n) :
    n ≤ dispLeft X life ↔ ∃ k ≤ life, walkOfSteps 0 X k ≤ -(n : ℤ) := by
  rw [dispLeft_eq_dispRight_neg, le_dispRight_iff n life hn]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [walkOfSteps_zero_neg]; omega

/-- Characterization of `n ≤ dispStar X life` for $n \ge 1$. -/
lemma le_dispStar_iff {X : ℕ → ℤ} (n life : ℕ) (hn : 1 ≤ n) :
    n ≤ dispStar X life ↔ ∃ k ≤ life, n ≤ (walkOfSteps 0 X k).natAbs := by
  rw [dispStar_def, le_max_iff, le_dispRight_iff n life hn, le_dispLeft_iff n life hn]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, h⟩
    rcases le_or_gt 0 (walkOfSteps 0 X k) with h0 | h0
    · left; exact ⟨k, hk, by omega⟩
    · right; exact ⟨k, hk, by omega⟩

/-- First hitting time $\tau_n^* := \inf\{m \ge 1 : |S_m| = n\}$ in `WithTop ℕ`
($\inf \varnothing = \top$). -/
noncomputable def hitTimeStar (X : ℕ → ℤ) (n : ℕ) : WithTop ℕ :=
  ⨅ (m : {m : ℕ // 1 ≤ m ∧ (walkOfSteps 0 X m).natAbs = n}), (m.1 : WithTop ℕ)

/-- Definitional unfolding of `hitTimeStar`. -/
lemma hitTimeStar_def (X : ℕ → ℤ) (n : ℕ) :
    hitTimeStar X n =
      ⨅ (m : {m : ℕ // 1 ≤ m ∧ (walkOfSteps 0 X m).natAbs = n}), (m.1 : WithTop ℕ) := rfl

/-- First hitting time $\tau_n^+ := \inf\{m \ge 1 : S_m = n\}$ in `WithTop ℕ`. -/
noncomputable def hitTimePos (X : ℕ → ℤ) (n : ℕ) : WithTop ℕ :=
  ⨅ (m : {m : ℕ // 1 ≤ m ∧ walkOfSteps 0 X m = (n : ℤ)}), (m.1 : WithTop ℕ)

/-- Definitional unfolding of `hitTimePos`. -/
lemma hitTimePos_def (X : ℕ → ℤ) (n : ℕ) :
    hitTimePos X n =
      ⨅ (m : {m : ℕ // 1 ≤ m ∧ walkOfSteps 0 X m = (n : ℤ)}), (m.1 : WithTop ℕ) := rfl

/-- First hitting time $\tau_n^- := \inf\{m \ge 1 : S_m = -n\}$ in `WithTop ℕ`. -/
noncomputable def hitTimeNeg (X : ℕ → ℤ) (n : ℕ) : WithTop ℕ :=
  ⨅ (m : {m : ℕ // 1 ≤ m ∧ walkOfSteps 0 X m = -(n : ℤ)}), (m.1 : WithTop ℕ)

/-- Definitional unfolding of `hitTimeNeg`. -/
lemma hitTimeNeg_def (X : ℕ → ℤ) (n : ℕ) :
    hitTimeNeg X n =
      ⨅ (m : {m : ℕ // 1 ≤ m ∧ walkOfSteps 0 X m = -(n : ℤ)}), (m.1 : WithTop ℕ) := rfl

private lemma hitTime_le_iff_aux (P : ℕ → Prop) {k : ℕ} :
    (⨅ m : {m : ℕ // P m}, (m.1 : WithTop ℕ)) ≤ (k : WithTop ℕ) ↔ ∃ m ≤ k, P m := by
  classical
  constructor
  · intro h
    by_contra! hno
    have hlt : (k : WithTop ℕ) < ⨅ m : {m : ℕ // P m}, (m.1 : WithTop ℕ) := by
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) (le_iInf fun m ↦ ?_)
      have hm : ¬ m.1 ≤ k := fun hmle ↦ hno m.1 hmle m.2
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge hm))
    exact hlt.not_ge h
  · rintro ⟨m, hmk, hm⟩
    exact iInf_le_of_le ⟨m, hm⟩ (WithTop.coe_le_coe.mpr hmk)

/-- Threshold characterization of `hitTimeStar`. -/
lemma hitTimeStar_le_iff {X : ℕ → ℤ} {n k : ℕ} :
    hitTimeStar X n ≤ (k : WithTop ℕ) ↔ ∃ m ≤ k, 1 ≤ m ∧ (walkOfSteps 0 X m).natAbs = n := by
  rw [hitTimeStar_def]
  exact hitTime_le_iff_aux (fun m ↦ 1 ≤ m ∧ (walkOfSteps 0 X m).natAbs = n)

/-- Threshold characterization of `hitTimePos`. -/
lemma hitTimePos_le_iff {X : ℕ → ℤ} {n k : ℕ} :
    hitTimePos X n ≤ (k : WithTop ℕ) ↔ ∃ m ≤ k, 1 ≤ m ∧ walkOfSteps 0 X m = (n : ℤ) := by
  rw [hitTimePos_def]
  exact hitTime_le_iff_aux (fun m ↦ 1 ≤ m ∧ walkOfSteps 0 X m = (n : ℤ))

/-- Threshold characterization of `hitTimeNeg`. -/
lemma hitTimeNeg_le_iff {X : ℕ → ℤ} {n k : ℕ} :
    hitTimeNeg X n ≤ (k : WithTop ℕ) ↔ ∃ m ≤ k, 1 ≤ m ∧ walkOfSteps 0 X m = -(n : ℤ) := by
  rw [hitTimeNeg_def]
  exact hitTime_le_iff_aux (fun m ↦ 1 ≤ m ∧ walkOfSteps 0 X m = -(n : ℤ))

/-- Negation duality between `hitTimeNeg` and `hitTimePos`. -/
lemma hitTimeNeg_eq_hitTimePos_neg (X : ℕ → ℤ) (n : ℕ) :
    hitTimeNeg X n = hitTimePos (fun j ↦ -X j) n := by
  rw [hitTimeNeg_def, hitTimePos_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  · have hm := m.2.2; rw [walkOfSteps_zero_neg] at hm; omega
  · have hm := m.2.2; rw [walkOfSteps_zero_neg]; omega

/-- Negating step increments leaves `hitTimeStar` unchanged. -/
@[simp]
lemma hitTimeStar_neg (X : ℕ → ℤ) (n : ℕ) :
    hitTimeStar (fun j ↦ -X j) n = hitTimeStar X n := by
  rw [hitTimeStar_def, hitTimeStar_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  · have hm := m.2.2; rw [walkOfSteps_zero_neg]; simpa using hm
  · have hm := m.2.2; rw [walkOfSteps_zero_neg] at hm; simpa using hm

/-- Two-sided hitting time is bounded by rightward hitting time:
`hitTimeStar X n ≤ hitTimePos X n`. -/
lemma hitTimeStar_le_hitTimePos (X : ℕ → ℤ) (n : ℕ) :
    hitTimeStar X n ≤ hitTimePos X n := by
  rw [hitTimeStar_def, hitTimePos_def]
  refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  rw [m.2.2]; exact Int.natAbs_natCast n

/-- Two-sided hitting time is bounded by leftward hitting time:
`hitTimeStar X n ≤ hitTimeNeg X n`. -/
lemma hitTimeStar_le_hitTimeNeg (X : ℕ → ℤ) (n : ℕ) :
    hitTimeStar X n ≤ hitTimeNeg X n := by
  rw [hitTimeStar_def, hitTimeNeg_def]
  refine le_iInf fun m ↦ iInf_le_of_le ⟨m.1, m.2.1, ?_⟩ le_rfl
  rw [m.2.2]; simp

/-- Lower bound `n ≤ hitTimeStar X n` for nearest-neighbour steps. -/
lemma le_hitTimeStar {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (n : ℕ) :
    (n : WithTop ℕ) ≤ hitTimeStar X n := by
  rw [hitTimeStar_def]
  refine le_iInf fun m ↦ Nat.cast_le.mpr ?_
  exact le_of_eq_of_le m.2.2.symm (natAbs_walkOfSteps_le hstep m.1)

/-- Lower bound `n ≤ hitTimePos X n` for nearest-neighbour steps. -/
lemma le_hitTimePos {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (n : ℕ) :
    (n : WithTop ℕ) ≤ hitTimePos X n :=
  (le_hitTimeStar hstep n).trans (hitTimeStar_le_hitTimePos X n)

/-- Lower bound `n ≤ hitTimeNeg X n` for nearest-neighbour steps. -/
lemma le_hitTimeNeg {X : ℕ → ℤ} (hstep : ∀ j, X j = 1 ∨ X j = -1) (n : ℕ) :
    (n : WithTop ℕ) ≤ hitTimeNeg X n :=
  (le_hitTimeStar hstep n).trans (hitTimeStar_le_hitTimeNeg X n)

/-- Measurability criterion for maps into `WithTop ℕ` via sublevel sets
`{ω | f ω ≤ (r : WithTop ℕ)}`. -/
lemma measurable_withTopNat {Ω : Type*} [MeasurableSpace Ω] {f : Ω → WithTop ℕ}
    (hf : ∀ r : ℕ, MeasurableSet {ω | f ω ≤ (r : WithTop ℕ)}) : Measurable f := by
  refine measurable_to_countable' fun t ↦ ?_
  cases t with
  | top =>
    have heq : f ⁻¹' {⊤} = (⋃ k : ℕ, {ω | f ω ≤ (k : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq]
      cases h : f ω with
      | top => simp
      | coe m =>
        simp only [ENat.some_eq_natCast, WithTop.natCast_ne_top, Nat.cast_le, not_exists, not_le,
          false_iff, not_forall, not_lt]
        exact ⟨m, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion hf).compl
  | coe k =>
    change MeasurableSet (f ⁻¹' {(k : WithTop ℕ)})
    have heq : f ⁻¹' {(k : WithTop ℕ)} =
        {ω | f ω ≤ (k : WithTop ℕ)} \ ⋃ j ∈ Finset.range k, {ω | f ω ≤ (j : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_range, not_exists]
      constructor
      · intro h; rw [h]; refine ⟨le_rfl, fun j hj hle ↦ ?_⟩
        norm_cast at hle; omega
      · rintro ⟨hle, hnot⟩
        cases hs : f ω with
        | top => rw [hs] at hle; exact absurd hle (by simp)
        | coe m =>
          have hmk : m ≤ k := by rw [hs] at hle; simpa using hle
          rcases eq_or_lt_of_le hmk with rfl | hlt
          · rfl
          · exact False.elim (hnot m hlt (hs ▸ le_rfl))
    rw [heq]
    exact (hf k).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hf j)

/-- Measurability of `hitTimeStar · n`. -/
lemma measurable_hitTimeStar (n : ℕ) : Measurable (fun X : ℕ → ℤ ↦ hitTimeStar X n) := by
  refine measurable_withTopNat fun r ↦ ?_
  simp_rw [hitTimeStar_le_iff]
  have hset : {X : ℕ → ℤ | ∃ m ≤ r, 1 ≤ m ∧ (walkOfSteps 0 X m).natAbs = n} =
      ⋃ m ∈ Finset.Icc 1 r, {X : ℕ → ℤ | (walkOfSteps 0 X m).natAbs = n} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨m, hm1, hm2, hm3⟩ ↦ ⟨m, ⟨hm2, hm1⟩, hm3⟩,
      fun ⟨m, ⟨hm2, hm1⟩, hm3⟩ ↦ ⟨m, hm1, hm2, hm3⟩⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    ((measurable_from_top : Measurable Int.natAbs).comp (measurable_walkOfSteps 0 m))
      (MeasurableSet.singleton n)

/-- Measurability of `hitTimePos · n`. -/
lemma measurable_hitTimePos (n : ℕ) : Measurable (fun X : ℕ → ℤ ↦ hitTimePos X n) := by
  refine measurable_withTopNat fun r ↦ ?_
  simp_rw [hitTimePos_le_iff]
  have hset : {X : ℕ → ℤ | ∃ m ≤ r, 1 ≤ m ∧ walkOfSteps 0 X m = (n : ℤ)} =
      ⋃ m ∈ Finset.Icc 1 r, {X : ℕ → ℤ | walkOfSteps 0 X m = (n : ℤ)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨m, hm1, hm2, hm3⟩ ↦ ⟨m, ⟨hm2, hm1⟩, hm3⟩,
      fun ⟨m, ⟨hm2, hm1⟩, hm3⟩ ↦ ⟨m, hm1, hm2, hm3⟩⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    (measurable_walkOfSteps 0 m) (MeasurableSet.singleton (n : ℤ))

/-- Measurability of `hitTimeNeg · n`. -/
lemma measurable_hitTimeNeg (n : ℕ) : Measurable (fun X : ℕ → ℤ ↦ hitTimeNeg X n) := by
  have heq : (fun X : ℕ → ℤ ↦ hitTimeNeg X n) = fun X ↦ hitTimePos (fun j ↦ -X j) n :=
    funext fun X ↦ hitTimeNeg_eq_hitTimePos_neg X n
  rw [heq]
  exact (measurable_hitTimePos n).comp (Measurable.of_eval fun j ↦ (measurable_pi_apply j).neg)

/-- Measurability of `dispRight · l`. -/
lemma measurable_dispRight (l : ℕ) : Measurable (fun X : ℕ → ℤ ↦ dispRight X l) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hge : ∀ n : ℕ, MeasurableSet {X : ℕ → ℤ | n ≤ dispRight X l} := by
    intro n
    cases n with
    | zero => simp [MeasurableSet.univ]
    | succ n =>
      simp_rw [le_dispRight_iff (n + 1) l (Nat.succ_pos n)]
      have heq : {X : ℕ → ℤ | ∃ k ≤ l, ((n + 1 : ℕ) : ℤ) ≤ walkOfSteps 0 X k} =
          ⋃ k ∈ Finset.range (l + 1),
            {X : ℕ → ℤ | ((n + 1 : ℕ) : ℤ) ≤ walkOfSteps 0 X k} := by
        ext X; simp
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        (measurable_walkOfSteps 0 k) measurableSet_Ici
  have heq : (fun X : ℕ → ℤ ↦ dispRight X l) ⁻¹' {m} =
      {X : ℕ → ℤ | m ≤ dispRight X l} \ {X : ℕ → ℤ | m + 1 ≤ dispRight X l} := by
    ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]; omega
  rw [heq]
  exact (hge m).diff (hge (m + 1))

/-- Measurability of `dispLeft · l`. -/
lemma measurable_dispLeft (l : ℕ) : Measurable (fun X : ℕ → ℤ ↦ dispLeft X l) := by
  simp_rw [dispLeft_eq_dispRight_neg]
  exact (measurable_dispRight l).comp (Measurable.of_eval fun j ↦ (measurable_pi_apply j).neg)

/-- Measurability of `dispStar · l`. -/
lemma measurable_dispStar (l : ℕ) : Measurable (fun X : ℕ → ℤ ↦ dispStar X l) := by
  simp_rw [dispStar_def]
  exact (measurable_dispRight l).max (measurable_dispLeft l)

/-- Joint measurability on `ParticleEnv` of `(q ↦ dispRight q.2 (weibullLife γ q.1.1 q.1.2))`. -/
lemma measurable_particleEnv_dispRight (γ : ℝ) :
    Measurable (fun q : ParticleEnv ↦ dispRight q.2 (weibullLife γ q.1.1 q.1.2)) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hdecomp : (fun q : ParticleEnv ↦ dispRight q.2 (weibullLife γ q.1.1 q.1.2)) ⁻¹' {k} =
      ⋃ l : ℕ, {q : ParticleEnv | weibullLife γ q.1.1 q.1.2 = l} ∩
        {q : ParticleEnv | dispRight q.2 l = k} := by
    ext q; simp
  rw [hdecomp]
  exact MeasurableSet.iUnion fun l ↦
    (((measurable_weibullLife γ).comp measurable_fst) (MeasurableSet.singleton l)).inter
      (((measurable_dispRight l).comp measurable_snd) (MeasurableSet.singleton k))

/-- Joint measurability on `ParticleEnv` of `(q ↦ dispLeft q.2 (weibullLife γ q.1.1 q.1.2))`. -/
lemma measurable_particleEnv_dispLeft (γ : ℝ) :
    Measurable (fun q : ParticleEnv ↦ dispLeft q.2 (weibullLife γ q.1.1 q.1.2)) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hdecomp : (fun q : ParticleEnv ↦ dispLeft q.2 (weibullLife γ q.1.1 q.1.2)) ⁻¹' {k} =
      ⋃ l : ℕ, {q : ParticleEnv | weibullLife γ q.1.1 q.1.2 = l} ∩
        {q : ParticleEnv | dispLeft q.2 l = k} := by
    ext q; simp
  rw [hdecomp]
  exact MeasurableSet.iUnion fun l ↦
    (((measurable_weibullLife γ).comp measurable_fst) (MeasurableSet.singleton l)).inter
      (((measurable_dispLeft l).comp measurable_snd) (MeasurableSet.singleton k))

/-- Joint measurability on `ParticleEnv` of `(q ↦ dispStar q.2 (weibullLife γ q.1.1 q.1.2))`. -/
lemma measurable_particleEnv_dispStar (γ : ℝ) :
    Measurable (fun q : ParticleEnv ↦ dispStar q.2 (weibullLife γ q.1.1 q.1.2)) := by
  simp_rw [dispStar_def]
  exact (measurable_particleEnv_dispRight γ).max (measurable_particleEnv_dispLeft γ)

/-- Single-particle two-sided displacement tail probability $\mathbb{P}(D^* \ge n)$. -/
noncomputable def probDispStar (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  particleLaw f_π r {q : ParticleEnv | n ≤ dispStar q.2 (weibullLife γ q.1.1 q.1.2)}

/-- Definitional unfolding of `probDispStar`. -/
lemma probDispStar_def (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) :
    probDispStar f_π γ r n =
      particleLaw f_π r {q : ParticleEnv | n ≤ dispStar q.2 (weibullLife γ q.1.1 q.1.2)} := rfl

/-- Single-particle rightward displacement tail probability $\mathbb{P}(D^\to \ge n)$. -/
noncomputable def probDispRight (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  particleLaw f_π r {q : ParticleEnv | n ≤ dispRight q.2 (weibullLife γ q.1.1 q.1.2)}

/-- Definitional unfolding of `probDispRight`. -/
lemma probDispRight_def (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) :
    probDispRight f_π γ r n =
      particleLaw f_π r {q : ParticleEnv | n ≤ dispRight q.2 (weibullLife γ q.1.1 q.1.2)} := rfl

/-- Single-particle leftward displacement tail probability $\mathbb{P}(D^\leftarrow \ge n)$. -/
noncomputable def probDispLeft (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  particleLaw f_π r {q : ParticleEnv | n ≤ dispLeft q.2 (weibullLife γ q.1.1 q.1.2)}

/-- Definitional unfolding of `probDispLeft`. -/
lemma probDispLeft_def (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) :
    probDispLeft f_π γ r n =
      particleLaw f_π r {q : ParticleEnv | n ≤ dispLeft q.2 (weibullLife γ q.1.1 q.1.2)} := rfl

/-- Measurability of `{q | n ≤ dispStar ...}` in `ParticleEnv`. -/
lemma measurableSet_particleDispStar_ge (γ : ℝ) (n : ℕ) :
    MeasurableSet {q : ParticleEnv | n ≤ dispStar q.2 (weibullLife γ q.1.1 q.1.2)} :=
  (measurable_particleEnv_dispStar γ) measurableSet_Ici

/-- Measurability of `{q | n ≤ dispRight ...}` in `ParticleEnv`. -/
lemma measurableSet_particleDispRight_ge (γ : ℝ) (n : ℕ) :
    MeasurableSet {q : ParticleEnv | n ≤ dispRight q.2 (weibullLife γ q.1.1 q.1.2)} :=
  (measurable_particleEnv_dispRight γ) measurableSet_Ici

/-- Measurability of `{q | n ≤ dispLeft ...}` in `ParticleEnv`. -/
lemma measurableSet_particleDispLeft_ge (γ : ℝ) (n : ℕ) :
    MeasurableSet {q : ParticleEnv | n ≤ dispLeft q.2 (weibullLife γ q.1.1 q.1.2)} :=
  (measurable_particleEnv_dispLeft γ) measurableSet_Ici

/-- `probDispStar f_π γ r n` is finite (in fact $\le 1$) for a probability law. -/
lemma probDispStar_ne_top {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispStar f_π γ r n ≠ ⊤ := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  rw [probDispStar_def]; exact measure_ne_top _ _

/-- `probDispRight f_π γ r n` is finite (in fact $\le 1$) for a probability law. -/
lemma probDispRight_ne_top {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispRight f_π γ r n ≠ ⊤ := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  rw [probDispRight_def]; exact measure_ne_top _ _

/-- `probDispLeft f_π γ r n` is finite (in fact $\le 1$) for a probability law. -/
lemma probDispLeft_ne_top {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispLeft f_π γ r n ≠ ⊤ := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  rw [probDispLeft_def]; exact measure_ne_top _ _

/-- Leftward displacement tail at drift $r$ equals rightward displacement tail at drift $1 - r$. -/
lemma probDispLeft_eq_probDispRight {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispLeft f_π γ r n = probDispRight f_π γ (1 - r) n := by
  have : IsProbabilityMeasure (lifeLaw f_π) := isProbabilityMeasure_lifeLaw hf_nn hf_int
  have : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  have : IsProbabilityMeasure (walkLaw (1 - r)) :=
    isProbabilityMeasure_walkLaw (sub_nonneg.mpr hr1) (by linarith)
  have hmp := (MeasurePreserving.id (lifeLaw f_π)).prod (measurePreserving_neg_walkLaw hr0 hr1)
  rw [probDispLeft_def, probDispRight_def, particleLaw_eq_prod, particleLaw_eq_prod, ← hmp.map_eq,
    Measure.map_apply hmp.measurable (measurableSet_particleDispRight_ge γ n)]
  congr 1; ext q; simp [dispLeft_eq_dispRight_neg]

end Papers.arxiv_2606_11068
