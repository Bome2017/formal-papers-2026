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

public import Papers.arxiv_2606_11068.Defs

/-!
# Frog Model Activation Times, Reflection Symmetry, and Survival Events

This module defines configuration accessors, site activation times $T(y)$, survival and extinction
events, confinement and directional-survival lemmas, and spatial-walk reflection symmetry on the
canonical frog-model probability space.

## Main declarations

- `Papers.«arxiv-2606.11068».initCount`,
  `Papers.«arxiv-2606.11068».particleLife`,
  `Papers.«arxiv-2606.11068».particleWalk`,
  `Papers.«arxiv-2606.11068».particleDispRight`,
  `Papers.«arxiv-2606.11068».particleDispLeft`,
  `Papers.«arxiv-2606.11068».particleDispStar`: site and particle observables.
- `Papers.«arxiv-2606.11068».siteStepDelay`,
  `Papers.«arxiv-2606.11068».minChainTime`,
  `Papers.«arxiv-2606.11068».actTime`: activation-time chain construction $T(y)$.
- `Papers.«arxiv-2606.11068».frogSurvives`,
  `Papers.«arxiv-2606.11068».frogSurvivesRight`,
  `Papers.«arxiv-2606.11068».frogSurvivesLeft`,
  `Papers.«arxiv-2606.11068».frogDiesOut`: frog-model survival and extinction events.
- `Papers.«arxiv-2606.11068».frogDiesOut_of_confined`,
  `Papers.«arxiv-2606.11068».frogSurvives_iff_right_or_left`,
  `Papers.«arxiv-2606.11068».measurePreserving_reflectConfig`: confinement extinction,
  directional survival characterization, and left-right spatial reflection symmetry.

## Source correspondence

Corresponds to Section `\ref{sec:model}` of `drift_frog.tex` (`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Site and Particle Configuration Accessors -/

/-- Initial number of particles $\eta_x$ at site $x \in \mathbb{Z}$. -/
def initCount (ω : ℤ → SiteEnv) (x : ℤ) : ℕ := (ω x).1

/-- Definitional unfolding of `initCount`. -/
lemma initCount_def (ω : ℤ → SiteEnv) (x : ℤ) : initCount ω x = (ω x).1 := rfl

/-- Random survival parameter $\pi_{x, i}$ of particle $(x, i)$. -/
def particleParam (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) : ℝ := ((ω x).2 i).1.1

/-- Definitional unfolding of `particleParam`. -/
lemma particleParam_def (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) :
    particleParam ω x i = ((ω x).2 i).1.1 := rfl

/-- Discrete Weibull lifetime $\Xi_{x, i}$ of particle $(x, i)$. -/
noncomputable def particleLife (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) : ℕ :=
  weibullLife γ ((ω x).2 i).1.1 ((ω x).2 i).1.2

/-- Definitional unfolding of `particleLife`. -/
lemma particleLife_def (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) :
    particleLife γ ω x i = weibullLife γ ((ω x).2 i).1.1 ((ω x).2 i).1.2 := rfl

/-- Position $S_m^{x, i}$ of particle $(x, i)$ after $m$ steps. -/
def particleWalk (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) (m : ℕ) : ℤ :=
  walkOfSteps x ((ω x).2 i).2 m

/-- Definitional unfolding of `particleWalk`. -/
lemma particleWalk_def (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) (m : ℕ) :
    particleWalk ω x i m = walkOfSteps x ((ω x).2 i).2 m := rfl

/-- Rightward maximal displacement $D_{x,i}^\to$ of particle $(x, i)$. -/
noncomputable def particleDispRight (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) : ℕ :=
  dispRight ((ω x).2 i).2 (particleLife γ ω x i)

/-- Definitional unfolding of `particleDispRight`. -/
lemma particleDispRight_def (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) :
    particleDispRight γ ω x i = dispRight ((ω x).2 i).2 (particleLife γ ω x i) := rfl

/-- Leftward maximal displacement $D_{x,i}^\leftarrow$ of particle $(x, i)$. -/
noncomputable def particleDispLeft (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) : ℕ :=
  dispLeft ((ω x).2 i).2 (particleLife γ ω x i)

/-- Definitional unfolding of `particleDispLeft`. -/
lemma particleDispLeft_def (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) :
    particleDispLeft γ ω x i = dispLeft ((ω x).2 i).2 (particleLife γ ω x i) := rfl

/-- Two-sided maximal displacement $D_{x,i}^*$ of particle $(x, i)$. -/
noncomputable def particleDispStar (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) : ℕ :=
  dispStar ((ω x).2 i).2 (particleLife γ ω x i)

/-- Definitional unfolding of `particleDispStar`. -/
lemma particleDispStar_def (γ : ℝ) (ω : ℤ → SiteEnv) (x : ℤ) (i : ℕ) :
    particleDispStar γ ω x i = dispStar ((ω x).2 i).2 (particleLife γ ω x i) := rfl

/-- Measurability of `initCount · x`. -/
lemma measurable_initCount (x : ℤ) : Measurable (fun ω : ℤ → SiteEnv ↦ initCount ω x) := by
  simp_rw [initCount_def]
  exact measurable_fst.comp (measurable_pi_apply x)

/-- Measurability of the `(x, i)`-th particle environment `(ω ↦ (ω x).2 i)`. -/
lemma measurable_particleEnv (x : ℤ) (i : ℕ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ (ω x).2 i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply x))

/-- Measurability of `particleLife γ · x i`. -/
lemma measurable_particleLife (γ : ℝ) (x : ℤ) (i : ℕ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ particleLife γ ω x i) := by
  simp_rw [particleLife_def]
  exact (measurable_weibullLife γ).comp (measurable_fst.comp (measurable_particleEnv x i))

/-- Measurability of `particleDispRight γ · x i`. -/
lemma measurable_particleDispRight (γ : ℝ) (x : ℤ) (i : ℕ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ particleDispRight γ ω x i) := by
  simp_rw [particleDispRight_def, particleLife_def]
  exact (measurable_particleEnv_dispRight γ).comp (measurable_particleEnv x i)

/-- Measurability of `particleDispLeft γ · x i`. -/
lemma measurable_particleDispLeft (γ : ℝ) (x : ℤ) (i : ℕ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ particleDispLeft γ ω x i) := by
  simp_rw [particleDispLeft_def, particleLife_def]
  exact (measurable_particleEnv_dispLeft γ).comp (measurable_particleEnv x i)

/-- Measurability of `particleDispStar γ · x i`. -/
lemma measurable_particleDispStar (γ : ℝ) (x : ℤ) (i : ℕ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ particleDispStar γ ω x i) := by
  simp_rw [particleDispStar_def, particleLife_def]
  exact (measurable_particleEnv_dispStar γ).comp (measurable_particleEnv x i)

/-! ### 2. Marginals and Spatial Reflection under `frogMeasure` -/

/-- Under `frogMeasure μ_η f_π r`, each particle environment `(ω ↦ (ω x).2 i)` has law
`particleLaw f_π r`. -/
lemma measurePreserving_particleEnv {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℤ) (i : ℕ) :
    MeasurePreserving (fun ω : ℤ → SiteEnv ↦ (ω x).2 i)
      (frogMeasure μ_η f_π r) (particleLaw f_π r) := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  have h1 : MeasurePreserving (fun ω : ℤ → SiteEnv ↦ ω x)
      (frogMeasure μ_η f_π r) (siteLaw μ_η f_π r) := by
    rw [frogMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℤ ↦ siteLaw μ_η f_π r) x
  have h2 : MeasurePreserving (Prod.snd : SiteEnv → ℕ → ParticleEnv)
      (siteLaw μ_η f_π r) (Measure.infinitePi fun _ : ℕ ↦ particleLaw f_π r) := by
    rw [siteLaw_def]
    exact measurePreserving_snd
  have h3 : MeasurePreserving (fun p : ℕ → ParticleEnv ↦ p i)
      (Measure.infinitePi fun _ : ℕ ↦ particleLaw f_π r) (particleLaw f_π r) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ particleLaw f_π r) i
  exact (h3.comp h2).comp h1

/-- Marginal law equality for `particleDispStar`:
$\mathbb{P}_{\mathrm{frog}}(D_{x, i}^* \ge n) = \mathbb{P}(D^* \ge n)$. -/
lemma frogMeasure_particleDispStar_eq {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℤ) (i n : ℕ) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | n ≤ particleDispStar γ ω x i} =
      probDispStar f_π γ r n := by
  have hmp := measurePreserving_particleEnv (μ_η := μ_η) hf_nn hf_int hr0 hr1 x i
  rw [probDispStar_def, ← hmp.map_eq,
    Measure.map_apply hmp.measurable (measurableSet_particleDispStar_ge γ n)]
  rfl

/-- Marginal law equality for `particleDispRight`. -/
lemma frogMeasure_particleDispRight_eq {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℤ) (i n : ℕ) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | n ≤ particleDispRight γ ω x i} =
      probDispRight f_π γ r n := by
  have hmp := measurePreserving_particleEnv (μ_η := μ_η) hf_nn hf_int hr0 hr1 x i
  rw [probDispRight_def, ← hmp.map_eq,
    Measure.map_apply hmp.measurable (measurableSet_particleDispRight_ge γ n)]
  rfl

/-- Marginal law equality for `particleDispLeft`. -/
lemma frogMeasure_particleDispLeft_eq {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℤ) (i n : ℕ) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | n ≤ particleDispLeft γ ω x i} =
      probDispLeft f_π γ r n := by
  have hmp := measurePreserving_particleEnv (μ_η := μ_η) hf_nn hf_int hr0 hr1 x i
  rw [probDispLeft_def, ← hmp.map_eq,
    Measure.map_apply hmp.measurable (measurableSet_particleDispLeft_ge γ n)]
  rfl

/-- Almost surely under `frogMeasure μ_η f_π r`, all particles take nearest-neighbour steps
$\pm 1$. -/
lemma ae_step_frogMeasure {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ᵐ ω ∂(frogMeasure μ_η f_π r), ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1 := by
  have : IsProbabilityMeasure (lifeLaw f_π) := isProbabilityMeasure_lifeLaw hf_nn hf_int
  have : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  rw [ae_all_iff]; intro x
  rw [ae_all_iff]; intro i
  have hmp_part := measurePreserving_particleEnv (μ_η := μ_η) hf_nn hf_int hr0 hr1 x i
  have hmp_walk : MeasurePreserving (Prod.snd : ParticleEnv → ℕ → ℤ)
      (particleLaw f_π r) (walkLaw r) := by
    rw [particleLaw_eq_prod]
    exact measurePreserving_snd
  exact (hmp_walk.comp hmp_part).quasiMeasurePreserving.ae (ae_step_walkLaw hr0 hr1)

/-- Negating the walk increments inside one particle environment. -/
def negParticleEnv (q : ParticleEnv) : ParticleEnv := (q.1, fun j ↦ -q.2 j)

/-- Definitional unfolding of `negParticleEnv`. -/
lemma negParticleEnv_def (q : ParticleEnv) : negParticleEnv q = (q.1, fun j ↦ -q.2 j) := rfl

/-- Measurability of `negParticleEnv`. -/
lemma measurable_negParticleEnv : Measurable negParticleEnv := by
  rw [show negParticleEnv = fun q : ParticleEnv ↦ (q.1, fun j ↦ -q.2 j) from
    funext negParticleEnv_def]
  exact measurable_fst.prodMk
    (Measurable.of_eval fun j ↦ ((measurable_pi_apply j).comp measurable_snd).neg)

/-- `negParticleEnv` maps `particleLaw f_π r` to `particleLaw f_π (1 - r)`. -/
lemma measurePreserving_negParticleEnv {f_π : ℝ → ℝ} {r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MeasurePreserving negParticleEnv (particleLaw f_π r) (particleLaw f_π (1 - r)) := by
  have : IsProbabilityMeasure (lifeLaw f_π) := isProbabilityMeasure_lifeLaw hf_nn hf_int
  have : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  have : IsProbabilityMeasure (walkLaw (1 - r)) :=
    isProbabilityMeasure_walkLaw (sub_nonneg.mpr hr1) (by linarith)
  rw [particleLaw_eq_prod, particleLaw_eq_prod]
  exact (MeasurePreserving.id (lifeLaw f_π)).prod (measurePreserving_neg_walkLaw hr0 hr1)

/-- Spatial and increment reflection of a full frog-model configuration `ω`. -/
def reflectConfig (ω : ℤ → SiteEnv) : ℤ → SiteEnv :=
  fun x ↦ ((ω (-x)).1, fun i ↦ negParticleEnv ((ω (-x)).2 i))

/-- Definitional unfolding of `reflectConfig`. -/
lemma reflectConfig_def (ω : ℤ → SiteEnv) :
    reflectConfig ω = fun x ↦ ((ω (-x)).1, fun i ↦ negParticleEnv ((ω (-x)).2 i)) := rfl

/-- `reflectConfig` is an involution. -/
@[simp]
lemma reflectConfig_involutive (ω : ℤ → SiteEnv) : reflectConfig (reflectConfig ω) = ω := by
  ext x <;> simp [reflectConfig_def, negParticleEnv_def]

/-- Measurability of `reflectConfig`. -/
lemma measurable_reflectConfig : Measurable reflectConfig := by
  rw [show reflectConfig = fun ω (x : ℤ) ↦ ((ω (-x)).1, fun i ↦ negParticleEnv ((ω (-x)).2 i))
    from funext reflectConfig_def]
  refine Measurable.of_eval fun x ↦ ?_
  refine (measurable_fst.comp (measurable_pi_apply (-x))).prodMk ?_
  exact Measurable.of_eval fun i ↦
    measurable_negParticleEnv.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_pi_apply (-x))))

/-- `reflectConfig` maps `frogMeasure μ_η f_π r` to `frogMeasure μ_η f_π (1 - r)`. -/
lemma measurePreserving_reflectConfig {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MeasurePreserving reflectConfig
      (frogMeasure μ_η f_π r) (frogMeasure μ_η f_π (1 - r)) where
  measurable := measurable_reflectConfig
  map_eq := by
    have : IsProbabilityMeasure (particleLaw f_π r) :=
      isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
    have : IsProbabilityMeasure (particleLaw f_π (1 - r)) :=
      isProbabilityMeasure_particleLaw hf_nn hf_int (sub_nonneg.mpr hr1) (by linarith)
    have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
      isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
    have : IsProbabilityMeasure (siteLaw μ_η f_π (1 - r)) :=
      isProbabilityMeasure_siteLaw hf_nn hf_int (sub_nonneg.mpr hr1) (by linarith)
    let negSite : SiteEnv → SiteEnv := Prod.map id (fun p i ↦ negParticleEnv (p i))
    have hsite_mp : MeasurePreserving negSite (siteLaw μ_η f_π r) (siteLaw μ_η f_π (1 - r)) := by
      rw [siteLaw_def, siteLaw_def]
      refine (MeasurePreserving.id μ_η).prod
        ⟨Measurable.of_eval fun i ↦ measurable_negParticleEnv.comp (measurable_pi_apply i), ?_⟩
      rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_negParticleEnv)]
      exact congrArg Measure.infinitePi (funext fun _ ↦
        (measurePreserving_negParticleEnv hf_nn hf_int hr0 hr1).map_eq)
    let perm : (ℤ → SiteEnv) → (ℤ → SiteEnv) := fun ω x ↦ ω (-x)
    have hperm_mp : MeasurePreserving perm (frogMeasure μ_η f_π r) (frogMeasure μ_η f_π r) := by
      refine ⟨Measurable.of_eval fun x ↦ measurable_pi_apply (-x), ?_⟩
      rw [frogMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj neg_injective
    let mapNeg : (ℤ → SiteEnv) → (ℤ → SiteEnv) := fun ω x ↦ negSite (ω x)
    have hmapNeg_mp : MeasurePreserving mapNeg (frogMeasure μ_η f_π r)
        (frogMeasure μ_η f_π (1 - r)) := by
      refine ⟨Measurable.of_eval fun x ↦ hsite_mp.measurable.comp (measurable_pi_apply x), ?_⟩
      rw [frogMeasure_def, frogMeasure_def,
        Measure.infinitePi_map_pi _ (fun _ ↦ hsite_mp.measurable)]
      exact congrArg Measure.infinitePi (funext fun _ ↦ hsite_mp.map_eq)
    have hcomp : reflectConfig = mapNeg ∘ perm := by
      ext ω x <;> simp [reflectConfig_def, negSite, perm, mapNeg]
    rw [hcomp]
    exact (hmapNeg_mp.comp hperm_mp).map_eq

/-! ### 3. Activation Times, Confinement, and Survival Events -/

/-- Shortest step delay for a single particle initially at $x$ to visit $y$ before dying. -/
noncomputable def siteStepDelay (γ : ℝ) (ω : ℤ → SiteEnv) (x y : ℤ) : WithTop ℕ :=
  ⨅ (p : {p : ℕ × ℕ //
      p.1 < initCount ω x ∧ p.2 ≤ particleLife γ ω x p.1 ∧ particleWalk ω x p.1 p.2 = y}),
    (p.1.2 : WithTop ℕ)

/-- Definitional unfolding of `siteStepDelay`. -/
lemma siteStepDelay_def (γ : ℝ) (ω : ℤ → SiteEnv) (x y : ℤ) :
    siteStepDelay γ ω x y = ⨅ (p : {p : ℕ × ℕ //
      p.1 < initCount ω x ∧ p.2 ≤ particleLife γ ω x p.1 ∧ particleWalk ω x p.1 p.2 = y}),
      (p.1.2 : WithTop ℕ) := rfl

/-- Minimum activation time of site $y$ along particle chains of length at most $n$ starting from
the origin $0$. -/
noncomputable def minChainTime (γ : ℝ) (ω : ℤ → SiteEnv) : ℕ → ℤ → WithTop ℕ
  | 0, y => if y = 0 then 0 else ⊤
  | n + 1, y =>
    min (minChainTime γ ω n y)
      (⨅ x : ℤ, minChainTime γ ω n x + siteStepDelay γ ω x y)

/-- Activation time $T(y) \in \mathbb{N} \cup \{\infty\}$ of site $y \in \mathbb{Z}$ in the frog
model started with all particles at $0$ active at time $0$. -/
noncomputable def actTime (γ : ℝ) (ω : ℤ → SiteEnv) (y : ℤ) : WithTop ℕ :=
  ⨅ n : ℕ, minChainTime γ ω n y

/-- Definitional unfolding of `actTime`. -/
lemma actTime_def (γ : ℝ) (ω : ℤ → SiteEnv) (y : ℤ) :
    actTime γ ω y = ⨅ n : ℕ, minChainTime γ ω n y := rfl

@[simp]
lemma minChainTime_zero (γ : ℝ) (ω : ℤ → SiteEnv) (y : ℤ) :
    minChainTime γ ω 0 y = if y = 0 then 0 else ⊤ := rfl

lemma minChainTime_antitone (γ : ℝ) (ω : ℤ → SiteEnv) (y : ℤ) :
    Antitone (fun n ↦ minChainTime γ ω n y) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left _ _

@[simp]
lemma actTime_zero (γ : ℝ) (ω : ℤ → SiteEnv) : actTime γ ω 0 = 0 :=
  le_antisymm (iInf_le_of_le 0 (by simp)) bot_le

lemma actTime_le_minChainTime (γ : ℝ) (ω : ℤ → SiteEnv) (n : ℕ) (y : ℤ) :
    actTime γ ω y ≤ minChainTime γ ω n y :=
  iInf_le _ n

lemma exists_minChainTime_eq_actTime {γ : ℝ} {ω : ℤ → SiteEnv} {y : ℤ} {t : ℕ}
    (ht : actTime γ ω y = (t : WithTop ℕ)) :
    ∃ n : ℕ, minChainTime γ ω n y = (t : WithTop ℕ) := by
  by_contra! hno
  have hlt : (t : WithTop ℕ) < actTime γ ω y := by
    rw [actTime_def]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)) (le_iInf fun n ↦ ?_)
    have hge : (t : WithTop ℕ) ≤ minChainTime γ ω n y := ht ▸ actTime_le_minChainTime γ ω n y
    have hne : minChainTime γ ω n y ≠ (t : WithTop ℕ) := hno n
    cases hm : minChainTime γ ω n y with
    | top => simp
    | coe m =>
      rw [hm] at hge hne
      have : t < m := lt_of_le_of_ne (WithTop.coe_le_coe.mp hge)
        (fun heq ↦ hne (congrArg _ heq.symm))
      exact WithTop.coe_le_coe.mpr this
  exact hlt.ne' ht

lemma siteStepDelay_le {γ : ℝ} {ω : ℤ → SiteEnv} {x y : ℤ} {i k : ℕ}
    (hi : i < initCount ω x) (hk : k ≤ particleLife γ ω x i)
    (hwalk : particleWalk ω x i k = y) :
    siteStepDelay γ ω x y ≤ (k : WithTop ℕ) :=
  iInf_le_of_le ⟨(i, k), hi, hk, hwalk⟩ le_rfl

lemma exists_particle_of_siteStepDelay_eq {γ : ℝ} {ω : ℤ → SiteEnv} {x y : ℤ} {k : ℕ}
    (hk : siteStepDelay γ ω x y = (k : WithTop ℕ)) :
    ∃ i < initCount ω x, k ≤ particleLife γ ω x i ∧ particleWalk ω x i k = y := by
  by_contra! hno
  have hlt : (k : WithTop ℕ) < siteStepDelay γ ω x y := by
    rw [siteStepDelay_def]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) (le_iInf fun p ↦ ?_)
    have hge : (k : WithTop ℕ) ≤ (p.1.2 : WithTop ℕ) := hk ▸ iInf_le _ p
    have hne : p.1.2 ≠ k := fun heq ↦ hno p.1.1 p.2.1 (heq ▸ p.2.2.1) (heq ▸ p.2.2.2)
    exact WithTop.coe_le_coe.mpr (lt_of_le_of_ne (WithTop.coe_le_coe.mp hge) hne.symm)
  exact hlt.ne' hk

lemma actTime_le_add_of_particle_hit {γ : ℝ} {ω : ℤ → SiteEnv} {x y : ℤ} {i k : ℕ}
    (hi : i < initCount ω x) (hk : k ≤ particleLife γ ω x i) (hwalk : particleWalk ω x i k = y) :
    actTime γ ω y ≤ actTime γ ω x + (k : WithTop ℕ) := by
  cases hx : actTime γ ω x with
  | top => simp
  | coe t₀ =>
    obtain ⟨n, hn⟩ := exists_minChainTime_eq_actTime hx
    refine (actTime_le_minChainTime γ ω (n + 1) y).trans ?_
    refine (min_le_right _ _).trans ((iInf_le _ x).trans ?_)
    rw [hn]
    exact add_le_add_right (siteStepDelay_le hi hk hwalk) _

private lemma iInf_add_eq_of_eq_coe {ι : Type*} (f : ι → WithTop ℕ) {n : ℕ}
    (h : ⨅ i : ι, f i = (n : WithTop ℕ)) : ∃ i : ι, f i = (n : WithTop ℕ) := by
  by_contra! hno
  have hlt : (n : WithTop ℕ) < ⨅ i : ι, f i := by
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) (le_iInf fun i ↦ ?_)
    have hge : (n : WithTop ℕ) ≤ f i := h ▸ iInf_le _ i
    cases hi : f i with
    | top => simp
    | coe m =>
      rw [hi] at hge
      have hne : f i ≠ (n : WithTop ℕ) := hno i
      have hm : m ≠ n := fun hmn ↦ hne (hi ▸ congrArg _ hmn)
      exact WithTop.coe_le_coe.mpr (lt_of_le_of_ne (WithTop.coe_le_coe.mp hge) hm.symm)
  exact hlt.ne' h

private lemma exists_parent_of_minChainTime {γ : ℝ} {ω : ℤ → SiteEnv} {t : ℕ}
    (ht_pos : 0 < t) :
    ∀ (n : ℕ) (y : ℤ), actTime γ ω y = (t : WithTop ℕ) → minChainTime γ ω n y = (t : WithTop ℕ) →
      ∃ (x : ℤ) (i k t₀ : ℕ), i < initCount ω x ∧ k ≤ particleLife γ ω x i ∧
        particleWalk ω x i k = y ∧ actTime γ ω x = (t₀ : WithTop ℕ) ∧ t₀ + k = t ∧ 0 < k
  | 0, y, _, hn => by
    rw [minChainTime_zero] at hn
    split_ifs at hn with hy
    · exfalso
      have : (0 : WithTop ℕ) = (t : WithTop ℕ) := hn
      norm_cast at this; omega
    · simp at hn
  | n + 1, y, ht, hn => by
    have hmin := min_eq_iff.mp hn
    rcases hmin with ⟨h_left, _⟩ | ⟨h_right, _⟩
    · exact exists_parent_of_minChainTime ht_pos n y ht h_left
    · obtain ⟨x, hx⟩ := iInf_add_eq_of_eq_coe _ h_right
      cases hmx : minChainTime γ ω n x with
      | top => rw [hmx] at hx; simp at hx
      | coe s₀ =>
        cases hdx : siteStepDelay γ ω x y with
        | top => rw [hdx] at hx; simp at hx
        | coe k =>
          rw [hmx, hdx] at hx
          simp only [ENat.some_eq_natCast] at hx
          have hx_nat : s₀ + k = t := by exact_mod_cast hx
          obtain ⟨i, hi, hk, hwalk⟩ := exists_particle_of_siteStepDelay_eq hdx
          by_cases hk0 : k = 0
          · subst hk0
            have hyx : x = y := by
              simpa [particleWalk_def, walkOfSteps_zero] using hwalk
            subst hyx
            have hs₀ : s₀ = t := by omega
            subst hs₀
            exact exists_parent_of_minChainTime ht_pos n x ht hmx
          · have hact_x : actTime γ ω x = (s₀ : WithTop ℕ) := by
              refine le_antisymm ((actTime_le_minChainTime γ ω n x).trans_eq hmx) ?_
              have hle := actTime_le_add_of_particle_hit (y := y) hi hk hwalk
              rw [ht] at hle
              cases hax : actTime γ ω x with
              | top =>
                exfalso
                have hlt := (actTime_le_minChainTime γ ω n x).trans_eq hmx
                rw [hax] at hlt
                simp at hlt
              | coe u =>
                rw [hax, ENat.some_eq_natCast] at hle
                have hle' : t ≤ u + k := by exact_mod_cast hle
                rw [ENat.some_eq_natCast]
                exact_mod_cast (by omega : s₀ ≤ u)
            exact ⟨x, i, k, s₀, hi, hk, hwalk, hact_x, hx_nat, Nat.pos_of_ne_zero hk0⟩

lemma exists_parent_of_actTime_pos {γ : ℝ} {ω : ℤ → SiteEnv} {y : ℤ} {t : ℕ}
    (ht_pos : 0 < t) (ht : actTime γ ω y = (t : WithTop ℕ)) :
    ∃ (x : ℤ) (i k t₀ : ℕ), i < initCount ω x ∧ k ≤ particleLife γ ω x i ∧
      particleWalk ω x i k = y ∧ actTime γ ω x = (t₀ : WithTop ℕ) ∧ t₀ + k = t ∧ 0 < k := by
  obtain ⟨n, hn⟩ := exists_minChainTime_eq_actTime ht
  exact exists_parent_of_minChainTime ht_pos n y ht hn

/-- Spatial and step reflection invariance of `siteStepDelay`. -/
@[simp]
lemma siteStepDelay_reflectConfig (γ : ℝ) (ω : ℤ → SiteEnv) (x y : ℤ) :
    siteStepDelay γ (reflectConfig ω) x y = siteStepDelay γ ω (-x) (-y) := by
  rw [siteStepDelay_def, siteStepDelay_def]
  have h1 : ∀ i, particleLife γ (reflectConfig ω) x i = particleLife γ ω (-x) i := fun i ↦ by
    simp [particleLife_def, reflectConfig_def, negParticleEnv_def]
  have h2 : ∀ i k, particleWalk (reflectConfig ω) x i k = -particleWalk ω (-x) i k :=
    fun i k ↦ by
      rw [particleWalk_def, particleWalk_def, walkOfSteps_eq_add x, walkOfSteps_eq_add (-x)]
      simp [reflectConfig_def, negParticleEnv_def]
      ring
  have h0 : initCount (reflectConfig ω) x = initCount ω (-x) := by
    simp [initCount_def, reflectConfig_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf fun p ↦ iInf_le_of_le ⟨p.1, ?_⟩ le_rfl
  · refine ⟨by rw [h0]; exact p.2.1, by rw [h1]; exact p.2.2.1, ?_⟩
    rw [h2, p.2.2.2, neg_neg]
  · refine ⟨by rw [← h0]; exact p.2.1, by rw [← h1]; exact p.2.2.1, ?_⟩
    rw [← neg_neg (particleWalk ω (-x) p.1.1 p.1.2), ← h2, p.2.2.2]

/-- Spatial reflection invariance of `minChainTime`. -/
@[simp]
lemma minChainTime_reflectConfig (γ : ℝ) (ω : ℤ → SiteEnv) :
    ∀ n (y : ℤ), minChainTime γ (reflectConfig ω) n y = minChainTime γ ω n (-y)
  | 0, y => by simp [minChainTime]
  | n + 1, y => by
    simp only [minChainTime, minChainTime_reflectConfig γ ω n y]
    congr 1
    refine le_antisymm ?_ ?_
    · refine le_iInf fun x ↦ (iInf_le _ (-x)).trans_eq ?_
      simp only [minChainTime_reflectConfig, siteStepDelay_reflectConfig, neg_neg]
    · refine le_iInf fun x ↦ (iInf_le _ (-x)).trans_eq ?_
      simp only [minChainTime_reflectConfig, siteStepDelay_reflectConfig]

/-- Spatial reflection invariance of `actTime`: $T_{\mathrm{reflect}(\omega)}(y) = T_\omega(-y)$. -/
@[simp]
lemma actTime_reflectConfig (γ : ℝ) (ω : ℤ → SiteEnv) (y : ℤ) :
    actTime γ (reflectConfig ω) y = actTime γ ω (-y) := by
  simp [actTime_def]

lemma measurableSet_siteStepDelay_le (γ : ℝ) (x y : ℤ) (k : ℕ) :
    MeasurableSet {ω : ℤ → SiteEnv | siteStepDelay γ ω x y ≤ (k : WithTop ℕ)} := by
  have heq : {ω : ℤ → SiteEnv | siteStepDelay γ ω x y ≤ (k : WithTop ℕ)} =
      ⋃ i : ℕ, ⋃ m ∈ Finset.range (k + 1),
        ({ω | i < initCount ω x} ∩ {ω | m ≤ particleLife γ ω x i} ∩
          {ω | particleWalk ω x i m = y}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_inter_iff]
    constructor
    · intro h
      by_contra! hno
      have hlt : (k : WithTop ℕ) < siteStepDelay γ ω x y := by
        rw [siteStepDelay_def]
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) (le_iInf fun p ↦ ?_)
        by_contra! hle
        exact hno p.1.1 p.1.2 (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hle))
          ⟨p.2.1, p.2.2.1⟩ p.2.2.2
      exact hlt.not_ge h
    · rintro ⟨i, m, hm, ⟨hi, hlife⟩, hwalk⟩
      exact (siteStepDelay_le hi hlife hwalk).trans (WithTop.coe_le_coe.mpr hm)
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ Finset.measurableSet_biUnion _ fun m _ ↦ ?_
  refine ((measurable_initCount x measurableSet_Ioi |>.inter ?_).inter ?_)
  · exact (measurable_particleLife γ x i) measurableSet_Ici
  · simp_rw [particleWalk_def]
    exact ((measurable_walkOfSteps x m).comp
      (measurable_snd.comp (measurable_particleEnv x i))) (MeasurableSet.singleton y)

lemma measurable_siteStepDelay (γ : ℝ) (x y : ℤ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ siteStepDelay γ ω x y) :=
  measurable_withTopNat (measurableSet_siteStepDelay_le γ x y)

lemma measurable_minChainTime (γ : ℝ) : ∀ n (y : ℤ), Measurable (fun ω : ℤ → SiteEnv ↦
    minChainTime γ ω n y)
  | 0, y => by simp only [minChainTime]; exact measurable_const
  | n + 1, y => by
    have hfun : (fun ω : ℤ → SiteEnv ↦ minChainTime γ ω (n + 1) y) = fun ω ↦
        min (minChainTime γ ω n y) (⨅ x : ℤ, minChainTime γ ω n x + siteStepDelay γ ω x y) := rfl
    rw [hfun]
    refine (measurable_minChainTime γ n y).min (measurable_withTopNat fun r ↦ ?_)
    have heq : {ω : ℤ → SiteEnv |
        (⨅ x : ℤ, minChainTime γ ω n x + siteStepDelay γ ω x y) ≤ (r : WithTop ℕ)} =
        ⋃ x : ℤ, {ω | minChainTime γ ω n x + siteStepDelay γ ω x y ≤ (r : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        by_contra! hno
        have hlt : (r : WithTop ℕ) < ⨅ x : ℤ, minChainTime γ ω n x + siteStepDelay γ ω x y := by
          refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)) (le_iInf fun x ↦ ?_)
          have hx := hno x
          cases h1 : minChainTime γ ω n x + siteStepDelay γ ω x y with
          | top => simp
          | coe m => rw [h1] at hx; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hx)
        exact hlt.not_ge h
      · rintro ⟨x, hx⟩
        exact (iInf_le _ x).trans hx
    rw [heq]
    exact MeasurableSet.iUnion fun x ↦
      ((measurable_minChainTime γ n x).add (measurable_siteStepDelay γ x y)) measurableSet_Iic

lemma measurable_actTime (γ : ℝ) (y : ℤ) :
    Measurable (fun ω : ℤ → SiteEnv ↦ actTime γ ω y) := by
  refine measurable_withTopNat fun r ↦ ?_
  have heq : {ω : ℤ → SiteEnv | actTime γ ω y ≤ (r : WithTop ℕ)} =
      ⋃ n : ℕ, {ω | minChainTime γ ω n y ≤ (r : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      cases ha : actTime γ ω y with
      | top => rw [ha] at h; simp at h
      | coe t₀ =>
        obtain ⟨n, hn⟩ := exists_minChainTime_eq_actTime ha
        rw [ha] at h
        exact ⟨n, hn ▸ h⟩
    · rintro ⟨n, hn⟩
      exact (actTime_le_minChainTime γ ω n y).trans hn
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (measurable_minChainTime γ n y) measurableSet_Iic

/-- The frog model survives on configuration `ω` if at every time $t \in \mathbb{N}$ there is at
least one active particle alive. -/
def frogSurvives (γ : ℝ) (ω : ℤ → SiteEnv) : Prop :=
  ∀ t : ℕ, ∃ (x : ℤ) (i m t₀ : ℕ), i < initCount ω x ∧ m ≤ particleLife γ ω x i ∧
    actTime γ ω x = (t₀ : WithTop ℕ) ∧ t₀ ≤ t ∧ t ≤ t₀ + m

/-- Definitional unfolding of `frogSurvives`. -/
lemma frogSurvives_def (γ : ℝ) (ω : ℤ → SiteEnv) :
    frogSurvives γ ω =
      (∀ t : ℕ, ∃ (x : ℤ) (i m t₀ : ℕ), i < initCount ω x ∧ m ≤ particleLife γ ω x i ∧
        actTime γ ω x = (t₀ : WithTop ℕ) ∧ t₀ ≤ t ∧ t ≤ t₀ + m) := rfl

/-- Rightward survival: every nonnegative site $m \ge 0$ is eventually activated. -/
def frogSurvivesRight (γ : ℝ) (ω : ℤ → SiteEnv) : Prop :=
  ∀ m : ℕ, actTime γ ω (m : ℤ) < ⊤

/-- Definitional unfolding of `frogSurvivesRight`. -/
lemma frogSurvivesRight_def (γ : ℝ) (ω : ℤ → SiteEnv) :
    frogSurvivesRight γ ω = (∀ m : ℕ, actTime γ ω (m : ℤ) < ⊤) := rfl

/-- Leftward survival: every nonpositive site $-m \le 0$ is eventually activated. -/
def frogSurvivesLeft (γ : ℝ) (ω : ℤ → SiteEnv) : Prop :=
  ∀ m : ℕ, actTime γ ω (-(m : ℤ)) < ⊤

/-- Definitional unfolding of `frogSurvivesLeft`. -/
lemma frogSurvivesLeft_def (γ : ℝ) (ω : ℤ → SiteEnv) :
    frogSurvivesLeft γ ω = (∀ m : ℕ, actTime γ ω (-(m : ℤ)) < ⊤) := rfl

/-- Leftward survival equals rightward survival of the reflected configuration. -/
lemma frogSurvivesRight_reflectConfig_iff (γ : ℝ) (ω : ℤ → SiteEnv) :
    frogSurvivesRight γ (reflectConfig ω) ↔ frogSurvivesLeft γ ω := by
  simp [frogSurvivesRight_def, frogSurvivesLeft_def]

/-- The frog model dies out on configuration `ω` if it does not survive. -/
def frogDiesOut (γ : ℝ) (ω : ℤ → SiteEnv) : Prop := ¬ frogSurvives γ ω

/-- Definitional unfolding of `frogDiesOut`. -/
lemma frogDiesOut_def (γ : ℝ) (ω : ℤ → SiteEnv) :
    frogDiesOut γ ω = ¬ frogSurvives γ ω := rfl

lemma measurableSet_frogSurvives (γ : ℝ) : MeasurableSet {ω : ℤ → SiteEnv | frogSurvives γ ω} := by
  have heq : {ω : ℤ → SiteEnv | frogSurvives γ ω} =
      ⋂ t : ℕ, ⋃ x : ℤ, ⋃ i : ℕ, ⋃ m : ℕ, ⋃ t₀ : ℕ,
        ({ω | i < initCount ω x} ∩ {ω | m ≤ particleLife γ ω x i} ∩
          {ω | actTime γ ω x = (t₀ : WithTop ℕ)} ∩ {ω | t₀ ≤ t ∧ t ≤ t₀ + m}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, frogSurvives_def, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · intro h t; obtain ⟨x, i, m, t₀, h1, h2, h3, h4, h5⟩ := h t
      exact ⟨x, i, m, t₀, ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩⟩⟩
    · intro h t; obtain ⟨x, i, m, t₀, ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩⟩⟩ := h t
      exact ⟨x, i, m, t₀, h1, h2, h3, h4, h5⟩
  rw [heq]
  refine MeasurableSet.iInter fun t ↦ MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun t₀ ↦ ?_
  have hc : MeasurableSet {ω : ℤ → SiteEnv | t₀ ≤ t ∧ t ≤ t₀ + m} := by
    by_cases h : t₀ ≤ t ∧ t ≤ t₀ + m <;> simp [h]
  exact ((((measurable_initCount x measurableSet_Ioi).inter
    ((measurable_particleLife γ x i) measurableSet_Ici)).inter
    ((measurable_actTime γ x) (MeasurableSet.singleton _))).inter hc)

lemma measurableSet_frogSurvivesRight (γ : ℝ) :
    MeasurableSet {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} := by
  have heq : {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} =
      ⋂ m : ℕ, (fun ω ↦ actTime γ ω (m : ℤ)) ⁻¹' {⊤}ᶜ := by
    ext ω; simp [frogSurvivesRight_def, lt_top_iff_ne_top]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ ((measurable_actTime γ m) (MeasurableSet.singleton ⊤).compl)

lemma measurableSet_frogSurvivesLeft (γ : ℝ) :
    MeasurableSet {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} := by
  have heq : {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} =
      ⋂ m : ℕ, (fun ω ↦ actTime γ ω (-(m : ℤ))) ⁻¹' {⊤}ᶜ := by
    ext ω; simp [frogSurvivesLeft_def, lt_top_iff_ne_top]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ ((measurable_actTime γ (-m)) (MeasurableSet.singleton ⊤).compl)

lemma measurableSet_frogDiesOut (γ : ℝ) : MeasurableSet {ω : ℤ → SiteEnv | frogDiesOut γ ω} :=
  (measurableSet_frogSurvives γ).compl

private lemma natAbs_le_minChainTime {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1) :
    ∀ n (y : ℤ), (y.natAbs : WithTop ℕ) ≤ minChainTime γ ω n y
  | 0, y => by
    rw [minChainTime_zero]
    split_ifs with hy
    · subst hy; simp
    · exact le_top
  | n + 1, y => by
    refine le_min (natAbs_le_minChainTime (γ := γ) hstep n y) (le_iInf fun x ↦ ?_)
    have ih := natAbs_le_minChainTime (γ := γ) hstep n x
    cases hmx : minChainTime γ ω n x with
    | top => simp
    | coe t₀ =>
      cases hdx : siteStepDelay γ ω x y with
      | top => simp
      | coe k =>
        rw [hmx] at ih
        obtain ⟨i, _, _, hwalk⟩ := exists_particle_of_siteStepDelay_eq hdx
        have hdiff : (y - x).natAbs ≤ k := by
          have hsub : y - x = walkOfSteps 0 ((ω x).2 i).2 k := by
            rw [← hwalk, particleWalk_def, walkOfSteps_sub_start]
          rw [hsub]
          exact natAbs_walkOfSteps_le (hstep x i) k
        rw [ENat.some_eq_natCast] at ih ⊢
        have hx0 : x.natAbs ≤ t₀ := by exact_mod_cast ih
        exact_mod_cast (by omega : y.natAbs ≤ t₀ + k)

lemma natAbs_le_actTime {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1) (y : ℤ) :
    (y.natAbs : WithTop ℕ) ≤ actTime γ ω y :=
  le_iInf fun n ↦ natAbs_le_minChainTime hstep n y

private lemma exists_alive_particle_of_actTime_gt {γ : ℝ} {ω : ℤ → SiteEnv} (t : ℕ)
    (y : ℤ) (ty : ℕ) (hty : actTime γ ω y = (ty : WithTop ℕ)) (hlt : t < ty) :
    ∃ (x : ℤ) (i m t₀ : ℕ), i < initCount ω x ∧ m ≤ particleLife γ ω x i ∧
      actTime γ ω x = (t₀ : WithTop ℕ) ∧ t₀ ≤ t ∧ t ≤ t₀ + m := by
  induction ty using Nat.strong_induction_on generalizing y with
  | ind ty ih =>
    have hty_pos : 0 < ty := Nat.zero_le t |>.trans_lt hlt
    obtain ⟨x, i, k, t₀, hi, hk, _, htx, hadd, _⟩ :=
      exists_parent_of_actTime_pos hty_pos hty
    by_cases ht₀ : t₀ ≤ t
    · exact ⟨x, i, k, t₀, hi, hk, htx, ht₀, hadd ▸ hlt.le⟩
    · exact ih t₀ (by omega) x htx (by omega)

/-- Rightward survival implies overall frog-model survival when steps are nearest-neighbour. -/
lemma frogSurvivesRight.frogSurvives {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1)
    (hR : frogSurvivesRight γ ω) : frogSurvives γ ω := by
  intro t
  have hfin := hR (t + 1)
  rw [lt_top_iff_ne_top] at hfin
  obtain ⟨ty, hty⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hle := natAbs_le_actTime hstep (t + 1 : ℕ) (γ := γ)
  rw [← hty, ENat.some_eq_natCast] at hle
  have hle' : ((t + 1 : ℕ) : ℤ).natAbs ≤ ty := by exact_mod_cast hle
  have hlt : t < ty := by omega
  exact exists_alive_particle_of_actTime_gt t (t + 1 : ℕ) ty hty.symm hlt

/-- Leftward survival implies overall frog-model survival when steps are nearest-neighbour. -/
lemma frogSurvivesLeft.frogSurvives {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1)
    (hL : frogSurvivesLeft γ ω) : frogSurvives γ ω := by
  intro t
  have hfin := hL (t + 1)
  rw [lt_top_iff_ne_top] at hfin
  obtain ⟨ty, hty⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hle := natAbs_le_actTime hstep (-(t + 1 : ℤ)) (γ := γ)
  have hty' : (ty : WithTop ℕ) = actTime γ ω (-(t + 1 : ℤ)) := by
    convert hty using 2
    omega
  rw [← hty'] at hle
  have hle' : (-(t + 1 : ℤ)).natAbs ≤ ty := by exact_mod_cast hle
  have hlt : t < ty := by omega
  exact exists_alive_particle_of_actTime_gt t (-(t + 1 : ℤ)) ty hty'.symm hlt

private lemma finite_box_diesOut {γ : ℝ} {ω : ℤ → SiteEnv} {L R : ℤ}
    (hbox_act : ∀ y : ℤ, actTime γ ω y < ⊤ → L ≤ y ∧ y ≤ R) :
    frogDiesOut γ ω := by
  intro hsurv
  let S : Finset ℤ := Finset.Icc L R
  let f : ℤ → ℕ := fun y ↦ ∑ j ∈ Finset.range (initCount ω y),
    ((actTime γ ω y).untopD 0 + particleLife γ ω y j)
  let T : ℕ := 1 + ∑ y ∈ S, f y
  obtain ⟨x, i, m, t₀, hi, hm, htx, _, hle⟩ := hsurv T
  obtain ⟨hxL, hxR⟩ := hbox_act x (by rw [htx]; exact WithTop.coe_lt_top t₀)
  have hxS : x ∈ S := Finset.mem_Icc.mpr ⟨hxL, hxR⟩
  have hiR : i ∈ Finset.range (initCount ω x) := Finset.mem_range.mpr hi
  have hsingle1 : (actTime γ ω x).untopD 0 + particleLife γ ω x i ≤ f x :=
    Finset.single_le_sum (f := fun j ↦ (actTime γ ω x).untopD 0 + particleLife γ ω x j)
      (fun _ _ ↦ Nat.zero_le _) hiR
  have hsingle2 : f x ≤ ∑ y ∈ S, f y :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hxS
  have huntop : (actTime γ ω x).untopD 0 = t₀ := by rw [htx]; rfl
  omega

/-- If no particle in $[-A, A]$ leaves $[-A, A]$ (i.e., $D_{x,i}^* \le A - |x|$ for all $|x| \le A$
and $i < \eta_x$), then the frog model dies out. -/
lemma frogDiesOut_of_confined {γ : ℝ} {ω : ℤ → SiteEnv} (A : ℕ)
    (hconf : ∀ x : ℤ, x.natAbs ≤ A → ∀ i < initCount ω x, particleDispStar γ ω x i ≤ A - x.natAbs) :
    frogDiesOut γ ω := by
  have hbox : ∀ n (y : ℤ), minChainTime γ ω n y < ⊤ → y.natAbs ≤ A := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [minChainTime_zero] at hy
      split_ifs at hy with heq
      · subst heq; simp
      · simp at hy
    | succ n ih =>
      intro y hy
      by_cases h1 : minChainTime γ ω n y < ⊤
      · exact ih y h1
      · have h1_top : minChainTime γ ω n y = ⊤ := top_unique (le_of_not_gt h1)
        have hy2 : (⨅ x : ℤ, minChainTime γ ω n x + siteStepDelay γ ω x y) < ⊤ := by
          change min (minChainTime γ ω n y)
            (⨅ x : ℤ, minChainTime γ ω n x + siteStepDelay γ ω x y) < ⊤ at hy
          simpa only [h1_top, min_top_left] using hy
        obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hy2.ne
        obtain ⟨x, hx⟩ := iInf_add_eq_of_eq_coe _ hT.symm
        have hmx_lt : minChainTime γ ω n x < ⊤ := by
          by_contra! htop; rw [top_unique htop, top_add] at hx; simp at hx
        have hdx_lt : siteStepDelay γ ω x y < ⊤ := by
          by_contra! htop; rw [top_unique htop, add_top] at hx; simp at hx
        obtain ⟨k, hk_eq⟩ := WithTop.ne_top_iff_exists.mp hdx_lt.ne
        obtain ⟨i, hi, hk, hwalk⟩ := exists_particle_of_siteStepDelay_eq hk_eq.symm
        have hxA : x.natAbs ≤ A := ih x hmx_lt
        have hdisp := hconf x hxA i hi
        have hsub : y - x = walkOfSteps 0 ((ω x).2 i).2 k := by
          rw [← hwalk, particleWalk_def, walkOfSteps_sub_start]
        have hdiff_le : (y - x).natAbs ≤ particleDispStar γ ω x i := by
          by_cases hdy : (y - x).natAbs = 0
          · omega
          · have hpos : 1 ≤ (y - x).natAbs := Nat.pos_of_ne_zero hdy
            rw [particleDispStar_def, dispStar_def, le_max_iff]
            rcases le_or_gt 0 (y - x) with hyx | hyx
            · left; rw [le_dispRight_iff _ _ hpos]; exact ⟨k, hk, by rw [← hsub]; omega⟩
            · right; rw [le_dispLeft_iff _ _ hpos]; exact ⟨k, hk, by rw [← hsub]; omega⟩
        have htri : y.natAbs ≤ x.natAbs + (y - x).natAbs := by omega
        omega
  refine finite_box_diesOut (L := -(A : ℤ)) (R := (A : ℤ)) fun y hy ↦ ?_
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hy.ne
  obtain ⟨n, hn⟩ := exists_minChainTime_eq_actTime ht.symm
  have habs := hbox n y (by rw [hn]; exact WithTop.coe_lt_top t)
  omega

private lemma actTime_antitone_right {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1)
    {R : ℕ} (hR : actTime γ ω (R : ℤ) = ⊤) (y : ℤ) (hy : (R : ℤ) ≤ y) :
    actTime γ ω y = ⊤ := by
  by_contra hne
  obtain ⟨ty, hty⟩ := WithTop.ne_top_iff_exists.mp hne
  induction ty using Nat.strong_induction_on generalizing y with
  | ind ty ih =>
    by_cases hty0 : ty = 0
    · subst hty0
      have h0 := natAbs_le_actTime hstep y (γ := γ)
      rw [← hty, ENat.some_eq_natCast] at h0
      have h0' : y.natAbs ≤ 0 := by exact_mod_cast h0
      have hy0 : y = 0 := by omega
      subst hy0
      have hR0 : R = 0 := by omega
      subst hR0
      simp at hR
    · obtain ⟨x, i, k, t₀, hi, hk, hwalk, htx, hadd, _⟩ :=
        exists_parent_of_actTime_pos (Nat.pos_of_ne_zero hty0) hty.symm
      by_cases hxR : (R : ℤ) ≤ x
      · exact ih t₀ (by omega) x hxR (htx ▸ WithTop.coe_ne_top) htx.symm
      · have hge : (((R : ℤ) - x).toNat : ℤ) ≤ walkOfSteps 0 ((ω x).2 i).2 k := by
          have hsub : y - x = walkOfSteps 0 ((ω x).2 i).2 k := by
            rw [← hwalk, particleWalk_def, walkOfSteps_sub_start]
          omega
        obtain ⟨m, hmk, hm⟩ := exists_walkOfSteps_eq_nat_of_ge (hstep x i) hge
        have hm_walk : particleWalk ω x i m = (R : ℤ) := by
          rw [particleWalk_def, walkOfSteps_eq_add, hm]
          omega
        have hle := actTime_le_add_of_particle_hit hi (hmk.trans hk) hm_walk
        rw [hR, htx] at hle
        norm_cast at hle

private lemma actTime_antitone_left {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1)
    {L : ℕ} (hL : actTime γ ω (-(L : ℤ)) = ⊤) (y : ℤ) (hy : y ≤ -(L : ℤ)) :
    actTime γ ω y = ⊤ := by
  by_contra hne
  obtain ⟨ty, hty⟩ := WithTop.ne_top_iff_exists.mp hne
  induction ty using Nat.strong_induction_on generalizing y with
  | ind ty ih =>
    by_cases hty0 : ty = 0
    · subst hty0
      have h0 := natAbs_le_actTime hstep y (γ := γ)
      rw [← hty, ENat.some_eq_natCast] at h0
      have h0' : y.natAbs ≤ 0 := by exact_mod_cast h0
      have hy0 : y = 0 := by omega
      subst hy0
      have hL0 : L = 0 := by omega
      subst hL0
      simp at hL
    · obtain ⟨x, i, k, t₀, hi, hk, hwalk, htx, hadd, _⟩ :=
        exists_parent_of_actTime_pos (Nat.pos_of_ne_zero hty0) hty.symm
      by_cases hxL : x ≤ -(L : ℤ)
      · exact ih t₀ (by omega) x hxL (htx ▸ WithTop.coe_ne_top) htx.symm
      · have hle_walk : walkOfSteps 0 ((ω x).2 i).2 k ≤ -((x - (-(L : ℤ))).toNat : ℤ) := by
          have hsub : y - x = walkOfSteps 0 ((ω x).2 i).2 k := by
            rw [← hwalk, particleWalk_def, walkOfSteps_sub_start]
          omega
        obtain ⟨m, hmk, hm⟩ := exists_walkOfSteps_eq_neg_nat_of_le (hstep x i) hle_walk
        have hm_walk : particleWalk ω x i m = -(L : ℤ) := by
          rw [particleWalk_def, walkOfSteps_eq_add, hm]
          omega
        have hle := actTime_le_add_of_particle_hit hi (hmk.trans hk) hm_walk
        rw [hL, htx] at hle
        norm_cast at hle

/-- Under nearest-neighbour walks, survival of the frog model is equivalent to rightward survival
or leftward survival. -/
lemma frogSurvives_iff_right_or_left {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1) :
    frogSurvives γ ω ↔ frogSurvivesRight γ ω ∨ frogSurvivesLeft γ ω := by
  constructor
  · intro hsurv
    by_contra! hnot
    obtain ⟨hnoR, hnoL⟩ := hnot
    simp only [frogSurvivesRight_def, not_forall, not_lt, top_le_iff] at hnoR
    simp only [frogSurvivesLeft_def, not_forall, not_lt, top_le_iff] at hnoL
    obtain ⟨R, hR⟩ := hnoR
    obtain ⟨L, hL⟩ := hnoL
    refine finite_box_diesOut (L := -(L : ℤ)) (R := (R : ℤ)) (fun y hy ↦ ⟨?_, ?_⟩) hsurv
    · by_contra! hlt
      rw [actTime_antitone_left hstep hL y hlt.le] at hy
      exact lt_irrefl ⊤ hy
    · by_contra! hgt
      rw [actTime_antitone_right hstep hR y hgt.le] at hy
      exact lt_irrefl ⊤ hy
  · rintro (hR | hL)
    · exact hR.frogSurvives hstep
    · exact hL.frogSurvives hstep

/-- Activation propagation rightward: if site $x$ is activated in finite time and particle $(x, i)$
with $i < \eta_x$ satisfies $x + D_{x,i}^\to \ge m$, then every site $y \in [x, m]$ is activated
in finite time. -/
lemma actTime_lt_top_of_particleDispRight {γ : ℝ} {ω : ℤ → SiteEnv}
    (hstep : ∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1)
    {x : ℤ} (hx : actTime γ ω x < ⊤) {i : ℕ} (hi : i < initCount ω x)
    {y : ℤ} (hxy : x ≤ y) (hreach : y ≤ x + (particleDispRight γ ω x i : ℤ)) :
    actTime γ ω y < ⊤ := by
  by_cases heq : y = x
  · exact heq ▸ hx
  · have hpos : 1 ≤ (y - x).toNat := by omega
    have hdisp : (y - x).toNat ≤ dispRight ((ω x).2 i).2 (particleLife γ ω x i) := by
      rw [← particleDispRight_def]; omega
    obtain ⟨k, hk, hwalk⟩ := (le_dispRight_iff _ _ hpos).mp hdisp
    have hwalk' : (((y - x).toNat : ℕ) : ℤ) ≤ walkOfSteps 0 ((ω x).2 i).2 k := hwalk
    obtain ⟨m, hmk, hm⟩ := exists_walkOfSteps_eq_nat_of_ge (hstep x i) hwalk'
    have hm_walk : particleWalk ω x i m = y := by
      rw [particleWalk_def, walkOfSteps_eq_add, hm]; omega
    have hle := actTime_le_add_of_particle_hit hi (hmk.trans hk) hm_walk
    cases htx : actTime γ ω x with
    | top => rw [htx] at hx; exact absurd hx (lt_irrefl ⊤)
    | coe t₀ =>
      rw [htx] at hle
      exact hle.trans_lt (WithTop.add_lt_top.mpr ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩)

end Papers.arxiv_2606_11068
