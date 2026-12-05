module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.VonMisesFisher.Equivariance

/-!
# Model Carriers, Bayesian Posterior Symmetry, and Three-Stage Interaction Objective

This module formalizes Section 2 (`Model Description`) of Dong, Jhunjhunwala, and Kanoria,
*Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search*
(`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.FeatureSpace`, `Papers.arxiv_2605_23944.FeatureSphere`: ambient
  Euclidean feature space $\mathbb{R}^d$ and unit sphere $\mathcal{S}^{d-1}$.
* `Papers.arxiv_2605_23944.priorMeasure`, `Papers.arxiv_2605_23944.messageMeasure`,
  `Papers.arxiv_2605_23944.posteriorMeasure`, `Papers.arxiv_2605_23944.vmfNormalizer`:
  uniform prior $p$, von Mises--Fisher communication channel $p_\kappa(\cdot \mid \mathbf{h})$,
  Bayesian posterior $q_\kappa(\cdot \mid \mathbf{m})$, and surface normalization constant
  $C_d(\kappa)$.
* `Papers.arxiv_2605_23944.jointPrefMsgMeasure`,
  `Papers.arxiv_2605_23944.jointPrefMsgMeasure_eq_bind_posterior`: joint preference-message law
  and Bayes' posterior symmetry theorem.
* `Papers.arxiv_2605_23944.productUtility`, `Papers.arxiv_2605_23944.menuMeasure`,
  `Papers.arxiv_2605_23944.menuMaxUtility`, `Papers.arxiv_2605_23944.interactionMeasure`,
  `Papers.arxiv_2605_23944.expectedMenuUtility`, `Papers.arxiv_2605_23944.expectedCommKL`,
  `Papers.arxiv_2605_23944.payoff`: user product utility, i.i.d. menu measure, three-stage
  interaction law, and net payoff $\mathcal{P}_d(\kappa, n)$.

## Source correspondence

* Section 2, `eq:vMF_dist`: `priorMeasure`, `messageMeasure`, `posteriorMeasure`, `vmfNormalizer`,
  `jointPrefMsgMeasure_eq_bind_posterior`, `payoff`, `payoff_zero_one`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23944

open MeasureTheory ProbabilityTheory InformationTheory Real Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Ambient Euclidean space and unit sphere -/

/-- Ambient $d$-dimensional Euclidean feature space $\mathbb{R}^d$. -/
abbrev FeatureSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Unit sphere $\mathcal{S}^{d-1} \subset \mathbb{R}^d$ of product and preference vectors. -/
abbrev FeatureSphere (d : ℕ) : Type := Metric.sphere (0 : FeatureSpace d) 1

/-- The real dimension of `FeatureSpace d` is `d`. -/
theorem finrank_featureSpace (d : ℕ) : Module.finrank ℝ (FeatureSpace d) = d :=
  finrank_euclideanSpace_fin

/-- In positive dimension `1 ≤ d`, the ambient feature space is nontrivial. -/
theorem nontrivial_featureSpace {d : ℕ} (hd : 1 ≤ d) : Nontrivial (FeatureSpace d) := by
  refine Module.finrank_pos_iff (R := ℝ).mp ?_
  rw [finrank_featureSpace]; omega

private lemma one_le_of_featureSphere {d : ℕ} (m : FeatureSphere d) : 1 ≤ d := by
  have : Nontrivial (FeatureSpace d) :=
    ⟨⟨(m : FeatureSpace d), 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  have hpos : 0 < Module.finrank ℝ (FeatureSpace d) := Module.finrank_pos
  rw [finrank_featureSpace] at hpos; omega

/-- Canonical first basis vector on the unit sphere when `1 ≤ d`. -/
def canonicalPole {d : ℕ} (hd : 1 ≤ d) : FeatureSphere d :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

/-- In positive dimension `1 ≤ d`, the unit sphere `FeatureSphere d` is nonempty. -/
theorem nonempty_featureSphere {d : ℕ} (hd : 1 ≤ d) : Nonempty (FeatureSphere d) :=
  ⟨canonicalPole hd⟩

/-! ### Prior, communication channel, posterior, and normalization constant -/

/-- Uniform prior probability measure $p$ on $\mathcal{S}^{d-1}$. -/
def priorMeasure (d : ℕ) : Measure (FeatureSphere d) :=
  TauCeti.Probability.uniformSphereMeasure (FeatureSpace d)

theorem priorMeasure_def (d : ℕ) :
    priorMeasure d = TauCeti.Probability.uniformSphereMeasure (FeatureSpace d) := by rfl

instance instIsFiniteMeasurePriorMeasure (d : ℕ) : IsFiniteMeasure (priorMeasure d) := by
  rw [priorMeasure_def]; infer_instance

/-- For `1 ≤ d`, the uniform prior `priorMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_priorMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (priorMeasure d) := by
  have := nontrivial_featureSpace hd
  rw [priorMeasure_def]; infer_instance

/-- User communication channel $p_\kappa(\cdot \mid \mathbf{h})$, modeled as the von Mises--Fisher
distribution centered at preference $\mathbf{h}$ with concentration $\kappa$. -/
def messageMeasure {d : ℕ} (h : FeatureSphere d) (κ : ℝ) : Measure (FeatureSphere d) :=
  TauCeti.Probability.vonMisesFisherMeasure h κ

theorem messageMeasure_def {d : ℕ} (h : FeatureSphere d) (κ : ℝ) :
    messageMeasure h κ = TauCeti.Probability.vonMisesFisherMeasure h κ := by rfl

instance instIsFiniteMeasureMessageMeasure {d : ℕ} (h : FeatureSphere d) (κ : ℝ) :
    IsFiniteMeasure (messageMeasure h κ) := by
  rw [messageMeasure_def]; infer_instance

/-- For `0 ≤ κ`, the message distribution `messageMeasure h κ` is a probability measure. -/
theorem isProbabilityMeasure_messageMeasure {d : ℕ} (h : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (messageMeasure h κ) :=
  TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure h hκ

/-- At zero precision `κ = 0`, the message channel equals the uniform prior. -/
@[simp]
theorem messageMeasure_zero {d : ℕ} (h : FeatureSphere d) :
    messageMeasure h 0 = priorMeasure d := by
  rw [messageMeasure_def, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg h le_rfl,
    zero_smul, TauCeti.Probability.vonMisesFisherNaturalMeasure_zero, priorMeasure_def]

/-- Agent's Bayesian posterior $q_\kappa(\cdot \mid \mathbf{m})$ over user preferences given
message $\mathbf{m}$, equal to the von Mises--Fisher distribution centered at $\mathbf{m}$. -/
def posteriorMeasure {d : ℕ} (m : FeatureSphere d) (κ : ℝ) : Measure (FeatureSphere d) :=
  TauCeti.Probability.vonMisesFisherMeasure m κ

theorem posteriorMeasure_def {d : ℕ} (m : FeatureSphere d) (κ : ℝ) :
    posteriorMeasure m κ = TauCeti.Probability.vonMisesFisherMeasure m κ := by rfl

instance instIsFiniteMeasurePosteriorMeasure {d : ℕ} (m : FeatureSphere d) (κ : ℝ) :
    IsFiniteMeasure (posteriorMeasure m κ) := by
  rw [posteriorMeasure_def]; infer_instance

/-- For `0 ≤ κ`, the posterior `posteriorMeasure m κ` is a probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {d : ℕ} (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (posteriorMeasure m κ) :=
  TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure m hκ

/-- At zero precision `κ = 0`, the posterior collapses to the uniform prior. -/
@[simp]
theorem posteriorMeasure_zero {d : ℕ} (m : FeatureSphere d) :
    posteriorMeasure m 0 = priorMeasure d := by
  rw [posteriorMeasure_def, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg m le_rfl,
    zero_smul, TauCeti.Probability.vonMisesFisherNaturalMeasure_zero, priorMeasure_def]

private lemma map_inner_priorMeasure_eq {d : ℕ} (m₁ m₂ : FeatureSphere d) :
    (priorMeasure d).map (fun x : FeatureSphere d ↦ ⟪(m₁ : FeatureSpace d), (x : FeatureSpace d)⟫) =
      (priorMeasure d).map
        (fun x : FeatureSphere d ↦ ⟪(m₂ : FeatureSpace d), (x : FeatureSpace d)⟫) := by
  have hd : 1 ≤ d := one_le_of_featureSphere m₁
  let i₀ : Fin (Module.finrank ℝ (FeatureSpace d)) :=
    ⟨0, by rw [finrank_featureSpace]; omega⟩
  have hkey : ∀ m : FeatureSphere d,
      (priorMeasure d).map
          (fun x : FeatureSphere d ↦ ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫) =
        (TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ (FeatureSpace d))))).map
            (fun u ↦ u.val i₀) := by
    intro m
    obtain ⟨f, hf⟩ :=
      TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (m : FeatureSpace d) i₀
    let fs : FeatureSphere d →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (FeatureSpace d)))) 1 :=
      Subtype.map f (fun x hx ↦ by simpa using hx)
    have hfs : Measurable fs := f.continuous.measurable.subtype_map _
    rw [priorMeasure_def, ← f.map_uniformSphereMeasure, Measure.map_map (by fun_prop) hfs]
    congr 1; ext x
    simp [fs, hf x, norm_eq_of_mem_sphere m]
  rw [hkey m₁, hkey m₂]

private lemma integral_exp_inner_priorMeasure_eq {d : ℕ} (m₁ m₂ : FeatureSphere d) (κ : ℝ) :
    (∫ x : FeatureSphere d,
        Real.exp (κ * ⟪(m₁ : FeatureSpace d), (x : FeatureSpace d)⟫) ∂priorMeasure d) =
      ∫ x : FeatureSphere d,
        Real.exp (κ * ⟪(m₂ : FeatureSpace d), (x : FeatureSpace d)⟫) ∂priorMeasure d := by
  have hcont : Continuous (fun w : ℝ ↦ Real.exp (κ * w)) := by fun_prop
  have h1 : (∫ x : FeatureSphere d,
      Real.exp (κ * ⟪(m₁ : FeatureSpace d), (x : FeatureSpace d)⟫) ∂priorMeasure d) =
      ∫ w : ℝ, Real.exp (κ * w) ∂(priorMeasure d).map
        (fun x : FeatureSphere d ↦ ⟪(m₁ : FeatureSpace d), (x : FeatureSpace d)⟫) :=
    (integral_map (by fun_prop) hcont.aestronglyMeasurable).symm
  have h2 : (∫ x : FeatureSphere d,
      Real.exp (κ * ⟪(m₂ : FeatureSpace d), (x : FeatureSpace d)⟫) ∂priorMeasure d) =
      ∫ w : ℝ, Real.exp (κ * w) ∂(priorMeasure d).map
        (fun x : FeatureSphere d ↦ ⟪(m₂ : FeatureSpace d), (x : FeatureSpace d)⟫) :=
    (integral_map (by fun_prop) hcont.aestronglyMeasurable).symm
  rw [h1, h2, map_inner_priorMeasure_eq m₁ m₂]

private lemma toSphere_eq_smul_priorMeasure {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (FeatureSpace d)).toSphere =
      ((volume : Measure (FeatureSpace d)).toSphere Set.univ) • priorMeasure d := by
  have := nontrivial_featureSpace hd
  have hne0 : (volume : Measure (FeatureSpace d)).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have htop : (volume : Measure (FeatureSpace d)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [priorMeasure_def, TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
    ENNReal.mul_inv_cancel hne0 htop, one_smul]

/-- Normalization constant $C_d(\kappa)$ of the von Mises--Fisher density with respect to the
Euclidean surface measure on $\mathcal{S}^{d-1}$ for $d \ge 1$ (and $0$ when $d = 0$). -/
def vmfNormalizer (d : ℕ) (κ : ℝ) : ℝ :=
  if hd : 1 ≤ d then
    (∫ x : FeatureSphere d,
      Real.exp (κ * ⟪(canonicalPole hd : FeatureSpace d), (x : FeatureSpace d)⟫)
      ∂(volume : Measure (FeatureSpace d)).toSphere)⁻¹
  else 0

/-- For any unit vector `m : FeatureSphere d`, `(vmfNormalizer d κ)⁻¹` equals the surface
integral of `exp (κ * ⟪m, x⟫)` over `FeatureSphere d`. -/
theorem inv_vmfNormalizer_eq_integral_toSphere {d : ℕ} (m : FeatureSphere d) (κ : ℝ) :
    (vmfNormalizer d κ)⁻¹ =
      ∫ x : FeatureSphere d,
        Real.exp (κ * ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫)
        ∂(volume : Measure (FeatureSpace d)).toSphere := by
  have hd : 1 ≤ d := one_le_of_featureSphere m
  simp only [vmfNormalizer, hd, ↓reduceDIte, inv_inv]
  rw [toSphere_eq_smul_priorMeasure hd, integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, integral_exp_inner_priorMeasure_eq (canonicalPole hd) m κ]

/-- At `κ = 0` and `1 ≤ d`, `(vmfNormalizer d 0)⁻¹` equals the surface area of
$\mathcal{S}^{d-1}$. -/
theorem inv_vmfNormalizer_zero {d : ℕ} (hd : 1 ≤ d) :
    (vmfNormalizer d 0)⁻¹ =
      ((volume : Measure (FeatureSpace d)).toSphere Set.univ).toReal := by
  have := isProbabilityMeasure_priorMeasure hd
  rw [inv_vmfNormalizer_eq_integral_toSphere (canonicalPole hd) 0,
    toSphere_eq_smul_priorMeasure hd, integral_smul_measure]
  simp [smul_eq_mul]

/-- For `1 ≤ d`, the normalization constant `vmfNormalizer d κ` is strictly positive. -/
theorem vmfNormalizer_pos {d : ℕ} (hd : 1 ≤ d) (κ : ℝ) : 0 < vmfNormalizer d κ := by
  have := nontrivial_featureSpace hd
  rw [← inv_pos, inv_vmfNormalizer_eq_integral_toSphere (canonicalPole hd) κ,
    toSphere_eq_smul_priorMeasure hd, integral_smul_measure, smul_eq_mul]
  have hsurf_pos : 0 < ((volume : Measure (FeatureSpace d)).toSphere Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  have hexp_pos : 0 < ∫ x : FeatureSphere d,
      Real.exp (κ * ⟪(canonicalPole hd : FeatureSpace d), (x : FeatureSpace d)⟫)
      ∂priorMeasure d := by
    simp_rw [← real_inner_smul_left, priorMeasure_def]
    exact TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_pos _
  exact mul_pos hsurf_pos hexp_pos

/-- Ratio `vmfNormalizer d 0 / vmfNormalizer d κ` equals the uniform-prior moment generating
integral `∫ exp (κ * ⟪m, x⟫) ∂priorMeasure d` for any direction `m : FeatureSphere d`. -/
theorem vmfNormalizer_zero_div_eq_integral_exp {d : ℕ} (m : FeatureSphere d) (κ : ℝ) :
    vmfNormalizer d 0 / vmfNormalizer d κ =
      ∫ x : FeatureSphere d,
        Real.exp (κ * ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫) ∂priorMeasure d := by
  have hd : 1 ≤ d := one_le_of_featureSphere m
  have := isProbabilityMeasure_priorMeasure hd
  have hc0 : vmfNormalizer d 0 ≠ 0 := (vmfNormalizer_pos hd 0).ne'
  have hcκ : vmfNormalizer d κ ≠ 0 := (vmfNormalizer_pos hd κ).ne'
  have hdiv : vmfNormalizer d 0 / vmfNormalizer d κ =
      (vmfNormalizer d κ)⁻¹ / (vmfNormalizer d 0)⁻¹ := by field_simp
  have hsurf_pos : 0 < ((volume : Measure (FeatureSpace d)).toSphere Set.univ).toReal := by
    have := nontrivial_featureSpace hd
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  rw [hdiv, inv_vmfNormalizer_eq_integral_toSphere m κ, inv_vmfNormalizer_zero hd,
    toSphere_eq_smul_priorMeasure hd, integral_smul_measure]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact mul_div_cancel_left₀ _ hsurf_pos.ne'

/-- Relative to `priorMeasure d`, `posteriorMeasure m κ` has density
`(vmfNormalizer d κ / vmfNormalizer d 0) * exp (κ * ⟪m, x⟫)` when `0 ≤ κ`. -/
theorem posteriorMeasure_eq_prior_withDensity {d : ℕ} (m : FeatureSphere d) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    posteriorMeasure m κ = (priorMeasure d).withDensity (fun x ↦
      ENNReal.ofReal (vmfNormalizer d κ / vmfNormalizer d 0 *
        Real.exp (κ * ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫))) := by
  have hd : 1 ≤ d := one_le_of_featureSphere m
  have hc0 : vmfNormalizer d 0 ≠ 0 := (vmfNormalizer_pos hd 0).ne'
  have hcκ : vmfNormalizer d κ ≠ 0 := (vmfNormalizer_pos hd κ).ne'
  rw [posteriorMeasure_def, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg m hκ,
    TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity,
    TauCeti.Probability.vonMisesFisherNaturalPDF_def,
    TauCeti.Probability.vonMisesFisherNaturalPDFReal_def, ← priorMeasure_def]
  congr 1; ext x
  simp_rw [real_inner_smul_left, ← vmfNormalizer_zero_div_eq_integral_exp m κ]
  congr 1; field_simp

/-- Relative to the Euclidean surface measure on $\mathcal{S}^{d-1}$, `posteriorMeasure m κ` has
density $C_d(\kappa) \exp(\kappa \langle \mathbf{m}, \mathbf{x} \rangle)$ when $0 \le \kappa$. -/
theorem posteriorMeasure_eq_toSphere_withDensity {d : ℕ} (m : FeatureSphere d) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    posteriorMeasure m κ = (volume : Measure (FeatureSpace d)).toSphere.withDensity (fun x ↦
      ENNReal.ofReal (vmfNormalizer d κ *
        Real.exp (κ * ⟪(m : FeatureSpace d), (x : FeatureSpace d)⟫))) := by
  have hd : 1 ≤ d := one_le_of_featureSphere m
  have hc0 : 0 < vmfNormalizer d 0 := vmfNormalizer_pos hd 0
  have hsurf : (volume : Measure (FeatureSpace d)).toSphere Set.univ =
      ENNReal.ofReal ((vmfNormalizer d 0)⁻¹) := by
    rw [inv_vmfNormalizer_zero hd, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ext s hs
  rw [posteriorMeasure_eq_prior_withDensity m hκ, toSphere_eq_smul_priorMeasure hd,
    withDensity_smul_measure, smul_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    smul_eq_mul, ← lintegral_const_mul _ (by fun_prop), hsurf]
  refine setLIntegral_congr_fun hs (fun x _ ↦ ?_)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc0.le)]
  congr 1; field_simp [hc0.ne']

/-! ### Measurability helpers & Bayes' rule -/

private lemma measurable_map_prodMk_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : α → Measure β} [∀ a, IsFiniteMeasure (μ a)] (hμ : Measurable μ) :
    Measurable (fun a : α ↦ (μ a).map (fun b ↦ (a, b))) := by
  have : ∀ a : α, IsFiniteMeasure ((μ a).map (fun b ↦ (a, b))) :=
    fun a ↦ Measure.isFiniteMeasure_map (μ a) _
  refine Measurable.measure_of_isPiSystem (S := Set.image2 (· ×ˢ ·) {s | MeasurableSet s}
      {t | MeasurableSet t}) generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have heq : (fun a : α ↦ ((μ a).map (fun b ↦ (a, b))) (s ×ˢ t)) =
        fun a ↦ s.indicator (fun a' ↦ μ a' t) a := by
      ext a; rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
      by_cases ha : a ∈ s <;> simp [ha]
    rw [heq]; exact ((Measure.measurable_coe ht).comp hμ).indicator hs
  · have heq : (fun a : α ↦ ((μ a).map (fun b ↦ (a, b))) Set.univ) = fun a ↦ μ a Set.univ := by
      ext a; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
    rw [heq]; exact (Measure.measurable_coe MeasurableSet.univ).comp hμ

private lemma measurable_map_prodMk_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : α → Measure β} [∀ a, IsFiniteMeasure (μ a)] (hμ : Measurable μ) :
    Measurable (fun a : α ↦ (μ a).map (fun b ↦ (b, a))) := by
  have heq : (fun a : α ↦ (μ a).map (fun b ↦ (b, a))) =
      (Measure.map Prod.swap) ∘ (fun a : α ↦ (μ a).map (fun b ↦ (a, b))) := by
    ext a : 1; simp only [Function.comp_apply]; rw [Measure.map_map measurable_swap (by fun_prop)]
    rfl
  rw [heq]; exact (Measure.measurable_map _ measurable_swap).comp (measurable_map_prodMk_left hμ)

private lemma measurable_posteriorMeasure_right {d : ℕ} (κ : ℝ) :
    Measurable (fun m : FeatureSphere d ↦ posteriorMeasure m κ) :=
  TauCeti.Probability.measurable_vonMisesFisherMeasure.comp (measurable_id.prodMk measurable_const)

private lemma measurable_messageMeasure_right {d : ℕ} (κ : ℝ) :
    Measurable (fun h : FeatureSphere d ↦ messageMeasure h κ) :=
  measurable_posteriorMeasure_right κ

/-- Joint probability measure of `(h, m)` under `h ~ priorMeasure d` and
`m ~ messageMeasure h κ`. -/
def jointPrefMsgMeasure (d : ℕ) (κ : ℝ) : Measure (FeatureSphere d × FeatureSphere d) :=
  (priorMeasure d).bind (fun h ↦ (messageMeasure h κ).map (fun m ↦ (h, m)))

theorem jointPrefMsgMeasure_def (d : ℕ) (κ : ℝ) :
    jointPrefMsgMeasure d κ =
      (priorMeasure d).bind (fun h ↦ (messageMeasure h κ).map (fun m ↦ (h, m))) := by rfl

/-- For `1 ≤ d` and `0 ≤ κ`, `jointPrefMsgMeasure d κ` is a probability measure. -/
theorem isProbabilityMeasure_jointPrefMsgMeasure {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (jointPrefMsgMeasure d κ) := by
  have := isProbabilityMeasure_priorMeasure hd
  rw [jointPrefMsgMeasure_def]
  refine isProbabilityMeasure_bind
    (measurable_map_prodMk_left (measurable_messageMeasure_right κ)).aemeasurable
    (Filter.Eventually.of_forall fun h ↦ ?_)
  have := isProbabilityMeasure_messageMeasure h hκ
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Explicit density of `jointPrefMsgMeasure d κ` with respect to the product of uniform priors. -/
theorem jointPrefMsgMeasure_eq_prod_withDensity {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    jointPrefMsgMeasure d κ =
      ((priorMeasure d).prod (priorMeasure d)).withDensity (fun p ↦
        ENNReal.ofReal (vmfNormalizer d κ / vmfNormalizer d 0 *
          Real.exp (κ * ⟪(p.1 : FeatureSpace d), (p.2 : FeatureSpace d)⟫))) := by
  have := isProbabilityMeasure_priorMeasure hd
  set w : FeatureSphere d × FeatureSphere d → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (vmfNormalizer d κ / vmfNormalizer d 0 *
      Real.exp (κ * ⟪(p.1 : FeatureSpace d), (p.2 : FeatureSpace d)⟫))
  have hw : Measurable w := by fun_prop
  ext s hs
  rw [jointPrefMsgMeasure_def,
    Measure.bind_apply hs
      (measurable_map_prodMk_left (measurable_messageMeasure_right κ)).aemeasurable,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hw.indicator hs).aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  have hmh : messageMeasure h κ = posteriorMeasure h κ := by
    rw [messageMeasure_def, posteriorMeasure_def]
  rw [Measure.map_apply (by fun_prop) hs, hmh, posteriorMeasure_eq_prior_withDensity h hκ,
    withDensity_apply _ (hs.preimage (by fun_prop)),
    ← lintegral_indicator (hs.preimage (by fun_prop))]
  refine lintegral_congr fun m ↦ ?_
  by_cases hm : (h, m) ∈ s <;> simp [hm, w]

/-- Bayes' posterior symmetry theorem: under the uniform prior and von Mises--Fisher channel,
sampling `h ~ priorMeasure d` then `m ~ messageMeasure h κ` yields the exact same joint law on
`(h, m)` as sampling `m ~ priorMeasure d` then `h ~ posteriorMeasure m κ`. -/
theorem jointPrefMsgMeasure_eq_bind_posterior {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    jointPrefMsgMeasure d κ =
      (priorMeasure d).bind (fun m ↦ (posteriorMeasure m κ).map (fun h ↦ (h, m))) := by
  have := isProbabilityMeasure_priorMeasure hd
  set w : FeatureSphere d × FeatureSphere d → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (vmfNormalizer d κ / vmfNormalizer d 0 *
      Real.exp (κ * ⟪(p.1 : FeatureSpace d), (p.2 : FeatureSpace d)⟫))
  have hw : Measurable w := by fun_prop
  rw [jointPrefMsgMeasure_eq_prod_withDensity hd hκ]
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod_symm _ (hw.indicator hs).aemeasurable,
    Measure.bind_apply hs
      (measurable_map_prodMk_right (measurable_posteriorMeasure_right κ)).aemeasurable]
  refine lintegral_congr fun m ↦ ?_
  rw [Measure.map_apply (by fun_prop) hs, posteriorMeasure_eq_prior_withDensity m hκ,
    withDensity_apply _ (hs.preimage (by fun_prop)),
    ← lintegral_indicator (hs.preimage (by fun_prop))]
  refine lintegral_congr fun h ↦ ?_
  by_cases hh : (h, m) ∈ s <;> simp [hh, w, real_inner_comm]

/-- For `1 ≤ d` and `0 ≤ κ`, the message marginal of `jointPrefMsgMeasure d κ` is the uniform
prior `priorMeasure d`. -/
theorem map_snd_jointPrefMsgMeasure {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    (jointPrefMsgMeasure d κ).map Prod.snd = priorMeasure d := by
  rw [jointPrefMsgMeasure_eq_bind_posterior hd hκ,
    Measure.map_bind
      (measurable_map_prodMk_right (measurable_posteriorMeasure_right κ)).aemeasurable
      measurable_snd.aemeasurable]
  have hcongr : (fun m : FeatureSphere d ↦
      ((posteriorMeasure m κ).map (fun h ↦ (h, m))).map Prod.snd) = Measure.dirac := by
    ext m s hs
    have := isProbabilityMeasure_posteriorMeasure m hκ
    rw [Measure.map_map measurable_snd (by fun_prop), Function.comp_def]
    simp [Measure.map_const]
  rw [hcongr, Measure.bind_dirac]

/-- For `0 ≤ κ`, the preference marginal of `jointPrefMsgMeasure d κ` is the uniform
prior `priorMeasure d`. -/
theorem map_fst_jointPrefMsgMeasure {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    (jointPrefMsgMeasure d κ).map Prod.fst = priorMeasure d := by
  rw [jointPrefMsgMeasure_def,
    Measure.map_bind
      (measurable_map_prodMk_left (measurable_messageMeasure_right κ)).aemeasurable
      measurable_fst.aemeasurable]
  have hcongr : (fun h : FeatureSphere d ↦
      ((messageMeasure h κ).map (fun m ↦ (h, m))).map Prod.fst) = Measure.dirac := by
    ext h s hs
    have := isProbabilityMeasure_messageMeasure h hκ
    rw [Measure.map_map measurable_fst (by fun_prop), Function.comp_def]
    simp [Measure.map_const]
  rw [hcongr, Measure.bind_dirac]

/-! ### Product utility, recommendation menu, and user objective -/

/-- Alignment utility $u(\boldsymbol\theta, \mathbf{h}) = \langle \mathbf{h}, \boldsymbol\theta
\rangle$ derived by a user with preference $\mathbf{h}$ from a product $\boldsymbol\theta$. -/
def productUtility {d : ℕ} (h θ : FeatureSphere d) : ℝ :=
  ⟪(h : FeatureSpace d), (θ : FeatureSpace d)⟫

theorem productUtility_def {d : ℕ} :
    productUtility (d := d) =
      fun h θ : FeatureSphere d ↦ ⟪(h : FeatureSpace d), (θ : FeatureSpace d)⟫ := by rfl

@[simp]
theorem productUtility_apply {d : ℕ} (h θ : FeatureSphere d) :
    productUtility h θ = ⟪(h : FeatureSpace d), (θ : FeatureSpace d)⟫ := by rfl

/-- Equivalent squared-distance form $u(\boldsymbol\theta, \mathbf{h}) = 1 - \frac{1}{2}
\|\boldsymbol\theta - \mathbf{h}\|_2^2$ on the unit sphere. -/
theorem productUtility_eq_one_sub_half_norm_sub_sq {d : ℕ} (h θ : FeatureSphere d) :
    productUtility h θ = 1 - (1 / 2 : ℝ) * ‖(θ : FeatureSpace d) - (h : FeatureSpace d)‖ ^ 2 := by
  rw [productUtility_apply, norm_sub_sq_real, norm_eq_of_mem_sphere θ, norm_eq_of_mem_sphere h,
    real_inner_comm]
  ring

/-- Product utility on the unit sphere lies in $[-1, 1]$. -/
theorem abs_productUtility_le_one {d : ℕ} (h θ : FeatureSphere d) :
    |productUtility h θ| ≤ 1 := by
  rw [productUtility_apply]
  calc
    |⟪(h : FeatureSpace d), (θ : FeatureSpace d)⟫| ≤
        ‖(h : FeatureSpace d)‖ * ‖(θ : FeatureSpace d)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_eq_of_mem_sphere h, norm_eq_of_mem_sphere θ, mul_one]

/-- Conditional distribution of an $n$-item recommendation menu sampled i.i.d. from
`posteriorMeasure m κ`. -/
def menuMeasure {d : ℕ} (m : FeatureSphere d) (κ : ℝ) (n : ℕ) :
    Measure (Fin n → FeatureSphere d) :=
  Measure.pi (fun _ : Fin n ↦ posteriorMeasure m κ)

theorem menuMeasure_def {d : ℕ} (m : FeatureSphere d) (κ : ℝ) (n : ℕ) :
    menuMeasure m κ n = Measure.pi (fun _ : Fin n ↦ posteriorMeasure m κ) := by rfl

instance instIsFiniteMeasureMenuMeasure {d : ℕ} (m : FeatureSphere d) (κ : ℝ) (n : ℕ) :
    IsFiniteMeasure (menuMeasure m κ n) := by
  rw [menuMeasure_def]; infer_instance

/-- For `0 ≤ κ`, the i.i.d. menu measure `menuMeasure m κ n` is a probability measure. -/
theorem isProbabilityMeasure_menuMeasure {d : ℕ} (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ)
    (n : ℕ) : IsProbabilityMeasure (menuMeasure m κ n) := by
  have := isProbabilityMeasure_posteriorMeasure m hκ
  rw [menuMeasure_def]; infer_instance

/-- Maximum product utility $\max_{i \in [n]} \langle \mathbf{h}, \boldsymbol\theta_i \rangle$
achieved over an $n$-item menu (returning `0` on an empty menu `n = 0`). -/
def menuMaxUtility {d n : ℕ} (h : FeatureSphere d) (θs : Fin n → FeatureSphere d) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ productUtility h (θs i))
  else 0

/-- For `0 < n`, `menuMaxUtility` equals `Finset.univ.sup'` over the $n$ menu items. -/
theorem menuMaxUtility_of_pos {d n : ℕ} (hn : 0 < n) (h : FeatureSphere d)
    (θs : Fin n → FeatureSphere d) :
    menuMaxUtility h θs =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun i ↦ productUtility h (θs i)) := by
  simp [menuMaxUtility, hn]

@[simp]
theorem menuMaxUtility_zero {d : ℕ} (h : FeatureSphere d) (θs : Fin 0 → FeatureSphere d) :
    menuMaxUtility h θs = 0 := by simp [menuMaxUtility]

@[simp]
theorem menuMaxUtility_one {d : ℕ} (h : FeatureSphere d) (θs : Fin 1 → FeatureSphere d) :
    menuMaxUtility h θs = productUtility h (θs 0) := by
  rw [menuMaxUtility_of_pos zero_lt_one]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; rfl)
    (Finset.le_sup' (fun i : Fin 1 ↦ productUtility h (θs i)) (Finset.mem_univ 0))

/-- Maximum menu utility is bounded in absolute value by `1`. -/
theorem abs_menuMaxUtility_le_one {d n : ℕ} (h : FeatureSphere d) (θs : Fin n → FeatureSphere d) :
    |menuMaxUtility h θs| ≤ 1 := by
  by_cases hn : 0 < n
  · rw [menuMaxUtility_of_pos hn, abs_le]
    refine ⟨?_, Finset.sup'_le _ _ fun i _ ↦ (abs_le.mp (abs_productUtility_le_one h (θs i))).2⟩
    exact (abs_le.mp (abs_productUtility_le_one h (θs ⟨0, hn⟩))).1.trans
      (Finset.le_sup' (fun i : Fin n ↦ productUtility h (θs i)) (Finset.mem_univ ⟨0, hn⟩))
  · simp [menuMaxUtility, hn]

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ g i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hg i (Finset.mem_singleton_self i)
  | cons i t hit htn ih =>
    simp_rw [Finset.sup'_cons htn]
    exact (hg i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

theorem measurable_menuMaxUtility_of_measurable {α : Type*} [MeasurableSpace α] {d n : ℕ}
    {g : α → FeatureSphere d} {θs : α → Fin n → FeatureSphere d} (hg : Measurable g)
    (hθs : Measurable θs) : Measurable (fun a ↦ menuMaxUtility (g a) (θs a)) := by
  by_cases hn : 0 < n
  · have heq : (fun a ↦ menuMaxUtility (g a) (θs a)) =
        fun a ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ productUtility (g a) (θs a i)) := by
      ext a; exact menuMaxUtility_of_pos hn (g a) (θs a)
    rw [heq]; refine measurable_finset_sup' _ _ fun i _ ↦ ?_
    have hi : Measurable (fun a ↦ θs a i) := (measurable_pi_iff.mp hθs) i
    simp only [productUtility_apply]; fun_prop
  · have heq : (fun a ↦ menuMaxUtility (g a) (θs a)) = fun _ ↦ 0 := by
      ext a; simp [menuMaxUtility, hn]
    rw [heq]; exact measurable_const

theorem measurable_menuMaxUtility {d n : ℕ} :
    Measurable (fun p : FeatureSphere d × (Fin n → FeatureSphere d) ↦ menuMaxUtility p.1 p.2) :=
  measurable_menuMaxUtility_of_measurable measurable_fst measurable_snd

private lemma measurable_menuMeasure {d : ℕ} (κ : ℝ) (n : ℕ) :
    Measurable (fun m : FeatureSphere d ↦ menuMeasure m κ n) := by
  have hpi : IsPiSystem
      (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s : Set (FeatureSphere d) |
        MeasurableSet s}) := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    refine ⟨fun i ↦ s₁ i ∩ s₂ i, fun i _ ↦ show MeasurableSet (s₁ i ∩ s₂ i) from
      (hs₁ i (Set.mem_univ i)).inter (hs₂ i (Set.mem_univ i)), ?_⟩
    ext f; simp [forall_and]
  refine Measurable.measure_of_isPiSystem
    (S := Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s | MeasurableSet s})
    generateFrom_pi.symm hpi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩; simp only [menuMeasure_def, Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_posteriorMeasure_right κ)
  · have huniv : (Set.univ : Set (Fin n → FeatureSphere d)) =
        Set.pi Set.univ (fun _ : Fin n ↦ Set.univ) := by simp
    simp only [menuMeasure_def, huniv, Measure.pi_pi]
    exact Finset.measurable_prod _ fun _ _ ↦
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_posteriorMeasure_right κ)

private lemma measurable_menu_triple {d : ℕ} (κ : ℝ) (n : ℕ) :
    Measurable (fun p : FeatureSphere d × FeatureSphere d ↦
      (menuMeasure p.2 κ n).map (fun θs ↦ (p.1, p.2, θs))) := by
  let μ : FeatureSphere d × FeatureSphere d → Measure (Fin n → FeatureSphere d) :=
    fun p ↦ menuMeasure p.2 κ n
  have hμ : Measurable μ := (measurable_menuMeasure (d := d) κ n).comp measurable_snd
  let e := MeasurableEquiv.prodAssoc
    (α := FeatureSphere d) (β := FeatureSphere d) (γ := Fin n → FeatureSphere d)
  have heq : (fun p : FeatureSphere d × FeatureSphere d ↦
      (menuMeasure p.2 κ n).map (fun θs ↦ (p.1, p.2, θs))) =
      (Measure.map e) ∘ (fun p ↦ (μ p).map (fun θs ↦ (p, θs))) := by
    ext ⟨h, m⟩ : 1; simp only [Function.comp_apply, μ]
    rw [Measure.map_map e.measurable (by fun_prop)]; rfl
  rw [heq]; exact (Measure.measurable_map _ e.measurable).comp (measurable_map_prodMk_left hμ)

/-- Full three-stage interaction measure on `(h, m, θs)` obtained by sampling `h ~ priorMeasure d`,
`m ~ messageMeasure h κ`, and `θs ~ menuMeasure m κ n`. -/
def interactionMeasure (d : ℕ) (κ : ℝ) (n : ℕ) :
    Measure (FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d)) :=
  (priorMeasure d).bind (fun h ↦
    (messageMeasure h κ).bind (fun m ↦ (menuMeasure m κ n).map (fun θs ↦ (h, m, θs))))

theorem interactionMeasure_def (d : ℕ) (κ : ℝ) (n : ℕ) :
    interactionMeasure d κ n =
      (priorMeasure d).bind (fun h ↦
        (messageMeasure h κ).bind (fun m ↦ (menuMeasure m κ n).map (fun θs ↦ (h, m, θs)))) := by rfl

/-- Equivalent two-stage presentation of `interactionMeasure` via `jointPrefMsgMeasure`. -/
theorem interactionMeasure_eq_jointPrefMsgMeasure_bind (d : ℕ) (κ : ℝ) (n : ℕ) :
    interactionMeasure d κ n =
      (jointPrefMsgMeasure d κ).bind
        (fun p ↦ (menuMeasure p.2 κ n).map (fun θs ↦ (p.1, p.2, θs))) := by
  rw [jointPrefMsgMeasure_def,
    Measure.bind_bind (measurable_map_prodMk_left (measurable_messageMeasure_right κ)).aemeasurable
      (measurable_menu_triple κ n).aemeasurable, interactionMeasure_def]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun h ↦ ?_)
  symm
  exact Measure.bind_map (by fun_prop) (measurable_menu_triple κ n).aemeasurable

/-- For `1 ≤ d` and `0 ≤ κ`, `interactionMeasure d κ n` is a probability measure. -/
theorem isProbabilityMeasure_interactionMeasure {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (n : ℕ) : IsProbabilityMeasure (interactionMeasure d κ n) := by
  rw [interactionMeasure_eq_jointPrefMsgMeasure_bind]
  have := isProbabilityMeasure_jointPrefMsgMeasure hd hκ
  refine isProbabilityMeasure_bind (measurable_menu_triple κ n).aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have := isProbabilityMeasure_menuMeasure p.2 hκ n
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem measurable_posterior_prod_menu {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    Measurable (fun m : FeatureSphere d ↦
      ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (fun q ↦ (q.1, m, q.2))) := by
  have hprob : ∀ m : FeatureSphere d,
      IsProbabilityMeasure ((posteriorMeasure m κ).prod (menuMeasure m κ n)) := fun m ↦ by
    have := isProbabilityMeasure_posteriorMeasure m hκ
    have := isProbabilityMeasure_menuMeasure m hκ n
    infer_instance
  have hfin : ∀ m : FeatureSphere d,
      IsFiniteMeasure ((posteriorMeasure m κ).prod (menuMeasure m κ n)) := fun _ ↦ inferInstance
  have hprod : Measurable (fun m : FeatureSphere d ↦
      (posteriorMeasure m κ).prod (menuMeasure m κ n)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := Set.image2 (· ×ˢ ·) {a | MeasurableSet a} {b | MeasurableSet b})
      generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hmul : (fun m : FeatureSphere d ↦
        ((posteriorMeasure m κ).prod (menuMeasure m κ n)) (a ×ˢ b)) =
        fun m ↦ posteriorMeasure m κ a * menuMeasure m κ n b := by
      ext m; have := isProbabilityMeasure_menuMeasure m hκ n; exact Measure.prod_prod a b
    rw [hmul]
    exact ((Measure.measurable_coe ha).comp (measurable_posteriorMeasure_right κ)).mul
      ((Measure.measurable_coe hb).comp (measurable_menuMeasure κ n))
  let sw : FeatureSphere d × (FeatureSphere d × (Fin n → FeatureSphere d)) →
      FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d) := fun r ↦ (r.2.1, r.1, r.2.2)
  have hsw : Measurable sw := by fun_prop
  have heq : (fun m : FeatureSphere d ↦
      ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (fun q ↦ (q.1, m, q.2))) =
      (Measure.map sw) ∘
        (fun m ↦ ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (fun q ↦ (m, q))) := by
    ext m : 1; simp only [Function.comp_apply]; rw [Measure.map_map hsw (by fun_prop)]; rfl
  rw [heq]; exact (Measure.measurable_map _ hsw).comp (measurable_map_prodMk_left hprod)

/-- Bayesian disintegration of the three-stage interaction: for `1 ≤ d` and `0 ≤ κ`, sampling
`(h, m, θs)` under `interactionMeasure d κ n` is identical to sampling `m ~ priorMeasure d` and
then conditionally independent `h ~ posteriorMeasure m κ` and `θs ~ menuMeasure m κ n`. -/
theorem interactionMeasure_eq_bind_posterior_prod_menu {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (n : ℕ) :
    interactionMeasure d κ n =
      (priorMeasure d).bind (fun m ↦
        ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (fun q ↦ (q.1, m, q.2))) := by
  rw [interactionMeasure_eq_jointPrefMsgMeasure_bind,
    jointPrefMsgMeasure_eq_bind_posterior hd hκ,
    Measure.bind_bind
      (measurable_map_prodMk_right (measurable_posteriorMeasure_right κ)).aemeasurable
      (measurable_menu_triple κ n).aemeasurable]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  have := isProbabilityMeasure_posteriorMeasure m hκ
  have := isProbabilityMeasure_menuMeasure m hκ n
  rw [Measure.bind_map (by fun_prop) (measurable_menu_triple κ n).aemeasurable]
  dsimp only
  have hm_meas : Measurable (fun a : FeatureSphere d ↦
      (menuMeasure m κ n).map (fun θs ↦ (a, m, θs))) := by
    simpa [Function.comp_def] using
      (measurable_menu_triple κ n).comp (measurable_id.prodMk (measurable_const (a := m)))
  ext s hs
  rw [Measure.bind_apply hs hm_meas.aemeasurable,
    Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun h ↦ ?_
  rw [Measure.map_apply (by fun_prop) hs]; rfl

/-- Expected product utility $\mathbb{E}[\max_{i \in [n]} \langle \mathbf{h}, \boldsymbol\theta_i
\rangle]$ over the three-stage interaction. -/
def expectedMenuUtility (d : ℕ) (κ : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, menuMaxUtility ω.1 ω.2.2 ∂interactionMeasure d κ n

theorem expectedMenuUtility_def (d : ℕ) (κ : ℝ) (n : ℕ) :
    expectedMenuUtility d κ n = ∫ ω, menuMaxUtility ω.1 ω.2.2 ∂interactionMeasure d κ n := by rfl

/-- Expected Kullback--Leibler divergence $\mathbb{E}_{\mathbf{h}, \mathbf{m}}[D_{\mathrm{KL}}
(q_\kappa(\cdot \mid \mathbf{m}) \Vert p)]$ quantifying information gain. -/
def expectedCommKL (d : ℕ) (κ : ℝ) : ℝ :=
  ∫ p, (InformationTheory.klDiv (posteriorMeasure p.2 κ) (priorMeasure d)).toReal
    ∂jointPrefMsgMeasure d κ

theorem expectedCommKL_def (d : ℕ) (κ : ℝ) :
    expectedCommKL d κ =
      ∫ p, (InformationTheory.klDiv (posteriorMeasure p.2 κ) (priorMeasure d)).toReal
        ∂jointPrefMsgMeasure d κ := by rfl

/-- User net objective $\mathcal{P}_d(\kappa, n)$ combining expected menu utility, search cost
$\lambda_s \log n$, and communication cost $\lambda_c \mathbb{E}[D_{\mathrm{KL}}]$. -/
def payoff (d : ℕ) (lam_s lam_c κ : ℝ) (n : ℕ) : ℝ :=
  expectedMenuUtility d κ n - lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ

theorem payoff_def (d : ℕ) (lam_s lam_c κ : ℝ) (n : ℕ) :
    payoff d lam_s lam_c κ n =
      expectedMenuUtility d κ n - lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ := by rfl

/-- At zero communication precision `κ = 0` and singleton menu `n = 1`, the expected net payoff
vanishes (`payoff d lam_s lam_c 0 1 = 0`). -/
theorem payoff_zero_one {d : ℕ} (hd : 1 ≤ d) (lam_s lam_c : ℝ) :
    payoff d lam_s lam_c 0 1 = 0 := by
  have := isProbabilityMeasure_priorMeasure hd
  have hkl : expectedCommKL d 0 = 0 := by simp [expectedCommKL_def]
  have hmenu : expectedMenuUtility d 0 1 = 0 := by
    rw [expectedMenuUtility_def, interactionMeasure_eq_bind_posterior_prod_menu hd le_rfl 1]
    set f : FeatureSphere d × FeatureSphere d × (Fin 1 → FeatureSphere d) → ℝ :=
      fun ω ↦ menuMaxUtility ω.1 ω.2.2
    have hf_meas : Measurable f :=
      measurable_menuMaxUtility_of_measurable measurable_fst (measurable_snd.comp measurable_snd)
    have hprob := isProbabilityMeasure_interactionMeasure hd (κ := 0) le_rfl 1
    rw [interactionMeasure_eq_bind_posterior_prod_menu hd le_rfl 1] at hprob
    have hf_int : Integrable f ((priorMeasure d).bind (fun m ↦
        ((posteriorMeasure m 0).prod (menuMeasure m 0 1)).map (fun q ↦ (q.1, m, q.2)))) := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simpa [Real.norm_eq_abs, f] using abs_menuMaxUtility_le_one ω.1 ω.2.2
    rw [Measure.integral_bind (measurable_posterior_prod_menu le_rfl 1).aemeasurable hf_int]
    have hinner : ∀ m : FeatureSphere d,
        ∫ ω, f ω ∂(((posteriorMeasure m 0).prod (menuMeasure m 0 1)).map
          (fun q ↦ (q.1, m, q.2))) = 0 := by
      intro m
      rw [integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
      simp only [posteriorMeasure_zero, f, menuMaxUtility_one]
      have hprod_int : Integrable (fun q : FeatureSphere d × (Fin 1 → FeatureSphere d) ↦
          productUtility q.1 (q.2 0)) ((priorMeasure d).prod (menuMeasure m 0 1)) := by
        have := isProbabilityMeasure_menuMeasure m (κ := 0) le_rfl 1
        refine Integrable.of_bound (by simp only [productUtility_apply]; fun_prop) 1
          (Filter.Eventually.of_forall fun q ↦ ?_)
        simpa [Real.norm_eq_abs] using abs_productUtility_le_one q.1 (q.2 0)
      rw [integral_prod _ hprod_int]
      have hzero : ∀ h : FeatureSphere d,
          ∫ θs : Fin 1 → FeatureSphere d, productUtility h (θs 0) ∂menuMeasure m 0 1 = 0 := by
        intro h
        have hpres : (menuMeasure m 0 1).map (fun θs : Fin 1 → FeatureSphere d ↦ θs 0) =
            priorMeasure d := by
          rw [menuMeasure_def]; simp only [posteriorMeasure_zero]
          exact (measurePreserving_eval (fun _ : Fin 1 ↦ priorMeasure d) 0).map_eq
        have heval : ∫ θs : Fin 1 → FeatureSphere d,
            productUtility h (θs 0) ∂menuMeasure m 0 1 =
            ∫ θ : FeatureSphere d, productUtility h θ ∂priorMeasure d := by
          rw [← hpres, integral_map (measurable_pi_apply 0).aemeasurable
            (by rw [productUtility_def]; fun_prop)]
        rw [heval]; simp_rw [productUtility_apply, priorMeasure_def]
        have hcoe_int : Integrable (fun θ : FeatureSphere d ↦ (θ : FeatureSpace d))
            (TauCeti.Probability.uniformSphereMeasure (FeatureSpace d)) :=
          Integrable.of_bound (by fun_prop) 1
            (Filter.Eventually.of_forall fun θ ↦ le_of_eq (norm_eq_of_mem_sphere θ))
        have hclm := (innerSL ℝ (h : FeatureSpace d)).integral_comp_comm hcoe_int
        simpa [TauCeti.Probability.integral_coe_uniformSphereMeasure] using hclm
      simp_rw [hzero, integral_zero]
    simp_rw [hinner, integral_zero]
  simp [payoff_def, hmenu, hkl]

end Papers.arxiv_2605_23944

end
end
