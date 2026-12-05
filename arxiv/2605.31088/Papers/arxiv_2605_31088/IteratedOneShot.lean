module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Renewal.CramerLundberg
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Iterated One-Shot Reflection Couplings for Gaussian Markov Chains

Formalization of Sections 5.1 and 5.2 of `arXiv:2605.31088` (*On couplings for kinetic Langevin
diffusions* by Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven) under standard Lean axioms.

## Main declarations

* `reflectionCouplingE`, `reflectionCouplingDir`, `reflectionCouplingProb`,
  `reflectionCouplingNoise`, `reflectionCouplingPair`, `reflectionCouplingKernel`: one-step
  Gaussian reflection coupling, Gaussian marginals, TV optimality, and Markov kernel (Sec. 5.1.1).
* `autoregressiveChain`, `iteratedOneShotPair`, `iteratedOneShotE`, `iteratedOneShotDir`,
  `iteratedOneShotProb`, `iteratedOneShotTildeNoise`, `CanonicalOneShotSpace`,
  `canonicalOneShotMeasure`: iterated one-shot coupling, canonical realization, stickiness,
  marginal and `markovChainLaw` identifications, and one-step rejection rate (Sec. 5.1.2).
* `linearChainProd`, `linearIteratedOneShot_rejection_iff`,
  `ae_linearIteratedOneShot_rejection_equivalences`, `linearIteratedOneShot_dir_eq`,
  `ae_linearIteratedOneShot_dir_eq`, `integral_stdNormalPDF_reflection_stdNormalCDF` (Sec. 5.2.1).
* `iteratedOneShotTheta`, `linearIteratedOneShot_ne_prob`,
  `markovChainLaw_reflectionCouplingKernel_ne_prob`: exact $n$-step non-meeting probability for
  linear Gaussian Markov chains under iterated one-shot coupling (Sec. 5.2.2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_31088

/-! ### 1. One-Step Gaussian Reflection Coupling (Section 5.1.1) -/

section ReflectionCoupling

/-- Canonical `[0, 1]` uniform measure `uniformMeasure 0 1` equals restricted Lebesgue measure. -/
theorem uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Set.Icc 0 1) := by
  rw [uniformMeasure_eq_smul, show ENNReal.ofReal (1 - 0 : ℝ) = 1 by simp, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

theorem uniformMeasure_zero_one_real_Iic {p : ℝ} (hp : 0 ≤ p) :
    (uniformMeasure 0 1).real (Set.Iic p) = min 1 p := by
  rw [← cdf_eq_real, cdf_uniformMeasure zero_lt_one]
  split_ifs with h0 h1
  · obtain rfl : p = 0 := le_antisymm h0 hp; simp
  · exact (min_eq_left h1).symm
  · push Not at h0 h1; rw [sub_zero, sub_zero, div_one, min_eq_right h1.le]

theorem uniformMeasure_zero_one_Iic {p : ℝ} (hp : 0 ≤ p) :
    uniformMeasure 0 1 (Set.Iic p) = ENNReal.ofReal (min 1 p) := by
  rw [← uniformMeasure_zero_one_real_Iic hp, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem uniformMeasure_zero_one_Ioi {p : ℝ} (hp : 0 ≤ p) :
    uniformMeasure 0 1 (Set.Ioi p) = ENNReal.ofReal (1 - min 1 p) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, uniformMeasure_zero_one_Iic hp,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (le_min zero_le_one hp)]

theorem uniformMeasure_zero_one_real_Ioi {p : ℝ} (hp : 0 ≤ p) :
    (uniformMeasure 0 1).real (Set.Ioi p) = 1 - min 1 p := by
  rw [measureReal_def, uniformMeasure_zero_one_Ioi hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_left 1 p))]

private lemma hasLaw_comp_measurable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {X : Ω → α} {μ : Measure α} {f : α → β}
    (hX : HasLaw X μ P) (hf : Measurable f) : HasLaw (fun ω ↦ f (X ω)) (μ.map f) P :=
  ⟨hf.comp_aemeasurable hX.aemeasurable, by
    change P.map (f ∘ X) = μ.map f
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX.aemeasurable, hX.map_eq]⟩

private lemma integrable_and_integral_one_of_prob_withDensity {X : Type*} [MeasurableSpace X]
    {ρ μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hμ : μ = ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Integrable f ρ ∧ ∫ x, f x ∂ρ = 1 := by
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂ρ < ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ]
    exact measure_lt_top μ Set.univ
  have hfi : Integrable f ρ := ⟨hf.aestronglyMeasurable, by
    simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 _)] using hlt⟩
  refine ⟨hfi, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) zero_le_one).mp ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)
  rwa [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ,
    ← ENNReal.ofReal_one] at h

section NoDecidableEq
variable {ι : Type*} [Fintype ι]

/-- Unit direction $e = E / \|E\|$ when $E \neq 0$, and $0$ when $E = 0$. -/
def reflectionCouplingDir (E : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := ‖E‖⁻¹ • E
theorem reflectionCouplingDir_def (E : EuclideanSpace ℝ ι) :
    reflectionCouplingDir E = ‖E‖⁻¹ • E := by rfl
@[simp] theorem reflectionCouplingDir_zero :
    reflectionCouplingDir (0 : EuclideanSpace ℝ ι) = 0 := by simp [reflectionCouplingDir]
@[simp] theorem norm_reflectionCouplingDir_of_ne_zero {E : EuclideanSpace ℝ ι} (hE : E ≠ 0) :
    ‖reflectionCouplingDir E‖ = 1 := by
  have hpos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  rw [reflectionCouplingDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']
@[simp] theorem norm_smul_reflectionCouplingDir (E : EuclideanSpace ℝ ι) :
    ‖E‖ • reflectionCouplingDir E = E := by
  by_cases hE : E = 0
  · subst hE; simp
  · rw [reflectionCouplingDir_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hE), one_smul]
theorem norm_mul_inner_reflectionCouplingDir (E z : EuclideanSpace ℝ ι) :
    ‖E‖ * ⟪reflectionCouplingDir E, z⟫ = ⟪E, z⟫ := by
  rw [← real_inner_smul_left, norm_smul_reflectionCouplingDir]
theorem reflectionCouplingDir_smul_pos {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ ι) :
    reflectionCouplingDir (c • v) = reflectionCouplingDir v := by
  rw [reflectionCouplingDir_def, reflectionCouplingDir_def, norm_smul, Real.norm_of_nonneg hc.le,
    mul_inv, smul_smul]; congr 1; field_simp [hc.ne']

/-- Likelihood ratio $p(z) = \exp(-\|E\|^2 / 2 + \langle E, z \rangle)$. -/
def reflectionCouplingProb (E z : EuclideanSpace ℝ ι) : ℝ := Real.exp (-‖E‖ ^ 2 / 2 + ⟪E, z⟫)
theorem reflectionCouplingProb_def (E z : EuclideanSpace ℝ ι) :
    reflectionCouplingProb E z = Real.exp (-‖E‖ ^ 2 / 2 + ⟪E, z⟫) := by rfl
@[simp] theorem reflectionCouplingProb_zero_left (z : EuclideanSpace ℝ ι) :
    reflectionCouplingProb (0 : EuclideanSpace ℝ ι) z = 1 := by simp [reflectionCouplingProb]
theorem reflectionCouplingProb_pos (E z : EuclideanSpace ℝ ι) :
    0 < reflectionCouplingProb E z := Real.exp_pos _

/-- Density-ratio representation
$p(z) = \varphi(\|E\| - \langle e, z\rangle) / \varphi(\langle e, z\rangle)$. -/
theorem reflectionCouplingProb_eq_div_stdNormalPDF (E z : EuclideanSpace ℝ ι) :
    reflectionCouplingProb E z =
      stdNormalPDF (‖E‖ - ⟪reflectionCouplingDir E, z⟫) /
        stdNormalPDF ⟪reflectionCouplingDir E, z⟫ := by
  rw [stdNormalPDF_eq, stdNormalPDF_eq, mul_div_mul_left _ _ (by positivity),
    ← Real.exp_sub, reflectionCouplingProb_def, ← norm_mul_inner_reflectionCouplingDir]
  congr 1; ring

/-- Coupled standard Gaussian noise $\tilde\xi$: shifts $\xi$ by $-E$ on $\{u \le p(\xi)\}$ and
reflects $\xi$ across $e^\perp$ on $\{u > p(\xi)\}$. -/
def reflectionCouplingNoise (E ξ : EuclideanSpace ℝ ι) (u : ℝ) : EuclideanSpace ℝ ι :=
  if u ≤ reflectionCouplingProb E ξ then ξ - E
  else ξ - (2 * ⟪reflectionCouplingDir E, ξ⟫) • reflectionCouplingDir E
theorem reflectionCouplingNoise_def (E ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    reflectionCouplingNoise E ξ u =
      if u ≤ reflectionCouplingProb E ξ then ξ - E
      else ξ - (2 * ⟪reflectionCouplingDir E, ξ⟫) • reflectionCouplingDir E := by rfl
@[simp] theorem reflectionCouplingNoise_zero (ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    reflectionCouplingNoise 0 ξ u = ξ := by simp [reflectionCouplingNoise]
theorem reflectionCouplingNoise_of_le {E ξ : EuclideanSpace ℝ ι} {u : ℝ}
    (hu : u ≤ reflectionCouplingProb E ξ) : reflectionCouplingNoise E ξ u = ξ - E := by
  rw [reflectionCouplingNoise_def, ite_eq_left_iff]; intro h; exact absurd hu h
theorem reflectionCouplingNoise_of_lt {E ξ : EuclideanSpace ℝ ι} {u : ℝ}
    (hu : reflectionCouplingProb E ξ < u) :
    reflectionCouplingNoise E ξ u =
      ξ - (2 * ⟪reflectionCouplingDir E, ξ⟫) • reflectionCouplingDir E := by
  rw [reflectionCouplingNoise_def, ite_eq_right_iff]; intro h; linarith

@[fun_prop] theorem measurable_reflectionCouplingDir :
    Measurable (@reflectionCouplingDir ι _) := by
  rw [show @reflectionCouplingDir ι _ = (fun q : ℝ × EuclideanSpace ℝ ι ↦ q.1 • q.2) ∘
      fun E : EuclideanSpace ℝ ι ↦ (‖E‖⁻¹, E) from funext reflectionCouplingDir_def]
  exact continuous_smul.measurable.comp ((continuous_norm.measurable.inv).prodMk measurable_id)
@[fun_prop] theorem measurable_reflectionCouplingProb :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      reflectionCouplingProb p.1 p.2) :=
  (by simp only [reflectionCouplingProb_def]; fun_prop : Continuous _).measurable
@[fun_prop] theorem measurable_reflectionCouplingNoise :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ ↦
      reflectionCouplingNoise p.1 p.2.1 p.2.2) := by
  rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ ↦
      reflectionCouplingNoise p.1 p.2.1 p.2.2) =
      fun p ↦ if p.2.2 ≤ reflectionCouplingProb p.1 p.2.1 then p.2.1 - p.1
        else p.2.1 - (2 * ⟪reflectionCouplingDir p.1, p.2.1⟫) • reflectionCouplingDir p.1 from
    funext fun p ↦ reflectionCouplingNoise_def p.1 p.2.1 p.2.2]
  exact Measurable.ite
    ((isClosed_le (by fun_prop)
      (by simp only [reflectionCouplingProb_def]; fun_prop)).measurableSet)
    (by fun_prop : Continuous _).measurable
    (((by fun_prop : Continuous fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      q.2 - (2 * ⟪q.1, q.2⟫) • q.1).measurable).comp
      ((measurable_reflectionCouplingDir.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)))
@[fun_prop] theorem measurable_reflectionCouplingNoise_const (E : EuclideanSpace ℝ ι) :
    Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ reflectionCouplingNoise E p.1 p.2) := by
  change Measurable ((fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ ↦
    reflectionCouplingNoise q.1 q.2.1 q.2.2) ∘ fun p ↦ (E, p))
  exact measurable_reflectionCouplingNoise.comp (continuous_const.measurable.prodMk measurable_id)

private def householderLIE {E : EuclideanSpace ℝ ι} (hE : E ≠ 0) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  let e := reflectionCouplingDir E
  have he_norm : ‖e‖ = 1 := norm_reflectionCouplingDir_of_ne_zero hE
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ z - (2 * ⟪e, z⟫) • e
      map_add' := fun x y ↦ by simp only [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
        congr 1; congr 1; ring }
  have hinv : Function.Involutive f := fun z ↦ by
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right, hee,
      mul_one]
    rw [show 2 * (⟪e, z⟫ - 2 * ⟪e, z⟫) = -(2 * ⟪e, z⟫) by ring, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
    norm_map' := fun z ↦ sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (by
      change ‖f z‖ ^ 2 = ‖z‖ ^ 2
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, he_norm, mul_one, mul_pow, sq_abs]
      rw [real_inner_comm z e]; ring) }

private lemma householderLIE_apply {E : EuclideanSpace ℝ ι} (hE : E ≠ 0) (z : EuclideanSpace ℝ ι) :
    householderLIE hE z = z - (2 * ⟪reflectionCouplingDir E, z⟫) • reflectionCouplingDir E := rfl

private lemma inner_householderLIE {E : EuclideanSpace ℝ ι} (hE : E ≠ 0) (w : EuclideanSpace ℝ ι) :
    ⟪E, householderLIE hE w⟫ = -⟪E, w⟫ := by
  have hEe : ⟪E, reflectionCouplingDir E⟫ = ‖E‖ := by
    nth_rw 1 [← norm_smul_reflectionCouplingDir E]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_reflectionCouplingDir_of_ne_zero hE, one_pow, mul_one]
  rw [householderLIE_apply, inner_sub_right, real_inner_smul_right, hEe, mul_assoc,
    mul_comm ⟪_, w⟫ ‖E‖, norm_mul_inner_reflectionCouplingDir]; ring

private lemma multivariateGaussian_one_withDensity [DecidableEq ι] (m : EuclideanSpace ℝ ι) :
    let c : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
    multivariateGaussian m (1 : Matrix ι ι ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (c * Real.exp (-‖x - m‖ ^ 2 / 2)) := by
  intro c; rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one m]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  simp only [Matrix.det_one, Real.one_rpow, mul_one, inv_one, c]; congr 2
  rw [show (1 : Matrix ι ι ℝ).toEuclideanLin (x - m) = x - m by ext i; simp,
    real_inner_self_eq_norm_sq]

/-- Pushing forward `(stdGaussian _) × (uniformMeasure 0 1)` along `reflectionCouplingNoise E`
yields `stdGaussian _`. -/
theorem map_reflectionCouplingNoise (E : EuclideanSpace ℝ ι) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)).map
      (fun p ↦ reflectionCouplingNoise E p.1 p.2) = stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  by_cases hE : E = 0
  · subst hE; rw [show (fun p : EuclideanSpace ℝ ι × ℝ ↦ reflectionCouplingNoise 0 p.1 p.2) =
      Prod.fst from funext fun p ↦ reflectionCouplingNoise_zero p.1 p.2]; exact Measure.fst_prod
  let R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := householderLIE hE
  have hR_inv : ∀ z, R (R z) = z := fun z ↦ R.symm_apply_apply z
  have hR_apply := householderLIE_apply hE
  let φ : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hφ0 : ∀ x, 0 ≤ φ x := fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  have hstd_dens : stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := stdGaussian_eq_withDensity
  have hshift_map : (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ z - E) =
      multivariateGaussian (-E) (1 : Matrix ι ι ℝ) := by
    rw [show (fun z : EuclideanSpace ℝ ι ↦ z - E) =
        fun z ↦ (1 : Matrix ι ι ℝ).toEuclideanLin z + (-E) by ext z i; simp [sub_eq_add_neg],
      ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one 1 (-E)]; simp
  have hshift_dens : multivariateGaussian (-E) (1 : Matrix ι ι ℝ) =
      volume.withDensity fun w ↦ ENNReal.ofReal (φ (w + E)) := by
    simpa only [φ, sub_neg_eq_add] using multivariateGaussian_one_withDensity (-E)
  ext A hA; have hm := measurable_reflectionCouplingNoise_const E
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
  simp_rw [show ∀ z : EuclideanSpace ℝ ι, uniformMeasure 0 1 (Prod.mk z ⁻¹'
      ((fun p : EuclideanSpace ℝ ι × ℝ ↦ reflectionCouplingNoise E p.1 p.2) ⁻¹' A)) =
      A.indicator (fun _ ↦ ENNReal.ofReal (min 1 (reflectionCouplingProb E z))) (z - E) +
        A.indicator (fun _ ↦ ENNReal.ofReal (1 - min 1 (reflectionCouplingProb E z))) (R z) from
    fun z ↦ by
      set B := Prod.mk z ⁻¹' ((fun p : EuclideanSpace ℝ ι × ℝ ↦
        reflectionCouplingNoise E p.1 p.2) ⁻¹' A)
      have hp0 := (reflectionCouplingProb_pos E z).le
      refine (measure_inter_add_sdiff B
        (measurableSet_Iic (a := reflectionCouplingProb E z))).symm.trans (congr_arg₂ (· + ·) ?_ ?_)
      · by_cases h1 : z - E ∈ A
        · rw [show B ∩ Set.Iic _ = Set.Iic (reflectionCouplingProb E z) by
            ext u; simp only [mem_inter_iff, mem_Iic, B, mem_preimage]
            exact ⟨fun h ↦ h.2, fun hu ↦ ⟨by rwa [reflectionCouplingNoise_of_le hu], hu⟩⟩,
            uniformMeasure_zero_one_Iic hp0, indicator_of_mem h1]
        · rw [show B ∩ Set.Iic (reflectionCouplingProb E z) = ∅ by
            ext u; simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and, B,
              mem_preimage]; intro h hu; rw [reflectionCouplingNoise_of_le hu] at h; exact h1 h,
            measure_empty, indicator_of_notMem h1]
      · by_cases h2 : R z ∈ A
        · rw [show B \ Set.Iic _ = Set.Ioi (reflectionCouplingProb E z) by
            ext u; simp only [Set.mem_sdiff, mem_Iic, not_le, mem_Ioi, B, mem_preimage]
            exact ⟨fun h ↦ h.2,
              fun hu ↦ ⟨by rwa [reflectionCouplingNoise_of_lt hu, ← hR_apply], hu⟩⟩,
            uniformMeasure_zero_one_Ioi hp0, indicator_of_mem h2]
        · rw [show B \ Set.Iic (reflectionCouplingProb E z) = ∅ by
            ext u; simp only [Set.mem_sdiff, mem_Iic, not_le, mem_empty_iff_false, iff_false,
              not_and, B, mem_preimage]
            intro h hu; rw [reflectionCouplingNoise_of_lt hu, ← hR_apply] at h; exact h2 h,
            measure_empty, indicator_of_notMem h2]]
  let g₁ := A.indicator fun w : EuclideanSpace ℝ ι ↦
    ENNReal.ofReal (min 1 (reflectionCouplingProb E (w + E)))
  let g₂ := A.indicator fun w : EuclideanSpace ℝ ι ↦
    ENNReal.ofReal (1 - min 1 (reflectionCouplingProb E (R w)))
  have hg₁_m : Measurable g₁ :=
    ((by simp only [reflectionCouplingProb_def]; fun_prop : Continuous _).measurable.ennreal_ofReal
      ).indicator hA
  have hg₂_m : Measurable g₂ :=
    ((by simp only [reflectionCouplingProb_def]; fun_prop : Continuous _).measurable.ennreal_ofReal
      ).indicator hA
  have hsubE : Measurable (fun z : EuclideanSpace ℝ ι ↦ z - E) :=
    (by fun_prop : Continuous _).measurable
  simp_rw [show ∀ z, A.indicator (fun _ ↦ ENNReal.ofReal (min 1 (reflectionCouplingProb E z)))
      (z - E) = g₁ (z - E) from fun z ↦ by by_cases hz : z - E ∈ A <;> simp [g₁, hz],
    show ∀ z, A.indicator (fun _ ↦ ENNReal.ofReal (1 - min 1 (reflectionCouplingProb E z)))
      (R z) = g₂ (R z) from fun z ↦ by by_cases hz : R z ∈ A <;> simp [g₂, hz, hR_inv]]
  have hg₁_sub : Measurable (fun z : EuclideanSpace ℝ ι ↦ g₁ (z - E)) := hg₁_m.comp hsubE
  have hφg₁ : Measurable (fun w : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (φ (w + E)) * g₁ w) :=
    (by fun_prop : Measurable fun w ↦ ENNReal.ofReal (φ (w + E))).mul hg₁_m
  rw [lintegral_add_left hg₁_sub, ← lintegral_map hg₁_m hsubE, hshift_map, hshift_dens,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg₁_m,
    ← lintegral_map hg₂_m R.continuous.measurable, ProbabilityTheory.stdGaussian_map R,
    hstd_dens, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg₂_m]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_left hφg₁, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ A
  · simp only [g₁, g₂, indicator_of_mem hw]
    have hp_s : φ (w + E) * reflectionCouplingProb E (w + E) = φ w := by
      simp only [φ, reflectionCouplingProb_def]; rw [mul_assoc, ← Real.exp_add]; congr 2
      rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm w E]; ring
    have hp_r : φ w * reflectionCouplingProb E (R w) = φ (w + E) := by
      simp only [φ, reflectionCouplingProb_def]
      rw [mul_assoc, ← Real.exp_add, inner_householderLIE hE w]; congr 2
      rw [norm_add_sq_real, real_inner_comm w E]; ring
    rw [← ENNReal.ofReal_mul (hφ0 _), mul_min_of_nonneg _ _ (hφ0 _), mul_one, hp_s,
      ← ENNReal.ofReal_mul (hφ0 _), mul_sub, mul_one, mul_min_of_nonneg _ _ (hφ0 _), mul_one,
      hp_r, min_comm (φ (w + E)) (φ w),
      ← ENNReal.ofReal_add (le_min (hφ0 _) (hφ0 _)) (sub_nonneg.mpr (min_le_left _ _)),
      add_sub_cancel]
  · change ENNReal.ofReal (φ (w + E)) * g₁ w + ENNReal.ofReal (φ w) * g₂ w =
      A.indicator (fun x ↦ ENNReal.ofReal (φ x)) w
    simp [g₁, g₂, hw]

/-- Coupled noise $\tilde\xi$ has law $\mathcal{N}(0, I)$ when $\xi \perp u$. -/
theorem hasLaw_reflectionCouplingNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E : EuclideanSpace ℝ ι) {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    HasLaw (fun ω ↦ reflectionCouplingNoise E (ξ ω) (u ω))
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  rw [← map_reflectionCouplingNoise E]
  exact hasLaw_comp_measurable (hindep.hasLaw_prod hξ hu)
    (measurable_reflectionCouplingNoise_const E)

private lemma prob_gt_reflectionCouplingProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E : EuclideanSpace ℝ ι) {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    P.real {ω | reflectionCouplingProb E (ξ ω) < u ω} = 2 * stdNormalCDF (‖E‖ / 2) - 1 := by
  classical
  have hpair := hindep.hasLaw_prod hξ hu
  let S_ev : Set (EuclideanSpace ℝ ι × ℝ) := {p | reflectionCouplingProb E p.1 < p.2}
  have hS_meas : MeasurableSet S_ev :=
    (isOpen_lt (by simp only [reflectionCouplingProb_def]; fun_prop) (by fun_prop)).measurableSet
  rw [show P.real {ω | reflectionCouplingProb E (ξ ω) < u ω} =
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)).real S_ev by
    rw [measureReal_def, measureReal_def, ← hpair.map_eq,
      Measure.map_apply_of_aemeasurable hpair.aemeasurable hS_meas]; rfl,
    measureReal_def, Measure.prod_apply hS_meas]
  simp_rw [show ∀ z : EuclideanSpace ℝ ι, uniformMeasure 0 1 (Prod.mk z ⁻¹' S_ev) =
      ENNReal.ofReal (1 - min 1 (reflectionCouplingProb E z)) from fun z ↦
    uniformMeasure_zero_one_Ioi (reflectionCouplingProb_pos E z).le]
  have hg_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ 1 - min 1 (reflectionCouplingProb E z))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    Integrable.of_bound
      (by simp only [reflectionCouplingProb_def]; fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left 1 _))]
        linarith [le_min zero_le_one (reflectionCouplingProb_pos E z).le])
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun z ↦
      sub_nonneg.mpr (min_le_left 1 _)),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ sub_nonneg.mpr (min_le_left 1 _))]
  let φ : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  let ψ : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - E‖ ^ 2 / 2)
  have hφ_m : Measurable φ := by fun_prop
  have hψ_m : Measurable ψ := by fun_prop
  have hφ0 : ∀ x, 0 ≤ φ x := fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  have hψ0 : ∀ x, 0 ≤ ψ x := fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  have hμ₀ : multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
    rw [multivariateGaussian_zero_one, stdGaussian_eq_withDensity]
  have hμE := multivariateGaussian_one_withDensity E
  obtain ⟨hφ_int, hφ1⟩ := integrable_and_integral_one_of_prob_withDensity hφ_m hφ0 hμ₀
  obtain ⟨hψ_int, hψ1⟩ := integrable_and_integral_one_of_prob_withDensity hψ_m hψ0 hμE
  rw [← multivariateGaussian_zero_one, hμ₀,
    integral_withDensity_eq_integral_toReal_smul hφ_m.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (∫ z, (ENNReal.ofReal (φ z)).toReal • (1 - min 1 (reflectionCouplingProb E z)) ∂volume) =
      ∫ z, (φ z - min (φ z) (ψ z)) ∂volume from integral_congr_ae
        (Filter.Eventually.of_forall fun z ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (hφ0 z), smul_eq_mul, mul_sub, mul_one,
            mul_min_of_nonneg _ _ (hφ0 z), mul_one]; congr 2
          simp only [φ, ψ, reflectionCouplingProb_def]; rw [mul_assoc, ← Real.exp_add]; congr 2
          rw [norm_sub_sq_real, real_inner_comm z E]; ring),
    integral_sub hφ_int (hφ_int.mono' (hφ_m.min hψ_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (hφ0 z) (hψ0 z))]; exact min_le_left _ _)),
    hφ1, ← dTV_eq_one_sub_integral_min_density hφ_m hψ_m hφ0 hψ0 hφ_int hψ_int hφ1 hψ1,
    ← hμ₀, ← hμE, dTV_multivariateGaussian_eq (0 : EuclideanSpace ℝ ι) E
      (B := (1 : Matrix ι ι ℝ)) (by simp) (by simp),
    show ‖(1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (E - 0)‖ = ‖E‖ by congr 1; ext i; simp]

end NoDecidableEq

section WithDecidableEq
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_nonsing_inv_toEuclideanLin {B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    (v : EuclideanSpace ℝ ι) : B.toEuclideanLin (B⁻¹.toEuclideanLin v) = v := by
  ext i; change (B.mulVec (B⁻¹.mulVec v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]

private lemma nonsing_inv_mul_toEuclideanLin {B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    (v : EuclideanSpace ℝ ι) : B⁻¹.toEuclideanLin (B.toEuclideanLin v) = v := by
  ext i; change (B⁻¹.mulVec (B.mulVec v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]

section ExplicitMu
variable (μ tildeμ : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)

/-- Standardized mean difference $E = B^{-1}(\tilde\mu - \mu)$. -/
def reflectionCouplingE : EuclideanSpace ℝ ι := B⁻¹.toEuclideanLin (tildeμ - μ)
theorem reflectionCouplingE_def :
    reflectionCouplingE μ tildeμ B = B⁻¹.toEuclideanLin (tildeμ - μ) := by rfl
@[simp] theorem reflectionCouplingE_self : reflectionCouplingE μ μ B = 0 := by
  simp [reflectionCouplingE]

/-- Coupled Gaussian pair $(X, \tilde X) = (\mu + B\xi, \tilde\mu + B\tilde\xi)$. -/
def reflectionCouplingPair (ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (μ + B.toEuclideanLin ξ,
    tildeμ + B.toEuclideanLin (reflectionCouplingNoise (reflectionCouplingE μ tildeμ B) ξ u))
theorem reflectionCouplingPair_def (ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    reflectionCouplingPair μ tildeμ B ξ u =
      (μ + B.toEuclideanLin ξ,
        tildeμ +
          B.toEuclideanLin (reflectionCouplingNoise (reflectionCouplingE μ tildeμ B) ξ u)) := by
  rfl
@[simp] theorem reflectionCouplingPair_fst (ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    (reflectionCouplingPair μ tildeμ B ξ u).1 = μ + B.toEuclideanLin ξ := by rfl
@[simp] theorem reflectionCouplingPair_snd (ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    (reflectionCouplingPair μ tildeμ B ξ u).2 =
      tildeμ + B.toEuclideanLin (reflectionCouplingNoise (reflectionCouplingE μ tildeμ B) ξ u) := by
  rfl
@[simp] theorem reflectionCouplingPair_self (ξ : EuclideanSpace ℝ ι) (u : ℝ) :
    reflectionCouplingPair μ μ B ξ u = (μ + B.toEuclideanLin ξ, μ + B.toEuclideanLin ξ) := by
  simp [reflectionCouplingPair]

end ExplicitMu

theorem reflectionCouplingPair_eq_of_le {μ tildeμ : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    (hB : IsUnit B.det) {ξ : EuclideanSpace ℝ ι} {u : ℝ}
    (hu : u ≤ reflectionCouplingProb (reflectionCouplingE μ tildeμ B) ξ) :
    (reflectionCouplingPair μ tildeμ B ξ u).1 = (reflectionCouplingPair μ tildeμ B ξ u).2 := by
  rw [reflectionCouplingPair_fst, reflectionCouplingPair_snd, reflectionCouplingNoise_of_le hu,
    map_sub, reflectionCouplingE_def, mul_nonsing_inv_toEuclideanLin hB]; abel

@[fun_prop] theorem measurable_reflectionCouplingE (B : Matrix ι ι ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      reflectionCouplingE p.1 p.2 B) := by simp only [reflectionCouplingE_def]; fun_prop
@[fun_prop] theorem measurable_reflectionCouplingPair (B : Matrix ι ι ℝ) :
    Measurable (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) ↦
      reflectionCouplingPair p.1.1 p.1.2 B p.2.1 p.2.2) := by
  have hadd : Measurable (fun q :
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      (q.1.1 + B.toEuclideanLin q.2.1, q.1.2 + B.toEuclideanLin q.2.2)) :=
    (by fun_prop : Continuous _).measurable
  exact hadd.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_reflectionCouplingNoise.comp
      (((measurable_reflectionCouplingE B).comp measurable_fst).prodMk measurable_snd))))
@[fun_prop] theorem measurable_reflectionCouplingPair_const (μ tildeμ : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × ℝ ↦ reflectionCouplingPair μ tildeμ B p.1 p.2) := by
  change Measurable ((fun q :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) ↦
    reflectionCouplingPair q.1.1 q.1.2 B q.2.1 q.2.2) ∘ fun p ↦ ((μ, tildeμ), p))
  exact (measurable_reflectionCouplingPair B).comp
    (continuous_const.measurable.prodMk measurable_id)

/-- First marginal: $X = \mu + B\xi \sim \mathcal{N}(\mu, B B^\top)$. -/
theorem hasLaw_reflectionCouplingPair_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ tildeμ : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).1)
      (multivariateGaussian μ (B * B.transpose)) P := by
  rw [show (fun ω ↦ (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).1) =
      fun ω ↦ B.toEuclideanLin (ξ ω) + μ by ext ω; simp [add_comm],
    ← show (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ B.toEuclideanLin z + μ) =
        multivariateGaussian μ (B * B.transpose) by
      rw [← multivariateGaussian_zero_one,
        TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one B μ]; simp]
  exact hasLaw_comp_measurable hξ
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ B.toEuclideanLin z + μ).measurable

section ProbSpace
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (μ tildeμ : EuclideanSpace ℝ ι)

/-- Second marginal: $\tilde X = \tilde\mu + B\tilde\xi \sim \mathcal{N}(\tilde\mu, B B^\top)$. -/
theorem hasLaw_reflectionCouplingPair_snd (B : Matrix ι ι ℝ)
    {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    HasLaw (fun ω ↦ (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).2)
      (multivariateGaussian tildeμ (B * B.transpose)) P := by
  rw [show (fun ω ↦ (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).2) =
      fun ω ↦ B.toEuclideanLin
        (reflectionCouplingNoise (reflectionCouplingE μ tildeμ B) (ξ ω) (u ω)) + tildeμ by
      ext ω; simp [add_comm],
    ← show (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ B.toEuclideanLin z + tildeμ) =
        multivariateGaussian tildeμ (B * B.transpose) by
      rw [← multivariateGaussian_zero_one,
        TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one B tildeμ]; simp]
  exact hasLaw_comp_measurable
    (hasLaw_reflectionCouplingNoise (reflectionCouplingE μ tildeμ B) hξ hu hindep)
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ B.toEuclideanLin z + tildeμ).measurable

/-- Joint distribution of `reflectionCouplingPair` couples the two Gaussian marginals. -/
theorem isCoupling_map_reflectionCouplingPair (B : Matrix ι ι ℝ)
    {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    IsCoupling (P.map fun ω ↦ reflectionCouplingPair μ tildeμ B (ξ ω) (u ω))
      (multivariateGaussian μ (B * B.transpose))
      (multivariateGaussian tildeμ (B * B.transpose)) := by
  have hm := (hasLaw_comp_measurable (hindep.hasLaw_prod hξ hu)
    (measurable_reflectionCouplingPair_const μ tildeμ B)).aemeasurable
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm]
    exact (hasLaw_reflectionCouplingPair_fst μ tildeμ B (u := u) hξ).map_eq
  · rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm]
    exact (hasLaw_reflectionCouplingPair_snd μ tildeμ B hξ hu hindep).map_eq

/-- Exact total-variation optimality (`\eqref{eq: one-shot TV distance}`). -/
theorem reflectionCouplingPair_ne_prob_eq_dTV {S B : Matrix ι ι ℝ}
    (hBB : B * B.transpose = S) (hB : IsUnit B.det) {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    P.real {ω | (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).1 ≠
        (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).2} =
      dTV (multivariateGaussian μ S) (multivariateGaussian tildeμ S) := by
  apply le_antisymm
  · have hsub : {ω | (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).1 ≠
        (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).2} ⊆
        {ω | reflectionCouplingProb (reflectionCouplingE μ tildeμ B) (ξ ω) < u ω} :=
      fun ω hne ↦ by_contra fun hle ↦ hne (reflectionCouplingPair_eq_of_le hB (le_of_not_gt hle))
    refine (measureReal_mono hsub).trans_eq ?_
    rw [prob_gt_reflectionCouplingProb_eq (reflectionCouplingE μ tildeμ B) hξ hu hindep,
      reflectionCouplingE_def, ← dTV_multivariateGaussian_eq μ tildeμ hBB hB]
  · exact dTV_le_measureReal_ne_of_hasLaw (hBB ▸ hasLaw_reflectionCouplingPair_fst μ tildeμ B hξ)
      (hBB ▸ hasLaw_reflectionCouplingPair_snd μ tildeμ B hξ hu hindep)

/-- Closed-form non-meeting probability (`\eqref{eq: one-shot TV distance}`). -/
theorem reflectionCouplingPair_ne_prob_eq {B : Matrix ι ι ℝ}
    (hB : IsUnit B.det) {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    P.real {ω | (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).1 ≠
        (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).2} =
      2 * stdNormalCDF (‖B⁻¹.toEuclideanLin (tildeμ - μ)‖ / 2) - 1 := by
  rw [reflectionCouplingPair_ne_prob_eq_dTV μ tildeμ rfl hB hξ hu hindep,
    dTV_multivariateGaussian_eq μ tildeμ rfl hB]

/-- The joint distribution of `reflectionCouplingPair` is a maximal coupling. -/
theorem isMaximalCoupling_map_reflectionCouplingPair {B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    {ξ : Ω → EuclideanSpace ℝ ι} {u : Ω → ℝ}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hu : HasLaw u (uniformMeasure 0 1) P) (hindep : IndepFun ξ u P) :
    IsMaximalCoupling (P.map fun ω ↦ reflectionCouplingPair μ tildeμ B (ξ ω) (u ω))
      (multivariateGaussian μ (B * B.transpose))
      (multivariateGaussian tildeμ (B * B.transpose)) := by
  rw [isMaximalCoupling_iff_two_mul_real_compl_diagonal_eq_tvDist
    (isCoupling_map_reflectionCouplingPair μ tildeμ B hξ hu hindep)]
  have hm := (hasLaw_comp_measurable (hindep.hasLaw_prod hξ hu)
    (measurable_reflectionCouplingPair_const μ tildeμ B)).aemeasurable
  rw [show (P.map fun ω ↦ reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).real
      (Set.diagonal (EuclideanSpace ℝ ι))ᶜ =
      P.real {ω | (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).1 ≠
        (reflectionCouplingPair μ tildeμ B (ξ ω) (u ω)).2} by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hm
      measurableSet_diagonal.compl, ← measureReal_def]; rfl,
    reflectionCouplingPair_ne_prob_eq_dTV μ tildeμ rfl hB hξ hu hindep, dTV_def]; ring

end ProbSpace

/-- Markov transition kernel realizing one step of the reflection coupling. -/
def reflectionCouplingKernel (h₁ h₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (Kernel.id ×ₖ
    Kernel.const (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1))).map
    (fun p ↦ reflectionCouplingPair (h₁ p.1.1) (h₂ p.1.2) B p.2.1 p.2.2)

theorem reflectionCouplingKernel_def (h₁ h₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) :
    reflectionCouplingKernel h₁ h₂ B =
      (Kernel.id ×ₖ
        Kernel.const (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1))).map
        (fun p ↦ reflectionCouplingPair (h₁ p.1.1) (h₂ p.1.2) B p.2.1 p.2.2) := by rfl

section KernelLemmas
variable {h₁ h₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
include hh₁ hh₂

private lemma measurable_reflectionCouplingStep (B : Matrix ι ι ℝ) :
    Measurable (fun p :
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) ↦
      reflectionCouplingPair (h₁ p.1.1) (h₂ p.1.2) B p.2.1 p.2.2) :=
  (measurable_reflectionCouplingPair B).comp ((hh₁.prodMap hh₂).prodMap measurable_id)

private lemma measurable_reflectionCouplingNoiseStep (B : Matrix ι ι ℝ) :
    Measurable (fun p :
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) ↦
      reflectionCouplingNoise (reflectionCouplingE (h₁ p.1.1) (h₂ p.1.2) B) p.2.1 p.2.2) :=
  measurable_reflectionCouplingNoise.comp
    (((measurable_reflectionCouplingE B).comp (hh₁.prodMap hh₂)).prodMap measurable_id)

theorem isMarkovKernel_reflectionCouplingKernel (B : Matrix ι ι ℝ) :
    IsMarkovKernel (reflectionCouplingKernel h₁ h₂ B) := by
  rw [reflectionCouplingKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_reflectionCouplingStep hh₁ hh₂ B)

theorem reflectionCouplingKernel_apply (B : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    reflectionCouplingKernel h₁ h₂ B z =
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)).map
        (fun w ↦ reflectionCouplingPair (h₁ z.1) (h₂ z.2) B w.1 w.2) := by
  have hm := measurable_reflectionCouplingStep hh₁ hh₂ B
  rw [reflectionCouplingKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), lintegral_dirac,
    Measure.map_apply (measurable_reflectionCouplingPair_const (h₁ z.1) (h₂ z.2) B) hs]; rfl

theorem isCoupling_reflectionCouplingKernel (B : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsCoupling (reflectionCouplingKernel h₁ h₂ B z)
      (multivariateGaussian (h₁ z.1) (B * B.transpose))
      (multivariateGaussian (h₂ z.2) (B * B.transpose)) := by
  rw [reflectionCouplingKernel_apply hh₁ hh₂ B z]
  exact isCoupling_map_reflectionCouplingPair (h₁ z.1) (h₂ z.2) B
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩ (indepFun_prod measurable_id measurable_id)

theorem isMaximalCoupling_reflectionCouplingKernel {B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsMaximalCoupling (reflectionCouplingKernel h₁ h₂ B z)
      (multivariateGaussian (h₁ z.1) (B * B.transpose))
      (multivariateGaussian (h₂ z.2) (B * B.transpose)) := by
  rw [reflectionCouplingKernel_apply hh₁ hh₂ B z]
  exact isMaximalCoupling_map_reflectionCouplingPair (h₁ z.1) (h₂ z.2) hB
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩ (indepFun_prod measurable_id measurable_id)

theorem reflectionCouplingKernel_compl_diagonal_real {B : Matrix ι ι ℝ} (hB : IsUnit B.det)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (reflectionCouplingKernel h₁ h₂ B z).real (Set.diagonal (EuclideanSpace ℝ ι))ᶜ =
      2 * stdNormalCDF (‖B⁻¹.toEuclideanLin (h₂ z.2 - h₁ z.1)‖ / 2) - 1 := by
  rw [reflectionCouplingKernel_apply hh₁ hh₂ B z, measureReal_def,
    Measure.map_apply (measurable_reflectionCouplingPair_const (h₁ z.1) (h₂ z.2) B)
      measurableSet_diagonal.compl, ← measureReal_def]
  exact reflectionCouplingPair_ne_prob_eq (h₁ z.1) (h₂ z.2) hB
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩ (indepFun_prod measurable_id measurable_id)

end KernelLemmas

instance instIsMarkovKernelReflectionCouplingKernelLinear (A₁ A₂ B : Matrix ι ι ℝ) :
    IsMarkovKernel (reflectionCouplingKernel A₁.toEuclideanLin A₂.toEuclideanLin B) :=
  isMarkovKernel_reflectionCouplingKernel (by fun_prop) (by fun_prop) B

end WithDecidableEq
end ReflectionCoupling

/-! ### 2. Iterated One-Shot Coupling (Section 5.1.2) -/

section IteratedOneShot

/-- Canonical sample space $\prod_{k \in \mathbb{N}} (\mathbb{R}^\iota \times \mathbb{R})$. -/
abbrev CanonicalOneShotSpace (ι : Type*) : Type _ := ℕ → EuclideanSpace ℝ ι × ℝ

/-- Infinite product measure $\bigotimes_k (\mathcal{N}(0, I) \otimes \mathrm{Unif}(0, 1))$. -/
def canonicalOneShotMeasure (ι : Type*) [Fintype ι] : Measure (CanonicalOneShotSpace ι) :=
  Measure.infinitePi fun _ : ℕ ↦ (stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1)
theorem canonicalOneShotMeasure_def (ι : Type*) [Fintype ι] :
    canonicalOneShotMeasure ι =
      Measure.infinitePi fun _ : ℕ ↦
        (stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1) := by rfl
instance instIsProbabilityMeasureCanonicalOneShotMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (canonicalOneShotMeasure ι) := by
  rw [canonicalOneShotMeasure_def]; infer_instance

/-- Coordinate Gaussian noise $\xi_k(\omega) = \omega_k^{(1)}$ on `CanonicalOneShotSpace ι`. -/
def canonicalOneShotNoise (ι : Type*) (k : ℕ) (ω : CanonicalOneShotSpace ι) :
    EuclideanSpace ℝ ι := (ω k).1
theorem canonicalOneShotNoise_def (ι : Type*) (k : ℕ) :
    canonicalOneShotNoise ι k = fun ω ↦ (ω k).1 := by rfl
@[simp] theorem canonicalOneShotNoise_apply (ι : Type*) (k : ℕ) (ω : CanonicalOneShotSpace ι) :
    canonicalOneShotNoise ι k ω = (ω k).1 := by rfl

/-- Coordinate uniform threshold $U_k(\omega) = \omega_k^{(2)}$ on `CanonicalOneShotSpace ι`. -/
def canonicalOneShotUniform (ι : Type*) (k : ℕ) (ω : CanonicalOneShotSpace ι) : ℝ := (ω k).2
theorem canonicalOneShotUniform_def (ι : Type*) (k : ℕ) :
    canonicalOneShotUniform ι k = fun ω ↦ (ω k).2 := by rfl
@[simp] theorem canonicalOneShotUniform_apply (ι : Type*) (k : ℕ) (ω : CanonicalOneShotSpace ι) :
    canonicalOneShotUniform ι k ω = (ω k).2 := by rfl

@[fun_prop] theorem measurable_canonicalOneShotNoise (ι : Type*) (k : ℕ) :
    Measurable (canonicalOneShotNoise ι k) := by
  rw [canonicalOneShotNoise_def]; exact measurable_fst.comp (measurable_pi_apply k)
@[fun_prop] theorem measurable_canonicalOneShotUniform (ι : Type*) (k : ℕ) :
    Measurable (canonicalOneShotUniform ι k) := by
  rw [canonicalOneShotUniform_def]; exact measurable_snd.comp (measurable_pi_apply k)

private lemma canonical_eval_hasLaw {ι : Type*} [Fintype ι] (k : ℕ) :
    HasLaw (fun ω : CanonicalOneShotSpace ι ↦ ω k)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1))
      (canonicalOneShotMeasure ι) :=
  ⟨(measurable_pi_apply k).aemeasurable, by
    rw [canonicalOneShotMeasure_def]; exact Measure.infinitePi_map_eval _ k⟩

theorem hasLaw_canonicalOneShotNoise (ι : Type*) [Fintype ι] (k : ℕ) :
    HasLaw (canonicalOneShotNoise ι k) (stdGaussian (EuclideanSpace ℝ ι))
      (canonicalOneShotMeasure ι) := by
  simpa [canonicalOneShotNoise_def, Measure.fst] using
    hasLaw_comp_measurable (canonical_eval_hasLaw k) measurable_fst

theorem hasLaw_canonicalOneShotUniform (ι : Type*) [Fintype ι] (k : ℕ) :
    HasLaw (canonicalOneShotUniform ι k) (uniformMeasure 0 1) (canonicalOneShotMeasure ι) := by
  simpa [canonicalOneShotUniform_def, Measure.snd] using
    hasLaw_comp_measurable (canonical_eval_hasLaw k) measurable_snd

theorem iIndepFun_canonicalOneShotNoise (ι : Type*) [Fintype ι] :
    iIndepFun (canonicalOneShotNoise ι) (canonicalOneShotMeasure ι) := by
  rw [canonicalOneShotMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp
    (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

theorem iIndepFun_canonicalOneShotUniform (ι : Type*) [Fintype ι] :
    iIndepFun (canonicalOneShotUniform ι) (canonicalOneShotMeasure ι) := by
  rw [canonicalOneShotMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp
    (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)

theorem indepFun_canonicalOneShotNoise_uniform (ι : Type*) [Fintype ι] :
    IndepFun (fun ω k ↦ canonicalOneShotNoise ι k ω)
      (fun ω k ↦ canonicalOneShotUniform ι k ω) (canonicalOneShotMeasure ι) := by
  have hf := measurable_pi_iff.mpr (measurable_canonicalOneShotNoise ι)
  have hg := measurable_pi_iff.mpr (measurable_canonicalOneShotUniform ι)
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    ((iIndepFun_canonicalOneShotNoise ι).hasLaw_infinitePi
      (hasLaw_canonicalOneShotNoise ι) hf.aemeasurable).map_eq,
    ((iIndepFun_canonicalOneShotUniform ι).hasLaw_infinitePi
      (hasLaw_canonicalOneShotUniform ι) hg.aemeasurable).map_eq, canonicalOneShotMeasure_def]
  exact ProbabilityTheory.infinitePi_prod_map_arrowProdEquivProdArrow
    (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι)) (fun _ : ℕ ↦ uniformMeasure 0 1)

theorem ae_mem_Ioc_canonicalOneShotUniform (ι : Type*) [Fintype ι] (k : ℕ) :
    ∀ᵐ ω ∂canonicalOneShotMeasure ι, canonicalOneShotUniform ι k ω ∈ Set.Ioc 0 1 := by
  have h := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)
  rw [← (hasLaw_canonicalOneShotUniform ι k).map_eq] at h
  exact ae_of_ae_map (measurable_canonicalOneShotUniform ι k).aemeasurable h

/-- Any i.i.d. $(\xi, U)$ realization induces `canonicalOneShotMeasure ι`. -/
theorem hasLaw_canonicalOneShot_of_iid {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    HasLaw (fun ω k ↦ (ξ k ω, U k ω)) (canonicalOneShotMeasure ι) P := by
  have hξ_pi := hξ_indep.hasLaw_infinitePi hξ (aemeasurable_pi_iff.mpr fun k ↦ (hξ k).aemeasurable)
  have hU_pi := hU_indep.hasLaw_infinitePi hU (aemeasurable_pi_iff.mpr fun k ↦ (hU k).aemeasurable)
  let e := MeasurableEquiv.arrowProdEquivProdArrow (EuclideanSpace ℝ ι) ℝ ℕ
  rw [← show ((Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι)).prod
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)).map e.symm =
      canonicalOneShotMeasure ι by
    rw [← ProbabilityTheory.infinitePi_prod_map_arrowProdEquivProdArrow,
      Measure.map_map e.symm.measurable e.measurable]; simp [canonicalOneShotMeasure_def]]
  exact hasLaw_comp_measurable (hξU.hasLaw_prod hξ_pi hU_pi) e.symm.measurable

private lemma lintegral_indep_step {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {Q : Measure Ω} [IsProbabilityMeasure Q] {ν : Measure β}
    [IsProbabilityMeasure ν] {Y : Ω → α} {W : Ω → β} (hY : Measurable Y)
    (hW : HasLaw W ν Q) (hind : IndepFun Y W Q) {A : Set α} (hA : MeasurableSet A)
    {S : Set (α × β)} (hS : MeasurableSet S) :
    Q {ω | Y ω ∈ A ∧ (Y ω, W ω) ∈ S} = ∫⁻ ω in Y ⁻¹' A, ν (Prod.mk (Y ω) ⁻¹' S) ∂Q := by
  have hYW := hind.hasLaw_prod ⟨hY.aemeasurable, rfl⟩ hW
  let T : Set (α × β) := (A ×ˢ Set.univ) ∩ S
  have hT : MeasurableSet T := (hA.prod MeasurableSet.univ).inter hS
  rw [show {ω | Y ω ∈ A ∧ (Y ω, W ω) ∈ S} = (fun ω ↦ (Y ω, W ω)) ⁻¹' T by ext ω; simp [T],
    ← Measure.map_apply_of_aemeasurable hYW.aemeasurable hT, hYW.map_eq, Measure.prod_apply hT]
  simp_rw [show ∀ y : α, ν (Prod.mk y ⁻¹' T) = A.indicator (fun z ↦ ν (Prod.mk z ⁻¹' S)) y from
    fun y ↦ by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]; congr 1; ext b; simp [T, hy]
      · rw [indicator_of_notMem hy, show Prod.mk y ⁻¹' T = ∅ by ext b; simp [T, hy], measure_empty]]
  rw [lintegral_map ((measurable_measure_prodMk_left hS).indicator hA) hY,
    ← lintegral_indicator (hY hA)]
  refine lintegral_congr fun ω ↦ ?_; by_cases hω : Y ω ∈ A <;> simp [hω]

private lemma canonical_indep_prefix {ι : Type*} [Fintype ι] (k : ℕ) :
    IndepFun (fun (ω : CanonicalOneShotSpace ι) (i : Fin k) ↦ ω i)
      (fun ω ↦ ω k) (canonicalOneShotMeasure ι) := by
  rw [canonicalOneShotMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun_prefix
    (fun i ↦ measurable_pi_apply i) k

private lemma continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCDF x).continuousAt

private lemma measurable_two_mul_stdNormalCDF_norm {ι : Type*} [Fintype ι] :
    Measurable (fun e : EuclideanSpace ℝ ι ↦ 2 * stdNormalCDF (‖e‖ / 2) - 1) :=
  ((by have := continuous_stdNormalCDF; fun_prop :
    Continuous fun x : ℝ ↦ 2 * stdNormalCDF (x / 2) - 1).measurable).comp continuous_norm.measurable

private lemma measurable_comp_reflectionCouplingE {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] {F : EuclideanSpace ℝ ι → ℝ} (hF : Measurable F)
    {h₁ h₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (B : Matrix ι ι ℝ) {Z : α → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hZ : Measurable Z) :
    Measurable (fun a ↦ F (reflectionCouplingE (h₁ (Z a).1) (h₂ (Z a).2) B)) :=
  hF.comp (((measurable_reflectionCouplingE B).comp (hh₁.prodMap hh₂)).comp hZ)

section CoupledChainDefs
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

section ExplicitHB
variable (h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ)

/-- Gaussian autoregressive Markov chain $Z_0 = z_0$, $Z_{k+1} = h_k(Z_k) + B_k \xi_k$. -/
def autoregressiveChain (z₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) :
    ℕ → Ω → EuclideanSpace ℝ ι
  | 0, _ => z₀
  | k + 1, ω => h k (autoregressiveChain z₀ ξ k ω) + (B k).toEuclideanLin (ξ k ω)
theorem autoregressiveChain_def (z₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι) :
    autoregressiveChain h B z₀ ξ = fun k ω ↦ match k with
      | 0 => z₀
      | k + 1 => h k (autoregressiveChain h B z₀ ξ k ω) + (B k).toEuclideanLin (ξ k ω) := by
  funext k ω; cases k <;> rfl
@[simp] theorem autoregressiveChain_zero (z₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) : autoregressiveChain h B z₀ ξ 0 ω = z₀ := by rfl
@[simp] theorem autoregressiveChain_succ (z₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) (ω : Ω) :
    autoregressiveChain h B z₀ ξ (k + 1) ω =
      h k (autoregressiveChain h B z₀ ξ k ω) + (B k).toEuclideanLin (ξ k ω) := by rfl

private lemma autoregressiveChain_comp_noise (z₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) (ω : Ω) :
    autoregressiveChain h B z₀ ξ k ω =
      autoregressiveChain h B z₀ (fun j (x : ℕ → EuclideanSpace ℝ ι) ↦ x j) k (fun j ↦ ξ j ω) := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Iterated one-shot reflection coupling $(Z_k, \tilde Z_k)_{k \ge 0}$
(`\eqref{eq: iterated one-shot coupling}`). -/
def iteratedOneShotPair (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _ => (z₀, tildeZ₀)
  | k + 1, ω =>
      let prev := iteratedOneShotPair z₀ tildeZ₀ ξ U k ω
      reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) (ξ k ω) (U k ω)
theorem iteratedOneShotPair_def (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) :
    iteratedOneShotPair h B z₀ tildeZ₀ ξ U = fun k ω ↦ match k with
      | 0 => (z₀, tildeZ₀)
      | k + 1 =>
          let prev := iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω
          reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) (ξ k ω) (U k ω) := by
  funext k ω; cases k <;> rfl
@[simp] theorem iteratedOneShotPair_zero (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (ω : Ω) :
    iteratedOneShotPair h B z₀ tildeZ₀ ξ U 0 ω = (z₀, tildeZ₀) := by rfl
@[simp] theorem iteratedOneShotPair_succ (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω =
      let prev := iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω
      reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) (ξ k ω) (U k ω) := by rfl

/-- Standardized drift difference $E_{k+1} = B_k^{-1}(h_k(\tilde Z_k) - h_k(Z_k))$ at step $k$. -/
def iteratedOneShotE (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  reflectionCouplingE (h k (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).1)
    (h k (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2) (B k)
theorem iteratedOneShotE_def (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω =
      reflectionCouplingE (h k (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).1)
        (h k (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2) (B k) := by rfl

/-- Unit reflection direction $e_{k+1} = E_{k+1} / \|E_{k+1}\|$ at 0-indexed step $k$. -/
def iteratedOneShotDir (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  reflectionCouplingDir (iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω)
theorem iteratedOneShotDir_def (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iteratedOneShotDir h B z₀ tildeZ₀ ξ U k ω =
      reflectionCouplingDir (iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω) := by rfl

/-- Likelihood ratio $p_{k+1}(z)$ at 0-indexed step $k$. -/
def iteratedOneShotProb (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (z : EuclideanSpace ℝ ι) :
    ℝ := reflectionCouplingProb (iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω) z
theorem iteratedOneShotProb_def (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (z : EuclideanSpace ℝ ι) :
    iteratedOneShotProb h B z₀ tildeZ₀ ξ U k ω z =
      reflectionCouplingProb (iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω) z := by rfl

/-- Coupled noise increment $\tilde\xi_k$ driving the second chain at 0-indexed step $k$. -/
def iteratedOneShotTildeNoise (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  reflectionCouplingNoise (iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω) (ξ k ω) (U k ω)
theorem iteratedOneShotTildeNoise_def (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U k ω =
      reflectionCouplingNoise (iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω) (ξ k ω) (U k ω) := by rfl

@[simp] theorem iteratedOneShotPair_fst_eq_autoregressiveChain (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).1 = autoregressiveChain h B z₀ ξ k ω := by
  induction k with | zero => rfl | succ k ih => simp [ih]

theorem iteratedOneShotPair_snd_eq_autoregressiveChain (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2 =
      autoregressiveChain h B tildeZ₀ (iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U) k ω := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, iteratedOneShotTildeNoise_def, iteratedOneShotE_def]

/-- Stickiness: once $Z_k = \tilde Z_k$, equality holds at all $\ell \ge k$. -/
theorem iteratedOneShotPair_eq_of_le (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) {k ℓ : ℕ} {ω : Ω} (hkℓ : k ≤ ℓ)
    (heq : (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).1 =
      (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2) :
    (iteratedOneShotPair h B z₀ tildeZ₀ ξ U ℓ ω).1 =
      (iteratedOneShotPair h B z₀ tildeZ₀ ξ U ℓ ω).2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkℓ; clear hkℓ
  induction d with
  | zero => simpa using heq
  | succ d ih =>
    simp only [Nat.add_succ, iteratedOneShotPair_succ]; rw [ih, reflectionCouplingPair_self]

@[simp] theorem iteratedOneShotPair_self (z₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iteratedOneShotPair h B z₀ z₀ ξ U k ω =
      (autoregressiveChain h B z₀ ξ k ω, autoregressiveChain h B z₀ ξ k ω) := by
  have heq := iteratedOneShotPair_eq_of_le h B z₀ z₀ ξ U (Nat.zero_le k) (ω := ω) rfl
  exact Prod.ext (iteratedOneShotPair_fst_eq_autoregressiveChain _ _ _ _ _ _ _ _)
    (heq.symm.trans (iteratedOneShotPair_fst_eq_autoregressiveChain _ _ _ _ _ _ _ _))

private def iteratedOneShotFin (z₀ tildeZ₀ : EuclideanSpace ℝ ι) :
    (k : ℕ) → (Fin k → EuclideanSpace ℝ ι × ℝ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _ => (z₀, tildeZ₀)
  | k + 1, w =>
      let prev := iteratedOneShotFin z₀ tildeZ₀ k (fun i ↦ w i.castSucc)
      reflectionCouplingPair (h k prev.1) (h k prev.2) (B k) (w (Fin.last k)).1 (w (Fin.last k)).2

private lemma iteratedOneShotFin_eq (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ)
    (ω : CanonicalOneShotSpace ι) :
    iteratedOneShotFin h B z₀ tildeZ₀ k (fun i ↦ ω i) =
      iteratedOneShotPair h B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k ω := by
  induction k with | zero => rfl | succ k ih => simp [iteratedOneShotFin, ← ih]

private lemma iteratedOneShotPair_comp_canonical (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → EuclideanSpace ℝ ι) (U : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω =
      iteratedOneShotPair h B z₀ tildeZ₀ (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k
        (fun j ↦ (ξ j ω, U j ω)) := by
  induction k with | zero => rfl | succ k ih => simp [ih]

end ExplicitHB

/-- Now-equals-forever property: $\mathbb{P}(Z_k = \tilde Z_k \wedge Z_\ell \neq \tilde Z_\ell) = 0$
for $k \le \ell$. -/
theorem iteratedOneShotPair_now_equals_forever [MeasurableSpace Ω] (P : Measure Ω)
    (h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (B : ℕ → Matrix ι ι ℝ)
    (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (ξ : ℕ → Ω → EuclideanSpace ℝ ι)
    (U : ℕ → Ω → ℝ) {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    P {ω | (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).1 =
        (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2 ∧
      (iteratedOneShotPair h B z₀ tildeZ₀ ξ U ℓ ω).1 ≠
        (iteratedOneShotPair h B z₀ tildeZ₀ ξ U ℓ ω).2} = 0 := by
  rw [show {ω | _} = (∅ : Set Ω) by
    ext ω; simp only [Set.mem_ofPred, mem_empty_iff_false, iff_false, not_and]
    exact fun heq hne ↦ hne (iteratedOneShotPair_eq_of_le h B z₀ tildeZ₀ ξ U hkℓ heq),
    measure_empty]

private lemma measurable_autoregressiveChain_seq
    {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ k, Measurable (h k))
    (B : ℕ → Matrix ι ι ℝ) (z₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (autoregressiveChain h B z₀ (fun j (x : ℕ → EuclideanSpace ℝ ι) ↦ x j) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact ((by fun_prop : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      p.1 + (B k).toEuclideanLin p.2).measurable).comp
      (((hh k).comp ih).prodMk (measurable_pi_apply k))

private lemma measurable_iteratedOneShotFin
    {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ k, Measurable (h k))
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (iteratedOneShotFin h B z₀ tildeZ₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_reflectionCouplingStep (hh k) (hh k) (B k)).comp
      ((ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)).prodMk
        (measurable_pi_apply (Fin.last k)))

private lemma measurable_canonicalIteratedOneShotPair
    {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ k, Measurable (h k))
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (iteratedOneShotPair h B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k) := by
  rw [show iteratedOneShotPair h B z₀ tildeZ₀ (canonicalOneShotNoise ι)
      (canonicalOneShotUniform ι) k = fun ω ↦ iteratedOneShotFin h B z₀ tildeZ₀ k (fun i ↦ ω i)
    from funext fun ω ↦ (iteratedOneShotFin_eq h B z₀ tildeZ₀ k ω).symm]
  exact (measurable_iteratedOneShotFin hh B z₀ tildeZ₀ k).comp
    (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply i.1)

private lemma measurable_canonicalIteratedOneShotTildeNoise
    {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ k, Measurable (h k))
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    Measurable (iteratedOneShotTildeNoise h B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k) := by
  rw [show iteratedOneShotTildeNoise h B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k =
      (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) ↦
        reflectionCouplingNoise (reflectionCouplingE (h k p.1.1) (h k p.1.2) (B k)) p.2.1 p.2.2) ∘
      fun ω : CanonicalOneShotSpace ι ↦
        (iteratedOneShotPair h B z₀ tildeZ₀ (canonicalOneShotNoise ι)
          (canonicalOneShotUniform ι) k ω, ω k)
    from funext fun ω ↦ by rw [Function.comp_apply, iteratedOneShotTildeNoise_def,
      iteratedOneShotE_def, canonicalOneShotNoise_apply, canonicalOneShotUniform_apply]]
  exact (measurable_reflectionCouplingNoiseStep (hh k) (hh k) (B k)).comp
    ((measurable_canonicalIteratedOneShotPair hh B z₀ tildeZ₀ k).prodMk (measurable_pi_apply k))

private lemma canonical_step_lintegral
    {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ j, Measurable (h j))
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) (k : ℕ)
    {A : Set (Fin (k + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hA : MeasurableSet A)
    {C : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hC : MeasurableSet C) :
    let ZC := iteratedOneShotPair h B z₀ tildeZ₀
      (canonicalOneShotNoise ι) (canonicalOneShotUniform ι)
    canonicalOneShotMeasure ι {ω | (fun i : Fin (k + 1) ↦ ZC i.1 ω) ∈ A ∧ ZC (k + 1) ω ∈ C} =
      ∫⁻ ω in (fun ω (i : Fin (k + 1)) ↦ ZC i.1 ω) ⁻¹' A,
        reflectionCouplingKernel (h k) (h k) (B k) (ZC k ω) C ∂canonicalOneShotMeasure ι := by
  intro ZC
  let Y : CanonicalOneShotSpace ι → Fin k → EuclideanSpace ℝ ι × ℝ := fun ω i ↦ ω i
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply i.1
  let prefFin : (Fin k → EuclideanSpace ℝ ι × ℝ) →
      Fin (k + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun w j ↦ iteratedOneShotFin h B z₀ tildeZ₀ j.1
      (fun i : Fin j.1 ↦ w (i.castLE (Nat.le_of_lt_succ j.2)))
  have hprefFin : Measurable prefFin := measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦
    (measurable_iteratedOneShotFin hh B z₀ tildeZ₀ j.1).comp
      (measurable_pi_iff.mpr fun (i : Fin j.1) ↦
        measurable_pi_apply (i.castLE (Nat.le_of_lt_succ j.2)))
  have hpref_eq : ∀ ω, prefFin (Y ω) = fun j : Fin (k + 1) ↦ ZC j.1 ω := fun ω ↦
    funext fun j ↦ iteratedOneShotFin_eq h B z₀ tildeZ₀ j.1 ω
  let S : Set ((Fin k → EuclideanSpace ℝ ι × ℝ) × (EuclideanSpace ℝ ι × ℝ)) :=
    {q | reflectionCouplingPair (h k (prefFin q.1 (Fin.last k)).1)
      (h k (prefFin q.1 (Fin.last k)).2) (B k) q.2.1 q.2.2 ∈ C}
  have hS : MeasurableSet S :=
    ((measurable_reflectionCouplingStep (hh k) (hh k) (B k)).comp
      (((measurable_pi_apply (Fin.last k)).comp
        (hprefFin.comp measurable_fst)).prodMk measurable_snd)) hC
  rw [show {ω | (fun i : Fin (k + 1) ↦ ZC i.1 ω) ∈ A ∧ ZC (k + 1) ω ∈ C} =
      {ω | Y ω ∈ prefFin ⁻¹' A ∧ (Y ω, ω k) ∈ S} by ext ω; simp [S, hpref_eq, ZC],
    lintegral_indep_step hY_meas (canonical_eval_hasLaw k) (canonical_indep_prefix k)
      (hprefFin hA) hS,
    show Y ⁻¹' (prefFin ⁻¹' A) = (fun ω (i : Fin (k + 1)) ↦ ZC i.1 ω) ⁻¹' A by
      ext ω; simp [hpref_eq]]
  have hZC_meas := measurable_canonicalIteratedOneShotPair hh B z₀ tildeZ₀
  refine setLIntegral_congr_fun
    ((measurable_pi_iff.mpr fun (i : Fin (k + 1)) ↦ hZC_meas i.1) hA) fun ω _ ↦ ?_
  have hlast : prefFin (Y ω) (Fin.last k) = ZC k ω := congr_fun (hpref_eq ω) (Fin.last k)
  rw [reflectionCouplingKernel_apply (hh k) (hh k) (B k) (ZC k ω),
    Measure.map_apply (measurable_reflectionCouplingPair_const _ _ _) hC]
  congr 1; ext a; simp only [mem_preimage, Set.mem_ofPred, S, hlast]

private lemma map_canonicalIteratedOneShotTildeNoise
    {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ k, Measurable (h k))
    (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) :
    (canonicalOneShotMeasure ι).map (fun ω k ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀
        (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k ω) =
      Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have htildeC_meas := measurable_canonicalIteratedOneShotTildeNoise hh B z₀ tildeZ₀
  have hprefix_prod : ∀ (n : ℕ) (t : ℕ → Set (EuclideanSpace ℝ ι)), (∀ j, MeasurableSet (t j)) →
      canonicalOneShotMeasure ι {ω | ∀ j < n, iteratedOneShotTildeNoise h B z₀ tildeZ₀
          (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) j ω ∈ t j} =
        ∏ j ∈ Finset.range n, stdGaussian (EuclideanSpace ℝ ι) (t j) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      let Y : CanonicalOneShotSpace ι → Fin n → EuclideanSpace ℝ ι × ℝ := fun ω i ↦ ω i
      have hY_meas : Measurable Y := measurable_pi_iff.mpr fun (i : Fin n) ↦ measurable_pi_apply i.1
      let tildeFin : (j : Fin n) → (Fin n → EuclideanSpace ℝ ι × ℝ) → EuclideanSpace ℝ ι :=
        fun j w ↦
          let prev := iteratedOneShotFin h B z₀ tildeZ₀ j.1
            (fun i : Fin j.1 ↦ w (i.castLE (Nat.le_of_lt j.2)))
          reflectionCouplingNoise (reflectionCouplingE (h j.1 prev.1) (h j.1 prev.2) (B j.1))
            (w j).1 (w j).2
      have htildeFin : ∀ j : Fin n, Measurable (tildeFin j) := fun j ↦
        (measurable_reflectionCouplingNoiseStep (hh j.1) (hh j.1) (B j.1)).comp
          (((measurable_iteratedOneShotFin hh B z₀ tildeZ₀ j.1).comp
            (measurable_pi_iff.mpr fun (i : Fin j.1) ↦
              measurable_pi_apply (i.castLE (Nat.le_of_lt j.2)))).prodMk (measurable_pi_apply j))
      let A : Set (Fin n → EuclideanSpace ℝ ι × ℝ) := ⋂ j : Fin n, tildeFin j ⁻¹' t j.1
      have hA : MeasurableSet A := MeasurableSet.iInter fun j ↦ htildeFin j (ht j.1)
      let S : Set ((Fin n → EuclideanSpace ℝ ι × ℝ) × (EuclideanSpace ℝ ι × ℝ)) :=
        {q | (let prev := iteratedOneShotFin h B z₀ tildeZ₀ n q.1
          reflectionCouplingNoise (reflectionCouplingE (h n prev.1) (h n prev.2) (B n))
            q.2.1 q.2.2) ∈ t n}
      have hS : MeasurableSet S :=
        ((measurable_reflectionCouplingNoiseStep (hh n) (hh n) (B n)).comp
          (((measurable_iteratedOneShotFin hh B z₀ tildeZ₀ n).comp measurable_fst).prodMk
            measurable_snd)) (ht n)
      have htildeFin_eq : ∀ (j : Fin n) (ω : CanonicalOneShotSpace ι),
          tildeFin j (Y ω) = iteratedOneShotTildeNoise h B z₀ tildeZ₀
            (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) j.1 ω := fun j ω ↦ by
        dsimp only [tildeFin, Y]
        rw [show (fun i : Fin j.1 ↦ ω (i.castLE (Nat.le_of_lt j.2)).1) = fun i ↦ ω i.1 from rfl,
          iteratedOneShotFin_eq, iteratedOneShotTildeNoise_def, iteratedOneShotE_def]; rfl
      have hEn_eq : ∀ ω : CanonicalOneShotSpace ι,
          ((Y ω, ω n) ∈ S) ↔ iteratedOneShotTildeNoise h B z₀ tildeZ₀
            (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) n ω ∈ t n := fun ω ↦ by
        simp only [S, Y, Set.mem_ofPred, iteratedOneShotFin_eq, iteratedOneShotTildeNoise_def,
          iteratedOneShotE_def, canonicalOneShotNoise_apply, canonicalOneShotUniform_apply]
      have hYA : Y ⁻¹' A = {ω | ∀ j < n, iteratedOneShotTildeNoise h B z₀ tildeZ₀
          (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) j ω ∈ t j} := by
        ext ω; simp only [mem_preimage, mem_iInter, A, htildeFin_eq, Set.mem_ofPred]
        exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩
      have hev : {ω : CanonicalOneShotSpace ι | ∀ j < n + 1, iteratedOneShotTildeNoise h B z₀
          tildeZ₀ (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) j ω ∈ t j} =
          {ω | Y ω ∈ A ∧ (Y ω, ω n) ∈ S} := by
        ext ω; change (∀ j < n + 1, _) ↔ ω ∈ Y ⁻¹' A ∧ (Y ω, ω n) ∈ S
        rw [hYA, Set.mem_ofPred, hEn_eq]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩,
          fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun e ↦ e ▸ h2)⟩
      rw [hev, lintegral_indep_step hY_meas (canonical_eval_hasLaw n)
        (canonical_indep_prefix n) hA hS]
      simp_rw [show ∀ ω, ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1))
          (Prod.mk (Y ω) ⁻¹' S) = stdGaussian (EuclideanSpace ℝ ι) (t n) from fun ω ↦ by
        let prev := iteratedOneShotFin h B z₀ tildeZ₀ n (Y ω)
        change ((stdGaussian (EuclideanSpace ℝ ι)).prod (uniformMeasure 0 1))
          ((fun p : EuclideanSpace ℝ ι × ℝ ↦
            reflectionCouplingNoise (reflectionCouplingE (h n prev.1) (h n prev.2) (B n))
              p.1 p.2) ⁻¹' t n) = _
        rw [← Measure.map_apply (measurable_reflectionCouplingNoise_const _) (ht n),
          map_reflectionCouplingNoise]]
      rw [setLIntegral_const, hYA, ih, Finset.prod_range_succ, mul_comm]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr htildeC_meas)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let N := s.sup id + 1
  let t' : ℕ → Set (EuclideanSpace ℝ ι) := fun j ↦ if j ∈ s then t j else Set.univ
  have ht' : ∀ j, MeasurableSet (t' j) := fun j ↦ by
    by_cases hj : j ∈ s <;> simp [t', hj, ht j]
  have hsub : s ⊆ Finset.range N := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  rw [show ((fun ω k ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀ (canonicalOneShotNoise ι)
      (canonicalOneShotUniform ι) k ω) ⁻¹' (s : Set ℕ).pi t) =
      {ω | ∀ j < N, iteratedOneShotTildeNoise h B z₀ tildeZ₀ (canonicalOneShotNoise ι)
        (canonicalOneShotUniform ι) j ω ∈ t' j} by
    ext ω; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred, t']
    refine ⟨fun h j _ ↦ by split_ifs with hj; exacts [h j hj, trivial], fun h j hj ↦ ?_⟩
    have hN := h j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    rwa [ite_eq_left_iff.mpr fun hns ↦ absurd hj hns] at hN,
    hprefix_prod N t' ht', ← Finset.prod_subset hsub]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [t', hj]
  · intro j _ hj; simp [t', hj]

section CoupledChainIID
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh : ∀ j, Measurable (h j))
  (B : ℕ → Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
  {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
  (hξ : ∀ j, HasLaw (ξ j) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
  (hU : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
  (hξU : IndepFun (fun ω j ↦ ξ j ω) (fun ω j ↦ U j ω) P)
include hh hξ hξ_indep hU hU_indep hξU

/-- Joint law of reflected noises $(\tilde\xi_k)_{k \in \mathbb{N}}$ is
$\bigotimes_{k \in \mathbb{N}} \mathcal{N}(0, I)$. -/
theorem hasLaw_iteratedOneShotTildeNoise_infinitePi :
    HasLaw (fun ω k ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U k ω)
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι)) P := by
  rw [show (fun ω k ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U k ω) =
      (fun ω' k ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀ (canonicalOneShotNoise ι)
        (canonicalOneShotUniform ι) k ω') ∘ fun ω j ↦ (ξ j ω, U j ω) by
    funext ω k; simp only [Function.comp_apply, iteratedOneShotTildeNoise_def,
      iteratedOneShotE_def, ← iteratedOneShotPair_comp_canonical, canonicalOneShotNoise_apply,
      canonicalOneShotUniform_apply],
    ← map_canonicalIteratedOneShotTildeNoise hh B z₀ tildeZ₀]
  exact hasLaw_comp_measurable (hasLaw_canonicalOneShot_of_iid hξ hξ_indep hU hU_indep hξU)
    (measurable_pi_iff.mpr (measurable_canonicalIteratedOneShotTildeNoise hh B z₀ tildeZ₀))

/-- Each reflected noise $\tilde\xi_k$ has marginal law $\mathcal{N}(0, I)$. -/
theorem hasLaw_iteratedOneShotTildeNoise (k : ℕ) :
    HasLaw (iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U k)
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  simpa [Measure.infinitePi_map_eval] using hasLaw_comp_measurable
    (hasLaw_iteratedOneShotTildeNoise_infinitePi hh B z₀ tildeZ₀ hξ hξ_indep hU hU_indep hξU)
    (measurable_pi_apply k)

/-- The reflected noises $(\tilde\xi_k)_{k \in \mathbb{N}}$ are mutually independent. -/
theorem iIndepFun_iteratedOneShotTildeNoise :
    iIndepFun (iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U) P := by
  have hpi := hasLaw_iteratedOneShotTildeNoise_infinitePi hh B z₀ tildeZ₀
    hξ hξ_indep hU hU_indep hξU
  let Ψ := hpi.aemeasurable.mk (fun ω k ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U k ω)
  have hΨ_meas : Measurable Ψ := hpi.aemeasurable.measurable_mk
  have hΨ_ae := hpi.aemeasurable.ae_eq_mk
  have hΨ_map : P.map Ψ = Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← Measure.map_congr hΨ_ae, hpi.map_eq]
  let X : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ Ψ ω k
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ (measurable_pi_apply k).comp hΨ_meas
  have hΨ_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas]
    have heval : ∀ k, P.map (X k) = stdGaussian (EuclideanSpace ℝ ι) := fun k ↦ by
      change P.map ((fun x : ℕ → EuclideanSpace ℝ ι ↦ x k) ∘ Ψ) = _
      rw [← Measure.map_map (measurable_pi_apply k) hΨ_meas, hΨ_map, Measure.infinitePi_map_eval]
    simpa [X, heval] using hΨ_map
  exact (iIndepFun_congr fun k ↦ hΨ_ae.mono fun ω hω ↦ (congr_fun hω k).symm).mp hΨ_indep

/-- Path-distribution identity for the second process $(\tilde Z_k)_{k \in \mathbb{N}}$. -/
theorem identDistrib_iteratedOneShotPair_snd_autoregressiveChain :
    IdentDistrib (fun ω k ↦ (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2)
      (fun ω k ↦ autoregressiveChain h B tildeZ₀ ξ k ω) P P := by
  let F : (ℕ → EuclideanSpace ℝ ι) → (ℕ → EuclideanSpace ℝ ι) :=
    fun x k ↦ autoregressiveChain h B tildeZ₀ (fun j y ↦ y j) k x
  have hF := measurable_pi_iff.mpr (measurable_autoregressiveChain_seq hh B tildeZ₀)
  have h1 := hasLaw_comp_measurable
    (hasLaw_iteratedOneShotTildeNoise_infinitePi hh B z₀ tildeZ₀ hξ hξ_indep hU hU_indep hξU) hF
  have h2 := hasLaw_comp_measurable
    (hξ_indep.hasLaw_infinitePi hξ (aemeasurable_pi_iff.mpr fun k ↦ (hξ k).aemeasurable)) hF
  rw [show (fun ω k ↦ (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω).2) =
      fun ω ↦ F (fun j ↦ iteratedOneShotTildeNoise h B z₀ tildeZ₀ ξ U j ω) by
      funext ω k
      rw [iteratedOneShotPair_snd_eq_autoregressiveChain, autoregressiveChain_comp_noise],
    show (fun ω k ↦ autoregressiveChain h B tildeZ₀ ξ k ω) = fun ω ↦ F (fun j ↦ ξ j ω) from
      funext fun ω ↦ funext fun k ↦ autoregressiveChain_comp_noise h B tildeZ₀ ξ k ω]
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

/-- At every step $k$, `iteratedOneShotPair` couples the step-$k$ marginals of the two chains. -/
theorem isCoupling_map_iteratedOneShotPair (k : ℕ) :
    IsCoupling (P.map (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k))
      (P.map (autoregressiveChain h B z₀ ξ k))
      (P.map (autoregressiveChain h B tildeZ₀ ξ k)) := by
  have hΦ := hasLaw_canonicalOneShot_of_iid hξ hξ_indep hU hU_indep hξU
  have hpair_meas : AEMeasurable (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k) P := by
    rw [show iteratedOneShotPair h B z₀ tildeZ₀ ξ U k =
        iteratedOneShotPair h B z₀ tildeZ₀ (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) k ∘
          fun ω j ↦ (ξ j ω, U j ω) from
      funext fun ω ↦ iteratedOneShotPair_comp_canonical h B z₀ tildeZ₀ ξ U k ω]
    exact (measurable_canonicalIteratedOneShotPair hh B z₀ tildeZ₀ k).comp_aemeasurable
      hΦ.aemeasurable
  have hid := (identDistrib_iteratedOneShotPair_snd_autoregressiveChain hh B z₀ tildeZ₀
    hξ hξ_indep hU hU_indep hξU).comp (measurable_pi_apply k)
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_meas]
    congr 1; funext ω; simp
  · rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_meas]
    exact hid.map_eq

private lemma setIntegral_iteratedOneShotPair_ne_succ {k : ℕ} (hBk : IsUnit (B k).det)
    {B_set : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hB_set : MeasurableSet B_set) :
    P.real ((iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ⁻¹' B_set) ∩
        {ω | (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
          (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).2}) =
      ∫ ω in iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ⁻¹' B_set,
        (2 * stdNormalCDF (‖iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω‖ / 2) - 1) ∂P := by
  have hΦ := hasLaw_canonicalOneShot_of_iid hξ hξ_indep hU hU_indep hξU
  let ZC := iteratedOneShotPair h B z₀ tildeZ₀ (canonicalOneShotNoise ι) (canonicalOneShotUniform ι)
  have hZC_meas := measurable_canonicalIteratedOneShotPair hh B z₀ tildeZ₀
  let A : Set (Fin (k + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    (fun w ↦ w (Fin.last k)) ⁻¹' B_set
  have hA : MeasurableSet A := (measurable_pi_apply (Fin.last k)) hB_set
  let g_state : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ 2 * stdNormalCDF (‖reflectionCouplingE (h k z.1) (h k z.2) (B k)‖ / 2) - 1
  have hgC_meas : Measurable (fun ω' ↦ g_state (ZC k ω')) :=
    measurable_comp_reflectionCouplingE measurable_two_mul_stdNormalCDF_norm (hh k) (hh k) (B k)
      (hZC_meas k)
  have hg_nonneg : ∀ z, 0 ≤ g_state z := fun _ ↦
    two_mul_stdNormalCDF_sub_one_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
  have hgC_int : Integrable (fun ω' ↦ g_state (ZC k ω')) (canonicalOneShotMeasure ι) :=
    Integrable.of_bound hgC_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg _)]; exact two_mul_stdNormalCDF_sub_one_le_one _)
  have hev_meas : MeasurableSet {ω' : CanonicalOneShotSpace ι |
      (fun i : Fin (k + 1) ↦ ZC i.1 ω') ∈ A ∧ ZC (k + 1) ω' ∈ (Set.diagonal _)ᶜ} :=
    ((measurable_pi_iff.mpr fun (i : Fin (k + 1)) ↦ hZC_meas i.1) hA).inter
      (measurableSet_diagonal.compl.preimage (hZC_meas (k + 1)))
  let _ : IsMarkovKernel (reflectionCouplingKernel (h k) (h k) (B k)) :=
    isMarkovKernel_reflectionCouplingKernel (hh k) (hh k) (B k)
  have hlint_eq : ∫⁻ ω' in (fun ω' (i : Fin (k + 1)) ↦ ZC i.1 ω') ⁻¹' A,
      reflectionCouplingKernel (h k) (h k) (B k) (ZC k ω') (Set.diagonal _)ᶜ
        ∂canonicalOneShotMeasure ι =
      ∫⁻ ω' in ZC k ⁻¹' B_set, ENNReal.ofReal (g_state (ZC k ω')) ∂canonicalOneShotMeasure ι :=
    setLIntegral_congr_fun ((measurable_pi_iff.mpr fun (i : Fin (k + 1)) ↦ hZC_meas i.1) hA)
      fun ω' _ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
          reflectionCouplingKernel_compl_diagonal_real (hh k) (hh k) hBk (ZC k ω')]
        dsimp only [g_state]; rw [reflectionCouplingE_def]
  rw [measureReal_def, show (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ⁻¹' B_set) ∩
        {ω | (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
          (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).2} =
      (fun ω j ↦ (ξ j ω, U j ω)) ⁻¹' {ω' | (fun i : Fin (k + 1) ↦ ZC i.1 ω') ∈ A ∧
        ZC (k + 1) ω' ∈ (Set.diagonal _)ᶜ} by
      ext ω; simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred, A, Fin.val_last, ZC,
        ← iteratedOneShotPair_comp_canonical, mem_compl_iff, mem_diagonal_iff],
    ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hev_meas, hΦ.map_eq,
    canonical_step_lintegral hh B z₀ tildeZ₀ k hA measurableSet_diagonal.compl, hlint_eq,
    ← ofReal_integral_eq_lintegral_ofReal hgC_int.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ hg_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hg_nonneg _),
    ← hΦ.map_eq, setIntegral_map (hZC_meas k hB_set)
      (by rw [hΦ.map_eq]; exact hgC_meas.aestronglyMeasurable) hΦ.aemeasurable,
    show (fun ω j ↦ (ξ j ω, U j ω)) ⁻¹' (ZC k ⁻¹' B_set) =
      iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ⁻¹' B_set by
      ext ω; simp only [mem_preimage, ZC, ← iteratedOneShotPair_comp_canonical]]
  congr 1; funext ω; dsimp only [g_state, ZC]
  rw [← iteratedOneShotPair_comp_canonical, ← iteratedOneShotE_def]

/-- Conditional one-step non-meeting rate (`\eqref{eq: conditioned one-step rejection rate}`). -/
theorem condExp_iteratedOneShotPair_ne_succ
    (hξ_meas : ∀ j, Measurable (ξ j)) (hU_meas : ∀ j, Measurable (U j))
    {k : ℕ} (hBk : IsUnit (B k).det) :
    P[({ω | (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
        (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).2}).indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k) inferInstance]
      =ᵐ[P] fun ω ↦ 2 * stdNormalCDF (‖iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω‖ / 2) - 1 := by
  have hZ_meas : ∀ j, Measurable (iteratedOneShotPair h B z₀ tildeZ₀ ξ U j) := fun j ↦ by
    rw [show iteratedOneShotPair h B z₀ tildeZ₀ ξ U j =
        iteratedOneShotPair h B z₀ tildeZ₀ (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) j ∘
          fun ω i ↦ (ξ i ω, U i ω)
      from funext fun ω ↦ iteratedOneShotPair_comp_canonical h B z₀ tildeZ₀ ξ U j ω]
    exact (measurable_canonicalIteratedOneShotPair hh B z₀ tildeZ₀ j).comp
      (measurable_pi_iff.mpr fun i ↦ (hξ_meas i).prodMk (hU_meas i))
  have hm_le : MeasurableSpace.comap (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := (hZ_meas k).comap_le
  let _ : SigmaFinite (P.trim hm_le) := (isFiniteMeasure_trim hm_le).toSigmaFinite
  let g_state : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ 2 * stdNormalCDF (‖reflectionCouplingE (h k z.1) (h k z.2) (B k)‖ / 2) - 1
  have hg_meas : Measurable g_state :=
    measurable_comp_reflectionCouplingE measurable_two_mul_stdNormalCDF_norm (hh k) (hh k) (B k)
      measurable_id
  have hg_m : StronglyMeasurable[MeasurableSpace.comap
      (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k) inferInstance]
      (fun ω ↦ g_state (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω)) :=
    hg_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hne_meas : MeasurableSet {ω | (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
      (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).2} :=
    measurableSet_diagonal.compl.preimage (hZ_meas (k + 1))
  have hgZ_meas : Measurable (fun ω ↦ g_state (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω)) :=
    measurable_comp_reflectionCouplingE measurable_two_mul_stdNormalCDF_norm (hh k) (hh k) (B k)
      (hZ_meas k)
  have hg_int : Integrable (fun ω ↦ g_state (iteratedOneShotPair h B z₀ tildeZ₀ ξ U k ω)) P :=
    Integrable.of_bound hgZ_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg
          (two_mul_stdNormalCDF_sub_one_nonneg (div_nonneg (norm_nonneg _) zero_le_two))]
        exact two_mul_stdNormalCDF_sub_one_le_one _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le ((integrable_const (1 : ℝ)).indicator
      hne_meas) (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_m.aestronglyMeasurable
    ).symm.trans (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [g_state]; rw [← iteratedOneShotE_def])
  obtain ⟨B_set, hB_set, rfl⟩ := hs; symm
  rw [setIntegral_indicator hne_meas, setIntegral_const, smul_eq_mul, mul_one,
    setIntegral_iteratedOneShotPair_ne_succ hh B z₀ tildeZ₀ hξ hξ_indep hU hU_indep hξU
      hBk hB_set]
  congr 1

/-- Unconditional one-step non-meeting expectation
(`\eqref{eq: conditioned one-step rejection rate}`). -/
theorem iteratedOneShotPair_ne_prob_succ {k : ℕ} (hBk : IsUnit (B k).det) :
    P.real {ω | (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).1 ≠
        (iteratedOneShotPair h B z₀ tildeZ₀ ξ U (k + 1) ω).2} =
      ∫ ω, (2 * stdNormalCDF (‖iteratedOneShotE h B z₀ tildeZ₀ ξ U k ω‖ / 2) - 1) ∂P := by
  simpa using setIntegral_iteratedOneShotPair_ne_succ hh B z₀ tildeZ₀
    hξ hξ_indep hU hU_indep hξU hBk MeasurableSet.univ

end CoupledChainIID

/-- In the time-homogeneous setting, `iteratedOneShotPair` has law `markovChainLaw` with kernel
`reflectionCouplingKernel h₀ h₀ B₀`. -/
theorem hasLaw_iteratedOneShotPair_markovChainLaw [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh₀ : Measurable h₀)
    (B₀ : Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι)
    {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {U : ℕ → Ω → ℝ}
    (hξ : ∀ k, HasLaw (ξ k) (stdGaussian (EuclideanSpace ℝ ι)) P) (hξ_indep : iIndepFun ξ P)
    (hU : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P) (hU_indep : iIndepFun U P)
    (hξU : IndepFun (fun ω k ↦ ξ k ω) (fun ω k ↦ U k ω) P) :
    let _ : IsMarkovKernel (reflectionCouplingKernel h₀ h₀ B₀) :=
      isMarkovKernel_reflectionCouplingKernel hh₀ hh₀ B₀
    HasLaw (fun ω k ↦ iteratedOneShotPair (fun _ ↦ h₀) (fun _ ↦ B₀) z₀ tildeZ₀ ξ U k ω)
      (markovChainLaw (Measure.dirac (z₀, tildeZ₀)) (reflectionCouplingKernel h₀ h₀ B₀)) P := by
  intro _
  let κ := reflectionCouplingKernel h₀ h₀ B₀
  let XC := iteratedOneShotPair (fun _ ↦ h₀) (fun _ ↦ B₀) z₀ tildeZ₀
    (canonicalOneShotNoise ι) (canonicalOneShotUniform ι)
  have hXC_meas : ∀ n, Measurable (XC n) :=
    measurable_canonicalIteratedOneShotPair (fun _ ↦ hh₀) (fun _ ↦ B₀) z₀ tildeZ₀
  have hQ : HasLaw (fun ω n ↦ XC n ω) (markovChainLaw (Measure.dirac (z₀, tildeZ₀)) κ)
      (canonicalOneShotMeasure ι) := by
    rw [TauCeti.Probability.hasLaw_markovChainLaw_iff (Measure.dirac (z₀, tildeZ₀)) κ
      (fun n ↦ (hXC_meas n).aemeasurable)]
    refine ⟨by change (canonicalOneShotMeasure ι).map (fun _ ↦ (z₀, tildeZ₀)) = _; simp,
      fun n ↦ Measure.ext_prod fun {A C} hA hC ↦ ?_⟩
    rw [TauCeti.Probability.prefixLaw_compProd_apply_prod κ hXC_meas n hA hC,
      Measure.map_apply ((measurable_pi_iff.mpr fun (i : Fin (n + 1)) ↦ hXC_meas i.1).prodMk
        (hXC_meas (n + 1))) (hA.prod hC)]
    exact canonical_step_lintegral (fun _ ↦ hh₀) (fun _ ↦ B₀) z₀ tildeZ₀ n hA hC
  rw [show (fun ω k ↦ iteratedOneShotPair (fun _ ↦ h₀) (fun _ ↦ B₀) z₀ tildeZ₀ ξ U k ω) =
      (fun ω' k ↦ XC k ω') ∘ fun ω j ↦ (ξ j ω, U j ω) from
    funext fun ω ↦ funext fun k ↦ iteratedOneShotPair_comp_canonical _ _ _ _ _ _ k ω]
  change HasLaw _ (markovChainLaw (Measure.dirac (z₀, tildeZ₀)) κ) P
  rw [← hQ.map_eq]
  exact hasLaw_comp_measurable (hasLaw_canonicalOneShot_of_iid hξ hξ_indep hU hU_indep hξU)
    (measurable_pi_iff.mpr hXC_meas)

/-- On path space, `markovChainLaw` with `reflectionCouplingKernel` satisfies now-equals-forever. -/
theorem markovChainLaw_reflectionCouplingKernel_now_equals_forever
    {h₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hh₀ : Measurable h₀)
    (B₀ : Matrix ι ι ℝ) (z₀ tildeZ₀ : EuclideanSpace ℝ ι) {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    let _ : IsMarkovKernel (reflectionCouplingKernel h₀ h₀ B₀) :=
      isMarkovKernel_reflectionCouplingKernel hh₀ hh₀ B₀
    markovChainLaw (Measure.dirac (z₀, tildeZ₀)) (reflectionCouplingKernel h₀ h₀ B₀)
      {x | (x k).1 = (x k).2 ∧ (x ℓ).1 ≠ (x ℓ).2} = 0 := by
  intro _
  have hlaw := hasLaw_iteratedOneShotPair_markovChainLaw hh₀ B₀ z₀ tildeZ₀
    (hasLaw_canonicalOneShotNoise ι) (iIndepFun_canonicalOneShotNoise ι)
    (hasLaw_canonicalOneShotUniform ι) (iIndepFun_canonicalOneShotUniform ι)
    (indepFun_canonicalOneShotNoise_uniform ι)
  let E_ev : Set (ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    {x | (x k).1 = (x k).2 ∧ (x ℓ).1 ≠ (x ℓ).2}
  have hE_ev : MeasurableSet E_ev :=
    (measurableSet_diagonal.preimage (measurable_pi_apply k)).inter
      (measurableSet_diagonal.compl.preimage (measurable_pi_apply ℓ))
  change markovChainLaw _ _ E_ev = 0
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hE_ev]
  exact iteratedOneShotPair_now_equals_forever (canonicalOneShotMeasure ι)
    (fun _ ↦ h₀) (fun _ ↦ B₀) z₀ tildeZ₀
    (canonicalOneShotNoise ι) (canonicalOneShotUniform ι) hkℓ

end CoupledChainDefs
end IteratedOneShot

end Papers.arxiv_2605_31088
