module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tue Do and Daniel Alabi, "Diffusion Sensitivity Geometry and Strong Duality for Optimal
Privacy-Utility Tradeoffs", arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original
paper copyright (c) 2026 Tue Do and Daniel Alabi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Core Definitions for Ideal Diffusion Denoiser Sensitivity and Privacy

This module defines the fundamental mathematical objects for the privacy-utility analysis of ideal
diffusion denoisers (`arXiv:2610.28991v1`):

1. **Ideal empirical posterior mean and diffusion noise predictor**:
   - Unnormalized Gaussian kernel weights `gaussianWeight`, multiset total weights `totalWeight`,
     normalized responsibilities `responsibility`, and posterior means `posteriorMean` (on
     multisets) and `posteriorMeanVec` (on indexed datasets).
   - Convex-hull containment `posteriorMean_mem_convexHull` and `posteriorMeanVec_mem_convexHull`.
   - Exact Bayes posterior weight identity `bayesPosteriorWeight_eq_responsibility` and
     conditional expectation characterization `condExp_posteriorMeanVec`.
   - Rescaled diffusion noise predictor `idealNoisePredictor` and reconstruction equivalence
     `diffusionPosteriorMean_eq_posteriorMean`.
2. **Gaussian release mechanism and weighted quadratic utility**:
   - Additive Gaussian mechanism `gaussianMechanism` and `idealDenoiserMechanism`, equivalence with
     centered Gaussian perturbation `gaussianMechanism_eq_map_add`, weighted quadratic error
     `integral_quadLoss_multivariateGaussian`, isotropic trace identity
     `integral_sq_norm_multivariateGaussian`, zero baseline cross-term
     `integral_inner_baseline_multivariateGaussian`, and noise-predictor perturbation scaling
     `map_noisePredictorPerturb_eq`.
3. **Deletion shifts, sensitivity sets, and privacy definitions**:
   - Record deletion shift `deletionShift`, add/remove adjacency `addRemoveAdjacent` and sensitivity
     set `addRemoveSensitivitySet`, replacement adjacency `replacementAdjacent` and sensitivity set
     `replacementSensitivitySet`.
   - Rényi differential privacy `IsRenyiDP`, zero-concentrated differential privacy `IsZCDP`,
     approximate differential privacy `IsApproxDP`, hypothesis-testing trade-off function `tradeOff`
     and Gaussian differential privacy `IsGDP`, and Cuff–Yu conditional mutual-information privacy
     `IsMIDP`.

## Main declarations

* `Papers.«arxiv-2610.28991».gaussianWeight`, `Papers.«arxiv-2610.28991».totalWeight`,
  `Papers.«arxiv-2610.28991».posteriorMean`, `Papers.«arxiv-2610.28991».responsibility`,
  `Papers.«arxiv-2610.28991».posteriorMeanVec`, `Papers.«arxiv-2610.28991».posteriorMean_map_univ`.
* `Papers.«arxiv-2610.28991».posteriorMean_mem_convexHull`,
  `Papers.«arxiv-2610.28991».posteriorMeanVec_mem_convexHull`,
  `Papers.«arxiv-2610.28991».bayesPosteriorWeight_eq_responsibility`,
  `Papers.«arxiv-2610.28991».condExp_posteriorMeanVec`.
* `Papers.«arxiv-2610.28991».rescaledNoiseScale`, `Papers.«arxiv-2610.28991».rescaledQuery`,
  `Papers.«arxiv-2610.28991».idealNoisePredictor`,
  `Papers.«arxiv-2610.28991».diffusionPosteriorMean`,
  `Papers.«arxiv-2610.28991».diffusionPosteriorMean_eq_posteriorMean`.
* `Papers.«arxiv-2610.28991».gaussianMechanism`, `Papers.«arxiv-2610.28991».idealDenoiserMechanism`,
  `Papers.«arxiv-2610.28991».utilityWeight`,
  `Papers.«arxiv-2610.28991».integral_quadLoss_multivariateGaussian`,
  `Papers.«arxiv-2610.28991».integral_sq_norm_multivariateGaussian`,
  `Papers.«arxiv-2610.28991».integral_inner_baseline_multivariateGaussian`,
  `Papers.«arxiv-2610.28991».map_noisePredictorPerturb_eq`,
  `Papers.«arxiv-2610.28991».map_meanPerturb_to_noisePredictor_eq`,
  `Papers.«arxiv-2610.28991».integral_quadLoss_noisePredictor`.
* `Papers.«arxiv-2610.28991».deletionShift`, `Papers.«arxiv-2610.28991».addRemoveAdjacent`,
  `Papers.«arxiv-2610.28991».addRemoveSensitivitySet`,
  `Papers.«arxiv-2610.28991».addRemoveSensitivitySet_eq_image_adjacent`,
  `Papers.«arxiv-2610.28991».replacementAdjacent`,
  `Papers.«arxiv-2610.28991».replacementSensitivitySet`.
* `Papers.«arxiv-2610.28991».IsRenyiDP`, `Papers.«arxiv-2610.28991».IsZCDP`,
  `Papers.«arxiv-2610.28991».IsApproxDP`, `Papers.«arxiv-2610.28991».tradeOff`,
  `Papers.«arxiv-2610.28991».gaussianTradeOff`, `Papers.«arxiv-2610.28991».IsGDP`,
  `Papers.«arxiv-2610.28991».condMutualInfo`, `Papers.«arxiv-2610.28991».IsMIDP`.

## Source correspondence

* Section 2.1 (`\label{sec:ideal-denoiser}`, Eqs. `\label{eq:weight}`, `\label{eq:mean}`,
  `\label{eq:diffusion}`): `gaussianWeight`, `totalWeight`, `responsibility`, `posteriorMean`,
  `posteriorMeanVec`, `posteriorMean_mem_convexHull`, `condExp_posteriorMeanVec`,
  `idealNoisePredictor`, `diffusionPosteriorMean_eq_posteriorMean`.
* Section 2.2 (`\label{eq:mechanism}`, `\label{eq:utility}`): `gaussianMechanism`,
  `idealDenoiserMechanism`, `utilityWeight`, `integral_quadLoss_multivariateGaussian`,
  `integral_sq_norm_multivariateGaussian`, `integral_inner_baseline_multivariateGaussian`,
  `map_noisePredictorPerturb_eq`, `map_meanPerturb_to_noisePredictor_eq`,
  `integral_quadLoss_noisePredictor`.
* Sections 3.1–3.2 (`\label{eq:globalset}`, `\label{eq:globalsetrep}`): `deletionShift`,
  `addRemoveAdjacent`, `addRemoveSensitivitySet`, `addRemoveSensitivitySet_eq_image_adjacent`,
  `replacementAdjacent`, `replacementSensitivitySet`.
* Section 4 (`\label{eq:rdpdef}`): `IsRenyiDP`, `IsZCDP`, `IsApproxDP`, `tradeOff`, `IsGDP`.
* Section 6.1 (`\label{eq:midpdef}`): `condMutualInfo`, `IsMIDP`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_28991

/-! ### 1. Gaussian weights, responsibilities, and empirical posterior mean -/

section IdealDenoiser

variable {d : ℕ}

/-- Unnormalized Gaussian kernel weight $w_g(x) = \exp(-\|g - x\|^2 / (2\sigma^2))$ at query
$g \in \mathbb{R}^d$ and scale $\sigma$. -/
noncomputable def gaussianWeight (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖g - x‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianWeight`. -/
lemma gaussianWeight_def (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight σ g x = Real.exp (-‖g - x‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Every Gaussian weight `gaussianWeight σ g x` is strictly positive. -/
@[simp]
lemma gaussianWeight_pos (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianWeight σ g x :=
  Real.exp_pos _

/-- Every Gaussian weight `gaussianWeight σ g x` is nonnegative. -/
lemma gaussianWeight_nonneg (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianWeight σ g x :=
  (gaussianWeight_pos σ g x).le

/-- Self-weight `gaussianWeight σ g g` equals `1`. -/
@[simp, grind =]
lemma gaussianWeight_self (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight σ g g = 1 := by
  simp [gaussianWeight_def]

/-- Symmetry of Gaussian weights: `gaussianWeight σ g x = gaussianWeight σ x g`. -/
lemma gaussianWeight_symm (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight σ g x = gaussianWeight σ x g := by
  simp [gaussianWeight_def, norm_sub_rev]

/-- Continuity of `g ↦ gaussianWeight σ g x`. -/
@[fun_prop]
lemma continuous_gaussianWeight_left (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun g ↦ gaussianWeight σ g x := by
  rw [show (fun g ↦ gaussianWeight σ g x) = fun g ↦ Real.exp (-‖g - x‖ ^ 2 / (2 * σ ^ 2)) from rfl]
  fun_prop

/-- Continuity of `x ↦ gaussianWeight σ g x`. -/
@[fun_prop]
lemma continuous_gaussianWeight_right (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x ↦ gaussianWeight σ g x := by
  rw [show (fun x ↦ gaussianWeight σ g x) = fun x ↦ Real.exp (-‖g - x‖ ^ 2 / (2 * σ ^ 2)) from rfl]
  fun_prop

/-- Sum of Gaussian weights over a finite multiset dataset `D`. -/
noncomputable def totalWeight (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (D.map (gaussianWeight σ g)).sum

/-- Definitional unfolding of `totalWeight`. -/
lemma totalWeight_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    totalWeight σ g D = (D.map (gaussianWeight σ g)).sum := rfl

@[simp, grind =]
lemma totalWeight_zero (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    totalWeight σ g 0 = 0 := by
  simp [totalWeight_def]

@[simp, grind =]
lemma totalWeight_singleton (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    totalWeight σ g {x} = gaussianWeight σ g x := by
  simp [totalWeight_def]

@[simp, grind =]
lemma totalWeight_cons (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    totalWeight σ g (x ::ₘ D) = gaussianWeight σ g x + totalWeight σ g D := by
  simp [totalWeight_def]

@[simp, grind =]
lemma totalWeight_add (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D₁ D₂ : Multiset (EuclideanSpace ℝ (Fin d))) :
    totalWeight σ g (D₁ + D₂) = totalWeight σ g D₁ + totalWeight σ g D₂ := by
  simp [totalWeight_def]

lemma totalWeight_map_univ {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    totalWeight σ g ((Finset.univ : Finset (Fin n)).val.map x) =
      ∑ i, gaussianWeight σ g (x i) := by
  rw [totalWeight_def, Multiset.map_map]
  rfl

/-- Total weight of any multiset is nonnegative. -/
lemma totalWeight_nonneg (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ totalWeight σ g D := by
  rw [totalWeight_def]
  exact Multiset.sum_nonneg fun w hw ↦ by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hw
    exact gaussianWeight_nonneg σ g x

/-- Total weight of any nonempty multiset dataset is strictly positive. -/
lemma totalWeight_pos (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {D : Multiset (EuclideanSpace ℝ (Fin d))} (hD : D ≠ 0) :
    0 < totalWeight σ g D := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hD
  obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [totalWeight_cons]
  exact add_pos_of_pos_of_nonneg (gaussianWeight_pos σ g x) (totalWeight_nonneg σ g D')

/-- Ideal denoiser normalized empirical posterior mean
$m_g(D) = \frac{\sum_{x \in D} w_g(x) x}{\sum_{x \in D} w_g(x)}$ on a finite multiset `D`. -/
noncomputable def posteriorMean (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (totalWeight σ g D)⁻¹ • (D.map fun x ↦ gaussianWeight σ g x • x).sum

/-- Definitional unfolding of `posteriorMean`. -/
lemma posteriorMean_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    posteriorMean σ g D =
      (totalWeight σ g D)⁻¹ • (D.map fun x ↦ gaussianWeight σ g x • x).sum := rfl

@[simp, grind =]
lemma posteriorMean_zero (σ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    posteriorMean σ g 0 = 0 := by
  simp [posteriorMean_def]

@[simp, grind =]
lemma posteriorMean_singleton (σ : ℝ) (g x : EuclideanSpace ℝ (Fin d)) :
    posteriorMean σ g {x} = x := by
  rw [posteriorMean_def, totalWeight_singleton, Multiset.map_singleton, Multiset.sum_singleton,
    smul_smul, inv_mul_cancel₀ (gaussianWeight_pos σ g x).ne', one_smul]

/-- Two-record formula for `posteriorMean σ g (x ::ₘ y ::ₘ 0)`. -/
lemma posteriorMean_pair (σ : ℝ) (g x y : EuclideanSpace ℝ (Fin d)) :
    posteriorMean σ g (x ::ₘ y ::ₘ 0) =
      (gaussianWeight σ g x / (gaussianWeight σ g x + gaussianWeight σ g y)) • x +
        (gaussianWeight σ g y / (gaussianWeight σ g x + gaussianWeight σ g y)) • y := by
  rw [posteriorMean_def, totalWeight_cons, totalWeight_cons, totalWeight_zero, add_zero,
    Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero,
    smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- Posterior responsibility $r_i(g; D) = w_g(x_i) / \sum_{j=1}^n w_g(x_j)$ for an indexed
dataset `x : Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def responsibility {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  gaussianWeight σ g (x i) / ∑ j, gaussianWeight σ g (x j)

/-- Definitional unfolding of `responsibility`. -/
lemma responsibility_def {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    responsibility σ g x i = gaussianWeight σ g (x i) / ∑ j, gaussianWeight σ g (x j) := rfl

lemma sum_gaussianWeight_pos {n : ℕ} (hn : 0 < n) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j, gaussianWeight σ g (x j) := by
  let i₀ : Fin n := ⟨0, hn⟩
  exact Finset.sum_pos' (fun j _ ↦ gaussianWeight_nonneg σ g (x j))
    ⟨i₀, Finset.mem_univ i₀, gaussianWeight_pos σ g (x i₀)⟩

lemma responsibility_pos {n : ℕ} (hn : 0 < n) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    0 < responsibility σ g x i :=
  div_pos (gaussianWeight_pos σ g (x i)) (sum_gaussianWeight_pos hn σ g x)

lemma responsibility_nonneg {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    0 ≤ responsibility σ g x i :=
  div_nonneg (gaussianWeight_nonneg σ g (x i))
    (Finset.sum_nonneg fun j _ ↦ gaussianWeight_nonneg σ g (x j))

@[simp, grind =]
lemma sum_responsibility_eq_one {n : ℕ} (hn : 0 < n) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i, responsibility σ g x i = 1 := by
  simp only [responsibility_def, ← Finset.sum_div]
  exact div_self (sum_gaussianWeight_pos hn σ g x).ne'

lemma responsibility_le_one {n : ℕ} (hn : 0 < n) (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    responsibility σ g x i ≤ 1 := by
  rw [← sum_responsibility_eq_one hn σ g x]
  exact Finset.single_le_sum (fun j _ ↦ responsibility_nonneg σ g x j) (Finset.mem_univ i)

/-- Continuity of `g ↦ responsibility σ g x i` when `0 < n`. -/
@[fun_prop]
lemma continuous_responsibility {n : ℕ} (hn : 0 < n) (σ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Continuous fun g ↦ responsibility σ g x i := by
  simp_rw [responsibility_def]
  exact (continuous_gaussianWeight_left σ (x i)).div
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_gaussianWeight_left σ (x j))
    (fun g ↦ (sum_gaussianWeight_pos hn σ g x).ne')

/-- Indexed-dataset posterior mean $m_g(D) = \sum_{i=1}^n r_i(g; D) x_i$. -/
noncomputable def posteriorMeanVec {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, responsibility σ g x i • x i

/-- Definitional unfolding of `posteriorMeanVec`. -/
lemma posteriorMeanVec_def {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    posteriorMeanVec σ g x = ∑ i, responsibility σ g x i • x i := rfl

/-- Agreement between the multiset posterior mean `posteriorMean` and the indexed posterior mean
`posteriorMeanVec`. -/
@[grind =]
theorem posteriorMean_map_univ {n : ℕ} (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    posteriorMean σ g ((Finset.univ : Finset (Fin n)).val.map x) = posteriorMeanVec σ g x := by
  rw [posteriorMean_def, totalWeight_map_univ, posteriorMeanVec_def, Multiset.map_map]
  have hsum : ((Finset.univ : Finset (Fin n)).val.map
      ((fun y ↦ gaussianWeight σ g y • y) ∘ x)).sum =
      ∑ i, gaussianWeight σ g (x i) • x i := rfl
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [responsibility_def, div_eq_inv_mul, smul_smul]

/-- Continuity of `g ↦ posteriorMeanVec σ g x` when `0 < n`. -/
@[fun_prop]
lemma continuous_posteriorMeanVec {n : ℕ} (hn : 0 < n) (σ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous fun g ↦ posteriorMeanVec σ g x := by
  simp_rw [posteriorMeanVec_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_responsibility hn σ x i).smul continuous_const

/-- Convex-hull membership for `posteriorMeanVec`: if every record `x i` lies in `K` (`0 < n`),
then `posteriorMeanVec σ g x ∈ convexHull ℝ K`. -/
theorem posteriorMeanVec_mem_convexHull {n : ℕ} (hn : 0 < n) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ K) :
    posteriorMeanVec σ g x ∈ convexHull ℝ K := by
  rw [posteriorMeanVec_def]
  exact (convex_convexHull ℝ K).sum_mem
    (fun i _ ↦ responsibility_nonneg σ g x i)
    (sum_responsibility_eq_one hn σ g x)
    (fun i _ ↦ subset_convexHull ℝ K (hx i))

/-- Convex-hull membership for `posteriorMean`: if `D ≠ 0` is a nonempty finite multiset in `K`,
then `posteriorMean σ g D ∈ convexHull ℝ K`. -/
theorem posteriorMean_mem_convexHull (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} {D : Multiset (EuclideanSpace ℝ (Fin d))}
    (hD : D ≠ 0) (hDK : ∀ x ∈ D, x ∈ K) :
    posteriorMean σ g D ∈ convexHull ℝ K := by
  let L := D.toList
  have hL : (L : Multiset (EuclideanSpace ℝ (Fin d))) = D := Multiset.coe_toList D
  have hL_eq : (Finset.univ : Finset (Fin L.length)).val.map (fun i : Fin L.length ↦ L[i]) =
      D := by
    change Multiset.map (fun i : Fin L.length ↦ L[i]) ↑(List.finRange L.length) = D
    simp only [Multiset.map_coe, ← List.ofFn_eq_map, Fin.getElem_fin, List.ofFn_getElem, hL]
  have hn : 0 < L.length := Nat.pos_of_ne_zero fun h0 ↦ by
    have hnil : L = [] := List.length_eq_zero_iff.mp h0
    rw [hnil] at hL
    exact hD hL.symm
  rw [← hL_eq, posteriorMean_map_univ]
  have hmemD : ∀ y, y ∈ L → y ∈ D := fun y hy ↦ hL ▸ Multiset.mem_coe.mpr hy
  exact posteriorMeanVec_mem_convexHull hn σ g fun i ↦ hDK L[i] (hmemD L[i] (List.getElem_mem ..))

end IdealDenoiser

/-! ### 2. Bayes posterior density identity and conditional expectation -/

section BayesPosterior

variable {d : ℕ}

private lemma gaussianDensity_eq_const_mul_weight (σ : ℝ) (hσ : 0 < σ)
    (x g : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g =
      (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * gaussianWeight σ g x := by
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (σ ^ 2) ^ d := by
    simp
  have hsig : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hmul_inv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) * ((σ ^ 2)⁻¹ • 1) = 1 := by
    simp [hsig]
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv hmul_inv
  have hlin : ((σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (g - x) =
      (σ ^ 2)⁻¹ • (g - x) := by
    simp
  have hquad : ⟪g - x, (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (g - x)⟫ =
      ‖g - x‖ ^ 2 / σ ^ 2 := by
    rw [hinv, hlin, inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [hdet, hquad, Fintype.card_fin]
  have hpow : (2 * π) ^ (-(d : ℝ) / 2) * ((σ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) =
      (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hsigp : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
    rw [← Real.rpow_natCast (σ ^ 2) d, ← Real.rpow_mul hsigp.le,
      Real.mul_rpow h2pi.le hsigp.le]
    ring_nf
  rw [gaussianWeight_def, hpow]
  congr 2
  ring

/-- **Bayes' rule posterior weight identity**: for `X₀` drawn uniformly from `(x₁, ..., xₙ)` and
`G = X₀ + σ Z` with `Z ~ N(0, I_d)` (`σ > 0`), the Bayes posterior probability of record
`i` given `G = g` equals `responsibility σ g x i`. -/
theorem bayesPosteriorWeight_eq_responsibility {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    multivariateGaussianPDFReal (x i) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g /
        ∑ j : Fin n, multivariateGaussianPDFReal (x j)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g =
      responsibility σ g x i := by
  simp_rw [gaussianDensity_eq_const_mul_weight σ hσ, ← Finset.mul_sum]
  have hc : (2 * π * σ ^ 2) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc, responsibility_def]

/-- Uniform probability measure on `Fin n`. -/
noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

instance instIsProbabilityMeasure_uniformFinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFinMeasure n) where
  measure_univ := by
    rw [uniformFinMeasure, smul_apply, Measure.count_univ, smul_eq_mul,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- Joint prior-noise probability measure `(Uniform(Fin n)) ⊗ N(0, I_d)` modeling `X₀` drawn
uniformly from `(x₁, ..., xₙ)` and independent standard normal noise `Z ~ N(0, I_d)`. -/
noncomputable def uniformRecordNoiseMeasure (n d : ℕ) :
    Measure (Fin n × EuclideanSpace ℝ (Fin d)) :=
  (uniformFinMeasure n).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))

instance instIsProbabilityMeasure_uniformRecordNoiseMeasure (n d : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformRecordNoiseMeasure n d) :=
  Measure.prod.instIsProbabilityMeasure _ _

private lemma integral_uniformRecordNoise_comp_eq_volume {n : ℕ} [NeZero n] {σ : ℝ} (hσ : 0 < σ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF_meas : ∀ i, Measurable (F i)) {C : ℝ} (hF_bound : ∀ i g, ‖F i g‖ ≤ C) :
    ∫ p : Fin n × EuclideanSpace ℝ (Fin d), F p.1 (x p.1 + σ • p.2)
        ∂(uniformRecordNoiseMeasure n d) =
      ((n : ℝ)⁻¹) • ∫ g : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin n, multivariateGaussianPDFReal (x i)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g • F i g ∂volume := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hmeas_prod : Measurable (fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦
      F p.1 (x p.1 + σ • p.2)) := by
    have hsplit : (fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦
        F p.1 (x p.1 + σ • p.2)) =
        fun p ↦ Finset.univ.sum fun i ↦ if p.1 = i then F i (x i + σ • p.2) else 0 := by
      ext p j; simp
    rw [hsplit]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        ((hF_meas i).comp (measurable_const.add (measurable_snd.const_smul σ))) measurable_const
  have hint_prod : Integrable (fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦
      F p.1 (x p.1 + σ • p.2)) (uniformRecordNoiseMeasure n d) :=
    Integrable.of_bound hmeas_prod.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hF_bound p.1 (x p.1 + σ • p.2))
  rw [uniformRecordNoiseMeasure, integral_prod _ hint_prod]
  have hunif : ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
      ∫ i, f i ∂(uniformFinMeasure n) = ((n : ℝ)⁻¹) • ∑ i, f i := fun f ↦ by
    rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [uniformFinMeasure, Measure.real_def, ENNReal.toReal_inv]
  rw [hunif]
  congr 1
  have hgauss : ∀ i : Fin n,
      ∫ z : EuclideanSpace ℝ (Fin d), F i (x i + σ • z)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∫ g : EuclideanSpace ℝ (Fin d),
          multivariateGaussianPDFReal (x i)
            ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g • F i g ∂volume := fun i ↦ by
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ x i + σ • z) =
        multivariateGaussian (x i) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        Matrix.PosSemidef.one (x i) σ
      simpa [multivariateGaussian_zero_one] using h
    let f_dens : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun g ↦
      ⟨multivariateGaussianPDFReal (x i) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g,
        multivariateGaussianPDFReal_nonneg _ _ g⟩
    have hf_dens_meas : Measurable f_dens :=
      (measurable_multivariateGaussianPDFReal _ _).subtype_mk
    have hdens_coe : multivariateGaussianPDF (x i) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        fun g ↦ (f_dens g : ℝ≥0∞) := by
      ext g
      rw [multivariateGaussianPDF_def]
      change ENNReal.ofReal (f_dens g : ℝ) = (f_dens g : ℝ≥0∞)
      rw [ENNReal.ofReal_coe_nnreal]
    rw [← integral_map (by fun_prop) (hF_meas i).aestronglyMeasurable,
      hmap, multivariateGaussian_eq_withDensity hS, hdens_coe,
      integral_withDensity_eq_integral_smul hf_dens_meas]
    rfl
  simp_rw [hgauss]
  have hint_vol : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun g ↦ multivariateGaussianPDFReal (x i)
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g • F i g) volume := fun i _ ↦ by
    have hdens : multivariateGaussian (x i) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        volume.withDensity (fun g ↦
          ENNReal.ofReal (multivariateGaussianPDFReal (x i)
            ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g)) := by
      simpa [multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hS (x i)
    have hint_pdf : Integrable (fun g ↦ multivariateGaussianPDFReal (x i)
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g) volume :=
      integrable_of_eq_withDensity hdens
        (measurable_multivariateGaussianPDFReal (x i) _).aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg (x i) _))
    refine (hint_pdf.const_mul (max C 0)).mono' ?_ (ae_of_all _ fun g ↦ ?_)
    · exact ((measurable_multivariateGaussianPDFReal _ _).smul (hF_meas i)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ g), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hF_bound i g).trans (le_max_left C 0))
        (multivariateGaussianPDFReal_nonneg _ _ g)
  exact (integral_finsetSum Finset.univ hint_vol).symm

/-- **Bayes conditional expectation theorem**: for `X₀` drawn uniformly from `(x₁, ..., xₙ)` and
`G = X₀ + σ Z` with `Z ~ N(0, I_d)` (`σ > 0`), the conditional expectation `𝔼[X₀ | G]` agrees
almost everywhere with `posteriorMeanVec σ G x`. -/
theorem condExp_posteriorMeanVec {n : ℕ} [NeZero n] {σ : ℝ} (hσ : 0 < σ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (uniformRecordNoiseMeasure n d)[fun p ↦ x p.1 |
        MeasurableSpace.comap (fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦ x p.1 + σ • p.2)
          inferInstance] =ᵐ[uniformRecordNoiseMeasure n d]
      fun p ↦ posteriorMeanVec σ (x p.1 + σ • p.2) x := by
  let P := uniformRecordNoiseMeasure n d
  let G : Fin n × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ x p.1 + σ • p.2
  have hG_meas : Measurable G := (Measurable.of_discrete.comp measurable_fst).add
    (measurable_snd.const_smul σ)
  let mG : MeasurableSpace (Fin n × EuclideanSpace ℝ (Fin d)) :=
    MeasurableSpace.comap G inferInstance
  have hmG : mG ≤ Prod.instMeasurableSpace :=
    fun _ ⟨_, ht, heq⟩ ↦ heq ▸ hG_meas ht
  let C : ℝ := ∑ i : Fin n, ‖x i‖
  have hX_bound : ∀ i : Fin n, ‖x i‖ ≤ C := fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)
  have hX_int : Integrable (fun p : Fin n × EuclideanSpace ℝ (Fin d) ↦ x p.1) P :=
    Integrable.of_bound (Measurable.of_discrete.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all P fun p ↦ hX_bound p.1)
  have hM_meas : StronglyMeasurable[mG] (fun p ↦ posteriorMeanVec σ (G p) x) :=
    (continuous_posteriorMeanVec (NeZero.pos n) σ x).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hM_bound : ∀ g : EuclideanSpace ℝ (Fin d), ‖posteriorMeanVec σ g x‖ ≤ C := fun g ↦ by
    rw [posteriorMeanVec_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (responsibility_nonneg σ g x i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (responsibility_le_one (NeZero.pos n) σ g x i)
  have hM_int : Integrable (fun p ↦ posteriorMeanVec σ (G p) x) P :=
    Integrable.of_bound (hM_meas.mono hmG).measurable.aestronglyMeasurable C
      (ae_of_all P fun p ↦ hM_bound (G p))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmG hX_int (fun s _ _ ↦ hM_int.integrableOn)
    (fun s hs _ ↦ ?_) hM_meas.aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hs
  let F₁ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun _ g ↦ A.indicator (fun g' ↦ posteriorMeanVec σ g' x) g
  let F₂ : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i g ↦ A.indicator (fun _ ↦ x i) g
  have hF₁_meas : ∀ i, Measurable (F₁ i) := fun _ ↦
    (continuous_posteriorMeanVec (NeZero.pos n) σ x).measurable.indicator hA
  have hF₂_meas : ∀ i, Measurable (F₂ i) := fun i ↦ measurable_const.indicator hA
  have hF₁_bound : ∀ i g, ‖F₁ i g‖ ≤ C := fun _ g ↦ by
    by_cases hg : g ∈ A
    · simp [F₁, hg, hM_bound g]
    · dsimp only [F₁]
      rw [Set.indicator_of_notMem hg, norm_zero]
      exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i)
  have hF₂_bound : ∀ i g, ‖F₂ i g‖ ≤ C := fun i g ↦ by
    by_cases hg : g ∈ A
    · simp [F₂, hg, hX_bound i]
    · dsimp only [F₂]
      rw [Set.indicator_of_notMem hg, norm_zero]
      exact Finset.sum_nonneg fun j _ ↦ norm_nonneg (x j)
  have hL : ∫ p in G ⁻¹' A, posteriorMeanVec σ (G p) x ∂P =
      ∫ p, F₁ p.1 (x p.1 + σ • p.2) ∂P :=
    (integral_indicator (hG_meas hA)).symm
  have hR : ∫ p in G ⁻¹' A, x p.1 ∂P = ∫ p, F₂ p.1 (x p.1 + σ • p.2) ∂P :=
    (integral_indicator (hG_meas hA)).symm
  rw [hL, hR, integral_uniformRecordNoise_comp_eq_volume hσ x F₁ hF₁_meas hF₁_bound,
    integral_uniformRecordNoise_comp_eq_volume hσ x F₂ hF₂_meas hF₂_bound]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  by_cases hg : g ∈ A
  · simp only [F₁, F₂, Set.indicator_of_mem hg, ← Finset.sum_smul]
    have hsum_pos : 0 < ∑ j : Fin n,
        multivariateGaussianPDFReal (x j) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) g := by
      simp_rw [gaussianDensity_eq_const_mul_weight σ hσ, ← Finset.mul_sum]
      exact mul_pos (by positivity) (sum_gaussianWeight_pos (NeZero.pos n) σ g x)
    rw [posteriorMeanVec_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← bayesPosteriorWeight_eq_responsibility hσ x g i,
      mul_div_cancel₀ _ hsum_pos.ne']
  · simp [F₁, F₂, hg]

end BayesPosterior

/-! ### 3. Diffusion noise predictor and Gaussian release utility -/

section DiffusionAndUtility

variable {d k : ℕ}

/-- Rescaled noise standard deviation $\sigma = \sqrt{(1 - a_t) / a_t}$ for diffusion signal
coefficient $a_t \in (0, 1)$. -/
noncomputable def rescaledNoiseScale (a_t : ℝ) : ℝ :=
  Real.sqrt ((1 - a_t) / a_t)

/-- Definitional unfolding of `rescaledNoiseScale`. -/
lemma rescaledNoiseScale_def (a_t : ℝ) :
    rescaledNoiseScale a_t = Real.sqrt ((1 - a_t) / a_t) := rfl

lemma rescaledNoiseScale_pos {a_t : ℝ} (ha0 : 0 < a_t) (ha1 : a_t < 1) :
    0 < rescaledNoiseScale a_t :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ha1) ha0)

lemma rescaledNoiseScale_sq {a_t : ℝ} (ha0 : 0 < a_t) (ha1 : a_t < 1) :
    rescaledNoiseScale a_t ^ 2 = (1 - a_t) / a_t :=
  Real.sq_sqrt (div_nonneg (sub_pos.mpr ha1).le ha0.le)

/-- Rescaled diffusion query $g = G_t / \sqrt{a_t}$. -/
noncomputable def rescaledQuery (a_t : ℝ) (G_t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt a_t)⁻¹ • G_t

/-- Definitional unfolding of `rescaledQuery`. -/
lemma rescaledQuery_def (a_t : ℝ) (G_t : EuclideanSpace ℝ (Fin d)) :
    rescaledQuery a_t G_t = (Real.sqrt a_t)⁻¹ • G_t := rfl

/-- Ideal diffusion noise predictor $\epsilon^*(G_t, t; D)$ associated with the empirical posterior
mean $m_g(D)$ at $g = G_t / \sqrt{a_t}$ and $\sigma = \sqrt{(1 - a_t) / a_t}$. -/
noncomputable def idealNoisePredictor (a_t : ℝ) (G_t : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (1 - a_t))⁻¹ •
    (G_t - Real.sqrt a_t • posteriorMean (rescaledNoiseScale a_t) (rescaledQuery a_t G_t) D)

/-- Definitional unfolding of `idealNoisePredictor`. -/
lemma idealNoisePredictor_def (a_t : ℝ) (G_t : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    idealNoisePredictor a_t G_t D = (Real.sqrt (1 - a_t))⁻¹ •
      (G_t - Real.sqrt a_t • posteriorMean (rescaledNoiseScale a_t) (rescaledQuery a_t G_t) D) :=
  rfl

/-- Posterior mean reconstruction
$m_t(G_t; D) = \frac{G_t - \sqrt{1 - a_t}\,\epsilon^*(G_t, t; D)}{\sqrt{a_t}}$
from the ideal noise predictor. -/
noncomputable def diffusionPosteriorMean (a_t : ℝ) (G_t : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt a_t)⁻¹ • (G_t - Real.sqrt (1 - a_t) • idealNoisePredictor a_t G_t D)

/-- Definitional unfolding of `diffusionPosteriorMean`. -/
lemma diffusionPosteriorMean_def (a_t : ℝ) (G_t : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    diffusionPosteriorMean a_t G_t D =
      (Real.sqrt a_t)⁻¹ • (G_t - Real.sqrt (1 - a_t) • idealNoisePredictor a_t G_t D) := rfl

/-- Equivalence between the diffusion noise-predictor reconstruction `diffusionPosteriorMean` and
the normalized empirical posterior mean `posteriorMean` at `g = G_t / √a_t` and
`σ = √((1 - a_t) / a_t)`. -/
theorem diffusionPosteriorMean_eq_posteriorMean {a_t : ℝ} (ha0 : 0 < a_t) (ha1 : a_t < 1)
    (G_t : EuclideanSpace ℝ (Fin d)) (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    diffusionPosteriorMean a_t G_t D =
      posteriorMean (rescaledNoiseScale a_t) (rescaledQuery a_t G_t) D := by
  have hsa : Real.sqrt a_t ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hs1a : Real.sqrt (1 - a_t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ha1)).ne'
  rw [diffusionPosteriorMean_def, idealNoisePredictor_def, smul_inv_smul₀ hs1a,
    sub_sub_cancel, inv_smul_smul₀ hsa]

/-- Gaussian mechanism releasing $m(D) + Z_S$ with $Z_S \sim \mathcal{N}(0, S)$. -/
noncomputable def gaussianMechanism {𝒟 : Type*}
    (m : 𝒟 → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (D : 𝒟) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (m D) S

/-- Definitional unfolding of `gaussianMechanism`. -/
lemma gaussianMechanism_def {𝒟 : Type*}
    (m : 𝒟 → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (D : 𝒟) :
    gaussianMechanism m S D = multivariateGaussian (m D) S := rfl

instance instIsProbabilityMeasure_gaussianMechanism {𝒟 : Type*}
    (m : 𝒟 → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (D : 𝒟) :
    IsProbabilityMeasure (gaussianMechanism m S D) :=
  inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (m D) S))

/-- Ideal diffusion denoiser Gaussian mechanism releasing $m_g(D) + Z_S$. -/
noncomputable def idealDenoiserMechanism (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Multiset (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianMechanism (posteriorMean σ g) S

/-- Definitional unfolding of `idealDenoiserMechanism`. -/
lemma idealDenoiserMechanism_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (D : Multiset (EuclideanSpace ℝ (Fin d))) :
    idealDenoiserMechanism σ g S D = multivariateGaussian (posteriorMean σ g D) S := rfl

/-- Pushforward characterization `gaussianMechanism m S D = (N(0, S)).map (fun z ↦ m D + z)`. -/
theorem gaussianMechanism_eq_map_add {𝒟 : Type*}
    (m : 𝒟 → EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (D : 𝒟) :
    gaussianMechanism m S D = (multivariateGaussian 0 S).map (fun z ↦ m D + z) := by
  simpa [gaussianMechanism_def] using (map_add_smul_multivariateGaussian 0 hS (m D) 1).symm

/-- Weighted quadratic loss matrix $W = L^{\mathsf{T}} Q L$. -/
def utilityWeight (L : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  L.transpose * Q * L

/-- Definitional unfolding of `utilityWeight`. -/
lemma utilityWeight_def (L : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    utilityWeight L Q = L.transpose * Q * L := rfl

lemma utilityWeight_posSemidef (L : Matrix (Fin k) (Fin d) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.PosSemidef) : (utilityWeight L Q).PosSemidef := by
  simpa [utilityWeight_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.conjTranspose_mul_mul_same L

private lemma inner_utilityWeight_eq (L : Matrix (Fin k) (Fin d) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪L.toEuclideanLin z, Q.toEuclideanLin (L.toEuclideanLin z)⟫ =
      ⟪z - 0, (utilityWeight L Q).toEuclideanLin (z - 0)⟫ := by
  rw [sub_zero, utilityWeight_def]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hL : (L.toEuclideanLin z).ofLp = L.mulVec z.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) L z
  have hQL : (Q.toEuclideanLin (L.toEuclideanLin z)).ofLp = Q.mulVec (L.mulVec z.ofLp) := by
    rw [← hL]
    exact Matrix.ofLp_toLpLin (p := 2) (q := 2) Q (L.toEuclideanLin z)
  have hWapply : ((L.transpose * Q * L).toEuclideanLin z).ofLp =
      (L.transpose * Q * L).mulVec z.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) (L.transpose * Q * L) z
  rw [hL, hQL, hWapply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_comm (Q.mulVec (L.mulVec z.ofLp)),
    dotProduct_comm (L.transpose.mulVec (Q.mulVec (L.mulVec z.ofLp)))]
  calc L.mulVec z.ofLp ⬝ᵥ Q.mulVec (L.mulVec z.ofLp)
      = Matrix.vecMul z.ofLp L.transpose ⬝ᵥ Q.mulVec (L.mulVec z.ofLp) := by
          rw [Matrix.vecMul_transpose]
    _ = z.ofLp ⬝ᵥ L.transpose.mulVec (Q.mulVec (L.mulVec z.ofLp)) :=
          (Matrix.dotProduct_mulVec z.ofLp L.transpose (Q.mulVec (L.mulVec z.ofLp))).symm

/-- **Weighted quadratic utility identity**: for $Z_S \sim \mathcal{N}(0, S)$
($S \succeq 0$), linear map $L$, symmetric weight $Q$, and $W = L^{\mathsf{T}} Q L$,
$\mathbb{E}[\langle L Z_S, Q (L Z_S) \rangle] = \mathrm{tr}(W S)$. -/
theorem integral_quadLoss_multivariateGaussian {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (L : Matrix (Fin k) (Fin d) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsHermitian) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        ⟪L.toEuclideanLin z, Q.toEuclideanLin (L.toEuclideanLin z)⟫
        ∂(multivariateGaussian 0 S) =
      (utilityWeight L Q * S).trace := by
  let W := utilityWeight L Q
  have hW : W.IsHermitian := by
    dsimp [W]
    rw [Matrix.IsHermitian, utilityWeight_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hQ.eq]
    simp [Matrix.mul_assoc]
  simp_rw [inner_utilityWeight_eq L Q]
  have hid := integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S)
    IsGaussian.memLp_two_id hW 0
  rw [covMatrix_multivariateGaussian 0 hS, integral_id_multivariateGaussian, sub_self,
    map_zero, inner_zero_right, add_zero] at hid
  exact hid

/-- Mean-squared Euclidean norm identity $\mathbb{E}\|Z_S\|^2 = \mathrm{tr}(S)$
for $Z_S \sim \mathcal{N}(0, S)$ with $S \succeq 0$. -/
theorem integral_sq_norm_multivariateGaussian {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂(multivariateGaussian 0 S) = S.trace := by
  have h := integral_quadLoss_multivariateGaussian hS
    (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isHermitian_one
  have hW : utilityWeight (1 : Matrix (Fin d) (Fin d) ℝ) 1 = 1 := by
    simp [utilityWeight_def]
  rw [hW, Matrix.one_mul] at h
  simpa [real_inner_self_eq_norm_sq] using h

/-- Orthogonality against baseline reconstruction error: $\mathbb{E}[\langle b, Z_S \rangle] = 0$
for $Z_S \sim \mathcal{N}(0, S)$. -/
theorem integral_inner_baseline_multivariateGaussian (S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ⟪b, z⟫ ∂(multivariateGaussian 0 S) = 0 := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪b, z⟫) = fun z ↦ ⟪b, id z⟫ := rfl
  rw [heq, integral_inner IsGaussian.integrable_id]
  simp only [id_eq, integral_id_multivariateGaussian, inner_zero_right]

/-- Equivalence between noise added to the ideal noise predictor $\epsilon^*$ and noise on the
posterior mean $m_t$: adding $Z_\epsilon \sim \mathcal{N}(0, S_\epsilon)$ to $\epsilon^*$
induces $-\sqrt{(1 - a_t)/a_t}\,Z_\epsilon \sim \mathcal{N}(0, \frac{1 - a_t}{a_t}S_\epsilon)$
on $m_t$. -/
theorem map_noisePredictorPerturb_eq {a_t : ℝ} (ha0 : 0 < a_t) (ha1 : a_t < 1)
    {S_ε : Matrix (Fin d) (Fin d) ℝ} (hS : S_ε.PosSemidef) :
    (multivariateGaussian 0 S_ε).map (fun z ↦ -(Real.sqrt ((1 - a_t) / a_t)) • z) =
      multivariateGaussian 0 (((1 - a_t) / a_t) • S_ε) := by
  have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hS 0
    (-Real.sqrt ((1 - a_t) / a_t))
  rw [neg_sq, Real.sq_sqrt (div_nonneg (sub_pos.mpr ha1).le ha0.le)] at h
  simpa using h

/-- Converse equivalence between posterior-mean noise $Z_\Sigma \sim \mathcal{N}(0, \Sigma)$ and
noise $-\sqrt{a_t/(1 - a_t)}\,Z_\Sigma \sim \mathcal{N}(0, \frac{a_t}{1 - a_t}\Sigma)$ added to
the ideal noise predictor $\epsilon^*$. -/
theorem map_meanPerturb_to_noisePredictor_eq {a_t : ℝ} (ha0 : 0 < a_t) (ha1 : a_t < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun z ↦ -(Real.sqrt (a_t / (1 - a_t))) • z) =
      multivariateGaussian 0 ((a_t / (1 - a_t)) • S) := by
  have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hS 0
    (-Real.sqrt (a_t / (1 - a_t)))
  rw [neg_sq, Real.sq_sqrt (div_nonneg ha0.le (sub_pos.mpr ha1).le)] at h
  simpa using h

/-- Weighted quadratic reconstruction error when Gaussian noise
$Z_\epsilon \sim \mathcal{N}(0, S_\epsilon)$ is added directly to the ideal noise predictor
$\epsilon^*$:
$\mathbb{E}\|L(-\sqrt{(1 - a_t)/a_t}\,Z_\epsilon)\|_Q^2
  = \frac{1 - a_t}{a_t}\mathrm{tr}(W S_\epsilon)$. -/
theorem integral_quadLoss_noisePredictor {a_t : ℝ} (ha0 : 0 < a_t) (ha1 : a_t < 1)
    {S_ε : Matrix (Fin d) (Fin d) ℝ} (hS : S_ε.PosSemidef) (L : Matrix (Fin k) (Fin d) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsHermitian) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        ⟪L.toEuclideanLin (-(Real.sqrt ((1 - a_t) / a_t)) • z),
          Q.toEuclideanLin (L.toEuclideanLin (-(Real.sqrt ((1 - a_t) / a_t)) • z))⟫
        ∂(multivariateGaussian 0 S_ε) =
      ((1 - a_t) / a_t) * (utilityWeight L Q * S_ε).trace := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ -(Real.sqrt ((1 - a_t) / a_t)) • z
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hmap := map_noisePredictorPerturb_eq ha0 ha1 hS
  have hquad := integral_quadLoss_multivariateGaussian
    (hS.smul (div_nonneg (sub_pos.mpr ha1).le ha0.le)) L hQ
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ⟪L.toEuclideanLin w, Q.toEuclideanLin (L.toEuclideanLin w)⟫)
      ((multivariateGaussian 0 S_ε).map f) := by
    rw [hmap]
    simp_rw [inner_utilityWeight_eq L Q]
    exact integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id
      (utilityWeight L Q) 0
  have hchg : ∫ w : EuclideanSpace ℝ (Fin d),
        ⟪L.toEuclideanLin w, Q.toEuclideanLin (L.toEuclideanLin w)⟫
        ∂((multivariateGaussian 0 S_ε).map f) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        ⟪L.toEuclideanLin (f z), Q.toEuclideanLin (L.toEuclideanLin (f z))⟫
        ∂(multivariateGaussian 0 S_ε) :=
    integral_map hf_meas.aemeasurable hint.aestronglyMeasurable
  rw [← hchg, hmap, hquad, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end DiffusionAndUtility

/-! ### 4. Deletion shifts, adjacency relations, and sensitivity sets -/

section SensitivitySets

variable {d : ℕ}

/-- Record deletion shift $s_k(g; D) = m_g(D) - m_g(D_{-k})$ obtained by removing record `x` from
multiset dataset `D`. -/
noncomputable def deletionShift (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  posteriorMean σ g D - posteriorMean σ g (D.erase x)

/-- Definitional unfolding of `deletionShift`. -/
lemma deletionShift_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D : Multiset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    deletionShift σ g D x = posteriorMean σ g D - posteriorMean σ g (D.erase x) := rfl

/-- Add/remove dataset adjacency on nonempty finite multisets supported in `K`: `D` and `D'`
differ by adding or deleting a single record in `K`. -/
def addRemoveAdjacent (K : Set (EuclideanSpace ℝ (Fin d)))
    (D D' : Multiset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ y ∈ D, y ∈ K) ∧ (∀ y ∈ D', y ∈ K) ∧ D ≠ 0 ∧ D' ≠ 0 ∧
    ((∃ x ∈ D, D' = D.erase x) ∨ (∃ x ∈ D', D = D'.erase x))

lemma addRemoveAdjacent_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (D D' : Multiset (EuclideanSpace ℝ (Fin d))) :
    addRemoveAdjacent K D D' =
      ((∀ y ∈ D, y ∈ K) ∧ (∀ y ∈ D', y ∈ K) ∧ D ≠ 0 ∧ D' ≠ 0 ∧
        ((∃ x ∈ D, D' = D.erase x) ∨ (∃ x ∈ D', D = D'.erase x))) := rfl

@[grind =]
lemma addRemoveAdjacent_iff (K : Set (EuclideanSpace ℝ (Fin d)))
    (D D' : Multiset (EuclideanSpace ℝ (Fin d))) :
    addRemoveAdjacent K D D' ↔
      (∀ y ∈ D, y ∈ K) ∧ (∀ y ∈ D', y ∈ K) ∧ D ≠ 0 ∧ D' ≠ 0 ∧
        ((∃ x ∈ D, D' = D.erase x) ∨ (∃ x ∈ D', D = D'.erase x)) := Iff.rfl

lemma addRemoveAdjacent_symm (K : Set (EuclideanSpace ℝ (Fin d))) :
    Std.Symm (addRemoveAdjacent K) where
  symm := by
    rintro D D' ⟨hD, hD', hne, hne', h | h⟩
    · exact ⟨hD', hD, hne', hne, Or.inr h⟩
    · exact ⟨hD', hD, hne', hne, Or.inl h⟩

/-- Global add/remove sensitivity set
$\mathcal{S}_g^{\mathrm{ar}} = \{\pm s_k(g; D) : D \subset K,\ |D| \ge 2\}$. -/
def addRemoveSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {s | ∃ D : Multiset (EuclideanSpace ℝ (Fin d)),
    (∀ y ∈ D, y ∈ K) ∧ 2 ≤ D.card ∧
      ∃ x ∈ D, s = deletionShift σ g D x ∨ s = -deletionShift σ g D x}

lemma addRemoveSensitivitySet_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    addRemoveSensitivitySet σ g K =
      {s | ∃ D : Multiset (EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ D, y ∈ K) ∧ 2 ≤ D.card ∧
          ∃ x ∈ D, s = deletionShift σ g D x ∨ s = -deletionShift σ g D x} := rfl

@[simp, grind =]
lemma mem_addRemoveSensitivitySet_iff (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin d)) :
    s ∈ addRemoveSensitivitySet σ g K ↔
      ∃ D : Multiset (EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ D, y ∈ K) ∧ 2 ≤ D.card ∧
          ∃ x ∈ D, s = deletionShift σ g D x ∨ s = -deletionShift σ g D x := Iff.rfl

/-- `addRemoveSensitivitySet σ g K` is symmetric under negation. -/
lemma neg_mem_addRemoveSensitivitySet {σ : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))} {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ addRemoveSensitivitySet σ g K) :
    -s ∈ addRemoveSensitivitySet σ g K := by
  obtain ⟨D, hDK, hcard, x, hx, rfl | rfl⟩ := hs
  · exact ⟨D, hDK, hcard, x, hx, Or.inr rfl⟩
  · exact ⟨D, hDK, hcard, x, hx, Or.inl (neg_neg (deletionShift σ g D x))⟩

/-- Replacement adjacency on nonempty finite multisets supported in `K`: `D` and `D'` share a
nonempty base multiset `D₀` and differ in a single replaced record `x ↦ x'`. -/
def replacementAdjacent (K : Set (EuclideanSpace ℝ (Fin d)))
    (D D' : Multiset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ D₀ : Multiset (EuclideanSpace ℝ (Fin d)),
    (∀ y ∈ D₀, y ∈ K) ∧ D₀ ≠ 0 ∧
      ∃ x ∈ K, ∃ x' ∈ K, D = x ::ₘ D₀ ∧ D' = x' ::ₘ D₀

lemma replacementAdjacent_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (D D' : Multiset (EuclideanSpace ℝ (Fin d))) :
    replacementAdjacent K D D' =
      (∃ D₀ : Multiset (EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ D₀, y ∈ K) ∧ D₀ ≠ 0 ∧
          ∃ x ∈ K, ∃ x' ∈ K, D = x ::ₘ D₀ ∧ D' = x' ::ₘ D₀) := rfl

@[grind =]
lemma replacementAdjacent_iff (K : Set (EuclideanSpace ℝ (Fin d)))
    (D D' : Multiset (EuclideanSpace ℝ (Fin d))) :
    replacementAdjacent K D D' ↔
      ∃ D₀ : Multiset (EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ D₀, y ∈ K) ∧ D₀ ≠ 0 ∧
          ∃ x ∈ K, ∃ x' ∈ K, D = x ::ₘ D₀ ∧ D' = x' ::ₘ D₀ := Iff.rfl

lemma replacementAdjacent_symm (K : Set (EuclideanSpace ℝ (Fin d))) :
    Std.Symm (replacementAdjacent K) where
  symm := by
    rintro D D' ⟨D₀, hD₀, hne, x, hx, x', hx', rfl, rfl⟩
    exact ⟨D₀, hD₀, hne, x', hx', x, hx, rfl, rfl⟩

lemma replacementAdjacent_card_eq {K : Set (EuclideanSpace ℝ (Fin d))}
    {D D' : Multiset (EuclideanSpace ℝ (Fin d))} (h : replacementAdjacent K D D') :
    D.card = D'.card := by
  obtain ⟨D₀, _, _, _, _, _, _, rfl, rfl⟩ := h
  simp

/-- Global replacement sensitivity set
$\mathcal{S}_g^{\mathrm{rep}} = \{s_k(g; D \cup \{x_k\}) - s_k(g; D \cup \{x_k'\}) :
D \subset K,\ |D| \ge 1\}$. -/
def replacementSensitivitySet (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {s | ∃ D₀ : Multiset (EuclideanSpace ℝ (Fin d)),
    (∀ y ∈ D₀, y ∈ K) ∧ 1 ≤ D₀.card ∧
      ∃ x ∈ K, ∃ x' ∈ K,
        s = deletionShift σ g (x ::ₘ D₀) x - deletionShift σ g (x' ::ₘ D₀) x'}

lemma replacementSensitivitySet_def (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    replacementSensitivitySet σ g K =
      {s | ∃ D₀ : Multiset (EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ D₀, y ∈ K) ∧ 1 ≤ D₀.card ∧
          ∃ x ∈ K, ∃ x' ∈ K,
            s = deletionShift σ g (x ::ₘ D₀) x - deletionShift σ g (x' ::ₘ D₀) x'} := rfl

@[simp, grind =]
lemma mem_replacementSensitivitySet_iff (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin d)) :
    s ∈ replacementSensitivitySet σ g K ↔
      ∃ D₀ : Multiset (EuclideanSpace ℝ (Fin d)),
        (∀ y ∈ D₀, y ∈ K) ∧ 1 ≤ D₀.card ∧
          ∃ x ∈ K, ∃ x' ∈ K,
            s = deletionShift σ g (x ::ₘ D₀) x - deletionShift σ g (x' ::ₘ D₀) x' := Iff.rfl

/-- Exact equality between `s_k(g; D₀ ∪ {x}) - s_k(g; D₀ ∪ {x'})` and the neighboring posterior
mean difference `m_g(D₀ ∪ {x}) - m_g(D₀ ∪ {x'})`. -/
theorem deletionShift_sub_deletionShift_eq (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (D₀ : Multiset (EuclideanSpace ℝ (Fin d))) (x x' : EuclideanSpace ℝ (Fin d)) :
    deletionShift σ g (x ::ₘ D₀) x - deletionShift σ g (x' ::ₘ D₀) x' =
      posteriorMean σ g (x ::ₘ D₀) - posteriorMean σ g (x' ::ₘ D₀) := by
  simp only [deletionShift_def, Multiset.erase_cons_head]
  abel

/-- `replacementSensitivitySet σ g K` coincides with the set of posterior mean differences across
all `replacementAdjacent K` pairs. -/
theorem replacementSensitivitySet_eq_image_adjacent (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    replacementSensitivitySet σ g K =
      {s | ∃ D D', replacementAdjacent K D D' ∧
        s = posteriorMean σ g D - posteriorMean σ g D'} := by
  ext s
  simp only [Set.mem_ofPred_eq, mem_replacementSensitivitySet_iff, replacementAdjacent_iff,
    Nat.one_le_iff_ne_zero]
  constructor
  · rintro ⟨D₀, hD₀, hne, x, hx, x', hx', rfl⟩
    exact ⟨x ::ₘ D₀, x' ::ₘ D₀, ⟨D₀, hD₀, Multiset.card_pos.mp (Nat.pos_of_ne_zero hne),
      x, hx, x', hx', rfl, rfl⟩, deletionShift_sub_deletionShift_eq σ g D₀ x x'⟩
  · rintro ⟨D, D', ⟨D₀, hD₀, hne, x, hx, x', hx', rfl, rfl⟩, rfl⟩
    exact ⟨D₀, hD₀, Multiset.card_pos.mpr hne |>.ne', x, hx, x', hx',
      (deletionShift_sub_deletionShift_eq σ g D₀ x x').symm⟩

/-- `addRemoveSensitivitySet σ g K` coincides with the set of posterior mean differences across
all `addRemoveAdjacent K` pairs. -/
theorem addRemoveSensitivitySet_eq_image_adjacent (σ : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    addRemoveSensitivitySet σ g K =
      {s | ∃ D D', addRemoveAdjacent K D D' ∧
        s = posteriorMean σ g D - posteriorMean σ g D'} := by
  ext s
  simp only [Set.mem_ofPred_eq, mem_addRemoveSensitivitySet_iff, addRemoveAdjacent_iff]
  constructor
  · rintro ⟨D, hDK, hcard, x, hx, rfl | rfl⟩
    · have hD0 : D ≠ 0 := fun h0 ↦ by simp [h0] at hcard
      have hDe0 : D.erase x ≠ 0 := by
        intro h0
        have hsub := Multiset.card_erase_add_one hx
        rw [h0, Multiset.card_zero] at hsub
        omega
      refine ⟨D, D.erase x, ⟨hDK, fun y hy ↦ hDK y (Multiset.mem_of_mem_erase hy), hD0, hDe0,
        Or.inl ⟨x, hx, rfl⟩⟩, ?_⟩
      exact deletionShift_def σ g D x
    · have hD0 : D ≠ 0 := fun h0 ↦ by simp [h0] at hcard
      have hDe0 : D.erase x ≠ 0 := by
        intro h0
        have hsub := Multiset.card_erase_add_one hx
        rw [h0, Multiset.card_zero] at hsub
        omega
      refine ⟨D.erase x, D, ⟨fun y hy ↦ hDK y (Multiset.mem_of_mem_erase hy), hDK, hDe0, hD0,
        Or.inr ⟨x, hx, rfl⟩⟩, ?_⟩
      rw [deletionShift_def]
      abel
  · rintro ⟨D, D', ⟨hDK, hD'K, hD0, hD'0, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩⟩, rfl⟩
    · have hcard_pos : 0 < (D.erase x).card := Multiset.card_pos.mpr hD'0
      have hcard : 2 ≤ D.card := by
        have h := Multiset.card_erase_add_one hx
        omega
      exact ⟨D, hDK, hcard, x, hx, Or.inl (deletionShift_def σ g D x).symm⟩
    · have hcard_pos : 0 < (D'.erase x).card := Multiset.card_pos.mpr hD0
      have hcard : 2 ≤ D'.card := by
        have h := Multiset.card_erase_add_one hx
        omega
      refine ⟨D', hD'K, hcard, x, hx, Or.inr ?_⟩
      rw [deletionShift_def]
      abel

end SensitivitySets

/-! ### 5. Rényi, zCDP, approximate DP, Gaussian DP, and MI-DP definitions -/

section PrivacyDefinitions

/-- $(\alpha, \varepsilon)$-Rényi differential privacy (RDP) for mechanism `M` and adjacency
`adj`. -/
def IsRenyiDP {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (α ε : ℝ) : Prop :=
  ∀ D D', adj D D' → renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε

lemma isRenyiDP_def {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (α ε : ℝ) :
    IsRenyiDP M adj α ε =
      (∀ D D', adj D D' → renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε) := rfl

@[grind =]
lemma isRenyiDP_iff {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (α ε : ℝ) :
    IsRenyiDP M adj α ε ↔
      ∀ D D', adj D D' → renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal ε := Iff.rfl

/-- $\rho$-zero-concentrated differential privacy (zCDP): $(\alpha, \rho \alpha)$-RDP for every
order $\alpha > 1$. -/
def IsZCDP {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (ρ : ℝ) : Prop :=
  ∀ α : ℝ, 1 < α → IsRenyiDP M adj α (ρ * α)

lemma isZCDP_def {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (ρ : ℝ) :
    IsZCDP M adj ρ = (∀ α : ℝ, 1 < α → IsRenyiDP M adj α (ρ * α)) := rfl

@[grind =]
lemma isZCDP_iff {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (ρ : ℝ) :
    IsZCDP M adj ρ ↔ ∀ α : ℝ, 1 < α → IsRenyiDP M adj α (ρ * α) := Iff.rfl

/-- $(\varepsilon, \delta)$-approximate differential privacy via
`InformationTheory.IsApproxIndistinguishable`. -/
def IsApproxDP {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (ε δ : ℝ) : Prop :=
  ∀ D D', adj D D' → IsApproxIndistinguishable ε δ (M D) (M D')

lemma isApproxDP_def {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (ε δ : ℝ) :
    IsApproxDP M adj ε δ =
      (∀ D D', adj D D' → IsApproxIndistinguishable ε δ (M D) (M D')) := rfl

@[grind =]
lemma isApproxDP_iff {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (ε δ : ℝ) :
    IsApproxDP M adj ε δ ↔
      ∀ D D', adj D D' → IsApproxIndistinguishable ε δ (M D) (M D') := Iff.rfl

/-- Hypothesis-testing trade-off function
$T(P, Q)(\alpha) = \inf \{ 1 - \mathbb{E}_Q[\phi] : \phi\text{ measurable},\ 0 \le \phi \le 1,\
\mathbb{E}_P[\phi] \le \alpha \}$
measuring minimum Type II error at Type I error level $\alpha$. -/
noncomputable def tradeOff {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (α : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∫ x, φ x ∂P) ≤ α ∧ t = 1 - ∫ x, φ x ∂Q}

lemma tradeOff_def {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (α : ℝ) :
    tradeOff P Q α =
      sInf {t : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∫ x, φ x ∂P) ≤ α ∧ t = 1 - ∫ x, φ x ∂Q} := rfl

/-- Standard normal trade-off function
$G_\mu(\alpha) = T(\mathcal{N}(0, 1), \mathcal{N}(\mu, 1))(\alpha)$. -/
noncomputable def gaussianTradeOff (μ α : ℝ) : ℝ :=
  tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α

lemma gaussianTradeOff_def (μ α : ℝ) :
    gaussianTradeOff μ α = tradeOff (gaussianReal 0 1) (gaussianReal μ 1) α := rfl

/-- $\mu$-Gaussian differential privacy (GDP): for every neighboring pair $(D, D')$ and every
significance level $\alpha \in [0, 1]$, $T(M(D), M(D'))(\alpha) \ge G_\mu(\alpha)$. -/
def IsGDP {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ D D', adj D D' → ∀ α ∈ Set.Icc (0 : ℝ) 1,
    gaussianTradeOff μ α ≤ tradeOff (M D) (M D') α

lemma isGDP_def {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (μ : ℝ) :
    IsGDP M adj μ = (0 ≤ μ ∧ ∀ D D', adj D D' → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      gaussianTradeOff μ α ≤ tradeOff (M D) (M D') α) := rfl

@[grind =]
lemma isGDP_iff {𝒟 Ω : Type*} [MeasurableSpace Ω]
    (M : 𝒟 → Measure Ω) (adj : 𝒟 → 𝒟 → Prop) (μ : ℝ) :
    IsGDP M adj μ ↔ 0 ≤ μ ∧ ∀ D D', adj D D' → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      gaussianTradeOff μ α ≤ tradeOff (M D) (M D') α := Iff.rfl

/-- Measurable bijection decomposing a length-`N` record tuple `x : Fin N → α` at coordinate `i`
into `(X_{-i}, X_i)`. -/
def splitCoord {α : Type*} [MeasurableSpace α] {N : ℕ} (i : Fin N) :
    (Fin N → α) ≃ᵐ ({j : Fin N // j ≠ i} → α) × α where
  toFun x := (fun j ↦ x j.1, x i)
  invFun p j := if h : j = i then p.2 else p.1 ⟨j, h⟩
  left_inv x := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext j
    · simp [j.2]
    · simp
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases h : j = i
    · subst h; simp [measurable_snd]
    · convert (measurable_pi_apply (⟨j, h⟩ : {k : Fin N // k ≠ i})).comp measurable_fst using 1
      ext x
      simp [h]

@[simp]
lemma splitCoord_apply_fst {α : Type*} [MeasurableSpace α] {N : ℕ} (i : Fin N)
    (x : Fin N → α) (j : {k : Fin N // k ≠ i}) :
    (splitCoord i x).1 j = x j.1 := rfl

@[simp]
lemma splitCoord_apply_snd {α : Type*} [MeasurableSpace α] {N : ℕ} (i : Fin N)
    (x : Fin N → α) :
    (splitCoord i x).2 = x i := rfl

@[simp]
lemma splitCoord_symm_apply_self {α : Type*} [MeasurableSpace α] {N : ℕ} (i : Fin N)
    (u : {k : Fin N // k ≠ i} → α) (a : α) :
    (splitCoord i).symm (u, a) i = a := by
  simp [splitCoord]

@[simp]
lemma splitCoord_symm_apply_ne {α : Type*} [MeasurableSpace α] {N : ℕ} (i : Fin N)
    (u : {k : Fin N // k ≠ i} → α) (a : α) {j : Fin N} (h : j ≠ i) :
    (splitCoord i).symm (u, a) j = u ⟨j, h⟩ := by
  simp [splitCoord, h]

/-- Single-record channel $W_{(i, u)} : \alpha \leadsto \Omega$ obtained by fixing all other
records $X_{-i} = u$ and varying coordinate $i$. -/
noncomputable def recordChannel {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {N : ℕ} (M : Kernel (Fin N → α) Ω) (i : Fin N) (u : {k : Fin N // k ≠ i} → α) :
    Kernel α Ω :=
  Kernel.mk (fun a ↦ M ((splitCoord i).symm (u, a)))
    (M.measurable.comp
      ((splitCoord i).symm.measurable.comp (measurable_const.prodMk measurable_id)))

@[simp, grind =]
lemma recordChannel_apply {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {N : ℕ} (M : Kernel (Fin N → α) Ω) (i : Fin N) (u : {k : Fin N // k ≠ i} → α) (a : α) :
    recordChannel M i u a = M ((splitCoord i).symm (u, a)) := rfl

instance instIsMarkovKernel_recordChannel {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {N : ℕ} (M : Kernel (Fin N → α) Ω) [IsMarkovKernel M] (i : Fin N)
    (u : {k : Fin N // k ≠ i} → α) :
    IsMarkovKernel (recordChannel M i u) where
  isProbabilityMeasure a := by
    rw [recordChannel_apply]
    infer_instance

/-- Conditional mutual information $I(X_i; M(X) \mid X_{-i})$ (in nats) under prior `P_X` on
`Fin N → α` and mechanism kernel `M : Kernel (Fin N → α) Ω`. -/
noncomputable def condMutualInfo {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ}
    (P_X : Measure (Fin N → α)) [IsFiniteMeasure P_X] (M : Kernel (Fin N → α) Ω) (i : Fin N) :
    ℝ≥0∞ :=
  let P_split := P_X.map (splitCoord i)
  have : IsFiniteMeasure P_split := Measure.isFiniteMeasure_map P_X (splitCoord i)
  ∫⁻ u, channelMutualInfo (P_split.condKernel u) (recordChannel M i u) ∂P_split.fst

lemma condMutualInfo_def {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ}
    (P_X : Measure (Fin N → α)) [IsFiniteMeasure P_X] (M : Kernel (Fin N → α) Ω) (i : Fin N) :
    condMutualInfo P_X M i =
      let P_split := P_X.map (splitCoord i)
      have : IsFiniteMeasure P_split := Measure.isFiniteMeasure_map P_X (splitCoord i)
      ∫⁻ u, channelMutualInfo (P_split.condKernel u) (recordChannel M i u) ∂P_split.fst := rfl

/-- Cuff–Yu $\kappa$-mutual-information differential privacy ($\kappa$-MI-DP):
$\sup_{P_X} \max_{i} I(X_i; M(X) \mid X_{-i}) \le \kappa$ over all joint priors `P_X` on
`Fin N → α`. -/
def IsMIDP {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ}
    (M : Kernel (Fin N → α) Ω) (κ : ℝ) : Prop :=
  ∀ (P_X : Measure (Fin N → α)) [IsProbabilityMeasure P_X],
    ∀ i : Fin N, condMutualInfo P_X M i ≤ ENNReal.ofReal κ

lemma isMIDP_def {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ}
    (M : Kernel (Fin N → α) Ω) (κ : ℝ) :
    IsMIDP M κ = (∀ (P_X : Measure (Fin N → α)) [IsProbabilityMeasure P_X],
      ∀ i : Fin N, condMutualInfo P_X M i ≤ ENNReal.ofReal κ) := rfl

@[grind =]
lemma isMIDP_iff {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ}
    (M : Kernel (Fin N → α) Ω) (κ : ℝ) :
    IsMIDP M κ ↔ ∀ (P_X : Measure (Fin N → α)) [IsProbabilityMeasure P_X],
      ∀ i : Fin N, condMutualInfo P_X M i ≤ ENNReal.ofReal κ := Iff.rfl

end PrivacyDefinitions

end Papers.arxiv_2610_28991
