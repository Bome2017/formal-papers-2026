module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.UniformCube
public import Papers.arxiv_2607_23057.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Probabilistic Tools on the Flat Torus

This module formalizes the probabilistic and functional-analytic estimates on the flat torus
$\mathbb{T}^d = [-\pi, \pi]^d$ equipped with the normalized uniform probability measure
$d\mu = (2\pi)^{-d}\,dx$ from Section 2 and Section 3.1 of Huang and Ye (`arXiv:2607.23057v1`):

1. **Normalized torus probability measure (`torusProbMeasure`)**: wraps
   `MeasureTheory.Measure.uniformCube d Real.pi` on `EuclideanSpace ℝ (Fin d)`, establishes
   its representation $(2\pi)^{-d}\,dx|_{[-\pi,\pi]^d}$, and decomposes $\rho(x) - 1$ as the
   average of $d$ independent mean-zero bounded variables $-\cos x_j$.
2. **Hoeffding's inequalities (`hoeffding_mgf_avg`, `hoeffding_mgf_avg_unit`,
   `hoeffding_tail_avg`, `hoeffding_normTorusWeight_exp`)**: derives moment-generating function
   and two-sided tail bounds for averages of independent bounded mean-zero random variables
   and specializes to $\mathbb{E}_\mu[\exp(A\sqrt{d}(\rho - 1)_+)] \le e^{A^2/2} + 1$.
3. **Donsker–Varadhan entropy inequality (`donsker_varadhan_entropy_sq`,
   `torus_donsker_varadhan_entropy_sq`)**: bounds $\mathbb{E}_\mu[W_0 f^2]$ in terms of
   $\mathrm{Ent}_\mu(f^2)$ and $\ln \mathbb{E}_\mu[e^{s W_0}]$.
4. **Dimension-free logarithmic Sobolev and Poincaré inequalities (`torus_logSobolev`,
   `torus_poincare`)**: establishes $\mathrm{Ent}_\mu(f^2) \le 4\pi \int_{\mathbb{T}^d}
   |\nabla f|^2\,d\mu$ for $f \in C^1(\mathbb{R}^d)$ and the sharp Poincaré inequality
   $\mathrm{Var}_\mu(v) \le \int_{\mathbb{T}^d} |\nabla v|^2\,d\mu$ for
   $v \in C^1(\mathbb{T}^d)$ via one-dimensional Fourier–Wirtinger analysis and Efron–Stein
   tensorization.

## Main declarations

* `Papers.arxiv_2607_23057.torusProbMeasure`, `integral_torusProbMeasure`,
  `ae_mem_torusCube_torusProbMeasure`, `normTorusWeight_sub_one_eq_avg`: normalized uniform
  probability measure on $[-\pi, \pi]^d$ and average decomposition of $\rho - 1$.
* `Papers.arxiv_2607_23057.hoeffding_mgf_avg`, `hoeffding_mgf_avg_unit`, `hoeffding_tail_avg`,
  `hoeffding_normTorusWeight_exp`: Hoeffding bounds for averages and for $(\rho - 1)_+$.
* `Papers.arxiv_2607_23057.donsker_varadhan_entropy_sq`,
  `torus_donsker_varadhan_entropy_sq`: Donsker–Varadhan entropy inequality.
* `Papers.arxiv_2607_23057.torus_logSobolev`, `torus_poincare`: dimension-free log-Sobolev and
  Poincaré inequalities on $\mathbb{T}^d$.

## Source correspondence

* Lemma 2.2 (`\label{lemHoeff}`, `\eqref{Hoefg}`, `\eqref{Hoeff}`): `Huang-Ye.tex` lines 350–367.
* Lemma 2.3: `Huang-Ye.tex` lines 370–379.
* Log-Sobolev inequality (`\eqref{lemEnt}`): `Huang-Ye.tex` lines 381–393.
* Poincaré inequality (`\eqref{new13}`) and exponential moment bound (`\eqref{Hoeff1}`):
  `Huang-Ye.tex` lines 460–463 and 491–495.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_23057

/-! ### Normalized Torus Probability Measure -/

section TorusMeasure

/-- The normalized uniform probability measure $d\mu = (2\pi)^{-d}\,dx$ on the flat torus
$\mathbb{T}^d = [-\pi, \pi]^d \subset \text{EuclideanSpace }\mathbb{R}\text{ (Fin }d\text{)}$. -/
@[expose] noncomputable def torusProbMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.Measure.uniformCube d Real.pi

/-- Definitional unfolding of `torusProbMeasure`. -/
theorem torusProbMeasure_def (d : ℕ) :
    torusProbMeasure d = MeasureTheory.Measure.uniformCube d Real.pi :=
  rfl

/-- Evaluation of `torusProbMeasure d` on a measurable set. -/
@[simp]
theorem torusProbMeasure_apply (d : ℕ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    torusProbMeasure d s =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi)
        ((WithLp.toLp 2) ⁻¹' s) :=
  Measure.uniformCube_apply d Real.pi hs

/-- `torusProbMeasure d` is a probability measure for every dimension `d : ℕ`. -/
instance isProbabilityMeasure_torusProbMeasure (d : ℕ) :
    IsProbabilityMeasure (torusProbMeasure d) :=
  Measure.isProbabilityMeasure_uniformCube d Real.pi_pos

/-- Representation of `torusProbMeasure d` as `(2 * π)⁻¹ ^ d` times Lebesgue measure restricted
to `torusCube d`. -/
theorem torusProbMeasure_eq_smul_restrict (d : ℕ) :
    torusProbMeasure d = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d) • volume.restrict (torusCube d) := by
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])
  let I : Set ℝ := Set.Icc (-Real.pi) Real.pi
  let cubePi : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ I
  have hIcc : TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict I := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ← ENNReal.ofReal_inv_of_pos hpi2,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hpi : (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d) •
        (Measure.pi fun _ : Fin d ↦ volume).restrict cubePi := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
      ← Set.pi_inter_distrib, Measure.pi_pi]
    simp_rw [hIcc, smul_apply, smul_eq_mul, Measure.restrict_apply (hs _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hpi2.le)]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi fun _ : Fin d ↦ volume) volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.measurableEmbedding
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' torusCube d =
      cubePi := by
    ext y
    simp only [Set.mem_preimage, mem_torusCube_iff, cubePi, Set.mem_pi, Set.mem_univ,
      forall_true_left, I]
  have himg : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' cubePi =
      torusCube d := by
    rw [← hpre]
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  have hrest_meas : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      ((Measure.pi fun _ : Fin d ↦ volume).restrict cubePi) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
  rw [torusProbMeasure_def, Measure.uniformCube_def, hpi, Measure.map_smul _ hrest_meas,
    ← hmp.map_eq, hemb.restrict_map, hpre]

/-- Almost every point with respect to `torusProbMeasure d` lies in `torusCube d`. -/
theorem ae_mem_torusCube_torusProbMeasure (d : ℕ) :
    ∀ᵐ x ∂torusProbMeasure d, x ∈ torusCube d := by
  rw [ae_iff, torusProbMeasure_eq_smul_restrict, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_torusCube d)]
  have hemp : {a | a ∉ torusCube d} ∩ torusCube d = ∅ := by ext x; simp
  rw [hemp, measure_empty, mul_zero]

/-- Integration against `torusProbMeasure d` equals `(2 * π)⁻¹ ^ d` times the set integral over
`torusCube d`. -/
theorem integral_torusProbMeasure (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂torusProbMeasure d = (2 * Real.pi)⁻¹ ^ d * ∫ x in torusCube d, f x := by
  have hnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ d := by positivity
  rw [torusProbMeasure_eq_smul_restrict, integral_smul_measure, ENNReal.toReal_ofReal hnn,
    smul_eq_mul]

private lemma integrable_torusProbMeasure_of_continuous {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable g (torusProbMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
  exact hC x hx

private lemma memLp_two_torusProbMeasure_of_continuous {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    MemLp g 2 (torusProbMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
  exact hC x hx

/-- Algebraic decomposition $\rho(x) - 1 = \frac{1}{d} \sum_{j=1}^d (-\cos x_j)$ for
$d \ge 1$. -/
theorem normTorusWeight_sub_one_eq_avg {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    normTorusWeight d x - 1 = (d : ℝ)⁻¹ * ∑ j : Fin d, (-Real.cos (x.ofLp j)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin (j : Fin d) : 2 * (Real.sin (x.ofLp j / 2)) ^ 2 = 1 - Real.cos (x.ofLp j) := by
    have h := Real.sin_sq_eq_half_sub (x.ofLp j / 2)
    have hmul : 2 * (x.ofLp j / 2) = x.ofLp j := by ring
    rw [hmul] at h; linarith
  rw [normTorusWeight_apply, torusWeight_apply, div_eq_inv_mul, mul_assoc, Finset.mul_sum]
  simp_rw [hsin, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hd_ne]
  ring

private lemma measurePreserving_ofLp_torusProbMeasure (d : ℕ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      (torusProbMeasure d)
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) := by
  refine ⟨WithLp.measurable_ofLp 2 (Fin d → ℝ), ?_⟩
  rw [torusProbMeasure_def, Measure.uniformCube_def,
    Measure.map_map (WithLp.measurable_ofLp 2 (Fin d → ℝ)) (WithLp.measurable_toLp 2 _)]
  have hid : ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ WithLp.toLp 2) = id := rfl
  rw [hid, Measure.map_id]

/-- The coordinate functions $x \mapsto -\cos(x_j)$ are mutually independent under
`torusProbMeasure d`. -/
theorem iIndepFun_neg_cos_torusProbMeasure (d : ℕ) :
    ProbabilityTheory.iIndepFun
      (fun (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦ -Real.cos (x.ofLp j))
      (torusProbMeasure d) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])
  let ν := Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y j ↦ -Real.cos (y j)
  have hg_meas : Measurable g :=
    measurable_pi_iff.mpr fun j ↦ Real.continuous_cos.neg.measurable.comp (measurable_pi_apply j)
  have h_meas : ∀ j : Fin d,
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ -Real.cos (x.ofLp j))
        (torusProbMeasure d) := fun j ↦
    (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous).measurable.aemeasurable
  have hpi : ProbabilityTheory.iIndepFun
      (fun (j : Fin d) (y : Fin d → ℝ) ↦ -Real.cos (y j)) ν :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ Real.continuous_cos.neg.measurable.aemeasurable
  have hpi_map := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (μ := ν) fun j ↦
    (Real.continuous_cos.neg.comp (continuous_apply j)).measurable.aemeasurable).mp hpi
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map h_meas]
  have hmp := measurePreserving_ofLp_torusProbMeasure d
  have hmap_lhs :
      Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ fun j ↦ -Real.cos (x.ofLp j))
          (torusProbMeasure d) =
        Measure.map g ν := by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ fun j ↦ -Real.cos (x.ofLp j)) =
        g ∘ WithLp.ofLp := rfl
    rw [hcomp, ← Measure.map_map hg_meas hmp.measurable, hmp.map_eq]
  have hmap_coord : ∀ j : Fin d,
      Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ -Real.cos (x.ofLp j))
          (torusProbMeasure d) =
        Measure.map (fun y : Fin d → ℝ ↦ -Real.cos (y j)) ν := fun j ↦ by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ -Real.cos (x.ofLp j)) =
        (fun y : Fin d → ℝ ↦ -Real.cos (y j)) ∘ WithLp.ofLp := rfl
    have hj_meas : Measurable (fun y : Fin d → ℝ ↦ -Real.cos (y j)) :=
      Real.continuous_cos.neg.measurable.comp (measurable_pi_apply j)
    rw [hcomp, ← Measure.map_map hj_meas hmp.measurable, hmp.map_eq]
  rw [hmap_lhs]
  have hmap_pi_eq :
      (Measure.pi fun i : Fin d ↦
        Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ -Real.cos (x.ofLp i))
          (torusProbMeasure d)) =
        Measure.pi fun i : Fin d ↦ Measure.map (fun y : Fin d → ℝ ↦ -Real.cos (y i)) ν :=
    congrArg Measure.pi (funext hmap_coord)
  rw [hmap_pi_eq]
  exact hpi_map

theorem integral_neg_cos_coord_torusProbMeasure (d : ℕ) (j : Fin d) :
    ∫ x, (-Real.cos (x.ofLp j)) ∂torusProbMeasure d = 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])
  have hcomp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j)
      (torusProbMeasure d) (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) :=
    (measurePreserving_eval _ j).comp (measurePreserving_ofLp_torusProbMeasure d)
  have h1d : ∫ t, (-Real.cos t) ∂TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi = 0 := by
    rw [TauCeti.Probability.integral_uniformMeasure (by linarith [Real.pi_pos]), smul_eq_mul,
      intervalIntegral.integral_neg, integral_cos]
    simp
  rw [← h1d, ← hcomp.map_eq]
  exact (MeasureTheory.integral_map hcomp.measurable.aemeasurable
    Real.continuous_cos.neg.aestronglyMeasurable).symm

end TorusMeasure

/-! ### Hoeffding's Inequalities (Lemma 2.2) -/

section Hoeffding

private lemma hasSubgaussianMGF_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {a b : ℝ} {Y : Fin d → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun Y μ) (h_meas : ∀ i, AEMeasurable (Y i) μ)
    (h_zero : ∀ i, μ[Y i] = 0) (h_bdd : ∀ i, ∀ᵐ w ∂μ, Y i w ∈ Set.Icc a b) :
    ProbabilityTheory.HasSubgaussianMGF (fun w ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, Y i w)
      (‖(d : ℝ)⁻¹‖₊ ^ 2 * ((d : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2)) μ := by
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ProbabilityTheory.HasSubgaussianMGF (Y i) ((‖b - a‖₊ / 2) ^ 2) μ := fun i _ ↦
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (h_meas i) (h_bdd i) (h_zero i)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun h_indep hsub
  have hcard : (∑ _ : Fin d, (‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = (d : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2 := by
    simp
  rw [hcard] at hsum
  have hcm := hsum.const_mul ((d : ℝ)⁻¹)
  convert hcm using 2
  congr 1
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  rfl

private lemma le_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (h : ∀ᵐ w ∂μ, X w ∈ Set.Icc a b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hlt
  rw [hemp] at h
  have huniv : μ Set.univ = 0 := by
    rw [ae_iff] at h
    convert h using 2
    ext w; simp
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- **Hoeffding MGF bound for averages** (`Huang-Ye.tex` line 360): for `1 ≤ d` and independent
mean-zero random variables $Y_1, \dots, Y_d \in [a, b]$, the average
$\overline{Y} = \frac{1}{d} \sum_{i=1}^d Y_i$ satisfies
$\mathbb{E}_\mu[e^{s \overline{Y}}] \le \exp\!\big(\frac{s^2 (b - a)^2}{8 d}\big)$. -/
theorem hoeffding_mgf_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} {Y : Fin d → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun Y μ) (h_meas : ∀ i, AEMeasurable (Y i) μ)
    (h_zero : ∀ i, μ[Y i] = 0) (h_bdd : ∀ i, ∀ᵐ w ∂μ, Y i w ∈ Set.Icc a b) (s : ℝ) :
    ∫ w, Real.exp (s * ((d : ℝ)⁻¹ * ∑ i : Fin d, Y i w)) ∂μ ≤
      Real.exp (s ^ 2 * (b - a) ^ 2 / (8 * (d : ℝ))) := by
  have hab : a ≤ b := le_of_ae_mem_Icc (h_bdd ⟨0, hd⟩)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsg := hasSubgaussianMGF_avg h_indep h_meas h_zero h_bdd
  have hmgf := hsg.mgf_le s
  rw [mgf] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  have hnn : ((‖b - a‖₊ : ℝ≥0) : ℝ) = b - a := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  have hdn : ((‖(d : ℝ)⁻¹‖₊ : ℝ≥0) : ℝ) = (d : ℝ)⁻¹ := by
    rw [coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_ofNat, hnn, hdn]
  field_simp [hd_ne]
  ring

/-- **Symmetric unit-interval Hoeffding MGF bound** (`\eqref{Hoeff}`, `Huang-Ye.tex` line 365):
when $Y_i \in [-1, 1]$, $\mathbb{E}_\mu[e^{s \overline{Y}}] \le e^{s^2 / (2d)}$. -/
theorem hoeffding_mgf_avg_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d) {Y : Fin d → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun Y μ) (h_meas : ∀ i, AEMeasurable (Y i) μ)
    (h_zero : ∀ i, μ[Y i] = 0) (h_bdd : ∀ i, ∀ᵐ w ∂μ, Y i w ∈ Set.Icc (-1) 1) (s : ℝ) :
    ∫ w, Real.exp (s * ((d : ℝ)⁻¹ * ∑ i : Fin d, Y i w)) ∂μ ≤
      Real.exp (s ^ 2 / (2 * (d : ℝ))) := by
  have h := hoeffding_mgf_avg hd h_indep h_meas h_zero h_bdd s
  refine h.trans_eq ?_
  congr 1; ring

/-- **Two-sided Hoeffding tail inequality** (`\eqref{Hoefg}`, `Huang-Ye.tex` line 356): for
$1 \le d$, $a < b$, and $t > 0$,
$\mu(|\overline{Y}| \ge t) \le 2 \exp\!\big(-\frac{2 d t^2}{(b - a)^2}\big)$. -/
theorem hoeffding_tail_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a < b)
    {Y : Fin d → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun Y μ)
    (h_meas : ∀ i, AEMeasurable (Y i) μ) (h_zero : ∀ i, μ[Y i] = 0)
    (h_bdd : ∀ i, ∀ᵐ w ∂μ, Y i w ∈ Set.Icc a b) {t : ℝ} (ht : 0 < t) :
    μ.real {w | t ≤ |(d : ℝ)⁻¹ * ∑ i : Fin d, Y i w|} ≤
      2 * Real.exp (-2 * (d : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsg := hasSubgaussianMGF_avg h_indep h_meas h_zero h_bdd
  have hpos := hsg.measure_ge_le ht.le
  have hneg := hsg.neg.measure_ge_le ht.le
  have hnn : ((‖b - a‖₊ : ℝ≥0) : ℝ) = b - a := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
  have hdn : ((‖(d : ℝ)⁻¹‖₊ : ℝ≥0) : ℝ) = (d : ℝ)⁻¹ := by
    rw [coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  have hexp :
      -t ^ 2 / (2 * ((‖(d : ℝ)⁻¹‖₊ ^ 2 * ((d : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2) : ℝ≥0) : ℝ)) =
      -2 * (d : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_ofNat, hnn, hdn]
    field_simp [hd_ne, hba_ne]
  rw [hexp] at hpos hneg
  have hunion : {w | t ≤ |(d : ℝ)⁻¹ * ∑ i : Fin d, Y i w|} ⊆
      {w | t ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, Y i w} ∪
        {w | t ≤ -((d : ℝ)⁻¹ * ∑ i : Fin d, Y i w)} := by
    intro w hw
    simp only [Set.mem_ofPred_eq, le_abs, Set.mem_union] at hw ⊢
    exact hw
  calc
    μ.real {w | t ≤ |(d : ℝ)⁻¹ * ∑ i : Fin d, Y i w|} ≤
        μ.real ({w | t ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, Y i w} ∪
          {w | t ≤ -((d : ℝ)⁻¹ * ∑ i : Fin d, Y i w)}) :=
      measureReal_mono hunion
    _ ≤ μ.real {w | t ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, Y i w} +
          μ.real {w | t ≤ -((d : ℝ)⁻¹ * ∑ i : Fin d, Y i w)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (d : ℝ) * t ^ 2 / (b - a) ^ 2) +
          Real.exp (-2 * (d : ℝ) * t ^ 2 / (b - a) ^ 2) :=
      add_le_add hpos hneg
    _ = 2 * Real.exp (-2 * (d : ℝ) * t ^ 2 / (b - a) ^ 2) := by ring

/-- **Exponential moment bound for $(\rho - 1)_+$** (`\eqref{Hoeff1}`, `Huang-Ye.tex` line 494):
for $d \ge 1$ and $A \in \mathbb{R}$,
$\mathbb{E}_\mu\big[e^{A \sqrt{d} (\rho - 1)_+}\big] \le e^{A^2 / 2} + 1$. -/
theorem hoeffding_normTorusWeight_exp {d : ℕ} (hd : 1 ≤ d) (A : ℝ) :
    ∫ x, Real.exp (A * √(d : ℝ) * max (normTorusWeight d x - 1) 0) ∂torusProbMeasure d ≤
      Real.exp (A ^ 2 / 2) + 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let Y : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ -Real.cos (x.ofLp j)
  have h_meas : ∀ j, AEMeasurable (Y j) (torusProbMeasure d) := fun j ↦
    (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous).measurable.aemeasurable
  have h_zero : ∀ j, (torusProbMeasure d)[Y j] = 0 :=
    integral_neg_cos_coord_torusProbMeasure d
  have h_bdd : ∀ j, ∀ᵐ x ∂torusProbMeasure d, Y j x ∈ Set.Icc (-1) 1 := fun j ↦
    .of_forall fun x ↦
      ⟨neg_le_neg (Real.cos_le_one _),
        by linarith [Real.neg_one_le_cos (x.ofLp j)]⟩
  have h_mgf := hoeffding_mgf_avg_unit hd (iIndepFun_neg_cos_torusProbMeasure d)
    h_meas h_zero h_bdd (A * √(d : ℝ))
  have hexp_simpl : (A * √(d : ℝ)) ^ 2 / (2 * (d : ℝ)) = A ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hd_ne]
  rw [hexp_simpl] at h_mgf
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.exp (A * √(d : ℝ) * max (normTorusWeight d x - 1) 0) ≤
        Real.exp (A * √(d : ℝ) * ((d : ℝ)⁻¹ * ∑ j : Fin d, Y j x)) + 1 := by
    intro x
    rw [← normTorusWeight_sub_one_eq_avg hd x]
    rcases le_total (normTorusWeight d x - 1) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero, Real.exp_zero]
      linarith [Real.exp_pos (A * √(d : ℝ) * (normTorusWeight d x - 1))]
    · rw [max_eq_left hge]
      linarith
  have hint1 : Integrable
      (fun x ↦ Real.exp (A * √(d : ℝ) * max (normTorusWeight d x - 1) 0))
      (torusProbMeasure d) :=
    integrable_torusProbMeasure_of_continuous (Real.continuous_exp.comp (continuous_const.mul
      (((contDiff_normTorusWeight d 0).continuous.sub continuous_const).max continuous_const)))
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, Y j x) := by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hsplit : (fun x ↦ ∑ j ∈ insert a s, Y j x) = fun x ↦ Y a x + ∑ j ∈ s, Y j x := by
        ext x
        exact Finset.sum_insert ha
      rw [hsplit]
      exact (Real.continuous_cos.neg.comp (EuclideanSpace.proj a).continuous).add ih
  have hint2 : Integrable
      (fun x ↦ Real.exp (A * √(d : ℝ) * ((d : ℝ)⁻¹ * ∑ j : Fin d, Y j x)))
      (torusProbMeasure d) :=
    integrable_torusProbMeasure_of_continuous
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hsum_cont)))
  calc
    ∫ x, Real.exp (A * √(d : ℝ) * max (normTorusWeight d x - 1) 0) ∂torusProbMeasure d
      ≤ ∫ x, (Real.exp (A * √(d : ℝ) * ((d : ℝ)⁻¹ * ∑ j : Fin d, Y j x)) + 1)
          ∂torusProbMeasure d :=
        integral_mono hint1 (hint2.add (integrable_const 1)) hpt
    _ = (∫ x, Real.exp (A * √(d : ℝ) * ((d : ℝ)⁻¹ * ∑ j : Fin d, Y j x)) ∂torusProbMeasure d) +
          1 := by
        rw [integral_add hint2 (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
          one_mul]
    _ ≤ Real.exp (A ^ 2 / 2) + 1 := by linarith [h_mgf]

end Hoeffding

/-! ### Donsker–Varadhan Entropy Inequality (Lemma 2.3) -/

section DonskerVaradhan

private lemma integrable_of_continuous_of_isCompact_ae {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμK : μ Kᶜ = 0) {g : E → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr hμK] with x hx
  exact hC x hx

/-- **Donsker–Varadhan entropy inequality** (`\eqref{ent}`, `Huang-Ye.tex` lines 371–378):
for a probability measure $\mu$ supported on a compact set $K$, continuous functions
$f, W_0 : E \to \mathbb{R}$, and $s > 0$,
$\mathbb{E}_\mu(W_0 f^2) \le \frac{1}{s}\mathrm{Ent}_\mu(f^2) +
\frac{1}{s}\big(\ln \int e^{s W_0}\,d\mu\big)\mathbb{E}_\mu(f^2)$. -/
theorem donsker_varadhan_entropy_sq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {f W₀ : E → ℝ} (hf : Continuous f) (hW₀ : Continuous W₀) {s : ℝ} (hs : 0 < s) :
    ∫ x, W₀ x * f x ^ 2 ∂μ ≤
      s⁻¹ * μ.entropy (fun x ↦ f x ^ 2) +
        s⁻¹ * Real.log (∫ x, Real.exp (s * W₀ x) ∂μ) * ∫ x, f x ^ 2 ∂μ := by
  have hg : Integrable (fun x ↦ f x ^ 2) μ :=
    integrable_of_continuous_of_isCompact_ae hK hμK (hf.pow 2)
  have hglog : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ :=
    integrable_of_continuous_of_isCompact_ae hK hμK (Real.continuous_mul_log.comp (hf.pow 2))
  have hgu : Integrable (fun x ↦ f x ^ 2 * (s * W₀ x)) μ :=
    integrable_of_continuous_of_isCompact_ae hK hμK ((hf.pow 2).mul (continuous_const.mul hW₀))
  have huexp : Integrable (fun x ↦ Real.exp (s * W₀ x)) μ :=
    integrable_of_continuous_of_isCompact_ae hK hμK
      (Real.continuous_exp.comp (continuous_const.mul hW₀))
  have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
    (.of_forall fun _ ↦ sq_nonneg _) hg hglog hgu huexp
  have hmul : ∫ x, f x ^ 2 * (s * W₀ x) ∂μ = s * ∫ x, W₀ x * f x ^ 2 ∂μ := by
    have heq : (fun x ↦ f x ^ 2 * (s * W₀ x)) = fun x ↦ s * (W₀ x * f x ^ 2) := by
      ext x; ring
    rw [heq, integral_const_mul]
  rw [hmul] at hdv
  have hscaled := mul_le_mul_of_nonneg_left hdv (inv_pos.mpr hs).le
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hscaled
  linarith [show s⁻¹ * ((∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, Real.exp (s * W₀ x) ∂μ)) =
      s⁻¹ * Real.log (∫ x, Real.exp (s * W₀ x) ∂μ) * ∫ x, f x ^ 2 ∂μ by ring]

/-- Specialization of `donsker_varadhan_entropy_sq` to `torusProbMeasure d`. -/
theorem torus_donsker_varadhan_entropy_sq (d : ℕ) {f W₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hW₀ : Continuous W₀) {s : ℝ} (hs : 0 < s) :
    ∫ x, W₀ x * f x ^ 2 ∂torusProbMeasure d ≤
      s⁻¹ * (torusProbMeasure d).entropy (fun x ↦ f x ^ 2) +
        s⁻¹ * Real.log (∫ x, Real.exp (s * W₀ x) ∂torusProbMeasure d) *
          ∫ x, f x ^ 2 ∂torusProbMeasure d :=
  donsker_varadhan_entropy_sq (isCompact_torusCube d)
    (ae_iff.mp (ae_mem_torusCube_torusProbMeasure d)) hf hW₀ hs

end DonskerVaradhan

/-! ### Dimension-Free Log-Sobolev and Poincaré Inequalities on $\mathbb{T}^d$ -/

section FunctionalInequalities

private lemma norm_fderiv_sq_eq_torusGradSq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ f x‖ ^ 2 = torusGradSq f x := by
  rw [PiLp.norm_sq_strongDual_eq_sum (fderiv ℝ f x), torusGradSq_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) j)) (1 : ℝ) =
      WithLp.toLp 2 (Pi.single j 1) := by
    simp
  have hnorm : ‖(fderiv ℝ f x).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) j))‖ =
      |torusPartial j f x| := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun r ↦ ?_
      have hr : r = r • (1 : ℝ) := by simp
      conv_lhs => rw [hr, ContinuousLinearMap.comp_apply, map_smul, hsingle]
      rw [map_smul, norm_smul, Real.norm_eq_abs, torusPartial_apply, Real.norm_eq_abs, mul_comm]
    · have hle := ((fderiv ℝ f x).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) j))).le_opNorm (1 : ℝ)
      rw [ContinuousLinearMap.comp_apply, hsingle, norm_one, mul_one, Real.norm_eq_abs] at hle
      exact hle
  rw [hnorm, sq_abs]

/-- **Dimension-free logarithmic Sobolev inequality on $\mathbb{T}^d$** (`\eqref{lemEnt}`,
`Huang-Ye.tex` line 384): for every $d \in \mathbb{N}$ and $f \in C^1(\mathbb{R}^d)$,
$\mathrm{Ent}_\mu(f^2) \le 4\pi \int_{\mathbb{T}^d} |\nabla f|^2\,d\mu$. -/
theorem torus_logSobolev (d : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    (torusProbMeasure d).entropy (fun x ↦ f x ^ 2) ≤
      4 * Real.pi * ∫ x, torusGradSq f x ∂torusProbMeasure d := by
  have hlsi := Measure.uniformCube_entropy_sq_le_of_contDiff_one d Real.pi_pos hf
  have hconst : 2 * (2 * Real.pi ^ 2 / Real.pi) = 4 * Real.pi := by
    field_simp [Real.pi_ne_zero]
    norm_num
  simp_rw [norm_fderiv_sq_eq_torusGradSq f] at hlsi
  rw [hconst] at hlsi
  exact hlsi

/-- **One-dimensional periodic Wirtinger inequality on $[-\pi, \pi]$**: for any $C^1$ function
$g : \mathbb{R} \to \mathbb{R}$ with $g(\pi) = g(-\pi)$,
$\int_{-\pi}^\pi g^2\,d\mu_1 - \big(\int_{-\pi}^\pi g\,d\mu_1\big)^2 \le
\int_{-\pi}^\pi (g')^2\,d\mu_1$. -/
private theorem wirtinger_uniformMeasure_pi {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : g Real.pi = g (-Real.pi)) :
    ∫ t, g t ^ 2 ∂TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi -
        (∫ t, g t ∂TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi) ^ 2 ≤
      ∫ t, (deriv g t) ^ 2 ∂TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi := by
  let a : ℝ := -Real.pi
  let b : ℝ := Real.pi
  have hab : a < b := by dsimp only [a, b]; linarith [Real.pi_pos]
  have hba : b - a = 2 * Real.pi := by dsimp only [a, b]; ring
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let μ₁ := TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi
  have hint_eq (h : ℝ → ℝ) :
      ∫ t, h t ∂μ₁ = (2 * Real.pi)⁻¹ * ∫ t in a..b, h t := by
    dsimp only [μ₁]
    rw [TauCeti.Probability.integral_uniformMeasure hab.le, hba, smul_eq_mul]
  let gC : ℝ → ℂ := fun t ↦ (g t : ℂ)
  let g'C : ℝ → ℂ := fun t ↦ ((deriv g t : ℝ) : ℂ)
  have hderivC : ∀ t : ℝ, HasDerivAt gC (g'C t) t := fun t ↦ by
    have hg_at : HasDerivAt g (deriv g t) t := (hg.differentiable one_ne_zero t).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) (Complex.ofRealCLM (deriv g t)) t :=
      (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt t hg_at
    simpa [gC, g'C] using hcomp
  have hg_cont : Continuous g := hg.continuous
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hg'C_int : IntervalIntegrable g'C volume a b :=
    (Complex.continuous_ofReal.comp hg'_cont).intervalIntegrable a b
  have : Fact (a < b) := ⟨hab⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hL2_g : MemLp gC 2 (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp hg_cont).continuousOn
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hg_cont).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Set.Ioc_subset_Icc_self ht)
  have hL2_g' : MemLp g'C 2 (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp hg'_cont).continuousOn
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hg'_cont).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Set.Ioc_subset_Icc_self ht)
  have hpars_g := hasSum_sq_fourierCoeffOn hab hL2_g
  have hpars_g' := hasSum_sq_fourierCoeffOn hab hL2_g'
  have hrhs_g : ((b - a)⁻¹ • ∫ t in a..b, ‖gC t‖ ^ 2) = ∫ t, g t ^ 2 ∂μ₁ := by
    rw [hint_eq, hba, smul_eq_mul]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp [gC]
  have hrhs_g' : ((b - a)⁻¹ • ∫ t in a..b, ‖g'C t‖ ^ 2) = ∫ t, (deriv g t) ^ 2 ∂μ₁ := by
    rw [hint_eq, hba, smul_eq_mul]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp [g'C]
  rw [hrhs_g] at hpars_g
  rw [hrhs_g'] at hpars_g'
  have hc0 : ‖fourierCoeffOn hab gC 0‖ ^ 2 = (∫ t, g t ∂μ₁) ^ 2 := by
    rw [fourierCoeffOn_eq_integral, hint_eq, hba]
    simp only [neg_zero, fourier_zero, one_smul, one_div]
    have hintC : ∫ t in a..b, gC t = ((∫ t in a..b, g t : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hintC, Complex.real_smul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hcn : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeffOn hab gC n‖ ^ 2 ≤ ‖fourierCoeffOn hab g'C n‖ ^ 2 := by
    intro n hn
    rw [fourierCoeffOn_of_hasDerivAt hab hn (fun t _ ↦ hderivC t) hg'C_int]
    have hdiff0 : gC b - gC a = 0 := by simp [gC, a, b, hper]
    have hbaC : (b : ℂ) - (a : ℂ) = 2 * (Real.pi : ℂ) := by
      dsimp only [a, b]; push_cast; ring
    rw [hdiff0, mul_zero, zero_sub, hbaC]
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcoeff :
        (1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          -(2 * (Real.pi : ℂ) * fourierCoeffOn hab g'C n)) =
        (1 / (Complex.I * (n : ℂ))) * fourierCoeffOn hab g'C n := by
      field_simp [hpi_ne, hn_ne, Complex.I_ne_zero]
    rw [hcoeff, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, mul_pow, div_pow, one_pow, sq_abs]
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have habs1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      have habs1R : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs1
      nlinarith [sq_abs (n : ℝ)]
    exact mul_le_of_le_one_left (sq_nonneg _) (div_le_one_of_le₀ hn_sq (sq_nonneg _))
  have hsum_split : ∫ t, g t ^ 2 ∂μ₁ =
      ‖fourierCoeffOn hab gC 0‖ ^ 2 +
        ∑' n : ℤ, if n = 0 then 0 else ‖fourierCoeffOn hab gC n‖ ^ 2 := by
    rw [← hpars_g.tsum_eq]
    exact hpars_g.summable.tsum_eq_add_tsum_ite (0 : ℤ)
  have hsum_dom :
      ∑' n : ℤ, (if n = 0 then 0 else ‖fourierCoeffOn hab gC n‖ ^ 2) ≤
        ∑' n : ℤ, ‖fourierCoeffOn hab g'C n‖ ^ 2 := by
    have hsumm_ite : Summable (fun n : ℤ ↦ if n = 0 then 0 else ‖fourierCoeffOn hab g'C n‖ ^ 2) :=
      Summable.of_nonneg_of_le
        (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl)
        hpars_g'.summable
    have h1 :
        ∑' n : ℤ, (if n = 0 then 0 else ‖fourierCoeffOn hab gC n‖ ^ 2) ≤
          ∑' n : ℤ, (if n = 0 then 0 else ‖fourierCoeffOn hab g'C n‖ ^ 2) := by
      refine Summable.tsum_le_tsum ?_ ?_ hsumm_ite
      · intro n
        split_ifs with hn
        · exact le_rfl
        · exact hcn n hn
      · refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
          hpars_g'.summable
        split_ifs with hn
        · exact sq_nonneg _
        · exact hcn n hn
    have h2 :
        ∑' n : ℤ, (if n = 0 then 0 else ‖fourierCoeffOn hab g'C n‖ ^ 2) ≤
          ∑' n : ℤ, ‖fourierCoeffOn hab g'C n‖ ^ 2 :=
      Summable.tsum_le_tsum (fun n ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl) hsumm_ite hpars_g'.summable
    exact h1.trans h2
  rw [hsum_split, hc0, ← hpars_g'.tsum_eq]
  linarith

/-- **Dimension-free Poincaré inequality on $\mathbb{T}^d$** (`\eqref{new13}`, `Huang-Ye.tex`
line 462): for every $d \in \mathbb{N}$ and $v \in C^1(\mathbb{T}^d)$,
$\int_{\mathbb{T}^d} v^2\,d\mu - \big(\int_{\mathbb{T}^d} v\,d\mu\big)^2 \le
\int_{\mathbb{T}^d} |\nabla v|^2\,d\mu$. -/
theorem torus_poincare (d : ℕ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsTorusSmooth d 1 v) :
    ∫ x, v x ^ 2 ∂torusProbMeasure d - (∫ x, v x ∂torusProbMeasure d) ^ 2 ≤
      ∫ x, torusGradSq v x ∂torusProbMeasure d := by
  let μ₀ := TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi
  have : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])
  let μ : Fin d → Measure ℝ := fun _ ↦ μ₀
  let F : (Fin d → ℝ) → ℝ := v ∘ WithLp.toLp 2
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi μ) (torusProbMeasure d) :=
    ⟨WithLp.measurable_toLp 2 _, (Measure.uniformCube_def d Real.pi).symm⟩
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.measurableEmbedding
  have hv_cont : Continuous v := hv.1.continuous
  have hFm : Measurable F := hv_cont.measurable.comp hmp.measurable
  have hv_memLp : MemLp v 2 (torusProbMeasure d) :=
    memLp_two_torusProbMeasure_of_continuous hv_cont
  have hFL : MemLp F 2 (Measure.pi μ) := hv_memLp.comp_measurePreserving hmp
  have hGi_cont (i : Fin d) : Continuous (fun z ↦ (torusPartial i v z) ^ 2) := by
    have hp : Continuous (torusPartial i v) := by
      have heq : torusPartial i v = fun z ↦ fderiv ℝ v z (WithLp.toLp 2 (Pi.single i 1)) :=
        funext fun z ↦ torusPartial_apply i v z
      rw [heq]
      exact (hv.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hp.pow 2
  have hGi_int (i : Fin d) :
      Integrable (fun z ↦ (torusPartial i v z) ^ 2) (torusProbMeasure d) :=
    integrable_torusProbMeasure_of_continuous (hGi_cont i)
  have hslice_bound : ∀ (i : Fin d) (x : Fin d → ℝ),
      evariance (fun y : ℝ ↦ F (Function.update x i y)) μ₀ ≤
        ENNReal.ofReal (∫ y : ℝ,
          (torusPartial i v (WithLp.toLp 2 (Function.update x i y))) ^ 2 ∂μ₀) := by
    intro i x
    let g : ℝ → ℝ := fun y ↦ F (Function.update x i y)
    have hupd_contDiff : ContDiff ℝ 1 (fun y : ℝ ↦ WithLp.toLp 2 (Function.update x i y)) :=
      (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (n := 1)).comp (contDiff_update 1 x i)
    have hg_cd : ContDiff ℝ 1 g := hv.1.comp hupd_contDiff
    have hg_per : g Real.pi = g (-Real.pi) := by
      dsimp only [g, F, Function.comp_def]
      have hpt : WithLp.toLp 2 (Function.update x i Real.pi) =
          WithLp.toLp 2 (Function.update x i (-Real.pi)) +
            (2 * Real.pi) • WithLp.toLp 2 (Pi.single i 1) := by
        ext j
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji
          simp
          ring
        · simp [hji]
      rw [hpt]
      exact hv.2 _ i
    have hg_deriv : ∀ y : ℝ,
        deriv g y = torusPartial i v (WithLp.toLp 2 (Function.update x i y)) := by
      intro y
      have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x i t))
          (WithLp.toLp 2 (Pi.single i 1)) y := by
        have hpi : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) y := by
          rw [hasDerivAt_pi]
          intro j
          by_cases hji : j = i
          · subst hji
            simpa using hasDerivAt_id' (𝕜 := ℝ) y
          · simpa [hji] using hasDerivAt_const y (x j)
        exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin d ↦ ℝ)
          (Function.update x i y)).comp_hasDerivAt y hpi).congr_deriv rfl
      have hcomp := ((hv.1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt y hline
      have hg_def : g = v ∘ fun t : ℝ ↦ WithLp.toLp 2 (Function.update x i t) := rfl
      rw [hg_def, hcomp.deriv, torusPartial_apply]
    have hg_memLp : MemLp g 2 μ₀ := by
      obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
      refine MemLp.of_bound hg_cd.continuous.aestronglyMeasurable Cg ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with y hy
      exact hCg y (Set.Ioc_subset_Icc_self hy)
    have hwirt := wirtinger_uniformMeasure_pi hg_cd hg_per
    simp_rw [hg_deriv] at hwirt
    rw [← hg_memLp.ofReal_variance_eq, variance_eq_sub hg_memLp]
    exact ENNReal.ofReal_le_ofReal hwirt
  have hcoord : ∀ i : Fin d,
      (∫⁻ x, evariance (fun y : ℝ ↦ F (Function.update x i y)) μ₀ ∂Measure.pi μ) ≤
        ENNReal.ofReal (∫ x, (torusPartial i v x) ^ 2 ∂torusProbMeasure d) := by
    intro i
    let Gi : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (torusPartial i v z) ^ 2
    have hGi_pi_int : Integrable (fun x : Fin d → ℝ ↦ Gi (WithLp.toLp 2 x)) (Measure.pi μ) :=
      hmp.integrable_comp_of_integrable (hGi_int i)
    have hupd_mp := TauCeti.measurePreserving_update_prod_pi μ i
    have hprod_int : Integrable (fun q : (Fin d → ℝ) × ℝ ↦
        Gi (WithLp.toLp 2 (Function.update q.1 i q.2))) ((Measure.pi μ).prod μ₀) :=
      hupd_mp.integrable_comp_of_integrable hGi_pi_int
    calc
      ∫⁻ x, evariance (fun y : ℝ ↦ F (Function.update x i y)) μ₀ ∂Measure.pi μ
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y : ℝ, Gi (WithLp.toLp 2 (Function.update x i y)) ∂μ₀)
            ∂Measure.pi μ :=
          lintegral_mono fun x ↦ hslice_bound i x
      _ = ENNReal.ofReal (∫ x, (∫ y : ℝ, Gi (WithLp.toLp 2 (Function.update x i y)) ∂μ₀)
            ∂Measure.pi μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · exact hprod_int.integral_prod_left
          · exact .of_forall fun x ↦ integral_nonneg fun y ↦ sq_nonneg _
      _ = ENNReal.ofReal (∫ x, Gi (WithLp.toLp 2 x) ∂Measure.pi μ) := by
          rw [TauCeti.integral_integral_update_pi μ i hGi_pi_int]
      _ = ENNReal.ofReal (∫ z, Gi z ∂torusProbMeasure d) := by
          congr 1
          exact hmp.integral_comp hemb Gi
  have hef := (TauCeti.Probability.efronStein μ hFm hFL).trans
    (Finset.sum_le_sum fun i _ ↦ hcoord i)
  have hsum_rhs :
      (∑ i : Fin d, ENNReal.ofReal (∫ z, (torusPartial i v z) ^ 2 ∂torusProbMeasure d)) =
      ENNReal.ofReal (∫ z, torusGradSq v z ∂torusProbMeasure d) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      ← MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hGi_int i)]
    rfl
  have hvar_eq : Var[F; Measure.pi μ] = Var[v; torusProbMeasure d] := by
    dsimp only [F]
    exact hmp.variance_fun_comp hv_cont.measurable.aemeasurable
  rw [hsum_rhs, ← hFL.ofReal_variance_eq, hvar_eq, variance_eq_sub hv_memLp] at hef
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun z ↦ torusGradSq_nonneg v z)).mp hef

end FunctionalInequalities

end Papers.arxiv_2607_23057
