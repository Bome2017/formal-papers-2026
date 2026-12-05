module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Verma, Riley Chen, Matthias
   Chung, "Latent Twin Operator", arXiv:2609.35531 (v1), https://arxiv.org/abs/2609.35531.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35531.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Torus Calculus, Kernel Integral Constancy, and Smoothing Bias

This module establishes the measure-theoretic and analytic infrastructure on the flat periodic
torus $\Omega = \prod_{i=1}^D (\mathbb{R} / L_i \mathbb{Z})$ needed for the Latent Twin Operator
error analysis of Verma, Chen, and Chung, *Latent Twin Operator* (`arXiv:2609.35531v1`).

## Main results

* `torusBox`, `torusVolume_univ`, `torusVolume_real_univ`, `isFiniteMeasure_torusVolume`,
  `isCompact_periodicTorus`, `integral_torusVolume_add_left`, `integral_torusVolume_eq_box`:
  compactness, total volume, translation invariance, and fundamental-box integration for
  `torusVolume`.
* `kernelIntegral_eq_zero`, `kernelIntegral_zero_eq_prod`, `kernelIntegral_pos`,
  `kernelLowerConst`, `kernelIntegral_zero_ge_of_le`: Lemma A.1 (`lem:kbar-constant`), showing
  that $\bar{\kappa}(x)$ is independent of $x$, positive, factors into 1D Gaussian integrals, and
  satisfies $\bar{\kappa}(0) \ge c_{\ell_0} \ell^D$ for $0 < \ell \le \ell_0$.
* `intervalIntegral_sq_mul_gaussian_le`, `torus_taylor_remainder_bound`,
  `norm_sub_le_lipschitz_of_isC2WithHessianBound`, `norm_sub_le_osc_of_isC2WithHessianBound`:
  1D Gaussian second-moment bound, periodic $C^2$ Taylor remainder, Lipschitz, and oscillation
  bounds.
* `smoothing_bias_bound`, `smoothing_bias_sup_bound`: Equation (6) (`eq:bias-bound`), proving
  $\|\bar{u}_\ell(x) - u(x)\| \le \frac{1}{2} D M \ell^2$ uniformly over $\Omega$.
-/

public section

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction BigOperators

namespace Papers.arxiv_2609_35531

/-! ### Torus measure, compactness, and fundamental box equivalence -/

/-- The centered fundamental box $\prod_{i=1}^D [-L_i / 2, L_i / 2) \subset \mathbb{R}^D$
representing the periodic torus `PeriodicTorus D L`. -/
noncomputable def torusBox (D : ℕ) (L : Fin D → ℝ) : Set (Fin D → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (-L i / 2) (L i / 2)

/-- Definitional unfolding of `torusBox`. -/
theorem torusBox_def (D : ℕ) (L : Fin D → ℝ) :
    torusBox D L = Set.univ.pi fun i ↦ Set.Ico (-L i / 2) (L i / 2) := by
  rfl

/-- Membership characterization for `torusBox`. -/
@[simp]
theorem mem_torusBox_iff {D : ℕ} {L : Fin D → ℝ} {z : Fin D → ℝ} :
    z ∈ torusBox D L ↔ ∀ i : Fin D, z i ∈ Set.Ico (-L i / 2) (L i / 2) := by
  rw [torusBox_def, Set.mem_univ_pi]

/-- `torusBox D L` is measurable. -/
theorem measurableSet_torusBox (D : ℕ) (L : Fin D → ℝ) :
    MeasurableSet (torusBox D L) := by
  rw [torusBox_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Total measure of `PeriodicTorus D L` under `torusVolume`. -/
theorem torusVolume_univ (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    torusVolume D L Set.univ = ENNReal.ofReal (torusTotalVolume D L) := by
  rw [torusVolume_def, torusTotalVolume_def]
  rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ]
  rw [Set.preimage_univ]
  have huniv : (Set.univ : Set (∀ i : Fin D, AddCircle (L i))) =
      Set.univ.pi fun _ ↦ Set.univ := by
    ext x
    simp
  rw [huniv, Measure.pi_pi]
  have hcoord : ∀ i : Fin D, (volume : Measure (AddCircle (L i))) Set.univ =
      ENNReal.ofReal (L i) := fun i ↦ by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
  simp_rw [hcoord]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Fact.out : 0 < L i).le]

/-- Real-valued total volume of `PeriodicTorus D L` under `torusVolume`. -/
theorem torusVolume_real_univ (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    (torusVolume D L).real Set.univ = torusTotalVolume D L := by
  rw [Measure.real_def, torusVolume_univ, ENNReal.toReal_ofReal (torusTotalVolume_pos D L).le]

/-- `torusVolume D L` is a finite measure. -/
theorem isFiniteMeasure_torusVolume (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    IsFiniteMeasure (torusVolume D L) :=
  ⟨by rw [torusVolume_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `PeriodicTorus D L` is compact when all periods are positive. -/
theorem isCompact_periodicTorus (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    IsCompact (Set.univ : Set (PeriodicTorus D L)) := by
  have huniv : (Set.univ : Set (PeriodicTorus D L)) =
      (WithLp.toLp 2 (V := ∀ i : Fin D, AddCircle (L i))) '' Set.univ := by
    ext x
    simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
    exact ⟨WithLp.ofLp x, rfl⟩
  rw [huniv]
  exact isCompact_univ.image (PiLp.continuous_toLp 2 _)

private theorem map_add_left_torusVolume (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (x : PeriodicTorus D L) :
    (torusVolume D L).map (x + ·) = torusVolume D L := by
  rw [torusVolume_def]
  have hcomp : ((x + ·) ∘ WithLp.toLp 2 (V := ∀ i : Fin D, AddCircle (L i))) =
      WithLp.toLp 2 ∘ fun y : ∀ i : Fin D, AddCircle (L i) ↦ fun i ↦ x i + y i := by
    ext y i
    rfl
  have hshift : Measurable (fun (y : ∀ i : Fin D, AddCircle (L i)) (i : Fin D) ↦ x i + y i) :=
    Measurable.of_eval fun i ↦ (continuous_const_add (x i)).measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map (continuous_const_add x).measurable (PiLp.continuous_toLp 2 _).measurable,
    hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hshift]
  congr 1
  have hpi : (Measure.pi fun i : Fin D ↦ (volume : Measure (AddCircle (L i)))).map
      (fun (y : ∀ i : Fin D, AddCircle (L i)) (i : Fin D) ↦ x i + y i) =
      Measure.pi fun i : Fin D ↦ (volume : Measure (AddCircle (L i))).map (x i + ·) :=
    Measure.pi_map_pi fun i ↦ (continuous_const_add (x i)).measurable.aemeasurable
  rw [hpi]
  congr 1
  ext1 i
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self
    (μ := (volume : Measure (AddCircle (L i)))) (x i)

/-- Translation invariance of integration against `torusVolume`. -/
theorem integral_torusVolume_add_left {D : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PeriodicTorus D L) (f : PeriodicTorus D L → E) :
    ∫ y, f (x + y) ∂(torusVolume D L) = ∫ y, f y ∂(torusVolume D L) := by
  have hemb : MeasurableEmbedding (fun y : PeriodicTorus D L ↦ x + y) :=
    (MeasurableEquiv.addLeft x).measurableEmbedding
  have h := hemb.integral_map (μ := torusVolume D L) (g := f)
  rw [map_add_left_torusVolume] at h
  exact h.symm

private noncomputable def torusBoxEquiv (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    ↥(torusBox D L) ≃ᵐ PeriodicTorus D L where
  toFun z := torusQuot D L (WithLp.toLp 2 z.1)
  invFun y :=
    ⟨fun i ↦ (AddCircle.equivIco (L i) (-L i / 2) (y i) : ℝ), by
      rw [mem_torusBox_iff]
      intro i
      have hmem := (AddCircle.equivIco (L i) (-L i / 2) (y i)).2
      have hadd : -L i / 2 + L i = L i / 2 := by ring
      exact ⟨hmem.1, hadd ▸ hmem.2⟩⟩
  left_inv z := by
    ext i
    have hadd : -L i / 2 + L i = L i / 2 := by ring
    have hz : z.1 i ∈ Set.Ico (-L i / 2) (-L i / 2 + L i) := by
      rw [hadd]
      exact (mem_torusBox_iff.mp z.2) i
    simp [torusQuot_apply, AddCircle.equivIco_coe_of_mem hz]
  right_inv y := by
    ext i
    simp [torusQuot_apply, AddCircle.coe_equivIco]
  measurable_toFun :=
    ((continuous_torusQuot D L).comp
      ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val)).measurable
  measurable_invFun := by
    refine Measurable.subtype_mk ?_
    refine Measurable.of_eval fun i ↦ ?_
    have h1 : Measurable (fun y : PeriodicTorus D L ↦ y i) :=
      (PiLp.continuous_apply 2 (fun i : Fin D ↦ AddCircle (L i)) i).measurable
    have h2 : Measurable (fun θ : AddCircle (L i) ↦
        (AddCircle.equivIco (L i) (-L i / 2) θ : ℝ)) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (L i) (-L i / 2)).measurable
    exact h2.comp h1

private theorem volume_restrict_torusBox (D : ℕ) (L : Fin D → ℝ) :
    (volume : Measure (Fin D → ℝ)).restrict (torusBox D L) =
      Measure.pi fun i : Fin D ↦
        (volume : Measure ℝ).restrict (Set.Ico (-L i / 2) (L i / 2)) := by
  rw [torusBox_def]
  exact Measure.restrict_pi_pi (μ := fun _ : Fin D ↦ (volume : Measure ℝ))
    (fun i ↦ Set.Ico (-L i / 2) (L i / 2))

private theorem map_torusBoxEquiv_volume (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    ((volume : Measure (Fin D → ℝ)).comap Subtype.val).map (torusBoxEquiv D L) =
      torusVolume D L := by
  have hsub : MeasurableEmbedding (Subtype.val : ↥(torusBox D L) → (Fin D → ℝ)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_torusBox D L)
  have hcomp : ((torusBoxEquiv D L : ↥(torusBox D L) → PeriodicTorus D L)) =
      (fun z : Fin D → ℝ ↦ torusQuot D L (WithLp.toLp 2 z)) ∘ Subtype.val := rfl
  have hψ : Measurable (fun z : Fin D → ℝ ↦ torusQuot D L (WithLp.toLp 2 z)) :=
    ((continuous_torusQuot D L).comp (PiLp.continuous_toLp 2 _)).measurable
  rw [hcomp, ← Measure.map_map hψ hsub.measurable, hsub.map_comap, Subtype.range_coe_subtype]
  have hcoord : ∀ i : Fin D,
      (volume : Measure ℝ).restrict (Set.Ico (-L i / 2) (L i / 2)) =
        (volume : Measure (AddCircle (L i))).map
          (fun θ ↦ (AddCircle.equivIco (L i) (-L i / 2) θ : ℝ)) := fun i ↦ by
    have hset : Set.Ico (-L i / 2) (-L i / 2 + L i) = Set.Ico (-L i / 2) (L i / 2) := by
      congr 1
      ring
    rw [← hset]
    exact (AddCircle.map_coe_equivIco_volume (T := L i) (-L i / 2)).symm
  have hpi : Measure.pi (fun i : Fin D ↦
      (volume : Measure ℝ).restrict (Set.Ico (-L i / 2) (L i / 2))) =
      (Measure.pi fun i : Fin D ↦ (volume : Measure (AddCircle (L i)))).map
        (fun y i ↦ (AddCircle.equivIco (L i) (-L i / 2) (y i) : ℝ)) := by
    simp_rw [hcoord]
    have : ∀ i : Fin D,
        SigmaFinite ((volume : Measure (AddCircle (L i))).map
          (fun θ ↦ (AddCircle.equivIco (L i) (-L i / 2) θ : ℝ))) := fun i ↦ by
      rw [← hcoord i]
      infer_instance
    exact (Measure.pi_map_pi fun i ↦
      (measurable_subtype_coe.comp
        (AddCircle.measurableEquivIco (L i) (-L i / 2)).measurable).aemeasurable).symm
  change Measure.map (fun z ↦ torusQuot D L (WithLp.toLp 2 z))
    ((volume : Measure (Fin D → ℝ)).restrict (torusBox D L)) = torusVolume D L
  rw [volume_restrict_torusBox, hpi]
  have hφ : Measurable (fun (y : ∀ i : Fin D, AddCircle (L i)) (i : Fin D) ↦
      (AddCircle.equivIco (L i) (-L i / 2) (y i) : ℝ)) :=
    Measurable.of_eval fun i ↦
      (measurable_subtype_coe.comp
        (AddCircle.measurableEquivIco (L i) (-L i / 2)).measurable).comp (measurable_pi_apply i)
  rw [Measure.map_map hψ hφ, torusVolume_def]
  congr 1
  ext y i
  simp [torusQuot_apply, AddCircle.coe_equivIco]

/-- Integration against `torusVolume` equals integration over the centered fundamental box
`torusBox D L`. -/
theorem integral_torusVolume_eq_box {D : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicTorus D L → E) :
    ∫ y, f y ∂(torusVolume D L) =
      ∫ z in torusBox D L, f (torusQuot D L (WithLp.toLp 2 z)) := by
  have hsub : MeasurableEmbedding (Subtype.val : ↥(torusBox D L) → (Fin D → ℝ)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_torusBox D L)
  have h1 := (torusBoxEquiv D L).measurableEmbedding.integral_map
    (μ := (volume : Measure (Fin D → ℝ)).comap Subtype.val) (g := f)
  rw [map_torusBoxEquiv_volume] at h1
  have h2 := hsub.integral_map (μ := (volume : Measure (Fin D → ℝ)).comap Subtype.val)
    (g := fun z ↦ f (torusQuot D L (WithLp.toLp 2 z)))
  rw [hsub.map_comap, Subtype.range_coe_subtype] at h2
  rw [h1]
  exact h2.symm

/-- Distance from `0` to `torusQuot D L (WithLp.toLp 2 z)` equals `‖WithLp.toLp 2 z‖` whenever
every coordinate lies in `[-L i / 2, L i / 2]`. -/
theorem dist_zero_torusQuot_eq_norm (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (z : Fin D → ℝ) (hz : ∀ i : Fin D, |z i| ≤ L i / 2) :
    dist (0 : PeriodicTorus D L) (torusQuot D L (WithLp.toLp 2 z)) =
      ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin D))‖ := by
  rw [dist_zero_left, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hLi : 0 < L i := Fact.out
  have hnorm : ‖(z i : AddCircle (L i))‖ = |z i| := by
    rw [AddCircle.norm_coe_eq_abs_iff (p := L i) hLi.ne', abs_of_pos hLi]
    exact hz i
  simp [torusQuot_apply, hnorm, Real.norm_eq_abs]

/-- Squared distance from `0` to `torusQuot D L (WithLp.toLp 2 z)` on the centered fundamental
domain. -/
theorem dist_zero_torusQuot_sq (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (z : Fin D → ℝ) (hz : ∀ i : Fin D, |z i| ≤ L i / 2) :
    dist (0 : PeriodicTorus D L) (torusQuot D L (WithLp.toLp 2 z)) ^ 2 =
      ∑ i : Fin D, (z i) ^ 2 := by
  rw [dist_zero_torusQuot_eq_norm D L z hz, PiLp.norm_eq_of_L2, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Product factorization of `gaussianKernel ℓ 0` on the centered fundamental domain. -/
theorem gaussianKernel_zero_torusQuot (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (z : Fin D → ℝ) (hz : ∀ i : Fin D, |z i| ≤ L i / 2) :
    gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) =
      ∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) := by
  rw [gaussianKernel_apply, dist_zero_torusQuot_sq D L z hz, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### Lemma A.1: kernel integral constancy and lower bound -/

/-- **Lemma A.1 (constancy, `lem:kbar-constant`)**: the continuous kernel integral
$\bar{\kappa}(x)$ is independent of $x \in \Omega$. -/
theorem kernelIntegral_eq_zero (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (x : PeriodicTorus D L) :
    kernelIntegral D L ℓ x = kernelIntegral D L ℓ 0 := by
  rw [kernelIntegral_apply, kernelIntegral_apply,
    ← integral_torusVolume_add_left x (fun y ↦ gaussianKernel ℓ x y)]
  congr 1
  ext y
  rw [gaussianKernel_apply, gaussianKernel_apply]
  have hdist : dist x (x + y) = dist 0 y := by
    rw [dist_eq_norm, dist_zero_left]
    simp
  rw [hdist]

/-- **Lemma A.1 (product formula, `lem:kbar-constant`)**: the continuous kernel integral factors
as a product of 1D Gaussian integrals over $[-L_i / 2, L_i / 2]$. -/
theorem kernelIntegral_zero_eq_prod (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] (ℓ : ℝ) :
    kernelIntegral D L ℓ 0 =
      ∏ i : Fin D, ∫ t in (-L i / 2)..(L i / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
  rw [kernelIntegral_apply, integral_torusVolume_eq_box]
  have hcongr : ∫ z in torusBox D L, gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) =
      ∫ z in torusBox D L, ∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) := by
    refine setIntegral_congr_fun (measurableSet_torusBox D L) fun z hz ↦ ?_
    refine gaussianKernel_zero_torusQuot D L ℓ z fun i ↦ ?_
    have hi := (mem_torusBox_iff.mp hz) i
    rw [abs_le]
    exact ⟨by linarith [hi.1], hi.2.le⟩
  rw [hcongr, volume_restrict_torusBox]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ t ↦ Real.exp (-t ^ 2 / (2 * ℓ ^ 2)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : -L i / 2 ≤ L i / 2 := by
    have hLi : 0 < L i := Fact.out
    linarith
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]

/-- **Lemma A.1 (positivity, `lem:kbar-constant`)**: $\bar{\kappa}(x) > 0$ everywhere on
$\Omega$. -/
theorem kernelIntegral_pos (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (x : PeriodicTorus D L) :
    0 < kernelIntegral D L ℓ x := by
  rw [kernelIntegral_eq_zero, kernelIntegral_zero_eq_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hLi : 0 < L i := Fact.out
  have hlt : -L i / 2 < L i / 2 := by linarith
  refine intervalIntegral.integral_pos hlt ?_ (fun t _ ↦ (Real.exp_pos _).le)
    ⟨0, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩
  exact (Continuous.continuousOn (by fun_prop))

/-- The positive reference constant
$c_{\ell_0} = \prod_{i=1}^D \int_{-L_i / (2 \ell_0)}^{L_i / (2 \ell_0)} e^{-s^2 / 2} \, \mathrm{d}s$
in the small-bandwidth lower bound $\bar{\kappa}(0) \ge c_{\ell_0} \ell^D$. -/
noncomputable def kernelLowerConst (D : ℕ) (L : Fin D → ℝ) (ℓ₀ : ℝ) : ℝ :=
  ∏ i : Fin D, ∫ s in (-L i / (2 * ℓ₀))..(L i / (2 * ℓ₀)), Real.exp (-s ^ 2 / 2)

/-- Definitional unfolding of `kernelLowerConst`. -/
theorem kernelLowerConst_def (D : ℕ) (L : Fin D → ℝ) (ℓ₀ : ℝ) :
    kernelLowerConst D L ℓ₀ =
      ∏ i : Fin D, ∫ s in (-L i / (2 * ℓ₀))..(L i / (2 * ℓ₀)), Real.exp (-s ^ 2 / 2) := by
  rfl

/-- Positivity of `kernelLowerConst D L ℓ₀` for $\ell_0 > 0$. -/
theorem kernelLowerConst_pos (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    0 < kernelLowerConst D L ℓ₀ := by
  rw [kernelLowerConst_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hLi : 0 < L i := Fact.out
  have hpos : 0 < L i / (2 * ℓ₀) := by positivity
  have hneg : -L i / (2 * ℓ₀) < L i / (2 * ℓ₀) := by
    have : -L i / (2 * ℓ₀) = -(L i / (2 * ℓ₀)) := by ring
    linarith
  refine intervalIntegral.integral_pos hneg (Continuous.continuousOn (by fun_prop))
    (fun s _ ↦ (Real.exp_pos _).le) ⟨0, ?_, Real.exp_pos _⟩
  constructor
  · have : -L i / (2 * ℓ₀) = -(L i / (2 * ℓ₀)) := by ring
    linarith
  · exact hpos.le

/-- **Lemma A.1 (bandwidth scaling lower bound)**: for $0 < \ell \le \ell_0$,
$c_{\ell_0} \ell^D \le \bar{\kappa}(0)$. -/
theorem kernelIntegral_zero_ge_of_le (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : 0 < ℓ) (hℓle : ℓ ≤ ℓ₀) :
    kernelLowerConst D L ℓ₀ * ℓ ^ D ≤ kernelIntegral D L ℓ 0 := by
  rw [kernelLowerConst_def, kernelIntegral_zero_eq_prod]
  have hpow : (∏ i : Fin D, ∫ s in (-L i / (2 * ℓ₀))..(L i / (2 * ℓ₀)), Real.exp (-s ^ 2 / 2)) *
      ℓ ^ D =
      ∏ i : Fin D,
        (ℓ * ∫ s in (-L i / (2 * ℓ₀))..(L i / (2 * ℓ₀)), Real.exp (-s ^ 2 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [hpow]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · refine mul_nonneg hℓ.le ?_
    have hLi : 0 < L i := Fact.out
    have hle : -L i / (2 * ℓ₀) ≤ L i / (2 * ℓ₀) := by
      have hpos : 0 < L i / (2 * ℓ₀) := by positivity
      have hneg : -L i / (2 * ℓ₀) = -(L i / (2 * ℓ₀)) := by ring
      linarith
    exact intervalIntegral.integral_nonneg hle fun _ _ ↦ (Real.exp_pos _).le
  · have hLi : 0 < L i := Fact.out
    have hsub : ℓ * ∫ s in (-L i / (2 * ℓ))..(L i / (2 * ℓ)), Real.exp (-s ^ 2 / 2) =
        ∫ t in (-L i / 2)..(L i / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
      have h1 : ℓ * ∫ s in (-L i / (2 * ℓ))..(L i / (2 * ℓ)),
          Real.exp (-(ℓ * s) ^ 2 / (2 * ℓ ^ 2)) =
          ∫ t in (ℓ * (-L i / (2 * ℓ)))..(ℓ * (L i / (2 * ℓ))),
            Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) :=
        intervalIntegral.mul_integral_comp_mul_left
          (f := fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * ℓ ^ 2)))
          (a := -L i / (2 * ℓ)) (b := L i / (2 * ℓ)) ℓ
      have harg : ∀ s : ℝ, -(ℓ * s) ^ 2 / (2 * ℓ ^ 2) = -s ^ 2 / 2 := fun s ↦ by
        field_simp [hℓ.ne']
      simp_rw [harg] at h1
      have ha : ℓ * (-L i / (2 * ℓ)) = -L i / 2 := by field_simp [hℓ.ne']
      have hb : ℓ * (L i / (2 * ℓ)) = L i / 2 := by field_simp [hℓ.ne']
      rwa [ha, hb] at h1
    rw [← hsub]
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    have hdiv : L i / (2 * ℓ₀) ≤ L i / (2 * ℓ) :=
      div_le_div_of_nonneg_left hLi.le (by positivity) (by linarith)
    have ha : -L i / (2 * ℓ) ≤ -L i / (2 * ℓ₀) := by
      have h1 : -L i / (2 * ℓ) = -(L i / (2 * ℓ)) := by ring
      have h2 : -L i / (2 * ℓ₀) = -(L i / (2 * ℓ₀)) := by ring
      linarith
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by fun_prop
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) volume u v :=
      fun u v ↦ hcont.intervalIntegrable u v
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-L i / (2 * ℓ)) (-L i / (2 * ℓ₀)))
      (hint (-L i / (2 * ℓ₀)) (L i / (2 * ℓ)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-L i / (2 * ℓ₀)) (L i / (2 * ℓ₀)))
      (hint (L i / (2 * ℓ₀)) (L i / (2 * ℓ)))
    have hnn1 : 0 ≤ ∫ s in (-L i / (2 * ℓ))..(-L i / (2 * ℓ₀)), Real.exp (-s ^ 2 / 2) :=
      intervalIntegral.integral_nonneg ha fun _ _ ↦ (Real.exp_pos _).le
    have hnn2 : 0 ≤ ∫ s in (L i / (2 * ℓ₀))..(L i / (2 * ℓ)), Real.exp (-s ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hdiv fun _ _ ↦ (Real.exp_pos _).le
    linarith

/-! ### 1D Gaussian second-moment bound and periodic $C^2$ bounds -/

/-- Integration-by-parts bound on the truncated 1D Gaussian second moment: for $a \ge 0$ and
$\ell > 0$,
$\int_{-a}^a t^2 e^{-t^2 / (2 \ell^2)} \, \mathrm{d}t \le
  \ell^2 \int_{-a}^a e^{-t^2 / (2 \ell^2)} \, \mathrm{d}t$. -/
theorem intervalIntegral_sq_mul_gaussian_le {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 < ℓ) :
    ∫ t in (-a)..a, t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) ≤
      ℓ ^ 2 * ∫ t in (-a)..a, Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
  let u : ℝ → ℝ := fun t ↦ t
  let u' : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := fun t ↦ -ℓ ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))
  let v' : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))
  have hu : ∀ t ∈ Set.uIcc (-a) a, HasDerivAt u (u' t) t := fun t _ ↦ hasDerivAt_id t
  have hv : ∀ t ∈ Set.uIcc (-a) a, HasDerivAt v (v' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * ℓ ^ 2)) (-t / ℓ ^ 2) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hneg := hpow.neg.div_const (2 * ℓ ^ 2)
      have hderiv_eq : -(2 * t) / (2 * ℓ ^ 2) = -t / ℓ ^ 2 := by field_simp [hℓ.ne']
      rwa [hderiv_eq] at hneg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * ℓ ^ 2)))
        (Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * (-t / ℓ ^ 2)) t := h1.exp
    have h3 := h2.const_mul (-ℓ ^ 2)
    have hval : -ℓ ^ 2 * (Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * (-t / ℓ ^ 2)) = v' t := by
      dsimp only [v']
      have hne : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ.ne'
      calc
        -ℓ ^ 2 * (Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * (-t / ℓ ^ 2))
            = (ℓ ^ 2 / ℓ ^ 2) * (t * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))) := by ring
        _ = t * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by rw [div_self hne, one_mul]
    rwa [hval] at h3
  have hu' : IntervalIntegrable u' volume (-a) a := continuous_const.intervalIntegrable (-a) a
  have hv' : IntervalIntegrable v' volume (-a) a :=
    (show Continuous v' by fun_prop).intervalIntegrable (-a) a
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ t in (-a)..a, u t * v' t =
      ∫ t in (-a)..a, t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [u, v']
    ring
  have hrhs_int : ∫ t in (-a)..a, u' t * v t =
      -ℓ ^ 2 * ∫ t in (-a)..a, Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
    have hcongr : ∫ t in (-a)..a, u' t * v t =
        ∫ t in (-a)..a, (-ℓ ^ 2) * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [u', v]
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hbdry : u a * v a - u (-a) * v (-a) ≤ 0 := by
    have hcalc : u a * v a - u (-a) * v (-a) =
        -2 * a * ℓ ^ 2 * Real.exp (-a ^ 2 / (2 * ℓ ^ 2)) := by
      simp only [u, v, neg_sq]
      ring
    rw [hcalc]
    have hpos : 0 ≤ 2 * a * ℓ ^ 2 * Real.exp (-a ^ 2 / (2 * ℓ ^ 2)) := by positivity
    linarith
  rw [hlhs, hrhs_int] at hibp
  linarith

private theorem hasDerivAt_line_comp {D p : ℕ} {f : EuclideanSpace ℝ (Fin D) →
    EuclideanSpace ℝ (Fin p)} (hf : ContDiff ℝ 2 f)
    (x0 z : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x0 + s • z)) (fderiv ℝ f (x0 + t • z) z) t := by
  have hdiff : DifferentiableAt ℝ f (x0 + t • z) :=
    (hf.differentiable (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun s : ℝ ↦ x0 + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add x0
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

private theorem hasDerivAt_line_comp_second {D p : ℕ} {f : EuclideanSpace ℝ (Fin D) →
    EuclideanSpace ℝ (Fin p)} (hf : ContDiff ℝ 2 f)
    (x0 z : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x0 + s • z) z)
      (iteratedFDeriv ℝ 2 f (x0 + t • z) ![z, z]) t := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (x0 + t • z) :=
    (hf'.differentiable (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun s : ℝ ↦ x0 + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add x0
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x0 + s • z))
      (fderiv ℝ (fderiv ℝ f) (x0 + t • z) z) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t hline
  have heval : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x0 + s • z) z)
      ((fderiv ℝ (fderiv ℝ f) (x0 + t • z) z) z) t :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin p)) z).hasFDerivAt.comp_hasDerivAt
      t hcomp
  simpa [iteratedFDeriv_two_apply] using heval

/-- Second-order Taylor remainder bound for periodic $C^2$ functions with Hessian bound $M$. -/
theorem torus_taylor_remainder_bound {D p : ℕ} {L : Fin D → ℝ} {M : ℝ}
    {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (_hM : 0 ≤ M)
    (x0 z : EuclideanSpace ℝ (Fin D)) :
    ‖u (torusQuot D L (x0 + z)) - u (torusQuot D L x0) -
        fderiv ℝ (u ∘ torusQuot D L) x0 z‖ ≤
      (1 / 2 : ℝ) * M * ‖z‖ ^ 2 := by
  rw [isC2WithHessianBound_def] at hu
  rcases hu with ⟨hc2, hhess⟩
  set f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin p) := u ∘ torusQuot D L
  set g : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ f (x0 + t • z)
  set g' : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ fderiv ℝ f (x0 + t • z) z
  set g'' : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ iteratedFDeriv ℝ 2 f (x0 + t • z) ![z, z]
  let H : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ g t + (1 - t) • g' t
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H ((1 - t) • g'' t) t := fun t _ ↦ by
    have hg1 : HasDerivAt g (g' t) t := hasDerivAt_line_comp hc2 x0 z t
    have hg2 : HasDerivAt g' (g'' t) t := hasDerivAt_line_comp_second hc2 x0 z t
    have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hsmul : HasDerivAt (fun s : ℝ ↦ (1 - s) • g' s)
        ((1 - t) • g'' t + (-1 : ℝ) • g' t) t := h1mt.smul hg2
    have hsum := hg1.add hsmul
    have hsimp : g' t + ((1 - t) • g'' t + (-1 : ℝ) • g' t) = (1 - t) • g'' t := by
      rw [neg_one_smul]
      abel
    rwa [hsimp] at hsum
  have hg''_cont : Continuous g'' := by
    have hc2_cont : Continuous (iteratedFDeriv ℝ 2 f) :=
      hc2.continuous_iteratedFDeriv (m := 2) le_rfl
    have hline_cont : Continuous (fun t : ℝ ↦ x0 + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin D))
      (EuclideanSpace ℝ (Fin p)) ![z, z]).continuous).comp (hc2_cont.comp hline_cont)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • g'' t) volume (0 : ℝ) 1 :=
    ((continuous_const.sub continuous_id).smul hg''_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint
  have hH10 : H 1 - H 0 =
      u (torusQuot D L (x0 + z)) - u (torusQuot D L x0) - fderiv ℝ f x0 z := by
    simp only [H, g, g', f, Function.comp_apply, sub_self, zero_smul, add_zero, sub_zero, one_smul,
      zero_smul]
    rw [sub_add_eq_sub_sub]
  rw [← hH10, ← hftc]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • g'' t‖ ≤ (1 - t) * (M * ‖z‖ ^ 2) := fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
    calc
      ‖g'' t‖
          ≤ ‖iteratedFDeriv ℝ 2 f (x0 + t • z)‖ * ∏ i : Fin 2, ‖(![z, z] : Fin 2 → _) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 f (x0 + t • z)‖ * ‖z‖ ^ 2 := by
        simp [Fin.prod_univ_two, pow_two]
      _ ≤ M * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (hhess _) (sq_nonneg _)
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (M * ‖z‖ ^ 2)) volume (0 : ℝ) 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  calc
    ‖∫ t in (0 : ℝ)..1, (1 - t) • g'' t‖
        ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖z‖ ^ 2) :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Filter.Eventually.of_forall hbound) hint_rhs
    _ = (∫ t in (0 : ℝ)..1, (1 - t)) * (M * ‖z‖ ^ 2) :=
      intervalIntegral.integral_mul_const _ _
    _ = (1 / 2 : ℝ) * M * ‖z‖ ^ 2 := by
      have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
        have hsub : ∫ t in (0 : ℝ)..1, (1 - t) =
            (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
          intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
            intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
        rw [hsub, intervalIntegral.integral_const, integral_id]
        norm_num
      rw [hhalf]
      ring

private theorem torusQuot_add_period_single (D : ℕ) (L : Fin D → ℝ)
    (x0 : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    torusQuot D L (x0 + L i • EuclideanSpace.single i (1 : ℝ)) = torusQuot D L x0 := by
  ext j
  simp only [torusQuot_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hji]

private theorem norm_fderiv_single_le {D p : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)] {M : ℝ}
    {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M)
    (x0 : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    ‖fderiv ℝ (u ∘ torusQuot D L) x0 (EuclideanSpace.single i (1 : ℝ))‖ ≤ (L i / 2) * M := by
  rw [isC2WithHessianBound_def] at hu
  rcases hu with ⟨hc2, hhess⟩
  set f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin p) := u ∘ torusQuot D L
  set e : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i (1 : ℝ)
  set v : EuclideanSpace ℝ (Fin p) := fderiv ℝ f x0 e
  set φ : ℝ → ℝ := fun t ↦ inner ℝ v (f (x0 + t • e))
  have hLi : 0 < L i := Fact.out
  have hper : ∀ t : ℝ, φ (t + L i) = φ t := fun t ↦ by
    simp only [φ, f, Function.comp_apply]
    have hadd : x0 + (t + L i) • e = (x0 + t • e) + L i • e := by
      rw [add_smul, add_assoc]
    rw [hadd, torusQuot_add_period_single]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (inner ℝ v (fderiv ℝ f (x0 + t • e) e)) t := fun t ↦ by
    have h1 := hasDerivAt_line_comp hc2 x0 e t
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t h1
  have hφ_deriv_eq : ∀ t : ℝ, deriv φ t = inner ℝ v (fderiv ℝ f (x0 + t • e) e) :=
    fun t ↦ (hφ_deriv t).deriv
  have hφ_deriv2 : ∀ t : ℝ, HasDerivAt (deriv φ)
      (inner ℝ v (iteratedFDeriv ℝ 2 f (x0 + t • e) ![e, e])) t := fun t ↦ by
    have hfun : deriv φ = fun s ↦ inner ℝ v (fderiv ℝ f (x0 + s • e) e) := funext hφ_deriv_eq
    rw [hfun]
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_comp_second hc2 x0 e t)
  have hrolle : ∃ t₀ ∈ Set.Ioo 0 (L i), deriv φ t₀ = 0 := by
    refine exists_deriv_eq_zero hLi ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn
    · simpa using (hper 0).symm
  rcases hrolle with ⟨t₀, ht₀, hdt₀⟩
  let t₁ : ℝ := if t₀ ≤ L i / 2 then t₀ else t₀ - L i
  have ht₁_abs : |t₁| ≤ L i / 2 := by
    simp only [t₁]
    split_ifs with h
    · rw [abs_of_nonneg ht₀.1.le]
      exact h
    · rw [abs_le]
      constructor <;> linarith [ht₀.1, ht₀.2]
  have hdt₁ : deriv φ t₁ = 0 := by
    simp only [t₁]
    split_ifs with h
    · exact hdt₀
    · have hshift : deriv (fun t ↦ φ (t + L i)) (t₀ - L i) = deriv φ t₀ := by
        simpa [sub_add_cancel] using (deriv_comp_add_const φ (L i) (t₀ - L i))
      have heq : (fun t ↦ φ (t + L i)) = φ := funext hper
      rw [heq] at hshift
      rw [hshift, hdt₀]
  have hmvt : ‖deriv φ 0 - deriv φ t₁‖ ≤ (‖v‖ * M) * ‖(0 : ℝ) - t₁‖ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv φ) (s := Set.univ) (C := ‖v‖ * M)
      (fun s _ ↦ (hφ_deriv2 s).differentiableAt)
      (fun s _ ↦ by
        rw [(hφ_deriv2 s).deriv, Real.norm_eq_abs]
        calc
          |inner ℝ v (iteratedFDeriv ℝ 2 f (x0 + s • e) ![e, e])|
              ≤ ‖v‖ * ‖iteratedFDeriv ℝ 2 f (x0 + s • e) ![e, e]‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖iteratedFDeriv ℝ 2 f (x0 + s • e)‖ *
                ∏ k : Fin 2, ‖(![e, e] : Fin 2 → _) k‖) :=
            mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖v‖ * ‖iteratedFDeriv ℝ 2 f (x0 + s • e)‖ := by
            have he_norm : ‖e‖ = 1 := by
              simp [e, EuclideanSpace.single]
            simp [Fin.prod_univ_two, he_norm]
          _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left (hhess _) (norm_nonneg v))
      convex_univ (Set.mem_univ t₁) (Set.mem_univ 0)
    exact h
  have hd0 : deriv φ 0 = ‖v‖ ^ 2 := by
    rw [hφ_deriv_eq 0]
    simp [v]
  rw [hd0, hdt₁, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖v‖)] at hmvt
  have hbound : ‖v‖ ^ 2 ≤ (L i / 2 * M) * ‖v‖ := by
    calc
      ‖v‖ ^ 2 ≤ (‖v‖ * M) * |t₁| := hmvt
      _ ≤ (‖v‖ * M) * (L i / 2) :=
        mul_le_mul_of_nonneg_left ht₁_abs (mul_nonneg (norm_nonneg v) hM)
      _ = (L i / 2 * M) * ‖v‖ := by ring
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    positivity
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    nlinarith

private theorem euclideanSpace_eq_sum_single {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) :
    w = ∑ i : Fin D, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private theorem norm_fderiv_le_of_isC2WithHessianBound {D p : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {M : ℝ} {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M)
    (x0 : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (u ∘ torusQuot D L) x0‖ ≤ (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  conv_lhs => rw [euclideanSpace_eq_sum_single w]
  rw [map_sum]
  calc
    ‖∑ i : Fin D, fderiv ℝ (u ∘ torusQuot D L) x0 (w i • EuclideanSpace.single i (1 : ℝ))‖
        ≤ ∑ i : Fin D,
            ‖fderiv ℝ (u ∘ torusQuot D L) x0 (w i • EuclideanSpace.single i (1 : ℝ))‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin D,
          |w i| * ‖fderiv ℝ (u ∘ torusQuot D L) x0 (EuclideanSpace.single i (1 : ℝ))‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin D, |w i| * ((L i / 2) * M) := by
      refine Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (norm_fderiv_single_le hu hM x0 i) (abs_nonneg _)
    _ = ((1 / 2 : ℝ) * M) * ∑ i : Fin D, L i * |w i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ ≤ ((1 / 2 : ℝ) * M) * (Real.sqrt (∑ i : Fin D, L i ^ 2) *
          Real.sqrt (∑ i : Fin D, |w i| ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ L (fun i ↦ |w i|))
        (by positivity)
    _ = ((1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M) * ‖w‖ := by
      rw [PiLp.norm_eq_of_L2]
      have hsq : ∑ i : Fin D, |w i| ^ 2 = ∑ i : Fin D, ‖w i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
      rw [hsq]
      ring

private theorem exists_torusQuot_lift (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (x : PeriodicTorus D L) :
    ∃ x0 : EuclideanSpace ℝ (Fin D), torusQuot D L x0 = x := by
  refine ⟨WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (L i) (-L i / 2) (x i) : ℝ)), ?_⟩
  ext i
  simp [torusQuot_apply, AddCircle.coe_equivIco]

/-- Lipschitz bound on `PeriodicTorus D L` for $C^2$ functions with Hessian bound $M$. -/
theorem norm_sub_le_lipschitz_of_isC2WithHessianBound {D p : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {M : ℝ} {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) (x y : PeriodicTorus D L) :
    ‖u x - u y‖ ≤ ((1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M) * dist x y := by
  rcases exists_torusQuot_lift D L x with ⟨x0, hx0⟩
  let z : Fin D → ℝ := fun i ↦ (AddCircle.equivIco (L i) (-L i / 2) ((y - x) i) : ℝ)
  have hz_abs : ∀ i : Fin D, |z i| ≤ L i / 2 := fun i ↦ by
    have hmem := (AddCircle.equivIco (L i) (-L i / 2) ((y - x) i)).2
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hz_quot : torusQuot D L (WithLp.toLp 2 z) = y - x := by
    ext i
    simp [z, torusQuot_apply, AddCircle.coe_equivIco]
  have hy_quot : torusQuot D L (x0 + WithLp.toLp 2 z) = y := by
    rw [torusQuot_add, hx0, hz_quot, add_sub_cancel]
  have hz_norm : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin D))‖ = dist x y := by
    rw [← dist_zero_torusQuot_eq_norm D L z hz_abs, hz_quot, dist_zero_left,
      dist_eq_norm, norm_sub_rev]
  have hdiff : ∀ w : EuclideanSpace ℝ (Fin D),
      DifferentiableAt ℝ (u ∘ torusQuot D L) w :=
    fun w ↦ ((isC2WithHessianBound_def D p L M u).mp hu).1.differentiable
      (by norm_num) |>.differentiableAt
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := u ∘ torusQuot D L) (s := Set.univ)
    (C := (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M)
    (fun w _ ↦ hdiff w)
    (fun w _ ↦ norm_fderiv_le_of_isC2WithHessianBound hu hM w)
    convex_univ (Set.mem_univ x0) (Set.mem_univ (x0 + WithLp.toLp 2 z))
  simp only [Function.comp_apply, hx0, hy_quot, add_sub_cancel_left] at hmvt
  rwa [norm_sub_rev, hz_norm] at hmvt

/-- Uniform oscillation bound on `PeriodicTorus D L` for $C^2$ functions with Hessian bound $M$. -/
theorem norm_sub_le_osc_of_isC2WithHessianBound {D p : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {M : ℝ} {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) (x y : PeriodicTorus D L) :
    ‖u x - u y‖ ≤ ((∑ i : Fin D, L i ^ 2) / 4) * M := by
  have hdist : dist x y ≤ (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin D, ‖(x - y) i‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ i : Fin D, L i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hLi : 0 < L i := Fact.out
      have hle : ‖(x - y) i‖ ≤ L i / 2 := by
        simpa [abs_of_pos hLi] using
          AddCircle.norm_le_half_period (p := L i) (x := (x - y) i) hLi.ne'
      have hsq : ‖(x - y) i‖ ^ 2 ≤ (L i / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith
    calc
      Real.sqrt (∑ i : Fin D, ‖(x - y) i‖ ^ 2)
          ≤ Real.sqrt ((1 / 4 : ℝ) * ∑ i : Fin D, L i ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (1 / 4 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) :=
        Real.sqrt_mul (by norm_num) _
      _ = (1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) := by
        have hhalf : Real.sqrt (1 / 4 : ℝ) = (1 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hhalf]
  calc
    ‖u x - u y‖
        ≤ ((1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M) * dist x y :=
      norm_sub_le_lipschitz_of_isC2WithHessianBound hu hM x y
    _ ≤ ((1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M) *
          ((1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2)) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = (1 / 4 : ℝ) * (Real.sqrt (∑ i : Fin D, L i ^ 2)) ^ 2 * M := by ring
    _ = ((∑ i : Fin D, L i ^ 2) / 4) * M := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      ring

/-! ### Equation (6): continuous kernel-smoothing bias bound -/

private theorem continuous_of_isC2WithHessianBound {D p : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] {M : ℝ} {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) :
    Continuous u := by
  let K : NNReal := ⟨(1 / 2 : ℝ) * Real.sqrt (∑ i : Fin D, L i ^ 2) * M, by positivity⟩
  have hlip : LipschitzWith K u := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm]
    exact norm_sub_le_lipschitz_of_isC2WithHessianBound hu hM x y
  exact hlip.continuous

private theorem intervalIntegral_odd_gaussian (a ℓ : ℝ) :
    ∫ t in (-a)..a, t * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a)
    (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)))
  simp only [neg_neg, neg_sq, neg_mul, intervalIntegral.integral_neg] at h
  linarith

private theorem integral_torusBox_linear_gaussian_eq_zero {D p : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] (ℓ : ℝ)
    (A : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    ∫ z in torusBox D L,
      gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) • A (WithLp.toLp 2 z) = 0 := by
  have hcongr : ∫ z in torusBox D L,
      gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) • A (WithLp.toLp 2 z) =
      ∫ z in torusBox D L,
        ∑ k : Fin D,
          ((∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * z k) •
            A (EuclideanSpace.single k (1 : ℝ)) := by
    refine setIntegral_congr_fun (measurableSet_torusBox D L) fun z hz ↦ ?_
    have hz_abs : ∀ i : Fin D, |z i| ≤ L i / 2 := fun i ↦ by
      have hi := (mem_torusBox_iff.mp hz) i
      exact abs_le.mpr ⟨by linarith [hi.1], hi.2.le⟩
    rw [gaussianKernel_zero_torusQuot D L ℓ z hz_abs]
    conv_lhs => rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 z)]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_smul]
  rw [hcongr]
  have hcompact_box : IsCompact (Set.univ.pi fun i : Fin D ↦ Set.Icc (-L i / 2) (L i / 2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub_box : torusBox D L ⊆ Set.univ.pi fun i : Fin D ↦ Set.Icc (-L i / 2) (L i / 2) := by
    intro z hz
    rw [Set.mem_univ_pi]
    intro i
    have hi := (mem_torusBox_iff.mp hz) i
    exact ⟨hi.1, hi.2.le⟩
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_smul_const]
    have hzero : ∫ z in torusBox D L,
        (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * z k = 0 := by
      have hfac : ∀ z : Fin D → ℝ,
          (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * z k =
            ∏ i : Fin D, if i = k then z i * Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))
              else Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) := fun z ↦ by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [ite_true]
        have heq : ∏ i ∈ Finset.univ.erase k,
            (if i = k then z i * Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))
              else Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) =
            ∏ i ∈ Finset.univ.erase k, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [Finset.ne_of_mem_erase hi]
        rw [heq]
        ring
      simp_rw [hfac]
      rw [volume_restrict_torusBox,
        MeasureTheory.integral_fintype_prod_eq_prod (f := fun i t ↦
          if i = k then t * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))
          else Real.exp (-t ^ 2 / (2 * ℓ ^ 2)))]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [ite_true]
      have hle : -L k / 2 ≤ L k / 2 := by
        have hLk : 0 < L k := Fact.out
        linarith
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        show -L k / 2 = -(L k / 2) by ring, intervalIntegral_odd_gaussian]
    rw [hzero, zero_smul]
  · intro k _
    have hcont : Continuous (fun z : Fin D → ℝ ↦
        ((∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * z k) •
          A (EuclideanSpace.single k (1 : ℝ))) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact hcompact_box).mono_set hsub_box

private theorem integral_torusBox_sq_gaussian_le {D : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (k : Fin D) :
    ∫ z in torusBox D L,
        (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2 ≤
      ℓ ^ 2 * kernelIntegral D L ℓ 0 := by
  have hfac : ∀ z : Fin D → ℝ,
      (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2 =
        ∏ i : Fin D, if i = k then (z i) ^ 2 * Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))
          else Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) := fun z ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [ite_true]
    have heq : ∏ i ∈ Finset.univ.erase k,
        (if i = k then (z i) ^ 2 * Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))
          else Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) =
        ∏ i ∈ Finset.univ.erase k, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [heq]
    ring
  simp_rw [hfac]
  rw [volume_restrict_torusBox,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun i t ↦
      if i = k then t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))
      else Real.exp (-t ^ 2 / (2 * ℓ ^ 2))),
    kernelIntegral_zero_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [ite_true]
  have heq : ∏ i ∈ Finset.univ.erase k,
      (∫ t in Set.Ico (-L i / 2) (L i / 2),
        if i = k then t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2))
        else Real.exp (-t ^ 2 / (2 * ℓ ^ 2))) =
      ∏ i ∈ Finset.univ.erase k,
        ∫ t in (-L i / 2)..(L i / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    simp only [hne, ite_false]
    have hle : -L i / 2 ≤ L i / 2 := by
      have hLi : 0 < L i := Fact.out
      linarith
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  rw [heq, ← mul_assoc]
  have hLk : 0 < L k := Fact.out
  have hle_k : -L k / 2 ≤ L k / 2 := by linarith
  have hk_eq : ∫ t in Set.Ico (-L k / 2) (L k / 2), t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) =
      ∫ t in (-L k / 2)..(L k / 2), t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_k]
  rw [hk_eq]
  have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase k,
      ∫ t in (-L i / 2)..(L i / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    have hLi : 0 < L i := Fact.out
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hk_bound : ∫ t in (-L k / 2)..(L k / 2), t ^ 2 * Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) ≤
      ℓ ^ 2 * ∫ t in (-L k / 2)..(L k / 2), Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := by
    have hneg : -L k / 2 = -(L k / 2) := by ring
    rw [hneg]
    exact intervalIntegral_sq_mul_gaussian_le (by positivity) hℓ
  exact mul_le_mul_of_nonneg_right hk_bound hrest_nn

/-- **Equation (6) (`eq:bias-bound`)**: pointwise kernel-smoothing bias bound
$\|\bar{u}_\ell(x) - u(x)\| \le \frac{1}{2} D M \ell^2$ for every $x \in \Omega$. -/
theorem smoothing_bias_bound {D p : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)] {M ℓ : ℝ}
    {u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) (hℓ : 0 < ℓ)
    (x : PeriodicTorus D L) :
    ‖continuousSmooth D p L ℓ u x - u x‖ ≤ (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 := by
  have : IsFiniteMeasure (torusVolume D L) := isFiniteMeasure_torusVolume D L
  have hκpos : 0 < kernelIntegral D L ℓ 0 := kernelIntegral_pos D L ℓ 0
  have hκx : kernelIntegral D L ℓ x = kernelIntegral D L ℓ 0 := kernelIntegral_eq_zero D L ℓ x
  have hu_cont : Continuous u := continuous_of_isC2WithHessianBound hu hM
  have hint_u : Integrable (fun y ↦ gaussianKernel ℓ x y • u y) (torusVolume D L) := by
    have hcont : Continuous (fun y ↦ gaussianKernel ℓ x y • u y) :=
      (continuous_gaussianKernel_right ℓ x).smul hu_cont
    exact integrableOn_univ.mp
      (hcont.continuousOn.integrableOn_compact (isCompact_periodicTorus D L))
  have hint_c : Integrable (fun y ↦ gaussianKernel ℓ x y • u x) (torusVolume D L) := by
    have hcont : Continuous (fun y ↦ gaussianKernel ℓ x y • u x) :=
      (continuous_gaussianKernel_right ℓ x).smul continuous_const
    exact integrableOn_univ.mp
      (hcont.continuousOn.integrableOn_compact (isCompact_periodicTorus D L))
  have hux : u x = (kernelIntegral D L ℓ x)⁻¹ •
      ∫ y, gaussianKernel ℓ x y • u x ∂(torusVolume D L) := by
    rw [integral_smul_const, ← kernelIntegral_apply, smul_smul,
      inv_mul_cancel₀ (hκx ▸ hκpos.ne'), one_smul]
  have hdiff_eq : continuousSmooth D p L ℓ u x - u x =
      (kernelIntegral D L ℓ 0)⁻¹ •
        ∫ y, gaussianKernel ℓ x y • (u y - u x) ∂(torusVolume D L) := by
    conv_lhs => rw [continuousSmooth_apply, hux]
    rw [← smul_sub, ← integral_sub hint_u hint_c, hκx]
    congr 2
    ext y
    rw [smul_sub]
  have hshift : ∫ y, gaussianKernel ℓ x y • (u y - u x) ∂(torusVolume D L) =
      ∫ y, gaussianKernel ℓ 0 y • (u (x + y) - u x) ∂(torusVolume D L) := by
    rw [← integral_torusVolume_add_left x (fun y ↦ gaussianKernel ℓ x y • (u y - u x))]
    congr 1
    ext y
    have hdist : dist x (x + y) = dist 0 y := by
      rw [dist_eq_norm, dist_zero_left]
      simp
    simp [gaussianKernel_apply, hdist]
  rcases exists_torusQuot_lift D L x with ⟨x0, hx0⟩
  set A : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    fderiv ℝ (u ∘ torusQuot D L) x0
  have hbox_eq : ∫ y, gaussianKernel ℓ 0 y • (u (x + y) - u x) ∂(torusVolume D L) =
      ∫ z in torusBox D L,
        gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
          (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0)) := by
    rw [integral_torusVolume_eq_box]
    refine setIntegral_congr_fun (measurableSet_torusBox D L) fun z _ ↦ ?_
    rw [← hx0, torusQuot_add]
  have hcompact_box : IsCompact (Set.univ.pi fun i : Fin D ↦ Set.Icc (-L i / 2) (L i / 2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub_box : torusBox D L ⊆ Set.univ.pi fun i : Fin D ↦ Set.Icc (-L i / 2) (L i / 2) := by
    intro z hz
    rw [Set.mem_univ_pi]
    intro i
    have hi := (mem_torusBox_iff.mp hz) i
    exact ⟨hi.1, hi.2.le⟩
  have hint_box1 : IntegrableOn (fun z : Fin D → ℝ ↦
      gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
        (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0))) (torusBox D L) := by
    have hcont : Continuous (fun z : Fin D → ℝ ↦
        gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
          (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0))) := by
      refine ((continuous_gaussianKernel_right ℓ 0).comp
        ((continuous_torusQuot D L).comp (PiLp.continuous_toLp 2 _))).smul ?_
      exact (hu_cont.comp ((continuous_torusQuot D L).comp
        (continuous_const.add (PiLp.continuous_toLp 2 _)))).sub continuous_const
    exact (hcont.continuousOn.integrableOn_compact hcompact_box).mono_set hsub_box
  have hint_box2 : IntegrableOn (fun z : Fin D → ℝ ↦
      gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
        A (WithLp.toLp 2 z)) (torusBox D L) := by
    have hcont : Continuous (fun z : Fin D → ℝ ↦
        gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) • A (WithLp.toLp 2 z)) := by
      refine ((continuous_gaussianKernel_right ℓ 0).comp
        ((continuous_torusQuot D L).comp (PiLp.continuous_toLp 2 _))).smul ?_
      exact A.continuous.comp (PiLp.continuous_toLp 2 _)
    exact (hcont.continuousOn.integrableOn_compact hcompact_box).mono_set hsub_box
  have hsub_lin : ∫ z in torusBox D L,
      gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
        (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0)) =
      ∫ z in torusBox D L,
        gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
          (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0) -
            A (WithLp.toLp 2 z)) := by
    have h := integral_sub hint_box1 hint_box2
    rw [integral_torusBox_linear_gaussian_eq_zero ℓ A, sub_zero] at h
    rw [← h]
    refine setIntegral_congr_fun (measurableSet_torusBox D L) fun z _ ↦ ?_
    simp only [smul_sub]
  have hint_rhs_k : ∀ k : Fin D, IntegrableOn (fun z : Fin D → ℝ ↦
      (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2) (torusBox D L) := by
    intro k
    have hcont : Continuous (fun z : Fin D → ℝ ↦
        (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact hcompact_box).mono_set hsub_box
  have hint_rhs : IntegrableOn (fun z : Fin D → ℝ ↦
      (1 / 2 : ℝ) * M *
        ∑ k : Fin D, (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2)
      (torusBox D L) := by
    have hcont : Continuous (fun z : Fin D → ℝ ↦
        (1 / 2 : ℝ) * M *
          ∑ k : Fin D, (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact hcompact_box).mono_set hsub_box
  have hnorm_int :
      ‖∫ z in torusBox D L,
          gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
            (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0) -
              A (WithLp.toLp 2 z))‖ ≤
        (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 * kernelIntegral D L ℓ 0 := by
    calc
      ‖∫ z in torusBox D L,
          gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
            (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0) -
              A (WithLp.toLp 2 z))‖
          ≤ ∫ z in torusBox D L,
              ‖gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
                (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0) -
                  A (WithLp.toLp 2 z))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z in torusBox D L,
            (1 / 2 : ℝ) * M *
              ∑ k : Fin D, (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2 := by
        refine setIntegral_mono_on ?_ hint_rhs (measurableSet_torusBox D L) fun z hz ↦ ?_
        · exact (hint_box1.sub hint_box2).norm.congr
            (Filter.Eventually.of_forall fun z ↦ by simp [smul_sub])
        · have hz_abs : ∀ i : Fin D, |z i| ≤ L i / 2 := fun i ↦ by
            have hi := (mem_torusBox_iff.mp hz) i
            exact abs_le.mpr ⟨by linarith [hi.1], hi.2.le⟩
          rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _),
            gaussianKernel_zero_torusQuot D L ℓ z hz_abs]
          have hrem := torus_taylor_remainder_bound hu hM x0 (WithLp.toLp 2 z)
          have hnorm_sq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin D))‖ ^ 2 =
              ∑ k : Fin D, (z k) ^ 2 := by
            rw [← dist_zero_torusQuot_eq_norm D L z hz_abs, dist_zero_torusQuot_sq D L z hz_abs]
          rw [hnorm_sq] at hrem
          calc
            (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) *
                ‖u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0) -
                  A (WithLp.toLp 2 z)‖
                ≤ (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) *
                    ((1 / 2 : ℝ) * M * ∑ k : Fin D, (z k) ^ 2) :=
              mul_le_mul_of_nonneg_left hrem (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            _ = (1 / 2 : ℝ) * M *
                  ∑ k : Fin D, (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2 := by
              rw [← Finset.mul_sum]
              ring
      _ = (1 / 2 : ℝ) * M *
            ∑ k : Fin D, ∫ z in torusBox D L,
              (∏ i : Fin D, Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2))) * (z k) ^ 2 := by
        rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_rhs_k k]
      _ ≤ (1 / 2 : ℝ) * M * ∑ _k : Fin D, (ℓ ^ 2 * kernelIntegral D L ℓ 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun k _ ↦ integral_torusBox_sq_gaussian_le hℓ k
      _ = (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 * kernelIntegral D L ℓ 0 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  rw [hdiff_eq, hshift, hbox_eq, hsub_lin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκpos.le)]
  calc
    (kernelIntegral D L ℓ 0)⁻¹ *
        ‖∫ z in torusBox D L,
          gaussianKernel ℓ 0 (torusQuot D L (WithLp.toLp 2 z)) •
            (u (torusQuot D L (x0 + WithLp.toLp 2 z)) - u (torusQuot D L x0) -
              A (WithLp.toLp 2 z))‖
        ≤ (kernelIntegral D L ℓ 0)⁻¹ *
            ((1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 * kernelIntegral D L ℓ 0) :=
      mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hκpos.le)
    _ = (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 := by
      field_simp [hκpos.ne']

/-- **Equation (6) (`eq:bias-bound`, uniform over $\mathcal{K}$)**:
$\sup_{u \in \mathcal{K}} \|\bar{u}_\ell - u\|_\infty \le \frac{1}{2} D M \ell^2$. -/
theorem smoothing_bias_sup_bound {D p : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)] {M ℓ : ℝ}
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u) (hM : 0 ≤ M) (hℓ : 0 < ℓ) :
    sSup ((fun u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p) ↦
      sSup (Set.range fun x ↦ ‖continuousSmooth D p L ℓ u x - u x‖)) '' K) ≤
      (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨u, huK, rfl⟩
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, rfl⟩
  exact smoothing_bias_bound (hK u huK) hM hℓ x

end Papers.arxiv_2609_35531
