module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sharp Gaussian Lipschitz Concentration via Log-Sobolev and Herbst's Argument

Self-contained proof under standard Lean axioms of the sharp Gaussian Lipschitz concentration
inequality on `EuclideanSpace ℝ ι`:

* Direct `n`-dimensional Gaussian Log-Sobolev inequality via `ContinuousLinearMap.rotation`
  interpolation and coordinatewise Gaussian integration by parts
  (`stdGaussian_logSobolev_bounded_contDiff`).
* Herbst's argument (`hasSubgaussianMGF_bounded_contDiff_stdGaussian`): every bounded `C¹`
  function `h : EuclideanSpace ℝ ι → ℝ` with `‖fderiv ℝ h x‖ ≤ K` satisfies
  `HasSubgaussianMGF (fun x ↦ h x - ∫ y, h y ∂(stdGaussian _)) (K²) (stdGaussian _)`.
* Smooth approximation and truncation (`hasSubgaussianMGF_lipschitz_stdGaussian`,
  `stdGaussian_lipschitz_upper_tail`): for every `K`-Lipschitz function
  `f : EuclideanSpace ℝ ι → ℝ` (`K > 0`) and `t ≥ 0`,
  `(stdGaussian (EuclideanSpace ℝ ι)).real {x | ∫ y, f y ∂(stdGaussian _) + t ≤ f x} ≤
    Real.exp (-t² / (2 * K²))`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace

/-! ### Section 1: Coordinatewise Integration by Parts on `stdGaussian (EuclideanSpace ℝ ι)` -/

section GaussianIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev ESp (ι : Type*) := EuclideanSpace ℝ ι

private theorem continuous_affine_ESp {α : Type*} [Finite α] (a : ESp α) (s : ℝ) :
    Continuous (fun v : ESp α ↦ a + s • v) := by
  have := Fintype.ofFinite α
  fun_prop

private theorem continuous_rot_pair_ESp {α : Type*} [Finite α] (c s : ℝ) :
    Continuous (fun p : ESp α × ESp α ↦ c • p.1 + s • p.2) := by
  have := Fintype.ofFinite α
  fun_prop

private theorem continuous_affine_left_ESp {α : Type*} [Finite α] (c : ℝ) (b : ESp α) :
    Continuous (fun x : ESp α ↦ c • x + b) := by
  have := Fintype.ofFinite α
  fun_prop

private theorem continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [DecidableEq ι] in
private theorem measurePreserving_toLp_stdGaussian :
    MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → ESp ι)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (ESp ι)) :=
  ⟨WithLp.measurable_toLp 2 _, ProbabilityTheory.map_pi_eq_stdGaussian⟩

/-- Coordinatewise Gaussian integration by parts on `stdGaussian (EuclideanSpace ℝ ι)`:
for a bounded `C¹` function `f` with bounded derivative,
`∫ v, v.ofLp i * f (a + s • v) ∂(stdGaussian _) =
  s * ∫ v, fderiv ℝ f (a + s • v) (EuclideanSpace.single i 1) ∂(stdGaussian _)`. -/
theorem integral_coord_mul_comp_affine_stdGaussian {f : EuclideanSpace ℝ ι → ℝ} {A B : ℝ}
    (hf : ContDiff ℝ 1 f) (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (a : EuclideanSpace ℝ ι) (s : ℝ) (i : ι) :
    ∫ v, v.ofLp i * f (a + s • v) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      s * ∫ v, fderiv ℝ f (a + s • v) (EuclideanSpace.single i 1)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hmp := measurePreserving_toLp_stdGaussian (ι := ι)
  let F : (ι → ℝ) → ℝ := fun x ↦ x i * f (a + s • WithLp.toLp 2 x)
  let G : (ι → ℝ) → ℝ := fun x ↦
    fderiv ℝ f (a + s • WithLp.toLp 2 x) (EuclideanSpace.single i 1)
  have haff_pi : Continuous (fun x : ι → ℝ ↦ a + s • WithLp.toLp 2 x) :=
    (continuous_affine_ESp a s).comp (PiLp.continuous_toLp 2 _)
  have hFc : Continuous F := (continuous_apply i).mul (hf.continuous.comp haff_pi)
  have hGc : Continuous G :=
    ((hf.continuous_fderiv one_ne_zero).comp haff_pi).clm_apply continuous_const
  have hF_int : Integrable F (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    have hxi : Integrable (fun x : ι → ℝ ↦ |x i|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
      have heval := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
      exact heval.integrable_comp_of_integrable
        (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
    refine (hxi.const_mul A).mono' hFc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |x i| * |f (a + s • WithLp.toLp 2 x)|
        ≤ |x i| * A := mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
      _ = A * |x i| := mul_comm _ _
  have hG_int : Integrable G (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    refine Integrable.of_bound hGc.aestronglyMeasurable B (ae_of_all _ fun x ↦ ?_)
    have hnorm := (fderiv ℝ f (a + s • WithLp.toLp 2 x)).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
    rw [hsingle, mul_one] at hnorm
    exact hnorm.trans (hB _)
  have hLHS : ∫ v, v.ofLp i * f (a + s • v) ∂(stdGaussian (ESp ι)) =
      ∫ x, F x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    have hfc : Continuous (fun v : ESp ι ↦ v.ofLp i * f (a + s • v)) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        (hf.continuous.comp (continuous_affine_ESp a s))
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hfc.aestronglyMeasurable]
  have hRHS : ∫ v, fderiv ℝ f (a + s • v) (EuclideanSpace.single i 1) ∂(stdGaussian (ESp ι)) =
      ∫ x, G x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    have hgc : Continuous (fun v : ESp ι ↦
        fderiv ℝ f (a + s • v) (EuclideanSpace.single i 1)) :=
      ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_affine_ESp a s)).clm_apply continuous_const
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hgc.aestronglyMeasurable]
  rw [hLHS, hRHS]
  have hupd := TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ gaussianReal 0 1) i
  have hF_prod : Integrable (fun q : (ι → ℝ) × ℝ ↦ F (Function.update q.1 i q.2))
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hupd.integrable_comp_of_integrable hF_int
  have hG_prod : Integrable (fun q : (ι → ℝ) × ℝ ↦ G (Function.update q.1 i q.2))
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hupd.integrable_comp_of_integrable hG_int
  have hF_eq : ∫ x, F x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ q, F (Function.update q.1 i q.2)
        ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    conv_lhs => rw [← hupd.map_eq]
    exact integral_map hupd.measurable.aemeasurable (hupd.map_eq.symm ▸ hFc.aestronglyMeasurable)
  have hG_eq : ∫ x, G x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ q, G (Function.update q.1 i q.2)
        ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    conv_lhs => rw [← hupd.map_eq]
    exact integral_map hupd.measurable.aemeasurable (hupd.map_eq.symm ▸ hGc.aestronglyMeasurable)
  rw [hF_eq, integral_prod _ hF_prod, hG_eq, integral_prod _ hG_prod, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- For fixed `x : ι → ℝ`, consider the 1D slice `t ↦ f (base + t • e_i)`.
  let base : ESp ι := a + s • WithLp.toLp 2 (Function.update x i 0)
  let h : ℝ → ℝ := fun t ↦ f (base + t • EuclideanSpace.single i (1 : ℝ))
  have hslice_eq : ∀ y : ℝ, a + s • WithLp.toLp 2 (Function.update x i y) =
      base + (s * y) • EuclideanSpace.single i (1 : ℝ) := by
    intro y
    ext j
    simp only [base, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hF_slice : ∀ y : ℝ, F (Function.update x i y) = y * h (0 + s * y) := by
    intro y
    simp only [F, Function.update_self, h, zero_add, hslice_eq]
  have hh_deriv : ∀ t : ℝ, HasDerivAt h
      (fderiv ℝ f (base + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ ↦ base + u • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add base
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin
  have hh_c1 : ContDiff ℝ 1 h :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hh_A : ∀ t, |h t| ≤ A := fun t ↦ hA _
  have hh_B : ∀ t, |deriv h t| ≤ B := fun t ↦ by
    rw [(hh_deriv t).deriv]
    have h1 := (fderiv ℝ f (base + t • EuclideanSpace.single i (1 : ℝ))).le_opNorm
      (EuclideanSpace.single i (1 : ℝ))
    have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
    rw [hsingle, mul_one] at h1
    exact h1.trans (hB _)
  simp_rw [hF_slice]
  rw [TauCeti.Probability.integral_mul_comp_affine_gaussianReal hh_c1 hh_A hh_B 0 s]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [(hh_deriv (0 + s * y)).deriv, zero_add, ← hslice_eq y]

/-- Full vector Gaussian integration by parts:
`∫ v, fderiv ℝ g u v * h (a + s • v) ∂(stdGaussian _) =
  s * ∑ i, fderiv ℝ g u (e_i) * ∫ v, fderiv ℝ h (a + s • v) (e_i) ∂(stdGaussian _)`. -/
theorem integral_fderiv_mul_comp_affine_stdGaussian {f : EuclideanSpace ℝ ι → ℝ} {A B : ℝ}
    (hf : ContDiff ℝ 1 f) (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (L : StrongDual ℝ (EuclideanSpace ℝ ι)) (a : EuclideanSpace ℝ ι) (s : ℝ) :
    ∫ v, L v * f (a + s • v) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      s * ∑ i : ι, L (EuclideanSpace.single i 1) *
        ∫ v, fderiv ℝ f (a + s • v) (EuclideanSpace.single i 1)
          ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hexpand : ∀ v : ESp ι, L v * f (a + s • v) =
      ∑ i : ι, L (EuclideanSpace.single i 1) * (v.ofLp i * f (a + s • v)) := by
    intro v
    have hv : v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => arg 1; rw [hv, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  simp_rw [hexpand]
  have hint_term : ∀ i : ι, Integrable (fun v : ESp ι ↦
      L (EuclideanSpace.single i 1) * (v.ofLp i * f (a + s • v))) (stdGaussian (ESp ι)) := by
    intro i
    refine Integrable.const_mul ?_ _
    have hc : Continuous (fun v : ESp ι ↦ v.ofLp i * f (a + s • v)) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        (hf.continuous.comp (continuous_affine_ESp a s))
    have hnorm : Integrable (fun v : ESp ι ↦ ‖v‖) (stdGaussian (ESp ι)) :=
      (IsGaussian.integrable_id (μ := stdGaussian (ESp ι))).norm
    refine (hnorm.const_mul A).mono' hc.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hvi : |v.ofLp i| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    calc |v.ofLp i| * |f (a + s • v)|
        ≤ ‖v‖ * A := mul_le_mul hvi (hA _) (abs_nonneg _) (norm_nonneg _)
      _ = A * ‖v‖ := mul_comm _ _
  rw [integral_finsetSum _ (fun i _ ↦ hint_term i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_coord_mul_comp_affine_stdGaussian hf hA hB a s i]
  ring

end GaussianIBP

/-! ### Section 2: Direct `n`-Dimensional Gaussian Log-Sobolev Inequality -/

section GaussianLogSobolev

variable {ι : Type*} [Fintype ι]

private theorem norm_fderiv_sq_eq_sum_single [DecidableEq ι] {f : ESp ι → ℝ} (x : ESp ι) :
    ‖fderiv ℝ f x‖ ^ 2 = ∑ i : ι, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 := by
  let L := fderiv ℝ f x
  let w : ESp ι := WithLp.toLp 2 fun i ↦ L (EuclideanSpace.single i 1)
  have hLw : ∀ v : ESp ι, L v = ⟪w, v⟫ := by
    intro v
    have hv : v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, map_smul, smul_eq_mul]
  have hL_eq : L = innerSL ℝ w := ContinuousLinearMap.ext hLw
  conv_lhs => rw [show fderiv ℝ f x = L from rfl, hL_eq]
  rw [innerSL_apply_norm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [w, Real.norm_eq_abs, sq_abs]
  rfl

private theorem hasFDerivAt_rot_avg {g : ESp ι → ℝ} {M B : ℝ}
    (hg : ContDiff ℝ 1 g) (hM : ∀ x, |g x| ≤ M) (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B)
    (θ : ℝ) (x : ESp ι) :
    HasFDerivAt (fun z : ESp ι ↦ ∫ y, g (cos θ • z + sin θ • y) ∂(stdGaussian (ESp ι)))
      (cos θ • ∫ y, fderiv ℝ g (cos θ • x + sin θ • y) ∂(stdGaussian (ESp ι))) x := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := stdGaussian (ESp ι))
    (F := fun (z : ESp ι) (y : ESp ι) ↦ g (cos θ • z + sin θ • y))
    (F' := fun (z : ESp ι) (y : ESp ι) ↦ cos θ • fderiv ℝ g (cos θ • z + sin θ • y))
    (x₀ := x) (bound := fun _ ↦ B) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun z ↦
      (hg.continuous.comp (continuous_affine_ESp (cos θ • z) (sin θ))).aestronglyMeasurable)
    (Integrable.of_bound
      (hg.continuous.comp (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable
      M (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hM _))
    ((((hg.continuous_fderiv one_ne_zero).comp
      (continuous_affine_ESp (cos θ • x) (sin θ))).const_smul (cos θ)).aestronglyMeasurable)
    (ae_of_all _ fun y z _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      calc |cos θ| * ‖fderiv ℝ g (cos θ • z + sin θ • y)‖
          ≤ 1 * B := mul_le_mul (abs_cos_le_one θ) (hB _) (norm_nonneg _) zero_le_one
        _ = B := one_mul B)
    (integrable_const B)
    (ae_of_all _ fun y z _ ↦ by
      have hlin : HasFDerivAt (fun u : ESp ι ↦ cos θ • u + sin θ • y)
          (cos θ • ContinuousLinearMap.id ℝ (ESp ι)) z := by
        simpa using ((hasFDerivAt_id z).const_smul (cos θ)).add_const (sin θ • y)
      have hcomp := (hg.differentiable one_ne_zero _).hasFDerivAt.comp z hlin
      simpa [Function.comp_def, ContinuousLinearMap.comp_smul] using hcomp)
  simpa [integral_smul] using h

/-- **Gaussian Log-Sobolev Inequality on `EuclideanSpace ℝ ι`** (for bounded positive `C¹`
functions with bounded gradient):
`∫ g x * log (g x) ∂μ - (∫ g ∂μ) * log (∫ g ∂μ) ≤ (1 / 2) * ∫ ‖fderiv ℝ g x‖² / g x ∂μ`. -/
theorem stdGaussian_logSobolev_bounded_contDiff {g : EuclideanSpace ℝ ι → ℝ} {m M B : ℝ}
    (hg : ContDiff ℝ 1 g) (hm_pos : 0 < m)
    (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) :
    ∫ x, g x * Real.log (g x) ∂(stdGaussian (EuclideanSpace ℝ ι)) -
        (∫ x, g x ∂(stdGaussian (EuclideanSpace ℝ ι))) *
          Real.log (∫ x, g x ∂(stdGaussian (EuclideanSpace ℝ ι))) ≤
      (1 / 2) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  let μ := stdGaussian (ESp ι)
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (le_trans (hm 0) (hM 0))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hg_abs : ∀ x, |g x| ≤ M := fun x ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hm_pos (hm x))]; exact hM x
  let G : ℝ → ESp ι → ℝ := fun θ x ↦ ∫ y, g (cos θ • x + sin θ • y) ∂μ
  let ψ : ℝ → ℝ := fun θ ↦ ∫ x, G θ x * Real.log (G θ x) ∂μ
  have hG_lb : ∀ θ x, m ≤ G θ x := fun θ x ↦ by
    have hint : Integrable (fun y : ESp ι ↦ g (cos θ • x + sin θ • y)) μ :=
      Integrable.of_bound
        (hg.continuous.comp (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable
        M (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hg_abs _)
    have h1 := integral_mono (integrable_const m) hint fun y ↦ hm _
    simpa [G] using h1
  have hG_ub : ∀ θ x, G θ x ≤ M := fun θ x ↦ by
    have hint : Integrable (fun y : ESp ι ↦ g (cos θ • x + sin θ • y)) μ :=
      Integrable.of_bound
        (hg.continuous.comp (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable
        M (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hg_abs _)
    have h1 := integral_mono hint (integrable_const M) fun y ↦ hM _
    simpa [G] using h1
  have hG_pos : ∀ θ x, 0 < G θ x := fun θ x ↦ lt_of_lt_of_le hm_pos (hG_lb θ x)
  have hG_c1_x : ∀ θ, ContDiff ℝ 1 (G θ) := fun θ ↦ by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_rot_avg hg hg_abs hB θ x).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ (G θ) =
      fun x ↦ cos θ • ∫ y, fderiv ℝ g (cos θ • x + sin θ • y) ∂μ := by
      ext x v; exact congrArg (fun L : StrongDual ℝ (ESp ι) ↦ L v)
        (hasFDerivAt_rot_avg hg hg_abs hB θ x).fderiv
    rw [hfderiv_eq]
    refine Continuous.const_smul ?_ (cos θ)
    refine continuous_of_dominated
      (fun x ↦ ((hg.continuous_fderiv one_ne_zero).comp
        (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ hB _)
      (integrable_const B)
      (ae_of_all _ fun y ↦ (hg.continuous_fderiv one_ne_zero).comp
        (continuous_affine_left_ESp (cos θ) (sin θ • y)))
  have hG_fderiv : ∀ θ x, fderiv ℝ (G θ) x =
      cos θ • ∫ y, fderiv ℝ g (cos θ • x + sin θ • y) ∂μ :=
    fun θ x ↦ (hasFDerivAt_rot_avg hg hg_abs hB θ x).fderiv
  have hG_fderiv_bound : ∀ θ x, ‖fderiv ℝ (G θ) x‖ ≤ B := fun θ x ↦ by
    rw [hG_fderiv, norm_smul, Real.norm_eq_abs]
    have hint_le : ‖∫ y, fderiv ℝ g (cos θ • x + sin θ • y) ∂μ‖ ≤ B := by
      have hle := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun y : ESp ι ↦ fderiv ℝ g (cos θ • x + sin θ • y)) (C := B)
        (ae_of_all _ fun y ↦ hB (cos θ • x + sin θ • y))
      simpa [probReal_univ] using hle
    calc |cos θ| * ‖∫ y, fderiv ℝ g (cos θ • x + sin θ • y) ∂μ‖
        ≤ 1 * B := mul_le_mul (abs_cos_le_one θ) hint_le (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  -- Derivative of `θ ↦ G θ x` for fixed `x`:
  have hG_deriv_θ : ∀ (θ : ℝ) (x : ESp ι),
      HasDerivAt (fun t ↦ G t x)
        (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) θ := by
    intro θ x
    have hnorm_int : Integrable (fun y : ESp ι ↦ B * (‖x‖ + ‖y‖)) μ :=
      ((integrable_const ‖x‖).add (IsGaussian.integrable_id (μ := μ)).norm).const_mul B
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t (y : ESp ι) ↦ g (cos t • x + sin t • y))
      (F' := fun t (y : ESp ι) ↦ fderiv ℝ g (cos t • x + sin t • y) (-sin t • x + cos t • y))
      (x₀ := θ) (bound := fun y ↦ B * (‖x‖ + ‖y‖)) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦
        (hg.continuous.comp (continuous_affine_ESp (cos t • x) (sin t))).aestronglyMeasurable)
      (Integrable.of_bound
        (hg.continuous.comp (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable
        M (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hg_abs _))
      ((((hg.continuous_fderiv one_ne_zero).comp
        (continuous_affine_ESp (cos θ • x) (sin θ))).clm_apply
        (continuous_affine_ESp (-sin θ • x) (cos θ))).aestronglyMeasurable)
      (ae_of_all _ fun y t _ ↦ by
        have hv : ‖-sin t • x + cos t • y‖ ≤ ‖x‖ + ‖y‖ := by
          calc ‖-sin t • x + cos t • y‖
              ≤ ‖-sin t • x‖ + ‖cos t • y‖ := norm_add_le _ _
            _ = |sin t| * ‖x‖ + |cos t| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_neg]
            _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := add_le_add
                (mul_le_mul_of_nonneg_right (abs_sin_le_one t) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (abs_cos_le_one t) (norm_nonneg _))
            _ = ‖x‖ + ‖y‖ := by ring
        calc ‖fderiv ℝ g (cos t • x + sin t • y) (-sin t • x + cos t • y)‖
            ≤ ‖fderiv ℝ g (cos t • x + sin t • y)‖ * ‖-sin t • x + cos t • y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ B * (‖x‖ + ‖y‖) := mul_le_mul (hB _) hv (norm_nonneg _) hB0)
      hnorm_int
      (ae_of_all _ fun y t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ cos s • x + sin s • y)
            (-sin t • x + cos t • y) t :=
          ((hasDerivAt_cos t).smul_const x).add ((hasDerivAt_sin t).smul_const y)
        exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin)
    exact h.2
  -- Uniform log bound `|log u + 1| ≤ L_log` on `[m, M]`:
  set L_log : ℝ := max |Real.log m| |Real.log M| + 1
  have hL_log_nn : 0 ≤ L_log := by positivity
  have hlog_bound : ∀ θ x, |Real.log (G θ x) + 1| ≤ L_log := fun θ x ↦ by
    have h1 : Real.log m ≤ Real.log (G θ x) := Real.log_le_log hm_pos (hG_lb θ x)
    have h2 : Real.log (G θ x) ≤ Real.log M := Real.log_le_log (hG_pos θ x) (hG_ub θ x)
    have habs : |Real.log (G θ x)| ≤ max |Real.log m| |Real.log M| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|]
      · linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]
    calc |Real.log (G θ x) + 1| ≤ |Real.log (G θ x)| + |1| := abs_add_le _ _
      _ ≤ max |Real.log m| |Real.log M| + 1 := by simpa using habs
  -- Derivative of `ψ`:
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ
      (∫ x, (Real.log (G θ x) + 1) *
        (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) ∂μ) θ := by
    intro θ
    set E_norm : ℝ := ∫ y : ESp ι, ‖y‖ ∂μ
    have hE_norm_nn : 0 ≤ E_norm := integral_nonneg fun _ ↦ norm_nonneg _
    have hdom_int : Integrable (fun x : ESp ι ↦ L_log * (B * (‖x‖ + E_norm))) μ :=
      (((IsGaussian.integrable_id (μ :=
        μ)).norm.add (integrable_const E_norm)).const_mul B).const_mul
        L_log
    have hG_cont_both : ∀ t, Continuous (G t) := fun t ↦ (hG_c1_x t).continuous
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t (x : ESp ι) ↦ G t x * Real.log (G t x))
      (F' := fun t (x : ESp ι) ↦ (Real.log (G t x) + 1) *
        (∫ y, fderiv ℝ g (cos t • x + sin t • y) (-sin t • x + cos t • y) ∂μ))
      (x₀ := θ) (bound := fun x ↦ L_log * (B * (‖x‖ + E_norm))) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦
        ((hG_cont_both t).mul ((hG_cont_both t).log fun x ↦ (hG_pos t x).ne')).aestronglyMeasurable)
      (Integrable.of_bound
        ((hG_cont_both θ).mul ((hG_cont_both θ).log fun x ↦ (hG_pos θ x).ne')).aestronglyMeasurable
        (M * L_log) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hG_pos θ x)]
          have hl : |Real.log (G θ x)| ≤ L_log := by
            have := hlog_bound θ x
            have h1 : Real.log m ≤ Real.log (G θ x) := Real.log_le_log hm_pos (hG_lb θ x)
            have h2 : Real.log (G θ x) ≤ Real.log M := Real.log_le_log (hG_pos θ x) (hG_ub θ x)
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|],
              by linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩
          exact mul_le_mul (hG_ub θ x) hl (abs_nonneg _) hM_pos.le))
      (by
        have hc1 : Continuous (fun x : ESp ι ↦ Real.log (G θ x) + 1) :=
          ((hG_cont_both θ).log fun x ↦ (hG_pos θ x).ne').add continuous_const
        have hF_cont : Continuous (fun p : ESp ι × ESp ι ↦
            fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)) :=
          ((hg.continuous_fderiv one_ne_zero).comp
            (continuous_rot_pair_ESp (cos θ) (sin θ))).clm_apply
            (continuous_rot_pair_ESp (-sin θ) (cos θ))
        have hm2 : StronglyMeasurable (fun x : ESp ι ↦
            ∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) :=
          hF_cont.stronglyMeasurable.integral_prod_right'
        exact (hc1.stronglyMeasurable.mul hm2).aestronglyMeasurable)
      (ae_of_all _ fun x t _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hint_le : |∫ y, fderiv ℝ g (cos t • x + sin t • y) (-sin t • x + cos t • y) ∂μ| ≤
            B * (‖x‖ + E_norm) := by
          have hnorm_id : Integrable (fun y : ESp ι ↦ ‖y‖) μ :=
            (IsGaussian.integrable_id (μ := μ)).norm
          have h1 : ‖∫ y, fderiv ℝ g (cos t • x + sin t • y) (-sin t • x + cos t • y) ∂μ‖ ≤
              ∫ y, B * (‖x‖ + ‖y‖) ∂μ := by
            refine norm_integral_le_of_norm_le
              (((integrable_const ‖x‖).add hnorm_id).const_mul B)
              (ae_of_all _ fun y ↦ ?_)
            have hv : ‖-sin t • x + cos t • y‖ ≤ ‖x‖ + ‖y‖ := by
              calc ‖-sin t • x + cos t • y‖
                  ≤ ‖-sin t • x‖ + ‖cos t • y‖ := norm_add_le _ _
                _ = |sin t| * ‖x‖ + |cos t| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
                    Real.norm_eq_abs, abs_neg]
                _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := add_le_add
                    (mul_le_mul_of_nonneg_right (abs_sin_le_one t) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (abs_cos_le_one t) (norm_nonneg _))
                _ = ‖x‖ + ‖y‖ := by ring
            calc ‖fderiv ℝ g (cos t • x + sin t • y) (-sin t • x + cos t • y)‖
                ≤ ‖fderiv ℝ g (cos t • x + sin t • y)‖ * ‖-sin t • x + cos t • y‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ B * (‖x‖ + ‖y‖) := mul_le_mul (hB _) hv (norm_nonneg _) hB0
          have h2 : ∫ y, B * (‖x‖ + ‖y‖) ∂μ = B * (‖x‖ + E_norm) := by
            rw [integral_const_mul, integral_add (integrable_const _) hnorm_id,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
          simpa only [Real.norm_eq_abs, h2] using h1
        exact mul_le_mul (hlog_bound t x) hint_le (abs_nonneg _) hL_log_nn)
      hdom_int
      (ae_of_all _ fun x t _ ↦ by
        have hG' := hG_deriv_θ t x
        have hmul := hG'.mul (hG'.log (hG_pos t x).ne')
        refine hmul.congr_deriv ?_
        have hne := (hG_pos t x).ne'
        field_simp [hne])
    exact h.2
  -- Now evaluate `ψ'(θ)` via rotation invariance + coordinatewise IBP + Cauchy--Schwarz!
  set I_dir : ℝ := ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ
  have hψ_deriv_le : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
      -(sin θ * cos θ * I_dir) ≤
        ∫ x, (Real.log (G θ x) + 1) *
          (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) ∂μ := by
    intro θ hθ
    have hsin_nn : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    -- Rewrite the double integral using Fubini and `map_rotation_eq_self`!
    let K : ESp ι × ESp ι → ℝ := fun p ↦
      (Real.log (G θ p.1) + 1) *
        fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)
    have hKc : Continuous K :=
      ((((hG_c1_x θ).continuous.log fun x ↦ (hG_pos θ x).ne').add continuous_const).comp
        continuous_fst).mul
        (((hg.continuous_fderiv one_ne_zero).comp
          (continuous_rot_pair_ESp (cos θ) (sin θ))).clm_apply
          (continuous_rot_pair_ESp (-sin θ) (cos θ)))
    have hK_int : Integrable K (μ.prod μ) := by
      have hdom : Integrable (fun p : ESp ι × ESp ι ↦ L_log * B * (‖p.1‖ + ‖p.2‖)) (μ.prod μ) :=
        (((IsGaussian.integrable_id (μ := μ)).norm.comp_fst μ).add
          ((IsGaussian.integrable_id (μ := μ)).norm.comp_snd μ)).const_mul (L_log * B)
      refine hdom.mono' hKc.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hv : ‖-sin θ • p.1 + cos θ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        calc ‖-sin θ • p.1 + cos θ • p.2‖
            ≤ ‖-sin θ • p.1‖ + ‖cos θ • p.2‖ := norm_add_le _ _
          _ = |sin θ| * ‖p.1‖ + |cos θ| * ‖p.2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_neg]
          _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := add_le_add
              (mul_le_mul_of_nonneg_right (abs_sin_le_one θ) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (abs_cos_le_one θ) (norm_nonneg _))
          _ = ‖p.1‖ + ‖p.2‖ := by ring
      calc |Real.log (G θ p.1) + 1| * |fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 +
        cos θ • p.2)|
          ≤ L_log * (B * (‖p.1‖ + ‖p.2‖)) := mul_le_mul (hlog_bound θ p.1)
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB _) hv (norm_nonneg _) hB0))
              (abs_nonneg _) hL_log_nn
        _ = L_log * B * (‖p.1‖ + ‖p.2‖) := by ring
    have hstep1 : ∫ x, (Real.log (G θ x) + 1) *
        (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) ∂μ =
        ∫ p, K p ∂(μ.prod μ) := by
      rw [integral_prod K hK_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact (integral_const_mul _ _).symm
    -- Apply rotation `rotation (-θ)` on `μ.prod μ`:
    have hrot_neg : (μ.prod μ).map (ContinuousLinearMap.rotation (-θ)) = μ.prod μ :=
      IsGaussian.map_rotation_eq_self (integral_id_stdGaussian) (-θ)
    have hrot_pos : (μ.prod μ).map (ContinuousLinearMap.rotation θ) = μ.prod μ :=
      IsGaussian.map_rotation_eq_self (integral_id_stdGaussian) θ
    have hK_rot : ∀ q : ESp ι × ESp ι,
        K (ContinuousLinearMap.rotation (-θ) q) =
          fderiv ℝ g q.1 q.2 * (Real.log (G θ (cos θ • q.1 + (-sin θ) • q.2)) + 1) := by
      intro q
      simp only [K, ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, neg_neg]
      have hc1 : cos θ • (cos θ • q.1 + -sin θ • q.2) + sin θ • (sin θ • q.1 + cos θ • q.2) =
        q.1 := by
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination q.1.ofLp j * Real.cos_sq_add_sin_sq θ
      have hc2 : -sin θ • (cos θ • q.1 + -sin θ • q.2) + cos θ • (sin θ • q.1 + cos θ • q.2) =
        q.2 := by
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination q.2.ofLp j * Real.cos_sq_add_sin_sq θ
      rw [hc1, hc2, mul_comm]
    have hstep2 : ∫ p, K p ∂(μ.prod μ) =
        ∫ u, ∫ v, fderiv ℝ g u v * (Real.log (G θ (cos θ • u + (-sin θ) • v)) + 1) ∂μ ∂μ := by
      have h1 : ∫ p, K p ∂(μ.prod μ) =
        ∫ q, K (ContinuousLinearMap.rotation (-θ) q) ∂(μ.prod μ) := by
        conv_lhs => rw [← hrot_neg]
        exact integral_map (ContinuousLinearMap.rotation (-θ)).continuous.measurable.aemeasurable
          (hrot_neg.symm ▸ hKc.aestronglyMeasurable)
      rw [h1]
      have hK_rot_int :
          Integrable (fun q ↦ K (ContinuousLinearMap.rotation (-θ) q)) (μ.prod μ) :=
        (hrot_neg ▸ hK_int).comp_measurable
          (ContinuousLinearMap.rotation (-θ)).continuous.measurable
      rw [integral_prod _ hK_rot_int]
      simp_rw [hK_rot]
    -- Apply vector Gaussian IBP in `v` for each fixed `u`:
    let hlogG : ESp ι → ℝ := fun z ↦ Real.log (G θ z) + 1
    have hhlogG_c1 : ContDiff ℝ 1 hlogG :=
      ((hG_c1_x θ).log (fun z ↦ (hG_pos θ z).ne')).add contDiff_const
    have hhlogG_fderiv : ∀ z, fderiv ℝ hlogG z = (G θ z)⁻¹ • fderiv ℝ (G θ) z := by
      intro z
      have h1 : HasFDerivAt (fun w ↦ Real.log (G θ w)) ((G θ z)⁻¹ • fderiv ℝ (G θ) z) z :=
        ((hG_c1_x θ).differentiable one_ne_zero z).hasFDerivAt.log (hG_pos θ z).ne'
      exact (h1.add_const 1).fderiv
    have hhlogG_B : ∀ z, ‖fderiv ℝ hlogG z‖ ≤ m⁻¹ * B := fun z ↦ by
      rw [hhlogG_fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hG_pos θ z)]
      exact mul_le_mul ((inv_le_inv₀ (hG_pos θ z) hm_pos).mpr (hG_lb θ z)) (hG_fderiv_bound θ z)
        (norm_nonneg _) (by positivity)
    have hstep3 : ∀ u : ESp ι,
        ∫ v, fderiv ℝ g u v * hlogG (cos θ • u + (-sin θ) • v) ∂μ =
          -sin θ * ∑ i : ι, fderiv ℝ g u (EuclideanSpace.single i 1) *
            ∫ v, (G θ (cos θ • u + (-sin θ) • v))⁻¹ *
              fderiv ℝ (G θ) (cos θ • u + (-sin θ) • v) (EuclideanSpace.single i 1) ∂μ := by
      intro u
      rw [integral_fderiv_mul_comp_affine_stdGaussian hhlogG_c1 (hlog_bound θ) hhlogG_B
        (fderiv ℝ g u) (cos θ • u) (-sin θ)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [hhlogG_fderiv]; rfl
    -- Rotate BACK by `rotation θ` to obtain `-sin θ * cos θ * ∫ (∑ i, (∫ ∂_i g)^2 / G θ) ∂μ`!
    let M_int : ESp ι × ESp ι → ℝ := fun p ↦
      ∑ i : ι, fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (EuclideanSpace.single i 1) *
        ((G θ p.1)⁻¹ * fderiv ℝ (G θ) p.1 (EuclideanSpace.single i 1))
    have hM_c : Continuous M_int := by
      refine continuous_finset_sum_real _ _ fun i _ ↦ ?_
      have hc1 : Continuous (fun p : ESp ι × ESp ι ↦
          fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (EuclideanSpace.single i 1)) :=
        (((hg.continuous_fderiv one_ne_zero).comp
          (continuous_rot_pair_ESp (cos θ) (sin θ))).clm_apply
          continuous_const)
      have hc2 : Continuous (fun p : ESp ι × ESp ι ↦
          (G θ p.1)⁻¹ * fderiv ℝ (G θ) p.1 (EuclideanSpace.single i 1)) :=
        (((hG_c1_x θ).continuous.comp continuous_fst).inv₀ (fun p ↦ (hG_pos θ p.1).ne')).mul
          ((((hG_c1_x θ).continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
            continuous_const)
      exact hc1.mul hc2
    have hM_int : Integrable M_int (μ.prod μ) := by
      refine Integrable.of_bound hM_c.aestronglyMeasurable
        ((Fintype.card ι : ℝ) * (B * (m⁻¹ * B))) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : ι, |fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (EuclideanSpace.single i 1) *
              ((G θ p.1)⁻¹ * fderiv ℝ (G θ) p.1 (EuclideanSpace.single i 1))|
          ≤ ∑ _i : ι, B * (m⁻¹ * B) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_inv, abs_of_pos (hG_pos θ p.1)]
            have h1 : |fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (EuclideanSpace.single i 1)| ≤ B := by
              have hle := (fderiv ℝ g (cos θ • p.1 + sin θ • p.2)).le_opNorm
                (EuclideanSpace.single i (1 : ℝ))
              have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
              rw [hs, mul_one, Real.norm_eq_abs] at hle
              exact hle.trans (hB _)
            have h2 : |fderiv ℝ (G θ) p.1 (EuclideanSpace.single i 1)| ≤ B := by
              have hle := (fderiv ℝ (G θ) p.1).le_opNorm (EuclideanSpace.single i (1 : ℝ))
              have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
              rw [hs, mul_one, Real.norm_eq_abs] at hle
              exact hle.trans (hG_fderiv_bound θ p.1)
            exact mul_le_mul h1
              (mul_le_mul ((inv_le_inv₀ (hG_pos θ p.1) hm_pos).mpr (hG_lb θ p.1)) h2
                (abs_nonneg _) (inv_nonneg.mpr hm_pos.le))
              (mul_nonneg (inv_nonneg.mpr (hG_pos θ p.1).le) (abs_nonneg _)) hB0
        _ = (Fintype.card ι : ℝ) * (B * (m⁻¹ * B)) := by simp
    have hM_rot : ∀ q : ESp ι × ESp ι,
        M_int (ContinuousLinearMap.rotation (-θ) q) =
          ∑ i : ι, fderiv ℝ g q.1 (EuclideanSpace.single i 1) *
            ((G θ (cos θ • q.1 + (-sin θ) • q.2))⁻¹ *
              fderiv ℝ (G θ) (cos θ • q.1 + (-sin θ) • q.2) (EuclideanSpace.single i 1)) := by
      intro q
      simp only [M_int, ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, neg_neg]
      have hc1 : cos θ • (cos θ • q.1 + -sin θ • q.2) + sin θ • (sin θ • q.1 + cos θ • q.2) =
        q.1 := by
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination q.1.ofLp j * Real.cos_sq_add_sin_sq θ
      rw [hc1]
    have hM_eq_rot : ∫ u, ∫ v, M_int (ContinuousLinearMap.rotation (-θ) (u, v)) ∂μ ∂μ =
        ∫ x, ∫ y, M_int (x, y) ∂μ ∂μ := by
      have hM_rot_int :
          Integrable (fun q ↦ M_int (ContinuousLinearMap.rotation (-θ) q)) (μ.prod μ) :=
        (hrot_neg ▸ hM_int).comp_measurable
          (ContinuousLinearMap.rotation (-θ)).continuous.measurable
      rw [← integral_prod _ hM_rot_int, ← integral_prod M_int hM_int]
      conv_rhs => rw [← hrot_neg]
      exact (integral_map (ContinuousLinearMap.rotation (-θ)).continuous.measurable.aemeasurable
        (hrot_neg.symm ▸ hM_c.aestronglyMeasurable)).symm
    have hderiv_eq : ∫ x, (Real.log (G θ x) + 1) *
        (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) ∂μ =
        -sin θ * ∫ x, ∫ y, M_int (x, y) ∂μ ∂μ := by
      rw [hstep1, hstep2]
      change ∫ u, ∫ v, fderiv ℝ g u v * hlogG (cos θ • u + (-sin θ) • v) ∂μ ∂μ = _
      simp_rw [hstep3, integral_const_mul]
      congr 1
      rw [← hM_eq_rot]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp_rw [hM_rot]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
      · intro i _
        refine Integrable.const_mul ?_ _
        refine Integrable.of_bound
          ((((hG_c1_x θ).continuous.comp
              (continuous_affine_ESp (cos θ • u) (-sin θ))).inv₀
              (fun v ↦ (hG_pos θ _).ne')).mul
            ((((hG_c1_x θ).continuous_fderiv one_ne_zero).comp
              (continuous_affine_ESp (cos θ • u) (-sin θ))).clm_apply
              continuous_const)).aestronglyMeasurable
          (m⁻¹ * B) (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hG_pos θ _)]
        have h2 : |fderiv ℝ (G θ) (cos θ • u + (-sin θ) • v) (EuclideanSpace.single i 1)| ≤ B := by
          have hle := (fderiv ℝ (G θ) (cos θ • u + (-sin θ) • v)).le_opNorm
            (EuclideanSpace.single i (1 : ℝ))
          have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
          rw [hs, mul_one, Real.norm_eq_abs] at hle
          exact hle.trans (hG_fderiv_bound θ _)
        exact mul_le_mul ((inv_le_inv₀ (hG_pos θ _) hm_pos).mpr (hG_lb θ _)) h2
          (abs_nonneg _) (inv_nonneg.mpr hm_pos.le)
    rw [hderiv_eq]
    -- Now bound `∫ x, ∫ y, M_int (x, y) ∂μ ∂μ ≤ cos θ * I_dir` via Cauchy--Schwarz!
    have hM_bound : ∫ x, ∫ y, M_int (x, y) ∂μ ∂μ ≤ cos θ * I_dir := by
      have hinner_bound : ∀ x : ESp ι,
          ∫ y, M_int (x, y) ∂μ ≤
            cos θ * ∫ y, ‖fderiv ℝ g (cos θ • x + sin θ • y)‖ ^ 2 / g (cos θ • x +
              sin θ • y) ∂μ := by
        intro x
        -- Evaluate `∫ y, M_int (x, y) ∂μ` using `hG_fderiv`:
        have hinner_eq : ∫ y, M_int (x, y) ∂μ =
            cos θ * ((G θ x)⁻¹ * ∑ i : ι,
              (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1) ∂μ) ^ 2) := by
          have hint_i : ∀ i : ι, Integrable (fun y : ESp ι ↦
              fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1)) μ := fun i ↦
            Integrable.of_bound
              (((hg.continuous_fderiv one_ne_zero).comp
                (continuous_affine_ESp (cos θ • x) (sin θ))).clm_apply
                continuous_const).aestronglyMeasurable B (ae_of_all _ fun y ↦ by
                have hle := (fderiv ℝ g (cos θ • x + sin θ • y)).le_opNorm
                  (EuclideanSpace.single i (1 : ℝ))
                have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
                rw [hs, mul_one] at hle
                exact hle.trans (hB _))
          have hM_sum : ∫ y, M_int (x, y) ∂μ =
              ∑ i : ι, (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1) ∂μ) *
                ((G θ x)⁻¹ * fderiv ℝ (G θ) x (EuclideanSpace.single i 1)) := by
            simp only [M_int]
            rw [integral_finsetSum]
            · refine Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
            · intro i _; exact (hint_i i).mul_const _
          rw [hM_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfd_i : fderiv ℝ (G θ) x (EuclideanSpace.single i 1) =
              cos θ * ∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1) ∂μ := by
            rw [hG_fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            congr 1
            have hint_L : Integrable (fun y : ESp ι ↦ fderiv ℝ g (cos θ • x + sin θ • y)) μ :=
              Integrable.of_bound
                ((hg.continuous_fderiv one_ne_zero).comp
                  (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable
                B (ae_of_all _ fun y ↦ hB _)
            exact ContinuousLinearMap.integral_apply hint_L (EuclideanSpace.single i 1)
          rw [hfd_i]; ring
        rw [hinner_eq]
        refine mul_le_mul_of_nonneg_left ?_ hcos_nn
        -- By Cauchy--Schwarz for each coordinate `i`:
        -- `(∫ a_i)^2 ≤ (∫ a_i^2 / g) * (∫ g) = (∫ a_i^2 / g) * G θ x`!
        have hcs_i : ∀ i : ι,
            (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1) ∂μ) ^ 2 ≤
              (∫ y, (fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1)) ^ 2 /
                g (cos θ • x + sin θ • y) ∂μ) * G θ x := by
          intro i
          let a : ESp ι → ℝ := fun y ↦
            fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1)
          let b : ESp ι → ℝ := fun y ↦ g (cos θ • x + sin θ • y)
          have ha_int : Integrable a μ :=
            Integrable.of_bound
              (((hg.continuous_fderiv one_ne_zero).comp
                (continuous_affine_ESp (cos θ • x) (sin θ))).clm_apply
                continuous_const).aestronglyMeasurable B (ae_of_all _ fun y ↦ by
                have hle := (fderiv ℝ g (cos θ • x + sin θ • y)).le_opNorm
                  (EuclideanSpace.single i (1 : ℝ))
                have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
                rw [hs, mul_one] at hle
                exact hle.trans (hB _))
          have hb_int : Integrable b μ :=
            Integrable.of_bound
              (hg.continuous.comp
                (continuous_affine_ESp (cos θ • x) (sin θ))).aestronglyMeasurable
              M (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hg_abs _)
          have hq_int : Integrable (fun y ↦ a y ^ 2 / b y) μ :=
            Integrable.of_bound
              (((((hg.continuous_fderiv one_ne_zero).comp
                (continuous_affine_ESp (cos θ • x) (sin θ))).clm_apply
                continuous_const).pow 2).div
                (hg.continuous.comp (continuous_affine_ESp (cos θ • x) (sin θ)))
                (fun y ↦ (lt_of_lt_of_le hm_pos (hm _)).ne')).aestronglyMeasurable
              (B ^ 2 / m) (ae_of_all _ fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
                  (lt_of_lt_of_le hm_pos (hm _)).le)]
                have ha_le : |a y| ≤ B := by
                  have hle := (fderiv ℝ g (cos θ • x + sin θ • y)).le_opNorm
                    (EuclideanSpace.single i (1 : ℝ))
                  have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
                  rw [hs, mul_one, Real.norm_eq_abs] at hle
                  exact hle.trans (hB _)
                have ha2 : a y ^ 2 ≤ B ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha_le 2
                exact div_le_div₀ (sq_nonneg B) ha2 hm_pos (hm _))
          -- Elementary quadratic Cauchy--Schwarz: for all `t : ℝ`,
          -- `0 ≤ ∫ (a y / √(b y) - t * √(b y))^2 = ∫ a^2 / b - 2 t ∫ a + t^2 ∫ b`!
          have hquad : ∀ t : ℝ,
              0 ≤ (∫ y, a y ^ 2 / b y ∂μ) - 2 * t * (∫ y, a y ∂μ) + t ^ 2 * (∫ y, b y ∂μ) := by
            intro t
            have hpw : ∀ y : ESp ι, 0 ≤ a y ^ 2 / b y - 2 * t * a y + t ^ 2 * b y := fun y ↦ by
              have hby : 0 < b y := lt_of_lt_of_le hm_pos (hm _)
              have hsq : 0 ≤ (a y - t * b y) ^ 2 / b y := div_nonneg (sq_nonneg _) hby.le
              have heq : (a y - t * b y) ^ 2 / b y = a y ^ 2 / b y - 2 * t * a y + t ^ 2 * b y := by
                field_simp [hby.ne']; ring
              linarith
            have hsub_int : Integrable (fun y ↦ a y ^ 2 / b y - 2 * t * a y) μ :=
              hq_int.sub (ha_int.const_mul (2 * t))
            have hnn : 0 ≤ ∫ y, (a y ^ 2 / b y - 2 * t * a y + t ^ 2 * b y) ∂μ :=
              integral_nonneg hpw
            rw [integral_add hsub_int (hb_int.const_mul (t ^ 2)),
              integral_sub hq_int (ha_int.const_mul (2 * t)),
              integral_const_mul, integral_const_mul] at hnn
            exact hnn
          have hG_pos' : 0 < ∫ y, b y ∂μ := hG_pos θ x
          have hplug := hquad ((∫ y, a y ∂μ) / (∫ y, b y ∂μ))
          have hne : (∫ y, b y ∂μ) ≠ 0 := hG_pos'.ne'
          have hsimp : (∫ y, a y ^ 2 / b y ∂μ) -
              2 * ((∫ y, a y ∂μ) / (∫ y, b y ∂μ)) * (∫ y, a y ∂μ) +
              ((∫ y, a y ∂μ) / (∫ y, b y ∂μ)) ^ 2 * (∫ y, b y ∂μ) =
              ((∫ y, a y ^ 2 / b y ∂μ) * (∫ y, b y ∂μ) - (∫ y, a y ∂μ) ^ 2) / (∫ y, b y ∂μ) := by
            field_simp [hne]; ring
          rw [hsimp, div_nonneg_iff] at hplug
          rcases hplug with ⟨hnum, _⟩ | ⟨_, hden⟩
          · exact sub_nonneg.mp hnum
          · linarith
        have hsum_cs : ∑ i : ι,
            (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1) ∂μ) ^ 2 ≤
            (∫ y, ‖fderiv ℝ g (cos θ • x + sin θ • y)‖ ^ 2 / g (cos θ • x + sin θ • y) ∂μ) *
              G θ x := by
          calc ∑ i : ι, (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1) ∂μ) ^ 2
              ≤ ∑ i : ι, (∫ y, (fderiv ℝ g (cos θ • x +
                sin θ • y) (EuclideanSpace.single i 1)) ^ 2 /
                  g (cos θ • x + sin θ • y) ∂μ) * G θ x :=
                Finset.sum_le_sum fun i _ ↦ hcs_i i
            _ = (∑ i : ι, ∫ y, (fderiv ℝ g (cos θ • x +
              sin θ • y) (EuclideanSpace.single i 1)) ^ 2 /
                  g (cos θ • x + sin θ • y) ∂μ) * G θ x := (Finset.sum_mul _ _ _).symm
            _ = (∫ y, ‖fderiv ℝ g (cos θ • x + sin θ • y)‖ ^ 2 /
                  g (cos θ • x + sin θ • y) ∂μ) * G θ x := by
                congr 1
                rw [← integral_finsetSum]
                · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                  dsimp only
                  rw [norm_fderiv_sq_eq_sum_single, Finset.sum_div]
                · intro i _
                  refine Integrable.of_bound
                    (((((hg.continuous_fderiv one_ne_zero).comp
                      (continuous_affine_ESp (cos θ • x) (sin θ))).clm_apply
                      continuous_const).pow 2).div
                      (hg.continuous.comp (continuous_affine_ESp (cos θ • x) (sin θ)))
                      (fun y ↦ (lt_of_lt_of_le hm_pos (hm _)).ne')).aestronglyMeasurable
                    (B ^ 2 / m) (ae_of_all _ fun y ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
                        (lt_of_lt_of_le hm_pos (hm _)).le)]
                      have h1 : |fderiv ℝ g (cos θ • x + sin θ • y) (EuclideanSpace.single i 1)| ≤
                        B := by
                        have hle := (fderiv ℝ g (cos θ • x + sin θ • y)).le_opNorm
                          (EuclideanSpace.single i (1 : ℝ))
                        have hs : ‖(EuclideanSpace.single i (1 : ℝ) : ESp ι)‖ = 1 := by simp
                        rw [hs, mul_one, Real.norm_eq_abs] at hle
                        exact hle.trans (hB _)
                      have h2 : (fderiv ℝ g (cos θ • x +
                        sin θ • y) (EuclideanSpace.single i 1)) ^ 2 ≤ B ^ 2 := by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                      exact div_le_div₀ (sq_nonneg B) h2 hm_pos (hm _))
        rw [inv_mul_le_iff₀ (hG_pos θ x), mul_comm]
        exact hsum_cs
      have hdir_prod_int : Integrable (fun p : ESp ι × ESp ι ↦
          ‖fderiv ℝ g (cos θ • p.1 + sin θ • p.2)‖ ^ 2 / g (cos θ • p.1 + sin θ • p.2))
          (μ.prod μ) := by
        refine Integrable.of_bound
          ((((hg.continuous_fderiv one_ne_zero).comp
            (continuous_rot_pair_ESp (cos θ) (sin θ))).norm.pow 2).div
            (hg.continuous.comp (continuous_rot_pair_ESp (cos θ) (sin θ)))
            (fun p ↦ (lt_of_lt_of_le hm_pos (hm _)).ne')).aestronglyMeasurable
          (B ^ 2 / m) (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
              (lt_of_lt_of_le hm_pos (hm _)).le)]
            exact div_le_div₀ (sq_nonneg B)
              (pow_le_pow_left₀ (norm_nonneg _) (hB _) 2) hm_pos (hm _))
      have hdir_rot : ∫ x, ∫ y,
          ‖fderiv ℝ g (cos θ • x + sin θ • y)‖ ^ 2 / g (cos θ • x + sin θ • y) ∂μ ∂μ = I_dir := by
        rw [← integral_prod _ hdir_prod_int]
        have hc : Continuous (fun q : ESp ι × ESp ι ↦ ‖fderiv ℝ g q.1‖ ^ 2 / g q.1) :=
          (((hg.continuous_fderiv one_ne_zero).comp continuous_fst).norm.pow 2).div
            (hg.continuous.comp continuous_fst) (fun q ↦ (lt_of_lt_of_le hm_pos (hm _)).ne')
        have hmap_eq : ∫ p, ‖fderiv ℝ g (cos θ • p.1 + sin θ • p.2)‖ ^ 2 /
            g (cos θ • p.1 + sin θ • p.2) ∂(μ.prod μ) =
            ∫ q, ‖fderiv ℝ g q.1‖ ^ 2 / g q.1
              ∂((μ.prod μ).map (ContinuousLinearMap.rotation θ)) :=
          (integral_map (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable
            hc.aestronglyMeasurable).symm
        rw [hmap_eq, hrot_pos]
        have hc_base : Continuous (fun z : ESp ι ↦ ‖fderiv ℝ g z‖ ^ 2 / g z) :=
          ((hg.continuous_fderiv one_ne_zero).norm.pow 2).div hg.continuous
            (fun z ↦ (lt_of_lt_of_le hm_pos (hm _)).ne')
        have hfst : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
        have h2 : ∫ q, ‖fderiv ℝ g q.1‖ ^ 2 / g q.1 ∂(μ.prod μ) =
            ∫ z, ‖fderiv ℝ g z‖ ^ 2 / g z ∂((μ.prod μ).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hc_base.aestronglyMeasurable).symm
        rw [h2, hfst.map_eq]
      calc ∫ x, ∫ y, M_int (x, y) ∂μ ∂μ
          ≤ ∫ x, cos θ * ∫ y,
              ‖fderiv ℝ g (cos θ • x + sin θ • y)‖ ^ 2 / g (cos θ • x + sin θ • y) ∂μ ∂μ :=
            integral_mono hM_int.integral_prod_left (hdir_prod_int.integral_prod_left.const_mul _)
              hinner_bound
        _ = cos θ * ∫ x, ∫ y,
              ‖fderiv ℝ g (cos θ • x + sin θ • y)‖ ^ 2 / g (cos θ • x + sin θ • y) ∂μ ∂μ :=
            integral_const_mul _ _
        _ = cos θ * I_dir := by rw [hdir_rot]
    have hmul := mul_le_mul_of_nonneg_left hM_bound hsin_nn
    linarith
  -- Monotonicity of `θ ↦ ψ θ + (1 / 2) * I_dir * sin θ ^ 2` on `[0, π / 2]`:
  have hmono : MonotoneOn (fun θ ↦ ψ θ + (1 / 2) * I_dir * sin θ ^ 2) (Set.Icc 0 (π / 2)) := by
    have hd : ∀ θ : ℝ, HasDerivAt (fun t ↦ ψ t + (1 / 2) * I_dir * sin t ^ 2)
        ((∫ x, (Real.log (G θ x) + 1) *
          (∫ y, fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y) ∂μ) ∂μ) +
          sin θ * cos θ * I_dir) θ := fun θ ↦ by
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * I_dir * sin t ^ 2)
          (sin θ * cos θ * I_dir) θ := by
        have hsin2 : HasDerivAt (fun t : ℝ ↦ sin t ^ 2) (2 * sin θ * cos θ) θ :=
          ((hasDerivAt_sin θ).fun_pow 2).congr_deriv (by simp)
        exact (hsin2.const_mul ((1 / 2) * I_dir)).congr_deriv (by ring)
      exact (hψ_deriv θ).add h2
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
      (fun θ _ ↦ (hd θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hd θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [(hd θ).deriv]
    linarith [hψ_deriv_le θ (interior_subset hθ)]
  have h0_le : ψ 0 + (1 / 2) * I_dir * sin 0 ^ 2 ≤
      ψ (π / 2) + (1 / 2) * I_dir * sin (π / 2) ^ 2 :=
    hmono ⟨le_rfl, (div_pos Real.pi_pos zero_lt_two).le⟩
      ⟨(div_pos Real.pi_pos zero_lt_two).le, le_rfl⟩ (div_pos Real.pi_pos zero_lt_two).le
  have hψ0 : ψ 0 = ∫ x, g x * Real.log (g x) ∂μ := by
    simp [ψ, G]
  have hψ_pi2 : ψ (π / 2) = (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ) := by
    simp [ψ, G]
  rw [hψ0, hψ_pi2, Real.sin_zero, Real.sin_pi_div_two] at h0_le
  linarith

end GaussianLogSobolev

/-! ### Section 3: Herbst's Argument and Sharp Gaussian Lipschitz Concentration -/

section HerbstAndLipschitz

variable {ι : Type*} [Fintype ι]

/-- **Herbst's argument**: every bounded `C¹` function `h : EuclideanSpace ℝ ι → ℝ` with
`‖fderiv ℝ h x‖ ≤ K` satisfies `HasSubgaussianMGF (fun x ↦ h x - ∫ y, h y ∂μ) (K^2) μ`. -/
theorem hasSubgaussianMGF_bounded_contDiff_stdGaussian {h : EuclideanSpace ℝ ι → ℝ} {A : ℝ}
    {K : ℝ≥0} (hh : ContDiff ℝ 1 h) (hA : ∀ x, |h x| ≤ A) (hK : ∀ x, ‖fderiv ℝ h x‖ ≤ (K : ℝ)) :
    HasSubgaussianMGF (fun x ↦ h x - ∫ y, h y ∂(stdGaussian (EuclideanSpace ℝ ι))) (K ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ := stdGaussian (ESp ι)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hmean_int : Integrable h μ :=
    Integrable.of_bound hh.continuous.aestronglyMeasurable A (ae_of_all _ fun x ↦ hA x)
  set c : ℝ := ∫ y, h y ∂μ
  -- First prove `mgf (h - c) μ t ≤ exp(K^2 * t^2 / 2)` for all `t ≥ 0` (then apply to `-h` for `t ≤
  -- 0`).
  have hnonneg : ∀ {f : ESp ι → ℝ}, ContDiff ℝ 1 f → (∀ x, |f x| ≤ A) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ (K : ℝ)) → ∀ {t : ℝ}, 0 ≤ t →
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ ≤ Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2) := by
    intro f hf hfA hfK t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set mf : ℝ := ∫ y, f y ∂μ
    have hmf_bound : |mf| ≤ A := by
      have hle := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := A)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hfA x)
      simpa [mf, Real.norm_eq_abs, probReal_univ] using hle
    let M : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * (f x - mf)) ∂μ
    have hM_pos : ∀ s : ℝ, 0 < M s := fun s ↦ by
      have hint : Integrable (fun x ↦ Real.exp (s * (f x - mf))) μ :=
        Integrable.of_bound
          (Real.continuous_exp.comp
            (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable
          (Real.exp (|s| * (2 * A))) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            refine Real.exp_le_exp.mpr ?_
            have hdiff : |f x - mf| ≤ 2 * A := by
              calc |f x - mf| ≤ |f x| + |mf| := abs_sub _ _
                _ ≤ A + A := add_le_add (hfA x) hmf_bound
                _ = 2 * A := by ring
            exact (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)))
      have hlb : Real.exp (-(|s| * (2 * A))) ≤ M s := by
        have h1 := integral_mono (integrable_const (Real.exp (-(|s| * (2 * A))))) hint fun x ↦ by
          refine Real.exp_le_exp.mpr ?_
          have hdiff : |f x - mf| ≤ 2 * A := by
            calc |f x - mf| ≤ |f x| + |mf| := abs_sub _ _
              _ ≤ A + A := add_le_add (hfA x) hmf_bound
              _ = 2 * A := by ring
          have habs : |s * (f x - mf)| ≤ |s| * (2 * A) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          linarith [neg_abs_le (s * (f x - mf))]
        simpa using h1
      exact lt_of_lt_of_le (Real.exp_pos _) hlb
    have hM_deriv : ∀ s : ℝ, HasDerivAt M (∫ x, (f x - mf) * Real.exp (s * (f x - mf)) ∂μ) s := by
      intro s
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun u x ↦ Real.exp (u * (f x - mf)))
        (F' := fun u x ↦ (f x - mf) * Real.exp (u * (f x - mf)))
        (x₀ := s) (bound := fun _ ↦ (2 * A) * Real.exp ((|s| + 1) * (2 * A)))
        (s := Metric.ball s 1) (Metric.ball_mem_nhds s zero_lt_one)
        (Filter.Eventually.of_forall fun u ↦
          (Real.continuous_exp.comp
            (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable)
        (Integrable.of_bound
          (Real.continuous_exp.comp
            (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable
          (Real.exp (|s| * (2 * A))) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            have hdiff : |f x - mf| ≤ 2 * A := by
              calc |f x - mf| ≤ |f x| + |mf| := abs_sub _ _
                _ ≤ A + A := add_le_add (hfA x) hmf_bound
                _ = 2 * A := by ring
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)))))
        (((hf.continuous.sub continuous_const).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hf.continuous.sub continuous_const)))).aestronglyMeasurable)
        (ae_of_all _ fun x u hu ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hu
          have hu_abs : |u| ≤ |s| + 1 := by
            have := abs_sub_abs_le_abs_sub u s; linarith
          have hdiff : |f x - mf| ≤ 2 * A := by
            calc |f x - mf| ≤ |f x| + |mf| := abs_sub _ _
              _ ≤ A + A := add_le_add (hfA x) hmf_bound
              _ = 2 * A := by ring
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul hdiff (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            exact mul_le_mul hu_abs hdiff (abs_nonneg _) (by positivity)))
        (integrable_const _)
        (ae_of_all _ fun x u _ ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ r * (f x - mf)) (f x - mf) u := by
            simpa using (hasDerivAt_id u).mul_const (f x - mf)
          simpa [mul_comm] using h1.exp)
      exact h.2
    -- Apply LSI to `g_s(x) = exp(s * (f x - mf))` for any `s > 0`:
    have hLSI_s : ∀ s : ℝ, 0 < s →
        s * (∫ x, (f x - mf) * Real.exp (s * (f x - mf)) ∂μ) - M s * Real.log (M s) ≤
          (1 / 2) * (s ^ 2 * (K : ℝ) ^ 2) * M s := by
      intro s hs
      let gs : ESp ι → ℝ := fun x ↦ Real.exp (s * (f x - mf))
      have hgs_c1 : ContDiff ℝ 1 gs :=
        (contDiff_const.mul (hf.sub contDiff_const)).exp
      have hdiff_bound : ∀ x, |f x - mf| ≤ 2 * A := fun x ↦ by
        calc |f x - mf| ≤ |f x| + |mf| := abs_sub _ _
          _ ≤ A + A := add_le_add (hfA x) hmf_bound
          _ = 2 * A := by ring
      have hgs_lb : ∀ x, Real.exp (-(s * (2 * A))) ≤ gs x := fun x ↦
        Real.exp_le_exp.mpr (by
          have := hdiff_bound x
          have h1 : -(2 * A) ≤ f x - mf := by linarith [neg_abs_le (f x - mf)]
          nlinarith)
      have hgs_ub : ∀ x, gs x ≤ Real.exp (s * (2 * A)) := fun x ↦
        Real.exp_le_exp.mpr (by
          have := hdiff_bound x
          have h1 : f x - mf ≤ 2 * A := by linarith [le_abs_self (f x - mf)]
          nlinarith)
      have hgs_fderiv : ∀ x, fderiv ℝ gs x = (s * gs x) • fderiv ℝ f x := fun x ↦ by
        have h1 : HasFDerivAt (fun z ↦ s * (f z - mf)) (s • fderiv ℝ f x) x :=
          ((hf.differentiable one_ne_zero x).hasFDerivAt.sub_const mf).const_mul s
        have h2 : HasFDerivAt gs (gs x • (s • fderiv ℝ f x)) x := h1.exp
        rw [h2.fderiv, smul_smul, mul_comm]
      have hgs_B : ∀ x, ‖fderiv ℝ gs x‖ ≤ s * Real.exp (s * (2 * A)) * (K : ℝ) := fun x ↦ by
        rw [hgs_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs (Real.exp_pos _))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hgs_ub x) hs.le) (hfK x)
          (norm_nonneg _) (by positivity)
      have hlsi := stdGaussian_logSobolev_bounded_contDiff hgs_c1 (Real.exp_pos _) hgs_lb hgs_ub
        hgs_B
      have hLHS_eq : ∫ x, gs x * Real.log (gs x) ∂μ =
          s * ∫ x, (f x - mf) * Real.exp (s * (f x - mf)) ∂μ := by
        have hpw : ∀ x, gs x * Real.log (gs x) = s * ((f x - mf) * Real.exp (s * (f x - mf))) := by
          intro x; simp only [gs, Real.log_exp]; ring
        simp_rw [hpw, integral_const_mul]
      have hRHS_le : ∫ x, ‖fderiv ℝ gs x‖ ^ 2 / gs x ∂μ ≤ s ^ 2 * (K : ℝ) ^ 2 * M s := by
        have hint_gs : Integrable gs μ :=
          Integrable.of_bound hgs_c1.continuous.aestronglyMeasurable (Real.exp (s * (2 * A)))
            (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]; exact hgs_ub x)
        have hpw : ∀ x, ‖fderiv ℝ gs x‖ ^ 2 / gs x ≤ s ^ 2 * (K : ℝ) ^ 2 * gs x := fun x ↦ by
          rw [hgs_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs (Real.exp_pos _)),
            mul_pow, mul_pow]
          have hpos : 0 < gs x := Real.exp_pos _
          have hsimp : s ^ 2 * gs x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 / gs x =
              s ^ 2 * ‖fderiv ℝ f x‖ ^ 2 * gs x := by field_simp [hpos.ne']
          rw [hsimp]
          have hfK2 : ‖fderiv ℝ f x‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hfK x) 2
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfK2 (sq_nonneg s)) hpos.le
        have hint_lhs : Integrable (fun x ↦ ‖fderiv ℝ gs x‖ ^ 2 / gs x) μ :=
          Integrable.of_bound
            (((hgs_c1.continuous_fderiv one_ne_zero).norm.pow 2).div hgs_c1.continuous
              (fun x ↦ (Real.exp_pos _).ne')).aestronglyMeasurable
            (s ^ 2 * (K : ℝ) ^ 2 * Real.exp (s * (2 * A))) (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
              exact (hpw x).trans (mul_le_mul_of_nonneg_left (hgs_ub x) (by positivity)))
        calc ∫ x, ‖fderiv ℝ gs x‖ ^ 2 / gs x ∂μ
            ≤ ∫ x, s ^ 2 * (K : ℝ) ^ 2 * gs x ∂μ :=
              integral_mono hint_lhs (hint_gs.const_mul _) hpw
          _ = s ^ 2 * (K : ℝ) ^ 2 * M s := integral_const_mul _ _
      rw [hLHS_eq] at hlsi
      linarith
    -- Define `H(s) = log (M s) / s` for `s > 0` and `H 0 = 0`; show `H(s) - (K^2/2)*s` is antitone
    -- on `[0, t]`:
    let H : ℝ → ℝ := fun s ↦ if s = 0 then 0 else Real.log (M s) / s
    have hM0 : M 0 = 1 := by simp [M]
    have hM'_0 : ∫ x, (f x - mf) * Real.exp (0 * (f x - mf)) ∂μ = 0 := by
      have hint_f : Integrable f μ :=
        Integrable.of_bound hf.continuous.aestronglyMeasurable A (ae_of_all _ fun x ↦ hfA x)
      simp only [zero_mul, Real.exp_zero, mul_one]
      rw [integral_sub hint_f (integrable_const mf), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self]
    have hH_cont0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      have hlogM_deriv : HasDerivAt (fun s ↦ Real.log (M s)) 0 0 := by
        have h1 := (hM_deriv 0).log (by rw [hM0]; exact one_ne_zero)
        rw [hM0, hM'_0, zero_div] at h1
        exact h1
      have hslope : Tendsto (fun s ↦ s⁻¹ * (Real.log (M s) - Real.log (M 0))) (𝓝[≠] 0) (𝓝 0) := by
        simpa [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hlogM_deriv
      have hslope' : Tendsto (fun s ↦ Real.log (M s) / s) (𝓝[>] 0) (𝓝 0) := by
        refine (hslope.mono_left (nhdsWithin_mono 0
          (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hs ↦ ne_of_gt hs))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp [hM0, div_eq_inv_mul]
      refine hslope'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [H, hs.ne']
    have hH_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun r ↦ H r - (K : ℝ) ^ 2 / 2 * r)
          ((s * (∫ x, (f x - mf) * Real.exp (s * (f x - mf)) ∂μ) - M s * Real.log (M s)) /
            (s ^ 2 * M s) - (K : ℝ) ^ 2 / 2) s := by
      intro s (hs : 0 < s)
      have heq_nhds : H =ᶠ[𝓝 s] fun r ↦ Real.log (M r) / r := by
        filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r)
        simp [H, hr.ne']
      have h1 : HasDerivAt (fun r ↦ Real.log (M r) / r)
          ((s * (∫ x, (f x - mf) * Real.exp (s * (f x - mf)) ∂μ) - M s * Real.log (M s)) /
            (s ^ 2 * M s)) s := by
        set I := ∫ x, (f x - mf) * Real.exp (s * (f x - mf)) ∂μ
        have hlog := (hM_deriv s).log (hM_pos s).ne'
        have hdiv := hlog.div (hasDerivAt_id s) hs.ne'
        refine hdiv.congr_deriv ?_
        have hMne := (hM_pos s).ne'
        simp only [id_eq]
        change (I / M s * s - Real.log (M s) * 1) / s ^ 2 =
          (s * I - M s * Real.log (M s)) / (s ^ 2 * M s)
        field_simp [hs.ne', hMne]
      have h2 : HasDerivAt (fun r ↦ (K : ℝ) ^ 2 / 2 * r) ((K : ℝ) ^ 2 / 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((K : ℝ) ^ 2 / 2)
      exact (h1.congr_of_eventuallyEq heq_nhds).sub h2
    have hanti : AntitoneOn (fun r ↦ H r - (K : ℝ) ^ 2 / 2 * r) (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · intro r hr
        by_cases hr0 : r = 0
        · subst hr0
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have hlin : Tendsto (fun r : ℝ ↦ (K : ℝ) ^ 2 / 2 * r) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun r : ℝ ↦ (K : ℝ) ^ 2 / 2 * r) :=
              continuous_id.const_mul ((K : ℝ) ^ 2 / 2)
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have hsub_tend : Tendsto (fun r ↦ H r - (K : ℝ) ^ 2 / 2 * r) (𝓝[>] 0) (𝓝 0) := by
            simpa using hH_cont0.sub hlin
          rw [Metric.tendsto_nhdsWithin_nhds] at hsub_tend
          obtain ⟨δ, hδ, hball⟩ := hsub_tend ε hε
          refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
          simp only [H, ↓reduceIte, mul_zero, sub_zero]
          by_cases hr0 : r = 0
          · subst hr0; simpa [H] using hε
          · exact hball (lt_of_le_of_ne hr.1 (Ne.symm hr0)) hdist
        · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
          exact (hH_deriv r hr_pos).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        exact (hH_deriv r hr.1).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hH_deriv r hr.1).deriv, sub_nonpos,
          div_le_iff₀ (mul_pos (sq_pos_of_pos hr.1) (hM_pos r))]
        have hlsi := hLSI_s r hr.1
        linarith
    have hle := hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    simp only [H, ↓reduceIte, mul_zero, sub_zero, ht_pos.ne'] at hle
    have hlog_le : Real.log (M t) ≤ (K : ℝ) ^ 2 * t ^ 2 / 2 := by
      have h1 : Real.log (M t) / t ≤ (K : ℝ) ^ 2 / 2 * t := by linarith
      have h2 := (div_le_iff₀ ht_pos).mp h1
      linarith
    have h3 := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hM_pos t)] at h3
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hbound : ∀ x, |h x - c| ≤ 2 * A := fun x ↦ by
      have hc : |c| ≤ A := by
        have hle := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := A)
          (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hA y)
        simpa [c, Real.norm_eq_abs, probReal_univ] using hle
      calc |h x - c| ≤ |h x| + |c| := abs_sub _ _
        _ ≤ A + A := add_le_add (hA x) hc
        _ = 2 * A := by ring
    exact Integrable.of_bound
      (Real.continuous_exp.comp
        (continuous_const.mul (hh.continuous.sub continuous_const))).aestronglyMeasurable
      (Real.exp (|t| * (2 * A))) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _))))
  · simp only [mgf, NNReal.coe_pow]
    by_cases ht : 0 ≤ t
    · exact hnonneg hh hA hK ht
    · push Not at ht
      have hneg := hnonneg hh.neg (fun x ↦ by simpa using hA x)
        (fun x ↦ by simpa [fderiv_neg] using hK x) (t := -t) (by linarith)
      have hmean_neg : ∫ y, -h y ∂μ = -c := integral_neg h
      have heq : (fun x ↦ Real.exp (-t * (-h x - ∫ y, -h y ∂μ))) =
          fun x ↦ Real.exp (t * (h x - c)) := by
        ext x; rw [hmean_neg]; congr 1; ring
      rw [heq] at hneg
      have hsq : (-t) ^ 2 = t ^ 2 := neg_sq t
      rwa [hsq] at hneg

/-- **Sharp Gaussian Lipschitz Concentration (MGF form)**: every `K`-Lipschitz function
`f : EuclideanSpace ℝ ι → ℝ` satisfies
`HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂(stdGaussian _)) (K²) (stdGaussian _)`. -/
theorem hasSubgaussianMGF_lipschitz_stdGaussian {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι))) (K ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ := stdGaussian (ESp ι)
  -- Step 1: Integrability of `f` (linear growth `|f x| ≤ |f 0| + K * ‖x‖`).
  have hf_growth : ∀ x : ESp ι, |f x| ≤ |f 0| + (K : ℝ) * ‖x‖ := fun x ↦ by
    have hd : |f x - f 0| ≤ (K : ℝ) * ‖x‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0
    have := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hf_int : Integrable f μ := by
    have hdom : Integrable (fun x : ESp ι ↦ |f 0| + (K : ℝ) * ‖x‖) μ :=
      (integrable_const _).add ((IsGaussian.integrable_id (μ := μ)).norm.const_mul _)
    exact hdom.mono' hf.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_growth x)
  -- Step 2: For any bounded `K`-Lipschitz `b : ESp ι → ℝ` (`|b x| ≤ R`), smooth approximation
  -- transfers `HasSubgaussianMGF (b - ∫ b) (K^2) μ`.
  have hbounded : ∀ {b : ESp ι → ℝ} {R : ℝ}, 0 ≤ R → LipschitzWith K b → (∀ x, |b x| ≤ R) →
      ∀ t : ℝ, ∫ x, Real.exp (t * (b x - ∫ y, b y ∂μ)) ∂μ ≤ Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2) := by
    intro b R hR hb hbR t
    have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
    choose g hgs hgK hgb using fun n ↦ hb.exists_contDiff_lipschitzWith_dist_lt (hε n)
    have hgn_bound : ∀ n x, |g n x| ≤ R + 1 := fun n x ↦ by
      have h1 : |g n x - b x| < 1 / ((n : ℝ) + 1) := by simpa [Real.dist_eq] using hgb n x
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 := abs_sub_abs_le_abs_sub (g n x) (b x)
      linarith [hbR x]
    have hgn_tendsto : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (b x)) := fun x ↦
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hgb n x).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have hmean_tendsto : Tendsto (fun n ↦ ∫ y, g n y ∂μ) atTop (𝓝 (∫ y, b y ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ R + 1)
        (fun n ↦ (hgs n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hgn_bound n x)
        (ae_of_all _ hgn_tendsto)
    have hmgf_tendsto : Tendsto (fun n ↦ ∫ x, Real.exp (t * (g n x - ∫ y, g n y ∂μ)) ∂μ) atTop
        (𝓝 (∫ x, Real.exp (t * (b x - ∫ y, b y ∂μ)) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ Real.exp (|t| * (2 * (R + 1))))
        (fun n ↦ (Real.continuous_exp.comp
          (continuous_const.mul ((hgs n).continuous.sub continuous_const))).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have hm_bd : |∫ y, g n y ∂μ| ≤ R + 1 := by
            have hle := norm_integral_le_of_norm_le_const (μ := μ) (f := g n) (C := R + 1)
              (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hgn_bound n y)
            simpa [Real.norm_eq_abs, probReal_univ] using hle
          have hdiff : |g n x - ∫ y, g n y ∂μ| ≤ 2 * (R + 1) := by
            calc |g n x - ∫ y, g n y ∂μ| ≤ |g n x| + |∫ y, g n y ∂μ| := abs_sub _ _
              _ ≤ (R + 1) + (R + 1) := add_le_add (hgn_bound n x) hm_bd
              _ = 2 * (R + 1) := by ring
          exact (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)))
        (ae_of_all _ fun x ↦
          Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul ((hgn_tendsto x).sub hmean_tendsto)))
    refine le_of_tendsto hmgf_tendsto (Eventually.of_forall fun n ↦ ?_)
    have hsubG := hasSubgaussianMGF_bounded_contDiff_stdGaussian
      ((hgs n).of_le (by simp)) (hgn_bound n) (fun x ↦ norm_fderiv_le_of_lipschitz ℝ (hgK n))
    simpa [mgf, NNReal.coe_pow] using hsubG.mgf_le t
  -- Step 3: Truncate `f` to `f_n(x) = max (-n) (min n (f x))` and pass to the limit via Fatou's
  -- lemma!
  let fn : ℕ → ESp ι → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (f x))
  have hfn_lip : ∀ n, LipschitzWith K (fn n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 : |max (-(n : ℝ)) (min (n : ℝ) (f x)) - max (-(n : ℝ)) (min (n : ℝ) (f y))| ≤
          |min (n : ℝ) (f x) - min (n : ℝ) (f y)| := by
        rw [max_comm (-(n : ℝ)), max_comm (-(n : ℝ))]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |min (n : ℝ) (f x) - min (n : ℝ) (f y)| ≤ |f x - f y| := by
        simp only [min_def]
        split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (f x - f y), neg_abs_le (f x - f y)]
      simpa [fn, Real.dist_eq] using (h1.trans h2).trans (hf.dist_le_mul x y)
  have hfn_bd : ∀ n x, |fn n x| ≤ (n : ℝ) := fun n x ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hfn_le_f : ∀ n x, |fn n x| ≤ |f x| := fun n x ↦ by
    rw [abs_le]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨?_, ?_⟩
    · exact le_max_iff.mpr (by
        by_cases h : -(n : ℝ) ≤ f x
        · right; exact le_min (by linarith [abs_nonneg (f x)]) (neg_abs_le (f x))
        · left; linarith [neg_abs_le (f x)])
    · exact max_le (by linarith [abs_nonneg (f x)]) ((min_le_right _ _).trans (le_abs_self _))
  have hfn_tendsto : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)) := fun x ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f x|) fun n hn ↦ ?_
    have h1 : |f x| ≤ (n : ℝ) := (Nat.le_ceil |f x|).trans (by exact_mod_cast hn)
    have h2 : f x ≤ (n : ℝ) := (le_abs_self _).trans h1
    have h3 : -(n : ℝ) ≤ f x := by linarith [neg_abs_le (f x)]
    simp [fn, min_eq_right h2, max_eq_right h3]
  have hmean_fn : Tendsto (fun n ↦ ∫ y, fn n y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ (hfn_lip n).continuous.aestronglyMeasurable) hf_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hfn_le_f n x)
      (ae_of_all _ hfn_tendsto)
  -- For EVERY `t : ℝ`, Fatou's lemma gives `∫⁻ ofReal (exp (t * (f x - ∫ f))) ∂μ ≤ ofReal (exp (K^2
  -- * t^2 / 2))`!
  have hlint_le : ∀ t : ℝ,
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂μ))) ∂μ ≤
        ENNReal.ofReal (Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2)) := by
    intro t
    have hliminf : ∀ x : ESp ι,
        ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂μ))) =
          liminf (fun n ↦ ENNReal.ofReal (Real.exp (t * (fn n x - ∫ y, fn n y ∂μ)))) atTop := by
      intro x
      have htend : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (t * (fn n x - ∫ y, fn n y ∂μ))))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂μ))))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul ((hfn_tendsto x).sub hmean_fn)))
      exact htend.liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂μ))) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (Real.exp (t * (fn n x -
          ∫ y, fn n y ∂μ)))) atTop ∂μ := by
          simp_rw [← hliminf]
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (t * (fn n x -
        ∫ y, fn n y ∂μ))) ∂μ) atTop :=
          lintegral_liminf_le fun n ↦
            ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_const.mul ((hfn_lip n).continuous.sub continuous_const)))).measurable)
      _ ≤ ENNReal.ofReal (Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2)) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          have hint_n : Integrable (fun x ↦ Real.exp (t * (fn n x - ∫ y, fn n y ∂μ))) μ := by
            have hm_bd : |∫ y, fn n y ∂μ| ≤ (n : ℝ) := by
              have hle := norm_integral_le_of_norm_le_const (μ := μ) (f := fn n) (C := (n : ℝ))
                (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hfn_bd n y)
              simpa [Real.norm_eq_abs, probReal_univ] using hle
            exact Integrable.of_bound
              (Real.continuous_exp.comp
                (continuous_const.mul
                  ((hfn_lip n).continuous.sub continuous_const))).aestronglyMeasurable
              (Real.exp (|t| * (2 * (n : ℝ)))) (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                have hdiff : |fn n x - ∫ y, fn n y ∂μ| ≤ 2 * (n : ℝ) := by
                  calc |fn n x - ∫ y, fn n y ∂μ| ≤ |fn n x| + |∫ y, fn n y ∂μ| := abs_sub _ _
                    _ ≤ (n : ℝ) + (n : ℝ) := add_le_add (hfn_bd n x) hm_bd
                    _ = 2 * (n : ℝ) := by ring
                exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_n
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal (hbounded (Nat.cast_nonneg n) (hfn_lip n) (hfn_bd n) t)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine ⟨(Real.continuous_exp.comp
      (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact (hlint_le t).trans_lt ENNReal.ofReal_lt_top
  · simp only [mgf, NNReal.coe_pow]
    have hint_t : Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂μ))) μ := by
      refine ⟨(Real.continuous_exp.comp
        (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact (hlint_le t).trans_lt ENNReal.ofReal_lt_top
    have h1 := hlint_le t
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h1

/-- **Sharp Gaussian Lipschitz upper-tail concentration**: for every `K`-Lipschitz function
`f : EuclideanSpace ℝ ι → ℝ` (`K > 0`) and `t ≥ 0`,
`(stdGaussian (EuclideanSpace ℝ ι)).real {x | ∫ y, f y ∂(stdGaussian _) + t ≤ f x} ≤
  Real.exp (-t² / (2 * K²))`. -/
theorem stdGaussian_lipschitz_upper_tail {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x | ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι)) + t ≤ f x} ≤
      Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  have hsub := hasSubgaussianMGF_lipschitz_stdGaussian hf
  have htail := hsub.measure_ge_le ht
  have heq : {x : ESp ι | ∫ y, f y ∂(stdGaussian (ESp ι)) + t ≤ f x} =
      {x : ESp ι | t ≤ f x - ∫ y, f y ∂(stdGaussian (ESp ι))} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq]
  simpa [NNReal.coe_pow] using htail

/-- Strict-inequality companion of `stdGaussian_lipschitz_upper_tail`. -/
theorem stdGaussian_lipschitz_upper_tail_lt {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x | ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι)) + t < f x} ≤
      Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  have hsub : {x : ESp ι | ∫ y, f y ∂(stdGaussian (ESp ι)) + t < f x} ⊆
      {x : ESp ι | ∫ y, f y ∂(stdGaussian (ESp ι)) + t ≤ f x} := fun _ hx ↦
    le_of_lt (show ∫ y, f y ∂(stdGaussian (ESp ι)) + t < f _ from hx)
  exact (measureReal_mono hsub).trans (stdGaussian_lipschitz_upper_tail hf ht)

end HerbstAndLipschitz

end Papers.arxiv_2604_03831
