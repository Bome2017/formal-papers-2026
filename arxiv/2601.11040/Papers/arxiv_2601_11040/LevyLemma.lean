module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Lipschitz Concentration and Lévy's Lemma (Appendix D.3, `lem:levy`)

This module proves Lévy's concentration lemma on complex and real unit spheres unconditionally
under standard Lean axioms from Gaussian concentration and the Gaussian Poincaré inequality in
`TauCeti`.

## Main results
- `hasSubgaussianMGF_stdGaussian_of_lipschitzWith`: sub-Gaussian concentration for arbitrary
  Lipschitz functions under `stdGaussian E`.
- `hasSubgaussianMGF_uniformSphere_of_lipschitzWith`, `levy_lemma_sphere`: Lévy's lemma on
  general finite-dimensional real spheres.
- `levy_lemma_complex_tight`, `levy_lemma`: **Lemma** (`lem:levy`, `main.tex:575-580`) on the
  complex unit sphere in $\mathbb{C}^N$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Finset TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2601_11040

/-! ### Section 1: Gaussian concentration for arbitrary Lipschitz functions -/

/-- **Gaussian concentration for arbitrary Lipschitz functions**: if `f : E → ℝ` is `K`-Lipschitz
on a finite-dimensional real inner product space `E`, then `f - 𝔼 f` is sub-Gaussian under
`stdGaussian E` with variance proxy `π² K² / 4`. -/
theorem hasSubgaussianMGF_stdGaussian_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂stdGaussian E)
      (NNReal.pi ^ 2 / 4 * K ^ 2) (stdGaussian E) := by
  set γ := stdGaussian E
  -- Helper: given `δ > 0`, smooth approximation `g` has `|g x - f x| < δ` and sub-Gaussian MGF.
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      ∃ g : E → ℝ, (∀ x, |g x - f x| < δ) ∧
        Integrable g γ ∧
        HasSubgaussianMGF (fun x ↦ g x - ∫ y, g y ∂γ) (NNReal.pi ^ 2 / 4 * K ^ 2) γ := by
    obtain ⟨g, hg_smooth, hg_lip, hdist⟩ := hf.exists_contDiff_lipschitzWith_dist_lt hδ
    have hderiv : ∀ x, ‖fderiv ℝ g x‖ ≤ (K : ℝ) := fun x ↦
      norm_fderiv_le_of_lipschitz ℝ hg_lip
    have hsg := TauCeti.Probability.hasSubgaussianMGF_stdGaussian_sub_integral
      (hg_smooth.of_le (by simp)) hderiv
    have hg_int : Integrable g γ := by
      have hsub := hsg.integrable.add (integrable_const (∫ y, g y ∂γ))
      refine hsub.congr (.of_forall fun x ↦ ?_)
      simp [γ]
    refine ⟨g, fun x ↦ by simpa [Real.dist_eq] using hdist x, hg_int, hsg⟩
  -- Deduce `Integrable f γ` from `δ = 1`.
  obtain ⟨g₁, hdist₁, hg₁_int, hsg₁⟩ := happrox 1 one_pos
  have hf_int : Integrable f γ := by
    refine Integrable.mono' (hg₁_int.norm.add (integrable_const (1 : ℝ)))
      hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have h1 := (hdist₁ x).le
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have htri := abs_sub_le (f x) (g₁ x) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith
  have hbound_exp (t : ℝ) (δ : ℝ) (hδ : 0 < δ) :
      Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂γ))) γ ∧
        mgf (fun x ↦ f x - ∫ y, f y ∂γ) γ t ≤
          Real.exp (2 * |t| * δ) *
            Real.exp (((NNReal.pi ^ 2 / 4 * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    obtain ⟨g, hdist, hg_int, hsg⟩ := happrox δ hδ
    have hmean_diff : |(∫ y, f y ∂γ) - (∫ y, g y ∂γ)| ≤ δ := by
      rw [← integral_sub hf_int hg_int]
      calc
        |∫ y, (f y - g y) ∂γ| ≤ ∫ y, |f y - g y| ∂γ := abs_integral_le_integral_abs
        _ ≤ ∫ _y, δ ∂γ :=
            integral_mono (hf_int.sub hg_int).abs (integrable_const δ) fun y ↦ by
              rw [abs_sub_comm]; exact (hdist y).le
        _ = δ := by simp [γ]
    have hpt (x : E) :
        Real.exp (t * (f x - ∫ y, f y ∂γ)) ≤
          Real.exp (2 * |t| * δ) * Real.exp (t * (g x - ∫ y, g y ∂γ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : |(f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ)| ≤ 2 * δ := by
        have h1 : (f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ) =
            (f x - g x) - ((∫ y, f y ∂γ) - (∫ y, g y ∂γ)) := by ring
        rw [h1]
        have hfg : |f x - g x| ≤ δ := by rw [abs_sub_comm]; exact (hdist x).le
        calc
          |(f x - g x) - ((∫ y, f y ∂γ) - (∫ y, g y ∂γ))|
            ≤ |f x - g x| + |(∫ y, f y ∂γ) - (∫ y, g y ∂γ)| := abs_sub _ _
          _ ≤ δ + δ := add_le_add hfg hmean_diff
          _ = 2 * δ := by ring
      have hmul : |t * ((f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ))| ≤ 2 * |t| * δ := by
        rw [abs_mul]
        calc
          |t| * |(f x - ∫ y, f y ∂γ) - (g x - ∫ y, g y ∂γ)|
            ≤ |t| * (2 * δ) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg t)
          _ = 2 * |t| * δ := by ring
      linarith [(abs_le.mp hmul).2]
    have hint_g : Integrable (fun x ↦ Real.exp (t * (g x - ∫ y, g y ∂γ))) γ :=
      hsg.integrable_exp_mul t
    have hint_f : Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂γ))) γ := by
      refine Integrable.mono' (hint_g.const_mul (Real.exp (2 * |t| * δ)))
        (Real.continuous_exp.comp
          (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpt x
    refine ⟨hint_f, ?_⟩
    calc
      mgf (fun x ↦ f x - ∫ y, f y ∂γ) γ t
        = ∫ x, Real.exp (t * (f x - ∫ y, f y ∂γ)) ∂γ := rfl
      _ ≤ ∫ x, Real.exp (2 * |t| * δ) * Real.exp (t * (g x - ∫ y, g y ∂γ)) ∂γ :=
          integral_mono hint_f (hint_g.const_mul _) hpt
      _ = Real.exp (2 * |t| * δ) * mgf (fun x ↦ g x - ∫ y, g y ∂γ) γ t := by
          rw [integral_const_mul]; rfl
      _ ≤ Real.exp (2 * |t| * δ) *
            Real.exp (((NNReal.pi ^ 2 / 4 * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hsg.mgf_le t) (Real.exp_pos _).le
  refine ⟨fun t ↦ (hbound_exp t 1 one_pos).1, fun t ↦ ?_⟩
  set C := Real.exp (((NNReal.pi ^ 2 / 4 * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2)
  have htend : Filter.Tendsto (fun δ : ℝ ↦ Real.exp (2 * |t| * δ) * C) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (2 * |t| * 0) * C)) :=
    ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
  simp only [mul_zero, Real.exp_zero, one_mul] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hbound_exp t δ hδ).2)

/-! ### Section 2: Lévy's Lemma on the unit sphere (Appendix D.3, `lem:levy`) -/

private theorem continuous_finset_sum_pi {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (v : ι → E) : Continuous (fun g : ι → ℝ ↦ ∑ i ∈ s, g i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_apply a).smul continuous_const).add ih

private theorem integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sq_norm_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hlin_cont : Continuous (fun g : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, g i • b i) :=
    continuous_finset_sum_pi Finset.univ b
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map hlin_cont.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hnorm (g : Fin (Module.finrank ℝ E) → ℝ) :
      ‖∑ i, g i • b i‖ ^ 2 = ∑ i, g i ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.repr_apply_apply]
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp_rw [hnorm]
  have hint_coord (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun g : Fin (Module.finrank ℝ E) → ℝ ↦ g i ^ 2)
        (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    have hmp := measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) i
    have hint1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      simpa using h
    exact hmp.integrable_comp_of_integrable hint1
  have hsum_int : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      ∫ g, ∑ i ∈ s, g i ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
        ∑ i ∈ s, ∫ g, g i ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hint_coord a) (integrable_finset_sum_aux t fun i _ ↦ hint_coord i), ih]
  rw [hsum_int]
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ∫ g : Fin (Module.finrank ℝ E) → ℝ, g i ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) i
    have hmap : (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1).map
        (fun g ↦ g i) = gaussianReal 0 1 := hmp.map_eq
    have hsq := TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))] at hsq
    simpa using hsq
  simp [hcoord]

private theorem sq_integral_norm_stdGaussian_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (Module.finrank ℝ E : ℝ) - 1 ≤ (∫ x : E, ‖x‖ ∂stdGaussian E) ^ 2 := by
  have hint_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) := by
    let b := stdOrthonormalBasis ℝ E
    have hlin_cont : Continuous (fun g : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, g i • b i) :=
      continuous_finset_sum_pi Finset.univ b
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) hlin_cont.aemeasurable]
    have hnorm : (fun g : Fin (Module.finrank ℝ E) → ℝ ↦ ‖∑ i, g i • b i‖ ^ 2) =
        fun g ↦ ∑ i, g i ^ 2 := by
      ext g
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [b.repr_apply_apply]
      simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    rw [Function.comp_def, hnorm]
    refine integrable_finset_sum_aux Finset.univ fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) i
    exact hmp.integrable_comp_of_integrable
      (by simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
  have hmem : MemLp (fun x : E ↦ ‖x‖) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr hint_sq
  have hlip : LipschitzWith 1 (fun x : E ↦ ‖x‖) := by
    simpa using lipschitzWith_one_norm (E := E)
  have hpoinc := (TauCeti.Probability.poincareInequality_stdGaussian (E :=
    E)).variance_le_of_lipschitzWith
    zero_le_one hlip hmem
  rw [variance_eq_sub hmem] at hpoinc
  simp only [Pi.pow_apply, integral_sq_norm_stdGaussian, NNReal.coe_one, one_pow, mul_one] at hpoinc
  linarith

private theorem abs_sub_mean_uniformSphere_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : Metric.sphere (0 : E) 1 → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (u : Metric.sphere (0 : E) 1) :
    |f u - ∫ w, f w ∂uniformSphereMeasure E| ≤ Real.sqrt 2 * (L : ℝ) := by
  set σ := uniformSphereMeasure E
  have hf_int : Integrable f σ := hf.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hdiff_eq : f u - ∫ w, f w ∂σ = ∫ w, (f u - f w) ∂σ := by
    rw [integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, one_smul]
  rw [hdiff_eq]
  have hnorm_int : Integrable (fun w : Metric.sphere (0 : E) 1 ↦ ‖(u : E) - (w : E)‖) σ :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))
  have hsq_int : Integrable (fun w : Metric.sphere (0 : E) 1 ↦ ‖(u : E) - (w : E)‖ ^ 2) σ :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))
  have hsq_val : ∫ w : Metric.sphere (0 : E) 1, ‖(u : E) - (w : E)‖ ^ 2 ∂σ = 2 := by
    have hexp (w : Metric.sphere (0 : E) 1) :
        ‖(u : E) - (w : E)‖ ^ 2 = 2 - 2 * ⟪(u : E), (w : E)⟫_ℝ := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp w.2]
      ring
    simp_rw [hexp]
    have hinner_int : Integrable (fun w : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (w : E)⟫_ℝ) σ :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    have hcoe_int : Integrable (fun w : Metric.sphere (0 : E) 1 ↦ (w : E)) σ :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 2) (hinner_int.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_inner hcoe_int,
      TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right]
    ring
  have hcs : ∫ w : Metric.sphere (0 : E) 1, ‖(u : E) - (w : E)‖ ∂σ ≤ Real.sqrt 2 := by
    have hvar : 0 ≤ variance (fun w : Metric.sphere (0 : E) 1 ↦ ‖(u : E) - (w : E)‖) σ :=
      variance_nonneg _ _
    have hmem : MemLp (fun w : Metric.sphere (0 : E) 1 ↦ ‖(u : E) - (w : E)‖) 2 σ :=
      (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    rw [variance_eq_sub hmem] at hvar
    simp only [Pi.pow_apply, hsq_val] at hvar
    have hsq_le : (∫ w : Metric.sphere (0 : E) 1, ‖(u : E) - (w : E)‖ ∂σ) ^ 2 ≤
      (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; linarith
    exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg 2)
  calc
    |∫ w, (f u - f w) ∂σ| ≤ ∫ w, |f u - f w| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ w, (L : ℝ) * ‖(u : E) - (w : E)‖ ∂σ := by
        refine integral_mono
          ((integrable_const _).sub hf_int).abs (hnorm_int.const_mul _) fun w ↦ ?_
        have hlip := hf.dist_le_mul u w
        simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using hlip
    _ = (L : ℝ) * ∫ w, ‖(u : E) - (w : E)‖ ∂σ := integral_const_mul _ _
    _ ≤ (L : ℝ) * Real.sqrt 2 := mul_le_mul_of_nonneg_left hcs L.coe_nonneg
    _ = Real.sqrt 2 * (L : ℝ) := mul_comm _ _

private theorem lipschitzWith_homogExtension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : Metric.sphere (0 : E) 1) {f₀ : Metric.sphere (0 : E) 1 → ℝ} {L : ℝ≥0}
    (hf₀ : LipschitzWith L f₀) (hbdd : ∀ u, |f₀ u| ≤ Real.sqrt 2 * (L : ℝ)) :
    LipschitzWith (⟨Real.sqrt 3, Real.sqrt_nonneg 3⟩ * L)
      (fun x : E ↦ ‖x‖ * f₀ (TauCeti.sphereDirection e x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have hcoe : ((⟨Real.sqrt 3, Real.sqrt_nonneg 3⟩ * L : ℝ≥0) : ℝ) = Real.sqrt 3 * (L : ℝ) := rfl
  rw [hcoe]
  -- Handle `x = 0` or `y = 0`.
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, zero_mul, zero_sub, abs_neg, abs_mul, abs_norm, norm_neg]
    have h1 := hbdd (TauCeti.sphereDirection e y)
    have h2 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    calc
      ‖y‖ * |f₀ (TauCeti.sphereDirection e y)|
        ≤ ‖y‖ * (Real.sqrt 2 * (L : ℝ)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖y‖ * (Real.sqrt 3 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 L.coe_nonneg) (norm_nonneg _)
      _ = Real.sqrt 3 * (L : ℝ) * ‖y‖ := by ring
  by_cases hy : y = 0
  · subst hy
    simp only [norm_zero, zero_mul, sub_zero, abs_mul, abs_norm]
    have h1 := hbdd (TauCeti.sphereDirection e x)
    have h2 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    calc
      ‖x‖ * |f₀ (TauCeti.sphereDirection e x)|
        ≤ ‖x‖ * (Real.sqrt 2 * (L : ℝ)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖x‖ * (Real.sqrt 3 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 L.coe_nonneg) (norm_nonneg _)
      _ = Real.sqrt 3 * (L : ℝ) * ‖x‖ := by ring
  -- Nonzero `x, y`: WLOG `‖x‖ ≤ ‖y‖` by symmetry.
  have hmain (p q : E) (hp : p ≠ 0) (hq : q ≠ 0) (hle : ‖p‖ ≤ ‖q‖) :
      |‖p‖ * f₀ (TauCeti.sphereDirection e p) - ‖q‖ * f₀ (TauCeti.sphereDirection e q)| ≤
        Real.sqrt 3 * (L : ℝ) * ‖p - q‖ := by
    set u := TauCeti.sphereDirection e p
    set v := TauCeti.sphereDirection e q
    have hp_eq : p = ‖p‖ • (u : E) := by
      dsimp only [u]
      rw [TauCeti.coe_sphereDirection_of_ne_zero e hp, NormedSpace.norm_smul_normalize]
    have hq_eq : q = ‖q‖ • (v : E) := by
      dsimp only [v]
      rw [TauCeti.coe_sphereDirection_of_ne_zero e hq, NormedSpace.norm_smul_normalize]
    have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv1 : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hgeom : ‖p - q‖ ^ 2 = (‖p‖ - ‖q‖) ^ 2 + ‖p‖ * ‖q‖ * ‖(u : E) - (v : E)‖ ^ 2 := by
      conv_lhs => rw [hp_eq, hq_eq]
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), hu1, hv1, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hsplit : ‖p‖ * f₀ u - ‖q‖ * f₀ v = ‖p‖ * (f₀ u - f₀ v) + (‖p‖ - ‖q‖) * f₀ v := by ring
    have hlip_uv : |f₀ u - f₀ v| ≤ (L : ℝ) * ‖(u : E) - (v : E)‖ := by
      simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using hf₀.dist_le_mul u v
    have hstep1 : |‖p‖ * f₀ u - ‖q‖ * f₀ v| ≤
        (L : ℝ) * (‖p‖ * ‖(u : E) - (v : E)‖) + (Real.sqrt 2 * (L : ℝ)) * |‖p‖ - ‖q‖| := by
      rw [hsplit]
      calc
        |‖p‖ * (f₀ u - f₀ v) + (‖p‖ - ‖q‖) * f₀ v|
          ≤ |‖p‖ * (f₀ u - f₀ v)| + |(‖p‖ - ‖q‖) * f₀ v| := abs_add_le _ _
        _ = ‖p‖ * |f₀ u - f₀ v| + |‖p‖ - ‖q‖| * |f₀ v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
        _ ≤ ‖p‖ * ((L : ℝ) * ‖(u : E) - (v : E)‖) + |‖p‖ - ‖q‖| * (Real.sqrt 2 * (L : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hlip_uv (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hbdd v) (abs_nonneg _))
        _ = (L : ℝ) * (‖p‖ * ‖(u : E) - (v : E)‖) + (Real.sqrt 2 * (L : ℝ)) * |‖p‖ - ‖q‖| := by
            ring
    have hsq : |‖p‖ * f₀ u - ‖q‖ * f₀ v| ^ 2 ≤ (Real.sqrt 3 * (L : ℝ) * ‖p - q‖) ^ 2 := by
      have hp_sq : ‖p‖ ^ 2 ≤ ‖p‖ * ‖q‖ := by nlinarith [norm_nonneg p]
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hstep1 2
      -- Cauchy–Schwarz: `(A C + B D)^2 ≤ (A^2 + B^2)(C^2 + D^2)`.
      have hcs : ((L : ℝ) * (‖p‖ * ‖(u : E) - (v : E)‖) +
          (Real.sqrt 2 * (L : ℝ)) * |‖p‖ - ‖q‖|) ^ 2 ≤
          ((L : ℝ) ^ 2 + (Real.sqrt 2 * (L : ℝ)) ^ 2) *
            ((‖p‖ * ‖(u : E) - (v : E)‖) ^ 2 + |‖p‖ - ‖q‖| ^ 2) := by
        nlinarith [sq_nonneg ((L : ℝ) * |‖p‖ - ‖q‖| -
          (Real.sqrt 2 * (L : ℝ)) * (‖p‖ * ‖(u : E) - (v : E)‖))]
      have hL2 : (L : ℝ) ^ 2 + (Real.sqrt 2 * (L : ℝ)) ^ 2 = 3 * (L : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hgeom_le : (‖p‖ * ‖(u : E) - (v : E)‖) ^ 2 + |‖p‖ - ‖q‖| ^ 2 ≤ ‖p - q‖ ^ 2 := by
        rw [hgeom, mul_pow, sq_abs]
        nlinarith [sq_nonneg ‖(u : E) - (v : E)‖]
      have hrhs_eq : (Real.sqrt 3 * (L : ℝ) * ‖p - q‖) ^ 2 = 3 * (L : ℝ) ^ 2 * ‖p - q‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hrhs_eq]
      exact hsq1.trans (hcs.trans (by
        rw [hL2]; exact mul_le_mul_of_nonneg_left hgeom_le (by positivity)))
    exact le_of_sq_le_sq hsq (by positivity)
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact hmain x y hx hy hxy
  · rw [abs_sub_comm, norm_sub_rev]
    exact hmain y x hy hx hyx

/-- **Sub-Gaussian concentration on the unit sphere**:
for any `L`-Lipschitz function `f : sphere (0 : E) 1 → ℝ` on a finite-dimensional real inner
product space `E` of dimension `M = finrank ℝ E ≥ 2`, `f - 𝔼 f` is sub-Gaussian under
`uniformSphereMeasure E` with variance proxy `3 π² L² / (4 (M - 1))`. -/
theorem hasSubgaussianMGF_uniformSphere_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hM : 2 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) 1 → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    let c : ℝ≥0 :=
      (3 * NNReal.pi ^ 2 * L ^ 2) / (4 * ⟨(Module.finrank ℝ E : ℝ) - 1, by
        have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hM
        linarith⟩)
    HasSubgaussianMGF (fun u ↦ f u -
      ∫ w, f w ∂uniformSphereMeasure E) c (uniformSphereMeasure E) := by
  intro c
  have hNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set σ := uniformSphereMeasure E
  set γ := stdGaussian E
  -- Pick any fixed unit vector `e : sphere (0 : E) 1` for `sphereDirection`.
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : Metric.sphere (0 : E) 1 :=
    ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
  let f₀ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ f u - ∫ w, f w ∂σ
  have hf₀_lip : LipschitzWith L f₀ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simpa [f₀, Real.dist_eq] using hf.dist_le_mul u v
  have hf₀_bdd : ∀ u, |f₀ u| ≤ Real.sqrt 2 * (L : ℝ) := abs_sub_mean_uniformSphere_le hf
  have hf₀_mean : ∫ u, f₀ u ∂σ = 0 := by
    have hf_int : Integrable f σ := hf.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    simp [f₀, integral_sub hf_int (integrable_const _), probReal_univ]
  let g : E → ℝ := fun x ↦ ‖x‖ * f₀ (TauCeti.sphereDirection e x)
  have hg_lip : LipschitzWith (⟨Real.sqrt 3, Real.sqrt_nonneg 3⟩ * L) g :=
    lipschitzWith_homogExtension e hf₀_lip hf₀_bdd
  -- Step 1: `g` has mean zero and Gaussian concentration under `γ = stdGaussian E`.
  have hprod := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  let Φ : E → Metric.sphere (0 : E) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)
  have hΦ_meas : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  set χm := chiMeasure (Module.finrank ℝ E) 1
  have : IsProbabilityMeasure χm :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hchi_int : Integrable (fun r : ℝ ↦ r) χm := by
    dsimp only [χm]
    rw [← TauCeti.Probability.stdGaussian_map_norm E]
    rw [integrable_map_measure (by fun_prop) measurable_norm.aemeasurable]
    have hsg_n := hasSubgaussianMGF_stdGaussian_of_lipschitzWith
      (by simpa using lipschitzWith_one_norm (E := E))
    have hadd := hsg_n.integrable.add (integrable_const (∫ y : E, ‖y‖ ∂γ))
    refine hadd.congr (.of_forall fun x ↦ ?_)
    simp [γ]
  have hg_mean : ∫ x, g x ∂γ = 0 := by
    have hprod_int : Integrable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 * f₀ p.1) (σ.prod χm)
      := by
      have hf₀_int : Integrable f₀ σ := hf₀_lip.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      simpa [mul_comm] using hf₀_int.mul_prod hchi_int
    have hmap_eq : ∫ x, g x ∂γ = ∫ p, p.2 * f₀ p.1 ∂(σ.prod χm) := by
      have hmeas_map : AEStronglyMeasurable
          (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ p.2 * f₀ p.1) (γ.map Φ) := by
        rw [hprod]; exact hprod_int.aestronglyMeasurable
      rw [← hprod, integral_map hΦ_meas.aemeasurable hmeas_map]
    rw [hmap_eq, integral_prod _ hprod_int]
    simp_rw [integral_mul_const, integral_const_mul, hf₀_mean, mul_zero]
  have hsg_g := hasSubgaussianMGF_stdGaussian_of_lipschitzWith hg_lip
  rw [hg_mean] at hsg_g
  simp only [sub_zero] at hsg_g
  -- Step 2: Radius expectation `μR = ∫ r ∂χm` satisfies `μR² ≥ M - 1 ≥ 1 > 0`.
  set μR : ℝ := ∫ r, r ∂χm
  have hμR_eq : μR = ∫ x : E, ‖x‖ ∂γ := by
    dsimp only [μR, χm]
    rw [← TauCeti.Probability.stdGaussian_map_norm E,
      integral_map measurable_norm.aemeasurable (by fun_prop)]
  have hμR_nn : 0 ≤ μR := by
    rw [hμR_eq]; exact integral_nonneg fun x ↦ norm_nonneg x
  have hM1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hM
    linarith
  have hμR_sq : (Module.finrank ℝ E : ℝ) - 1 ≤ μR ^ 2 := by
    rw [hμR_eq]; exact sq_integral_norm_stdGaussian_ge
  have hμR_pos : 0 < μR := by
    by_contra hle
    have h0 : μR = 0 := le_antisymm (not_lt.mp hle) hμR_nn
    rw [h0] at hμR_sq; norm_num at hμR_sq; linarith
  -- Step 3: Jensen's inequality in the independent radius `r` gives the sphere MGF bound!
  refine ⟨fun s ↦ ((Real.continuous_exp.comp
      (continuous_const.mul (hf.continuous.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), fun s ↦ ?_⟩
  set t := s / μR
  have hts : t * μR = s := div_mul_cancel₀ s hμR_pos.ne'
  have hint_prod (t' : ℝ) :
      Integrable (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ Real.exp (t' * (p.2 * f₀ p.1)))
        (σ.prod χm) := by
    have hcont_p : Continuous (fun p : Metric.sphere (0 : E) 1 × ℝ ↦
        Real.exp (t' * (p.2 * f₀ p.1))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.mul (hf₀_lip.continuous.comp continuous_fst)))
    rw [← hprod, integrable_map_measure hcont_p.aestronglyMeasurable hΦ_meas.aemeasurable]
    exact hsg_g.integrable_exp_mul t'
  have hjensen_u (u : Metric.sphere (0 : E) 1) :
      Real.exp (s * f₀ u) ≤ ∫ r, Real.exp (t * (r * f₀ u)) ∂χm := by
    have hlin : s * f₀ u = ∫ r, (t * f₀ u) * r ∂χm := by
      rw [integral_const_mul, ← hts]; ring
    have hint_r : Integrable (fun r : ℝ ↦ Real.exp ((t * f₀ u) * r)) χm := by
      -- Since `‖x‖` is 1-Lipschitz under `stdGaussian`, `exp(a * r)` is integrable under `χm`.
      dsimp only [χm]
      rw [← TauCeti.Probability.stdGaussian_map_norm E,
        integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
          measurable_norm.aemeasurable]
      have hsg_norm := hasSubgaussianMGF_stdGaussian_of_lipschitzWith
        (by simpa using lipschitzWith_one_norm (E := E))
      have hint := (hsg_norm.integrable_exp_mul (t * f₀ u)).const_mul
        (Real.exp ((t * f₀ u) * ∫ y : E, ‖y‖ ∂γ))
      refine hint.congr (.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, ← Real.exp_add]
      congr 1; ring
    have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) (hchi_int.const_mul (t * f₀ u))
      (by simpa [Function.comp_def] using hint_r)
    rw [← hlin] at hj
    refine hj.trans_eq (integral_congr_ae (.of_forall fun r ↦ ?_))
    dsimp only [Function.comp_apply]
    congr 1; ring
  have hstep : mgf f₀ σ s ≤ mgf g γ t := by
    have hint_f₀ : Integrable (fun u ↦ Real.exp (s * f₀ u)) σ :=
      (Real.continuous_exp.comp
        (continuous_const.mul hf₀_lip.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    calc
      mgf f₀ σ s = ∫ u, Real.exp (s * f₀ u) ∂σ := rfl
      _ ≤ ∫ u, ∫ r, Real.exp (t * (r * f₀ u)) ∂χm ∂σ :=
          integral_mono hint_f₀ (hint_prod t).integral_prod_left hjensen_u
      _ = ∫ p, Real.exp (t * (p.2 * f₀ p.1)) ∂(σ.prod χm) :=
          (integral_prod _ (hint_prod t)).symm
      _ = ∫ x, Real.exp (t * g x) ∂γ := by
          have hmeas_p : AEStronglyMeasurable
              (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ Real.exp (t * (p.2 * f₀ p.1))) (γ.map Φ) := by
            rw [hprod]; exact (hint_prod t).aestronglyMeasurable
          rw [← hprod, integral_map hΦ_meas.aemeasurable hmeas_p]
      _ = mgf g γ t := rfl
  refine hstep.trans ((hsg_g.mgf_le t).trans ?_)
  refine Real.exp_le_exp.mpr ?_
  let k3 : ℝ≥0 := ⟨Real.sqrt 3, Real.sqrt_nonneg 3⟩
  let m1 : ℝ≥0 := ⟨(Module.finrank ℝ E : ℝ) - 1, hM1_pos.le⟩
  have hcoe3 : (k3 : ℝ) = Real.sqrt 3 := rfl
  have hlhs : (((NNReal.pi ^ 2 / 4 * (k3 * L) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) =
      3 * Real.pi ^ 2 * (L : ℝ) ^ 2 * s ^ 2 / (8 * μR ^ 2) := by
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_real_pi]
    rw [hcoe3, mul_pow, Real.sq_sqrt (by norm_num)]
    dsimp [t]
    rw [div_pow]
    ring
  have hcoem : (((4 : ℝ≥0) * m1 : ℝ≥0) : ℝ) = 4 * ((Module.finrank ℝ E : ℝ) - 1) := rfl
  have hrhs : ((c : ℝ) * s ^ 2 / 2) =
      3 * Real.pi ^ 2 * (L : ℝ) ^ 2 * s ^ 2 / (8 * ((Module.finrank ℝ E : ℝ) - 1)) := by
    have hc_coe : (c : ℝ) =
        (3 * Real.pi ^ 2 * (L : ℝ) ^ 2) / (4 * ((Module.finrank ℝ E : ℝ) - 1)) := by
      dsimp only [c]
      change (((3 * NNReal.pi ^ 2 * L ^ 2) / (4 * m1) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_div, hcoem]
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_real_pi]
    rw [hc_coe]
    field_simp [hM1_pos.ne']
    ring
  rw [hlhs, hrhs]
  have hnum : 0 ≤ 3 * Real.pi ^ 2 * (L : ℝ) ^ 2 * s ^ 2 := by positivity
  exact div_le_div_of_nonneg_left hnum (by positivity) (by linarith)

/-- **Lévy's Lemma on a real unit sphere** (dimension `M ≥ 2`):
for any `L`-Lipschitz `f : sphere (0 : E) 1 → ℝ` (`L > 0`) and `ε ≥ 0`,
`σ {v | |f v - 𝔼 f| ≥ ε} ≤ 2 exp(-2 (M - 1) ε² / (3 π² L²))`. -/
theorem levy_lemma_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hM : 2 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : E) 1 → ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ)) (hf : LipschitzWith L f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real {v | ε ≤ |f v - ∫ w, f w ∂uniformSphereMeasure E|} ≤
      2 * Real.exp (-(2 * ((Module.finrank ℝ E : ℝ) -
        1) * ε ^ 2) / (3 * Real.pi ^ 2 * (L : ℝ) ^ 2)) := by
  have hsg := hasSubgaussianMGF_uniformSphere_of_lipschitzWith hM hf
  set σ := uniformSphereMeasure E
  set m := ∫ w, f w ∂σ
  have hsplit : {v | ε ≤ |f v - m|} ⊆ {v | ε ≤ f v - m} ∪ {v | ε ≤ -(f v - m)} := by
    intro v hv
    change ε ≤ |f v - m| at hv
    rw [le_abs'] at hv
    rcases hv with h | h
    · exact Or.inr (by change ε ≤ -(f v - m); linarith)
    · exact Or.inl h
  have hM1 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hM
    linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let m1 : ℝ≥0 := ⟨(Module.finrank ℝ E : ℝ) - 1, hM1.le⟩
  have hcoem : (((4 : ℝ≥0) * m1 : ℝ≥0) : ℝ) = 4 * ((Module.finrank ℝ E : ℝ) - 1) := rfl
  have hexp_eq :
      -ε ^ 2 / (2 * ((3 * NNReal.pi ^ 2 * L ^ 2) / (4 * m1) : ℝ≥0)) =
        -(2 * ((Module.finrank ℝ E : ℝ) - 1) * ε ^ 2) / (3 * Real.pi ^ 2 * (L : ℝ) ^ 2) := by
    rw [NNReal.coe_div, hcoem]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_real_pi]
    field_simp [hM1.ne', hpi.ne', hL.ne']
    ring
  calc
    σ.real {v | ε ≤ |f v - m|}
      ≤ σ.real {v | ε ≤ f v - m} + σ.real {v | ε ≤ -(f v - m)} :=
        (measureReal_mono hsplit).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(2 * ((Module.finrank ℝ E : ℝ) - 1) * ε ^ 2) /
          (3 * Real.pi ^ 2 * (L : ℝ) ^ 2)) +
        Real.exp (-(2 * ((Module.finrank ℝ E : ℝ) - 1) * ε ^ 2) /
          (3 * Real.pi ^ 2 * (L : ℝ) ^ 2)) := by
        rw [← hexp_eq]
        exact add_le_add (hsg.measure_ge_le hε) (hsg.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-(2 * ((Module.finrank ℝ E : ℝ) - 1) * ε ^ 2) /
          (3 * Real.pi ^ 2 * (L : ℝ) ^ 2)) := by ring

/-- **Lévy's Lemma on an `N`-dimensional complex Hilbert space (`lem:levy`, `main.tex:575-580`)**:
for any `L`-Lipschitz `f : sphere (0 : ℂ^N) 1 → ℝ` (`N ≥ 1`, `L > 0`) and `ε ≥ 0`,
`Pr { |f(v) - 𝔼[f]| ≥ ε } ≤ 2 exp(-2 N ε² / (3 π² L²)) ≤ 2 exp(-N ε² / (9 π³ L²))`.
(This proves both the tighter Gaussian-extension bound and Watrous's `9 π³ L²` bound.) -/
theorem levy_lemma_complex_tight {N : ℕ} (hN : 1 ≤ N)
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ))
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin N))).real
        {v | ε ≤ |f v - ∫ w, f w ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin N))|} ≤
      2 * Real.exp (-(2 * (N : ℝ) * ε ^ 2) / (3 * Real.pi ^ 2 * (L : ℝ) ^ 2)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin N)) = 2 * N := by
    have h := (TauCeti.complexEuclideanRealLinearIsometryEquiv N).toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin] at h
  have hM : 2 ≤ Module.finrank ℝ (EuclideanSpace ℂ (Fin N)) := by omega
  have h := levy_lemma_sphere hM hL hf hε
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [hfin]
  have hN_le : (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast; linarith
  have hdenom : 0 < 3 * Real.pi ^ 2 * (L : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hdenom]
  nlinarith [sq_nonneg ε]

/-- **Lemma (`lem:levy`, `main.tex:575-580`, Watrous constant `9 π³ L²`)**:
for any `L`-Lipschitz `f` on the unit sphere of `ℂ^N` (`N ≥ 1`, `L > 0`) and `ε ≥ 0`,
`Pr { |f(v) - 𝔼[f]| ≥ ε } ≤ 2 exp(-N ε² / (9 π³ L²))`. -/
theorem levy_lemma {N : ℕ} (hN : 1 ≤ N)
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ} {L : ℝ≥0} (hL : 0 < (L : ℝ))
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin N))).real
        {v | ε ≤ |f v - ∫ w, f w ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin N))|} ≤
      2 * Real.exp (-((N : ℝ) * ε ^ 2) / (9 * Real.pi ^ 3 * (L : ℝ) ^ 2)) := by
  refine (levy_lemma_complex_tight hN hL hf hε).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hd1 : 0 < 3 * Real.pi ^ 2 * (L : ℝ) ^ 2 := by positivity
  have hd2 : 0 < 9 * Real.pi ^ 3 * (L : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hN0 : 0 ≤ (N : ℝ) * ε ^ 2 := by positivity
  have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hL_sq : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hL
  have hprod : 0 < Real.pi ^ 2 * (L : ℝ) ^ 2 := mul_pos hpi_sq hL_sq
  have h1 : 3 * (Real.pi ^ 2 * (L : ℝ) ^ 2) ≤ 18 * Real.pi * (Real.pi ^ 2 * (L : ℝ) ^ 2) := by
    nlinarith
  nlinarith [mul_nonneg hN0 (sub_nonneg.mpr h1)]


end Papers.arxiv_2601_11040
