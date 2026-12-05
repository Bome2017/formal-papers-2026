module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17166.Defs
public import Papers.arxiv_2601_17166.OrnsteinUhlenbeckSemigroup

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Ornstein–Uhlenbeck Generator, Carré du Champ, and Gaussian Integration by Parts

This module develops the differential generator `ouGenerator`, the carré du champ `ouGamma`,
`ouCore` invariance under `ouSemigroup` and `ouGenerator`, `L^2` generator identification on
`ouCore`, Gaussian Stein integration by parts, and `L^2` contraction for the multidimensional
Ornstein–Uhlenbeck semigroup on `OUSpace n := EuclideanSpace ℝ (Fin (n + 2))`.

## Main declarations

* `Papers.arxiv_2601_17166.ouGenerator`: the Ornstein–Uhlenbeck generator
  `L f x = Δ f x - ⟪x, ∇ f x⟫_ℝ`, with smoothness, locality, and core invariance.
* `Papers.arxiv_2601_17166.ouCore_semigroup`: invariance of `ouCore n` under `ouSemigroup n t`
  for `t ≥ 0`.
* `Papers.arxiv_2601_17166.ouGamma`, `Papers.arxiv_2601_17166.ouCore_inDomain`,
  `Papers.arxiv_2601_17166.ouCore_l2Generator_ae`, and
  `Papers.arxiv_2601_17166.ouGamma_tendsto_core`: `L^2` generator identification and the
  carré du champ semigroup limit on `ouCore n`.
* `Papers.arxiv_2601_17166.ouCore_stein`, `Papers.arxiv_2601_17166.ouCore_ibp_generator`,
  `Papers.arxiv_2601_17166.dirichletForm_ouCore`, and
  `Papers.arxiv_2601_17166.ouL2Semigroup_norm_le`: Gaussian integration by parts, Dirichlet
  form evaluation on `ouCore n`, and `L^2` contractivity under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`):
  * Intended-domain witness for Assumptions 2.1–2.2 (`\label{ass:D}` and Section 2.1) on
    `ℝ^{n+2}` (`n + 2 ≥ 2`) with the standard Gaussian invariant measure.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Ornstein–Uhlenbeck generator and invariance of `ouCore` -/

section OUGenerator

variable {n : ℕ}

/-- Inner product with the Euclidean gradient equals the Fréchet derivative. -/
theorem inner_gradient_apply (f : OUSpace n → ℝ) (x v : OUSpace n) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- The multidimensional Ornstein–Uhlenbeck differential generator
`L f x = Δ f x - ⟪x, ∇ f x⟫_ℝ` on `OUSpace n`. -/
def ouGenerator (n : ℕ) (f : OUSpace n → ℝ) (x : OUSpace n) : ℝ :=
  Δ f x - ⟪x, gradient f x⟫_ℝ

/-- Defining formula for `ouGenerator`. -/
theorem ouGenerator_def (n : ℕ) (f : OUSpace n → ℝ) :
    ouGenerator n f = fun x ↦ Δ f x - ⟪x, gradient f x⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `ouGenerator`. -/
@[simp]
theorem ouGenerator_apply (n : ℕ) (f : OUSpace n → ℝ) (x : OUSpace n) :
    ouGenerator n f x = Δ f x - ⟪x, gradient f x⟫_ℝ := by
  rfl

/-- Smoothness of `ouGenerator n f` for smooth `f : OUSpace n → ℝ`. -/
theorem ouGenerator_smooth {f : OUSpace n → ℝ}
    (hf : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ (ouGenerator n f) := by
  have hf_diff : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf
  refine contMDiff_iff_contDiff.mpr ?_
  exact (hf_diff.laplacian (m := ∞) (by simp)).sub
    (contDiff_id.inner ℝ (hf_diff.gradient_right (m := ∞) (by simp)))

/-- Locality of `ouGenerator n`: `L f x` depends only on the germ of `f` at `x`. -/
theorem ouGenerator_local {f g : OUSpace n → ℝ} {x : OUSpace n}
    (_hf : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ f)
    (_hg : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ g)
    (hfg : f =ᶠ[𝓝 x] g) :
    ouGenerator n f x = ouGenerator n g x := by
  have hfd_ev : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := hfg.fderiv
  have hfd_eq : fderiv ℝ f x = fderiv ℝ g x := hfd_ev.eq_of_nhds
  have hgrad_eq : gradient f x = gradient g x := by simp only [gradient, hfd_eq]
  have hΔ_eq : Δ f x = Δ g x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd_ev.fderiv.eq_of_nhds]
  simp only [ouGenerator_apply, hΔ_eq, hgrad_eq]

/-- Polynomial weight `(1 + ‖x‖) ^ N` is integrable against `ouMeasure n`. -/
theorem polyBound_integrable_ou (n N : ℕ) :
    Integrable (fun x : OUSpace n ↦ (1 + ‖x‖) ^ N) (ouMeasure n) := by
  have hmem : MemLp (fun x : OUSpace n ↦ ‖x‖) (N : ℝ≥0∞) (ouMeasure n) := by
    simpa using (IsGaussian.memLp_id (μ := ouMeasure n) (p := (N : ℝ≥0∞)) (by simp)).norm
  have hadd : MemLp (fun x : OUSpace n ↦ 1 + ‖x‖) (N : ℝ≥0∞) (ouMeasure n) :=
    (memLp_const (1 : ℝ)).add hmem
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hpow := hadd.integrable_norm_rpow (p := (N : ℝ≥0∞)) (by simp [hN]) (by simp)
    refine hpow.congr (ae_of_all _ fun x ↦ ?_)
    have hx : 0 ≤ 1 + ‖x‖ := by positivity
    simp [Real.norm_of_nonneg hx, Real.rpow_natCast]

private lemma integrable_and_integral_sum_ou {ι : Type*} (s : Finset ι) {F : ι → OUSpace n → ℝ}
    (hF : ∀ i ∈ s, Integrable (F i) (ouMeasure n)) :
    Integrable (fun y ↦ ∑ i ∈ s, F i y) (ouMeasure n) ∧
      ∫ y, (∑ i ∈ s, F i y) ∂(ouMeasure n) = ∑ i ∈ s, ∫ y, F i y ∂(ouMeasure n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
      have h1 := hF a (Finset.mem_insert_self a s)
      have ⟨h2, h2eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨h1.add h2, by rw [integral_add h1 h2, h2eq]⟩

/-- Constant functions belong to `ouCore n`. -/
theorem ouCore_const (c : ℝ) : (fun _ : OUSpace n ↦ c) ∈ ouCore n := by
  rw [mem_ouCore_iff]
  refine ⟨contDiff_const, fun k ↦ ?_⟩
  rcases k with _ | k
  · exact ⟨|c|, 0, abs_nonneg c, fun _ ↦ by simp [norm_iteratedFDeriv_zero]⟩
  · exact ⟨0, 0, le_rfl, fun _ ↦ by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]⟩

private lemma ouCore_sum {ι : Type*} (s : Finset ι) {f : ι → OUSpace n → ℝ}
    (hf : ∀ i ∈ s, f i ∈ ouCore n) : (fun x ↦ ∑ i ∈ s, f i x) ∈ ouCore n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ouCore_const (n := n) 0)
  | insert a s ha ih =>
      have hsplit : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsplit]
      exact ouCore_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ouCore_clm (L : OUSpace n →L[ℝ] ℝ) : (fun x ↦ L x) ∈ ouCore n := by
  rw [mem_ouCore_iff]
  refine ⟨L.contDiff, fun k ↦ ?_⟩
  rcases k with _ | _ | k
  · refine ⟨‖L‖, 1, norm_nonneg L, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_one]
    exact (L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (norm_nonneg L))
  · refine ⟨‖L‖, 0, norm_nonneg L, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_one, L.fderiv, pow_zero, mul_one]
  · refine ⟨0, 0, le_rfl, fun x ↦ ?_⟩
    have h1 : fderiv ℝ (fun y ↦ L y) = fun _ ↦ L := by ext y v; simp
    have h0 : ‖iteratedFDeriv ℝ (k + 2) (fun y ↦ L y) x‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv, h1,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) _, Pi.zero_apply, norm_zero]
    linarith

private lemma clm_comp_iteratedFDeriv_mem_ouCore {m : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ OUSpace n) ℝ →L[ℝ] ℝ)
    {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    (fun x ↦ T (iteratedFDeriv ℝ m f x)) ∈ ouCore n := by
  rw [mem_ouCore_iff] at hf ⊢
  have hcd_m : ContDiff ℝ ∞ (iteratedFDeriv ℝ m f) := hf.1.iteratedFDeriv_right (m := ∞) (by simp)
  refine ⟨T.contDiff.comp hcd_m, fun k ↦ ?_⟩
  obtain ⟨C, N, hC, hbd⟩ := hf.2 (k + m)
  refine ⟨‖T‖ * C, N, mul_nonneg (norm_nonneg T) hC, fun x ↦ ?_⟩
  have hcomp :
      iteratedFDeriv ℝ k (T ∘ iteratedFDeriv ℝ m f) x =
        T.compContinuousMultilinearMap (iteratedFDeriv ℝ k (iteratedFDeriv ℝ m f) x) :=
    T.iteratedFDeriv_comp_left (n := ∞) (i := k) hcd_m.contDiffAt (by simp)
  change ‖iteratedFDeriv ℝ k (T ∘ iteratedFDeriv ℝ m f) x‖ ≤ _
  rw [hcomp]
  calc ‖T.compContinuousMultilinearMap (iteratedFDeriv ℝ k (iteratedFDeriv ℝ m f) x)‖
      ≤ ‖T‖ * ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m f) x‖ :=
        T.norm_compContinuousMultilinearMap_le _
    _ = ‖T‖ * ‖iteratedFDeriv ℝ (k + m) f x‖ := by rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
    _ ≤ ‖T‖ * (C * (1 + ‖x‖) ^ N) := mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg T)
    _ = ‖T‖ * C * (1 + ‖x‖) ^ N := by ring

/-- Directional Fréchet derivatives of `ouCore n` functions belong to `ouCore n`. -/
theorem fderiv_apply_mem_ouCore {f : OUSpace n → ℝ} (hf : f ∈ ouCore n)
    (v : OUSpace n) : (fun x ↦ fderiv ℝ f x v) ∈ ouCore n := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ OUSpace n) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ OUSpace n) ℝ ![v]
  have heq : (fun x ↦ fderiv ℝ f x v) = fun x ↦ T (iteratedFDeriv ℝ 1 f x) := by
    ext x; simp [T, iteratedFDeriv_one_apply]
  rw [heq]
  exact clm_comp_iteratedFDeriv_mem_ouCore T hf

/-- Invariance of `ouCore n` under the Ornstein–Uhlenbeck generator `ouGenerator n`. -/
theorem ouCore_generator {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    ouGenerator n f ∈ ouCore n := by
  let b := stdOrthonormalBasis ℝ (OUSpace n)
  let TΔ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ OUSpace n) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ OUSpace n) ℝ ![b i, b i]
  have hΔ_mem : Δ f ∈ ouCore n := by
    have heq : Δ f = fun x ↦ TΔ (iteratedFDeriv ℝ 2 f x) := by
      ext x; exact TauCeti.laplacian_eq_traceL_iteratedFDeriv f x
    rw [heq]
    exact clm_comp_iteratedFDeriv_mem_ouCore TΔ hf
  have hdrift_mem : (fun x : OUSpace n ↦ ⟪x, gradient f x⟫_ℝ) ∈ ouCore n := by
    have heq : (fun x : OUSpace n ↦ ⟪x, gradient f x⟫_ℝ) =
        fun x ↦ ∑ i, (fun y ↦ ⟪b i, y⟫_ℝ) x * (fun y ↦ fderiv ℝ f y (b i)) x := by
      ext x
      have hx_rep : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
      calc ⟪x, gradient f x⟫_ℝ
          = ⟪∑ i, ⟪b i, x⟫_ℝ • b i, gradient f x⟫_ℝ := by rw [← hx_rep]
        _ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, gradient f x⟫_ℝ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_left]
        _ = ∑ i, (fun y ↦ ⟪b i, y⟫_ℝ) x * (fun y ↦ fderiv ℝ f y (b i)) x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; rw [real_inner_comm, inner_gradient_apply]
    rw [heq]
    exact ouCore_sum Finset.univ fun i _ ↦
      ouCore_mul (ouCore_clm (innerSL ℝ (b i))) (fderiv_apply_mem_ouCore hf (b i))
  have hgen : ouGenerator n f = Δ f + (-1 : ℝ) • (fun x ↦ ⟪x, gradient f x⟫_ℝ) := by
    ext x; simp [sub_eq_add_neg]
  rw [hgen]
  exact ouCore_add hΔ_mem (ouCore_smul (-1) hdrift_mem)

private lemma polyBound_affine_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (x y : OUSpace n) (N : ℕ) :
    (1 + ‖a • x + b • y‖) ^ N ≤ (1 + ‖x‖) ^ N * (1 + ‖y‖) ^ N := by
  have hnorm : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = |a| * ‖x‖ + |b| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖x‖ + 1 * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg x))
          (mul_le_mul_of_nonneg_right hb (norm_nonneg y))
      _ = ‖x‖ + ‖y‖ := by ring
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x, norm_nonneg y, hnorm]) N

private lemma continuous_affine_ou (v : OUSpace n) (b : ℝ) :
    Continuous (fun y : OUSpace n ↦ v + b • y) :=
  continuous_const.add (continuous_id.const_smul b)

private lemma hasFDerivAt_mehler_integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    {F : OUSpace n → G} (hF_diff : ContDiff ℝ ∞ F)
    (hF_bd : ∀ m : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ z : OUSpace n, ‖iteratedFDeriv ℝ m F z‖ ≤ C * (1 + ‖z‖) ^ N)
    (x₀ : OUSpace n) :
    HasFDerivAt (fun x ↦ ∫ y, F (a • x + b • y) ∂(ouMeasure n))
      (∫ y, a • fderiv ℝ F (a • x₀ + b • y) ∂(ouMeasure n)) x₀ := by
  obtain ⟨C₀, N₀, hC₀, hbd₀⟩ := hF_bd 0
  obtain ⟨C₁, N₁, hC₁, hbd₁⟩ := hF_bd 1
  let B : OUSpace n → ℝ := fun y ↦ C₁ * (2 + ‖x₀‖) ^ N₁ * (1 + ‖y‖) ^ N₁
  have hB_int : Integrable B (ouMeasure n) :=
    (polyBound_integrable_ou n N₁).const_mul (C₁ * (2 + ‖x₀‖) ^ N₁)
  have hmeas_F : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun y ↦ F (a • x + b • y)) (ouMeasure n) :=
    Eventually.of_forall fun x ↦
      (hF_diff.continuous.comp (continuous_affine_ou (a • x) b)).aestronglyMeasurable
  have hint_x₀ : Integrable (fun y ↦ F (a • x₀ + b • y)) (ouMeasure n) := by
    refine ((polyBound_integrable_ou n N₀).const_mul (C₀ * (1 + ‖x₀‖) ^ N₀)).mono'
      (hF_diff.continuous.comp (continuous_affine_ou (a • x₀) b)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have h0 := hbd₀ (a • x₀ + b • y); rw [norm_iteratedFDeriv_zero] at h0
    calc ‖F (a • x₀ + b • y)‖ ≤ C₀ * (1 + ‖a • x₀ + b • y‖) ^ N₀ := h0
      _ ≤ C₀ * ((1 + ‖x₀‖) ^ N₀ * (1 + ‖y‖) ^ N₀) :=
        mul_le_mul_of_nonneg_left (polyBound_affine_le ha hb x₀ y N₀) hC₀
      _ = C₀ * (1 + ‖x₀‖) ^ N₀ * (1 + ‖y‖) ^ N₀ := by ring
  have hmeas_F' :
      AEStronglyMeasurable (fun y ↦ a • fderiv ℝ F (a • x₀ + b • y)) (ouMeasure n) :=
    (((hF_diff.continuous_fderiv (by simp)).comp
      (continuous_affine_ou (a • x₀) b)).const_smul a).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂ouMeasure n, ∀ x ∈ ball x₀ 1,
      ‖a • fderiv ℝ F (a • x + b • y)‖ ≤ B y := by
    refine ae_of_all _ fun y x hx ↦ ?_
    have h1 := hbd₁ (a • x + b • y); rw [norm_iteratedFDeriv_one] at h1
    have hx_le : 1 + ‖x‖ ≤ 2 + ‖x₀‖ := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        simpa [add_sub_cancel] using norm_add_le x₀ (x - x₀)
      linarith
    calc ‖a • fderiv ℝ F (a • x + b • y)‖
        = |a| * ‖fderiv ℝ F (a • x + b • y)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C₁ * (1 + ‖a • x + b • y‖) ^ N₁) :=
        mul_le_mul ha h1 (norm_nonneg _) zero_le_one
      _ ≤ C₁ * ((1 + ‖x‖) ^ N₁ * (1 + ‖y‖) ^ N₁) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (polyBound_affine_le ha hb x y N₁) hC₁
      _ ≤ C₁ * ((2 + ‖x₀‖) ^ N₁ * (1 + ‖y‖) ^ N₁) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hx_le N₁) (by positivity)) hC₁
      _ = B y := by ring
  have hdiff : ∀ᵐ y ∂ouMeasure n, ∀ x ∈ ball x₀ 1,
      HasFDerivAt (fun x ↦ F (a • x + b • y)) (a • fderiv ℝ F (a • x + b • y)) x := by
    refine ae_of_all _ fun y x _ ↦ ?_
    have hlin : HasFDerivAt (fun z : OUSpace n ↦ a • z + b • y)
        (a • ContinuousLinearMap.id ℝ (OUSpace n)) x := by
      simpa using ((hasFDerivAt_id x).const_smul a).add_const (b • y)
    have hF_at := (hF_diff.differentiable (by simp) (a • x + b • y)).hasFDerivAt
    have hcomp := hF_at.comp x hlin
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    hmeas_F hint_x₀ hmeas_F' hbound hB_int hdiff

private lemma mehler_integral_contDiff_and_bound (k : ℕ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {F : OUSpace n → G}, ContDiff ℝ ∞ F →
      (∀ m : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
        ∀ z : OUSpace n, ‖iteratedFDeriv ℝ m F z‖ ≤ C * (1 + ‖z‖) ^ N) →
      ContDiff ℝ k (fun x ↦ ∫ y, F (a • x + b • y) ∂(ouMeasure n)) ∧
        ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
          ∀ x : OUSpace n,
            ‖iteratedFDeriv ℝ k (fun x ↦ ∫ y, F (a • x + b • y) ∂(ouMeasure n)) x‖ ≤
              C * (1 + ‖x‖) ^ N := by
  induction k with
  | zero =>
      intro G _ _ _ F hF_diff hF_bd
      have hdiff : Differentiable ℝ (fun x ↦ ∫ y, F (a • x + b • y) ∂(ouMeasure n)) := fun x ↦
        (hasFDerivAt_mehler_integral ha hb hF_diff hF_bd x).differentiableAt
      refine ⟨contDiff_zero.mpr hdiff.continuous, ?_⟩
      obtain ⟨C₀, N₀, hC₀, hbd₀⟩ := hF_bd 0
      refine ⟨C₀ * ∫ y, (1 + ‖y‖) ^ N₀ ∂(ouMeasure n), N₀,
        mul_nonneg hC₀ (integral_nonneg fun _ ↦ by positivity), fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      calc ‖∫ y, F (a • x + b • y) ∂(ouMeasure n)‖
          ≤ ∫ y, ‖F (a • x + b • y)‖ ∂(ouMeasure n) := norm_integral_le_integral_norm _
        _ ≤ ∫ y, C₀ * (1 + ‖x‖) ^ N₀ * (1 + ‖y‖) ^ N₀ ∂(ouMeasure n) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((polyBound_integrable_ou n N₀).const_mul _) (ae_of_all _ fun y ↦ ?_)
          have h0 := hbd₀ (a • x + b • y); rw [norm_iteratedFDeriv_zero] at h0
          calc ‖F (a • x + b • y)‖ ≤ C₀ * (1 + ‖a • x + b • y‖) ^ N₀ := h0
            _ ≤ C₀ * ((1 + ‖x‖) ^ N₀ * (1 + ‖y‖) ^ N₀) :=
              mul_le_mul_of_nonneg_left (polyBound_affine_le ha hb x y N₀) hC₀
            _ = C₀ * (1 + ‖x‖) ^ N₀ * (1 + ‖y‖) ^ N₀ := by ring
        _ = C₀ * (∫ y, (1 + ‖y‖) ^ N₀ ∂(ouMeasure n)) * (1 + ‖x‖) ^ N₀ := by
          rw [integral_const_mul]; ring
  | succ k ih =>
      intro G _ _ _ F hF_diff hF_bd
      let H : OUSpace n → G := fun x ↦ ∫ y, F (a • x + b • y) ∂(ouMeasure n)
      let F' : OUSpace n → (OUSpace n →L[ℝ] G) := a • fderiv ℝ F
      have hH_fd : ∀ x, fderiv ℝ H x = ∫ y, F' (a • x + b • y) ∂(ouMeasure n) := fun x ↦
        (hasFDerivAt_mehler_integral ha hb hF_diff hF_bd x).fderiv
      have hH_diff : Differentiable ℝ H := fun x ↦
        (hasFDerivAt_mehler_integral ha hb hF_diff hF_bd x).differentiableAt
      have hF'_diff : ContDiff ℝ ∞ F' :=
        (hF_diff.fderiv_right (m := ∞) (by simp)).const_smul a
      have hF'_bd : ∀ m : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
          ∀ z : OUSpace n, ‖iteratedFDeriv ℝ m F' z‖ ≤ C * (1 + ‖z‖) ^ N := by
        intro m
        obtain ⟨C, N, hC, hbd⟩ := hF_bd (m + 1)
        refine ⟨C, N, hC, fun z ↦ ?_⟩
        have hsm : iteratedFDeriv ℝ m F' z = a • iteratedFDeriv ℝ m (fderiv ℝ F) z :=
          iteratedFDeriv_const_smul_apply
            ((hF_diff.fderiv_right (m := ∞) (by simp)).contDiffAt.of_le (mod_cast le_top))
        rw [hsm, norm_smul, Real.norm_eq_abs, norm_iteratedFDeriv_fderiv]
        calc |a| * ‖iteratedFDeriv ℝ (m + 1) F z‖
            ≤ 1 * (C * (1 + ‖z‖) ^ N) := mul_le_mul ha (hbd z) (norm_nonneg _) zero_le_one
          _ = C * (1 + ‖z‖) ^ N := one_mul _
      obtain ⟨hcd, C, N, hC, hbd⟩ := ih hF'_diff hF'_bd
      have hfd_eq : fderiv ℝ H = fun x ↦ ∫ y, F' (a • x + b • y) ∂(ouMeasure n) := funext hH_fd
      have hcd_succ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) H := by
        rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
        exact ⟨hH_diff, by simp, by rwa [hfd_eq]⟩
      refine ⟨hcd_succ, C, N, hC, fun x ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
      exact hbd x

/-- Semigroup invariance of `ouCore n`: for `t ≥ 0`, `f ∈ ouCore n ⟹ P_t f ∈ ouCore n`. -/
theorem ouCore_semigroup {t : ℝ} (ht : 0 ≤ t) {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    ouSemigroup n t f ∈ ouCore n := by
  have ha : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hb : |Real.sqrt (1 - Real.exp (-2 * t))| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    linarith [Real.exp_pos (-2 * t)]
  rw [mem_ouCore_iff] at hf ⊢
  rw [ouSemigroup_def]
  refine ⟨contDiff_infty.mpr fun k ↦ (mehler_integral_contDiff_and_bound k ha hb hf.1 hf.2).1,
    fun k ↦ (mehler_integral_contDiff_and_bound k ha hb hf.1 hf.2).2⟩

end OUGenerator

/-! ### 2. `L^2` generator identification and carré du champ limit on `ouCore` -/

section GeneratorAndGammaLimit

variable {n : ℕ}

/-- Pointwise carré du champ `Γ(f, g)(x) = ⟪∇ f x, ∇ g x⟫_ℝ` on `OUSpace n`. -/
def ouGamma (n : ℕ) (f g : OUSpace n → ℝ) (x : OUSpace n) : ℝ :=
  ⟪gradient f x, gradient g x⟫_ℝ

/-- Defining formula for `ouGamma`. -/
theorem ouGamma_def (n : ℕ) (f g : OUSpace n → ℝ) :
    ouGamma n f g = fun x ↦ ⟪gradient f x, gradient g x⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `ouGamma`. -/
@[simp]
theorem ouGamma_apply (n : ℕ) (f g : OUSpace n → ℝ) (x : OUSpace n) :
    ouGamma n f g x = ⟪gradient f x, gradient g x⟫_ℝ := by
  rfl

private lemma integrable_clm_ou (L : OUSpace n →L[ℝ] ℝ) :
    Integrable (fun y ↦ L y) (ouMeasure n) := by
  refine ((polyBound_integrable_ou n 1).const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  exact (L.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left (by rw [pow_one]; linarith [norm_nonneg y]) (norm_nonneg L))

private lemma integrable_bilin_diag_ou (B : OUSpace n →L[ℝ] OUSpace n →L[ℝ] ℝ) :
    Integrable (fun y ↦ B y y) (ouMeasure n) := by
  refine ((polyBound_integrable_ou n 2).const_mul ‖B‖).mono'
    (by fun_prop : Continuous fun y ↦ B y y).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have h1 : ‖B y y‖ ≤ ‖B‖ * ‖y‖ ^ 2 := by
    calc ‖B y y‖ ≤ ‖B y‖ * ‖y‖ := (B y).le_opNorm y
      _ ≤ (‖B‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg y)
      _ = ‖B‖ * ‖y‖ ^ 2 := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg y]) (norm_nonneg B))

private lemma integral_clm_stdGaussian (L : OUSpace n →L[ℝ] ℝ) :
    ∫ y, L y ∂(ouMeasure n) = 0 := by
  let negIso : OUSpace n ≃ₗᵢ[ℝ] OUSpace n := LinearIsometryEquiv.neg ℝ
  have hmap : (ouMeasure n).map negIso = ouMeasure n := ProbabilityTheory.stdGaussian_map negIso
  have heq : ∫ y, L (-y) ∂(ouMeasure n) = ∫ y, L y ∂(ouMeasure n) := by
    calc ∫ y, L (-y) ∂(ouMeasure n)
        = ∫ y, L y ∂((ouMeasure n).map negIso) :=
          (integral_map negIso.continuous.measurable.aemeasurable
            L.continuous.aestronglyMeasurable).symm
      _ = ∫ y, L y ∂(ouMeasure n) := by rw [hmap]
  have hlin : ∫ y, L (-y) ∂(ouMeasure n) = -(∫ y, L y ∂(ouMeasure n)) := by
    simp_rw [map_neg]; exact integral_neg _
  linarith

private lemma integral_inner_mul_inner_stdGaussian (u v : OUSpace n) :
    ∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂(ouMeasure n) = ⟪u, v⟫_ℝ := by
  have h1 : Integrable (fun y : OUSpace n ↦ ⟪u + v, y⟫_ℝ ^ 2) (ouMeasure n) :=
    (TauCeti.Probability.memLp_inner_stdGaussian (u + v) 2 (by simp)).integrable_sq
  have h2 : Integrable (fun y : OUSpace n ↦ ⟪u - v, y⟫_ℝ ^ 2) (ouMeasure n) :=
    (TauCeti.Probability.memLp_inner_stdGaussian (u - v) 2 (by simp)).integrable_sq
  have hsub : ∫ y, (⟪u + v, y⟫_ℝ ^ 2 - ⟪u - v, y⟫_ℝ ^ 2) ∂(ouMeasure n) =
      ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 := by
    rw [integral_sub h1 h2, TauCeti.Probability.integral_sq_inner_stdGaussian,
      TauCeti.Probability.integral_sq_inner_stdGaussian]
  have hpol : ∀ y : OUSpace n, ⟪u + v, y⟫_ℝ ^ 2 - ⟪u - v, y⟫_ℝ ^ 2 = 4 * (⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ) := by
    intro y; rw [inner_add_left, inner_sub_left]; ring
  simp_rw [hpol, integral_const_mul] at hsub
  have hnorm : ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * ⟪u, v⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  linarith

private lemma integral_bilin_diag_stdGaussian (B : OUSpace n →L[ℝ] OUSpace n →L[ℝ] ℝ) :
    ∫ y, B y y ∂(ouMeasure n) = TauCeti.traceL B := by
  let b := stdOrthonormalBasis ℝ (OUSpace n)
  have hexp : ∀ y : OUSpace n,
      B y y = ∑ i, ∑ j, (B (b i) (b j)) * (⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ) := by
    intro y
    have hy : y = ∑ i, ⟪b i, y⟫_ℝ • b i := (b.sum_repr' y).symm
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  have hint : ∀ i j, Integrable (fun y : OUSpace n ↦ B (b i) (b j) * (⟪b i, y⟫_ℝ * ⟪b j, y⟫_ℝ))
      (ouMeasure n) := fun i j ↦
    ((TauCeti.Probability.memLp_inner_stdGaussian (b i) 2 (by simp)).integrable_mul
      (TauCeti.Probability.memLp_inner_stdGaussian (b j) 2 (by simp))).const_mul _
  rw [(integrable_and_integral_sum_ou Finset.univ fun i _ ↦
    (integrable_and_integral_sum_ou Finset.univ fun j _ ↦ hint i j).1).2]
  simp_rw [(integrable_and_integral_sum_ou Finset.univ fun j _ ↦ hint _ j).2,
    integral_const_mul, integral_inner_mul_inner_stdGaussian,
    orthonormal_iff_ite.mp b.orthonormal]
  rw [TauCeti.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [b]

private lemma taylor_third_order_segment {f : OUSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    (x h : OUSpace n) :
    f (x + h) - (f x + fderiv ℝ f x h + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h) =
      ∫ s in (0 : ℝ)..1,
        ((1 - s) ^ 2 / 2) * iteratedFDeriv ℝ 3 f (x + s • h) ![h, h, h] := by
  let γ : ℝ → OUSpace n := fun s ↦ x + s • h
  let φ : ℝ → ℝ := fun s ↦ f (γ s)
  let φ₁ : ℝ → ℝ := fun s ↦ fderiv ℝ f (γ s) h
  let φ₂ : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ f) (γ s) h h
  let φ₃ : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 3 f (γ s) ![h, h, h]
  have hγ : ∀ s : ℝ, HasDerivAt γ h s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • h) ((1 : ℝ) • h) s := (hasDerivAt_id s).smul_const h
    rw [one_smul] at h1
    exact h1.const_add x
  have hφ : ∀ s : ℝ, HasDerivAt φ (φ₁ s) s := fun s ↦
    (hf.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hφ₁ : ∀ s : ℝ, HasDerivAt φ₁ (φ₂ s) s := fun s ↦ by
    have hfd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ s)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp (γ s) hfd).comp_hasDerivAt s (hγ s)
  have hφ₂ : ∀ s : ℝ, HasDerivAt φ₂ (φ₃ s) s := fun s ↦ by
    have h2diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (γ s) :=
      (hf.iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp) (γ s)
    have hfd2 : DifferentiableAt ℝ (fun z : OUSpace n ↦ iteratedFDeriv ℝ 2 f z ![h, h]) (γ s) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ OUSpace n) ℝ ![h, h]).differentiableAt.comp
        (γ s) h2diff
    have hval : fderiv ℝ (fun z : OUSpace n ↦ iteratedFDeriv ℝ 2 f z ![h, h]) (γ s) h = φ₃ s := by
      have hsucc := h2diff.iteratedFDeriv_succ_apply_left' (m := ![h, h, h])
      have htail : Fin.tail ![h, h, h] = ![h, h] := by ext i; fin_cases i <;> rfl
      rw [htail] at hsucc
      exact hsucc.symm
    have hcomp := hfd2.hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [hval] at hcomp
    convert hcomp using 1
    ext t; exact (iteratedFDeriv_two_apply f (γ t) ![h, h]).symm
  let ψ : ℝ → ℝ := fun s ↦ φ s + (1 - s) * φ₁ s + ((1 - s) ^ 2 / 2) * φ₂ s
  have hψ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (((1 - s) ^ 2 / 2) * φ₃ s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - s)) s := by
      convert (hd1.pow 2).div_const 2 using 1; ring
    convert ((hφ s).add (hd1.mul (hφ₁ s))).add (hd2.mul (hφ₂ s)) using 1; ring
  have hcont : Continuous (fun s : ℝ ↦ ((1 - s) ^ 2 / 2) * φ₃ s) := by
    have h3 : Continuous (iteratedFDeriv ℝ 3 f) := hf.continuous_iteratedFDeriv (by simp)
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ 2 / 2).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ OUSpace n) ℝ ![h, h, h]).continuous.comp
        (h3.comp hγc))
  simpa [ψ, φ, φ₁, φ₂, φ₃, γ] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hcont.intervalIntegrable 0 1)).symm

private lemma abs_exp_neg_sub_one_add_le {u : ℝ} (hu : 0 < u) :
    |Real.exp (-u) - 1 + u| ≤ u ^ 2 := by
  have hlow : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hmul : (1 + u) * Real.exp (-u) ≤ 1 := by
    calc (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_of_nonneg (by linarith)]
  nlinarith [Real.exp_pos (-u)]

private lemma ouSemigroup_sub_taylor_bound {f : OUSpace n → ℝ} (hf : f ∈ ouCore n)
    {C₃ : ℝ} {N₃ : ℕ} (hC₃ : 0 ≤ C₃)
    (hbd₃ : ∀ z : OUSpace n, ‖iteratedFDeriv ℝ 3 f z‖ ≤ C₃ * (1 + ‖z‖) ^ N₃)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x : OUSpace n) :
    |ouSemigroup n t f x - f x -
        ((Real.exp (-t) - 1) * ⟪x, gradient f x⟫_ℝ +
          (1 / 2 : ℝ) * (1 - Real.exp (-2 * t)) * Δ f x +
          (1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2 * fderiv ℝ (fderiv ℝ f) x x x)| ≤
      4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3) *
        ∫ y, (1 + ‖y‖) ^ (N₃ + 3) ∂(ouMeasure n) := by
  rw [mem_ouCore_iff] at hf
  obtain ⟨C₀, N₀, hC₀, hbd₀⟩ := hf.2 0
  set c : ℝ := Real.exp (-t) - 1
  set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let h : OUSpace n → OUSpace n := fun y ↦ c • x + b • y
  have h1_sub_e : 0 ≤ 1 - Real.exp (-2 * t) := by
    linarith [Real.exp_le_one_iff.mpr (show -2 * t ≤ 0 by linarith)]
  have hb_sq : b ^ 2 = 1 - Real.exp (-2 * t) := Real.sq_sqrt h1_sub_e
  have ha1 : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hb1 : |b| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; linarith [Real.exp_pos (-2 * t)]
  have hnorm_h : ∀ y : OUSpace n, ‖h y‖ ≤ 2 * Real.sqrt t * (1 + ‖x‖) * (1 + ‖y‖) := fun y ↦ by
    have hcb : |c| ≤ t := by
      rw [abs_le]; constructor <;>
        linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith), Real.add_one_le_exp (-t)]
    have hsqt : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by nlinarith)
    have hb_le : b ≤ 2 * Real.sqrt t := by
      have h1 : b ≤ Real.sqrt (2 * t) :=
        Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-2 * t)])
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [Real.sqrt_mul (by norm_num)] at h1; nlinarith [Real.sqrt_nonneg t]
    calc ‖h y‖ ≤ ‖c • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = |c| * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt t * ‖x‖ + (2 * Real.sqrt t) * ‖y‖ := by gcongr; exact hcb.trans hsqt
      _ ≤ 2 * Real.sqrt t * (1 + ‖x‖ + ‖y‖) := by
          nlinarith [Real.sqrt_nonneg t, norm_nonneg x, norm_nonneg y]
      _ ≤ 2 * Real.sqrt t * ((1 + ‖x‖) * (1 + ‖y‖)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x, norm_nonneg y]) (by positivity)
      _ = 2 * Real.sqrt t * (1 + ‖x‖) * (1 + ‖y‖) := by ring
  let R : OUSpace n → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ 2 / 2) * iteratedFDeriv ℝ 3 f (x + s • h y) ![h y, h y, h y]
  have hR_bd : ∀ y : OUSpace n,
      ‖R y‖ ≤ 4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3) * (1 + ‖y‖) ^ (N₃ + 3) := by
    intro y
    have hseg : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖((1 - s) ^ 2 / 2) * iteratedFDeriv ℝ 3 f (x + s • h y) ![h y, h y, h y]‖ ≤
          (1 / 2 : ℝ) * (C₃ * (1 + ‖x‖) ^ N₃ * (1 + ‖y‖) ^ N₃ *
            (2 * Real.sqrt t * (1 + ‖x‖) * (1 + ‖y‖)) ^ 3) := by
      intro s hs
      rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hs
      have harg : x + s • h y = (1 - s + s * Real.exp (-t)) • x + (s * b) • y := by
        dsimp only [h, c]; rw [smul_add, smul_smul, smul_smul, ← add_assoc]
        nth_rw 1 [← one_smul ℝ x]; rw [← add_smul]; congr 2; ring
      have ha_s : |1 - s + s * Real.exp (-t)| ≤ 1 := by
        have he0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
        have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [abs_of_nonneg (by nlinarith [hs.1, hs.2])]; nlinarith [hs.1, hs.2]
      have hb_s : |s * b| ≤ 1 := by
        have hb0 : 0 ≤ b := Real.sqrt_nonneg _
        have hble1 : b ≤ 1 := by rwa [abs_of_nonneg hb0] at hb1
        rw [abs_of_nonneg (mul_nonneg hs.1.le hb0)]; nlinarith [hs.1, hs.2]
      have h3_op := (iteratedFDeriv ℝ 3 f (x + s • h y)).le_opNorm ![h y, h y, h y]
      have hprod_fin : ∏ i : Fin 3, ‖(![h y, h y, h y] : Fin 3 → OUSpace n) i‖ = ‖h y‖ ^ 3 := by
        simp [Fin.prod_univ_three, pow_three, mul_assoc]
      rw [hprod_fin] at h3_op
      rw [norm_mul, Real.norm_eq_abs]
      calc |(1 - s) ^ 2 / 2| * ‖iteratedFDeriv ℝ 3 f (x + s • h y) ![h y, h y, h y]‖
          ≤ (1 / 2 : ℝ) * (‖iteratedFDeriv ℝ 3 f (x + s • h y)‖ * ‖h y‖ ^ 3) :=
            mul_le_mul (by rw [abs_of_nonneg (by positivity)]; nlinarith [hs.1, hs.2])
              h3_op (norm_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) * ((C₃ * ((1 + ‖x‖) ^ N₃ * (1 + ‖y‖) ^ N₃)) *
            (2 * Real.sqrt t * (1 + ‖x‖) * (1 + ‖y‖)) ^ 3) := by
            gcongr
            · exact (hbd₃ _).trans (mul_le_mul_of_nonneg_left
                (by rw [harg]; exact polyBound_affine_le ha_s hb_s x y N₃) hC₃)
            · exact hnorm_h y
        _ = _ := by ring
    calc ‖R y‖ ≤ (1 / 2 : ℝ) * (C₃ * (1 + ‖x‖) ^ N₃ * (1 + ‖y‖) ^ N₃ *
          (2 * Real.sqrt t * (1 + ‖x‖) * (1 + ‖y‖)) ^ 3) * |(1 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hseg
      _ = 4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3) * (1 + ‖y‖) ^ (N₃ + 3) := by
        rw [sub_zero, abs_one, mul_one, mul_pow, mul_pow, mul_pow, pow_add, pow_add]; ring
  let L_lin : OUSpace n →L[ℝ] ℝ :=
    b • fderiv ℝ f x + ((1 / 2 : ℝ) * (c * b)) • fderiv ℝ (fderiv ℝ f) x x +
      ((1 / 2 : ℝ) * (b * c)) • ((ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fderiv ℝ f) x))
  let C_const : ℝ := c * fderiv ℝ f x x + (1 / 2 : ℝ) * c ^ 2 * fderiv ℝ (fderiv ℝ f) x x x
  have hsplit : ∀ y : OUSpace n,
      f (Real.exp (-t) • x + b • y) - f x =
        C_const + L_lin y + ((1 / 2 : ℝ) * b ^ 2) * fderiv ℝ (fderiv ℝ f) x y y + R y := by
    intro y
    have harg : Real.exp (-t) • x + b • y = x + h y := by
      dsimp only [h, c]; rw [sub_smul, one_smul]; abel
    rw [harg]
    have htay := taylor_third_order_segment hf.1 x (h y)
    have h1 : fderiv ℝ f x (h y) = c * fderiv ℝ f x x + b * fderiv ℝ f x y := by
      simp [h, map_add, map_smul, smul_eq_mul]
    have h2 : fderiv ℝ (fderiv ℝ f) x (h y) (h y) =
        c ^ 2 * fderiv ℝ (fderiv ℝ f) x x x + c * b * fderiv ℝ (fderiv ℝ f) x x y +
        b * c * fderiv ℝ (fderiv ℝ f) x y x + b ^ 2 * fderiv ℝ (fderiv ℝ f) x y y := by
      simp only [h, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
    simp only [C_const, L_lin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    linarith [htay, h1, h2]
  have hf_int : Integrable (fun y ↦ f (Real.exp (-t) • x + b • y)) (ouMeasure n) := by
    refine ((polyBound_integrable_ou n N₀).const_mul (C₀ * (1 + ‖x‖) ^ N₀)).mono'
      (hf.1.continuous.comp (continuous_affine_ou (Real.exp (-t) • x) b)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have h0 := hbd₀ (Real.exp (-t) • x + b • y); rw [norm_iteratedFDeriv_zero] at h0
    calc ‖f (Real.exp (-t) • x + b • y)‖ ≤ C₀ * (1 + ‖Real.exp (-t) • x + b • y‖) ^ N₀ := h0
      _ ≤ C₀ * ((1 + ‖x‖) ^ N₀ * (1 + ‖y‖) ^ N₀) :=
        mul_le_mul_of_nonneg_left (polyBound_affine_le ha1 hb1 x y N₀) hC₀
      _ = C₀ * (1 + ‖x‖) ^ N₀ * (1 + ‖y‖) ^ N₀ := by ring
  have hint_R : Integrable R (ouMeasure n) := by
    have hR_eq : R = fun y ↦ (f (Real.exp (-t) • x + b • y) - f x) -
        (C_const + L_lin y + ((1 / 2 : ℝ) * b ^ 2) * fderiv ℝ (fderiv ℝ f) x y y) := by
      ext y; linarith [hsplit y]
    refine ((polyBound_integrable_ou n (N₃ + 3)).const_mul
      (4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3))).mono' ?_ (ae_of_all _ hR_bd)
    rw [hR_eq]
    exact (((hf.1.continuous.comp (continuous_affine_ou (Real.exp (-t) • x) b)).sub
      continuous_const).sub (by fun_prop)).aestronglyMeasurable
  have hi_c : Integrable (fun _ : OUSpace n ↦ C_const) (ouMeasure n) := integrable_const _
  have hi_l : Integrable (fun y : OUSpace n ↦ L_lin y) (ouMeasure n) := integrable_clm_ou L_lin
  have hi_q : Integrable (fun y : OUSpace n ↦ ((1 / 2 : ℝ) * b ^ 2) * fderiv ℝ (fderiv ℝ f) x y y)
      (ouMeasure n) := (integrable_bilin_diag_ou (fderiv ℝ (fderiv ℝ f) x)).const_mul _
  have hi_cl : Integrable (fun y : OUSpace n ↦ C_const + L_lin y) (ouMeasure n) := hi_c.add hi_l
  have hi_clq : Integrable (fun y : OUSpace n ↦
      C_const + L_lin y + ((1 / 2 : ℝ) * b ^ 2) * fderiv ℝ (fderiv ℝ f) x y y) (ouMeasure n) :=
    hi_cl.add hi_q
  have hdiff_eq : ouSemigroup n t f x - f x -
      (c * ⟪x, gradient f x⟫_ℝ + (1 / 2 : ℝ) * (1 - Real.exp (-2 * t)) * Δ f x +
        (1 / 2 : ℝ) * c ^ 2 * fderiv ℝ (fderiv ℝ f) x x x) = ∫ y, R y ∂(ouMeasure n) := by
    have hsub : ouSemigroup n t f x - f x =
        ∫ y, (f (Real.exp (-t) • x + b • y) - f x) ∂(ouMeasure n) := by
      rw [integral_sub hf_int (integrable_const (f x)), integral_const, smul_eq_mul,
        Measure.real_def, measure_univ]; simp [ouSemigroup_apply, b]
    rw [hsub]
    simp_rw [hsplit]
    rw [integral_add hi_clq hint_R, integral_add hi_cl hi_q, integral_add hi_c hi_l,
      integral_const, probReal_univ, one_smul, integral_clm_stdGaussian L_lin, add_zero,
      integral_const_mul, integral_bilin_diag_stdGaussian, ← TauCeti.laplacian_eq_traceL, hb_sq]
    have hgrad : fderiv ℝ f x x = ⟪x, gradient f x⟫_ℝ := by
      rw [real_inner_comm, inner_gradient_apply]
    dsimp only [C_const]; rw [hgrad]; ring
  rw [hdiff_eq]
  calc |∫ y, R y ∂(ouMeasure n)| = ‖∫ y, R y ∂(ouMeasure n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖R y‖ ∂(ouMeasure n) := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3)) * (1 + ‖y‖) ^ (N₃ + 3)
          ∂(ouMeasure n) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((polyBound_integrable_ou n (N₃ + 3)).const_mul _) (ae_of_all _ hR_bd)
    _ = 4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3) *
          ∫ y, (1 + ‖y‖) ^ (N₃ + 3) ∂(ouMeasure n) := integral_const_mul _ _

private lemma ouCore_taylor_pointwise_bound {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    ∃ (K : ℝ) (M : ℕ), 0 ≤ K ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x : OUSpace n,
      |t⁻¹ * (ouSemigroup n t f x - f x) - ouGenerator n f x| ≤
        K * Real.sqrt t * (1 + ‖x‖) ^ M := by
  have hf' := mem_ouCore_iff.mp hf
  obtain ⟨C₁, N₁, hC₁, hbd₁⟩ := hf'.2 1
  obtain ⟨C₂, N₂, hC₂, hbd₂⟩ := hf'.2 2
  obtain ⟨C₃, N₃, hC₃, hbd₃⟩ := hf'.2 3
  set I₃ : ℝ := ∫ y, (1 + ‖y‖) ^ (N₃ + 3) ∂(ouMeasure n)
  have hI₃ : 0 ≤ I₃ := integral_nonneg fun _ ↦ by positivity
  let M : ℕ := max (N₁ + 1) (max (N₂ + 2) (N₃ + 3))
  let K : ℝ := C₁ + (2 * Module.finrank ℝ (OUSpace n) + 1) * C₂ + 4 * C₃ * I₃
  refine ⟨K, M, by positivity, fun {t} ht ht1 x ↦ ?_⟩
  have hsqt : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrem := ouSemigroup_sub_taylor_bound hf hC₃ hbd₃ ht ht1 x
  have hcb : |Real.exp (-t) - 1| ≤ t := by
    rw [abs_le]; constructor <;>
      linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith), Real.add_one_le_exp (-t)]
  have he1 : |t⁻¹ * (Real.exp (-t) - 1) + 1| ≤ Real.sqrt t := by
    have hval : t⁻¹ * (Real.exp (-t) - 1) + 1 = (Real.exp (-t) - 1 + t) / t := by
      field_simp [ht.ne']
    rw [hval, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact (abs_exp_neg_sub_one_add_le ht).trans (by nlinarith [hsqt])
  have he2 : |t⁻¹ * ((1 / 2 : ℝ) * (1 - Real.exp (-2 * t))) - 1| ≤ 2 * Real.sqrt t := by
    have hval : t⁻¹ * ((1 / 2 : ℝ) * (1 - Real.exp (-2 * t))) - 1 =
        -((Real.exp (-(2 * t)) - 1 + 2 * t) / (2 * t)) := by
      have hneg : -(2 * t) = -2 * t := by ring
      rw [hneg]; field_simp [ht.ne']; ring
    rw [hval, abs_neg, abs_div, abs_of_pos (by linarith : 0 < 2 * t), div_le_iff₀ (by linarith)]
    exact (abs_exp_neg_sub_one_add_le (by linarith : 0 < 2 * t)).trans (by nlinarith [hsqt])
  have he3 : |t⁻¹ * ((1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2)| ≤ Real.sqrt t := by
    rw [abs_of_nonneg (by positivity)]
    have hc2 : (Real.exp (-t) - 1) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcb 2
    have hle : t⁻¹ * ((1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2) ≤ t / 2 := by
      calc t⁻¹ * ((1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2) ≤ t⁻¹ * ((1 / 2 : ℝ) * t ^ 2) := by gcongr
        _ = t / 2 := by field_simp [ht.ne']
    linarith
  have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hgr : |⟪x, gradient f x⟫_ℝ| ≤ C₁ * (1 + ‖x‖) ^ M := by
    have h1 := hbd₁ x; rw [norm_iteratedFDeriv_one] at h1
    calc |⟪x, gradient f x⟫_ℝ| ≤ ‖x‖ * ‖fderiv ℝ f x‖ := by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact abs_real_inner_le_norm _ _
      _ ≤ (1 + ‖x‖) * (C₁ * (1 + ‖x‖) ^ N₁) :=
          mul_le_mul (by linarith [norm_nonneg x]) h1 (norm_nonneg (fderiv ℝ f x)) (by positivity)
      _ = C₁ * (1 + ‖x‖) ^ (N₁ + 1) := by rw [pow_succ]; ring
      _ ≤ C₁ * (1 + ‖x‖) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_left _ _)) hC₁
  have hΔ : |Δ f x| ≤ (Module.finrank ℝ (OUSpace n) : ℝ) * C₂ * (1 + ‖x‖) ^ M := by
    have h2 := hbd₂ x; rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
    calc |Δ f x| = ‖Δ f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ (Module.finrank ℝ (OUSpace n) : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x‖ :=
          TauCeti.norm_laplacian_le f x
      _ ≤ (Module.finrank ℝ (OUSpace n) : ℝ) * (C₂ * (1 + ‖x‖) ^ N₂) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = (Module.finrank ℝ (OUSpace n) : ℝ) * C₂ * (1 + ‖x‖) ^ N₂ := by ring
      _ ≤ (Module.finrank ℝ (OUSpace n) : ℝ) * C₂ * (1 + ‖x‖) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1
            (le_trans (by omega) ((le_max_left _ _).trans (le_max_right _ _)))) (by positivity)
  have hH : |fderiv ℝ (fderiv ℝ f) x x x| ≤ C₂ * (1 + ‖x‖) ^ M := by
    have h2 := hbd₂ x; rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
    calc |fderiv ℝ (fderiv ℝ f) x x x| = ‖fderiv ℝ (fderiv ℝ f) x x x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖x‖ ^ 2 := by
          calc ‖fderiv ℝ (fderiv ℝ f) x x x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x x‖ * ‖x‖ :=
                (fderiv ℝ (fderiv ℝ f) x x).le_opNorm x
            _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖x‖) * ‖x‖ :=
                mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm x) (norm_nonneg x)
            _ = ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (C₂ * (1 + ‖x‖) ^ N₂) * (1 + ‖x‖) ^ 2 :=
          mul_le_mul h2 (by nlinarith [norm_nonneg x]) (by positivity) (by positivity)
      _ = C₂ * (1 + ‖x‖) ^ (N₂ + 2) := by rw [pow_add]; ring
      _ ≤ C₂ * (1 + ‖x‖) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1
            ((le_max_left _ _).trans (le_max_right _ _))) hC₂
  have hT4 : t⁻¹ * |ouSemigroup n t f x - f x -
      ((Real.exp (-t) - 1) * ⟪x, gradient f x⟫_ℝ +
        (1 / 2 : ℝ) * (1 - Real.exp (-2 * t)) * Δ f x +
        (1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2 * fderiv ℝ (fderiv ℝ f) x x x)| ≤
      4 * C₃ * I₃ * Real.sqrt t * (1 + ‖x‖) ^ M := by
    have hsqrt_div : t⁻¹ * (Real.sqrt t) ^ 3 = Real.sqrt t := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      calc t⁻¹ * Real.sqrt t ^ 3 = t⁻¹ * (Real.sqrt t ^ 2 * Real.sqrt t) := by ring
        _ = t⁻¹ * (t * Real.sqrt t) := by rw [hsq]
        _ = Real.sqrt t := by field_simp [ht.ne']
    calc t⁻¹ * |_| ≤ t⁻¹ * (4 * C₃ * (Real.sqrt t) ^ 3 * (1 + ‖x‖) ^ (N₃ + 3) * I₃) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr ht.le)
      _ = 4 * C₃ * I₃ * (t⁻¹ * (Real.sqrt t) ^ 3) * (1 + ‖x‖) ^ (N₃ + 3) := by ring
      _ = 4 * C₃ * I₃ * Real.sqrt t * (1 + ‖x‖) ^ (N₃ + 3) := by rw [hsqrt_div]
      _ ≤ 4 * C₃ * I₃ * Real.sqrt t * (1 + ‖x‖) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1
            ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
  set rem := ouSemigroup n t f x - f x -
      ((Real.exp (-t) - 1) * ⟪x, gradient f x⟫_ℝ +
        (1 / 2 : ℝ) * (1 - Real.exp (-2 * t)) * Δ f x +
        (1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2 * fderiv ℝ (fderiv ℝ f) x x x)
  have hdecomp : t⁻¹ * (ouSemigroup n t f x - f x) - ouGenerator n f x =
      (t⁻¹ * (Real.exp (-t) - 1) + 1) * ⟪x, gradient f x⟫_ℝ +
      (t⁻¹ * ((1 / 2 : ℝ) * (1 - Real.exp (-2 * t))) - 1) * Δ f x +
      (t⁻¹ * ((1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2)) * fderiv ℝ (fderiv ℝ f) x x x +
      t⁻¹ * rem := by
    dsimp only [rem]; simp only [ouGenerator_apply]; ring
  rw [hdecomp]
  have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have h1' : |(t⁻¹ * (Real.exp (-t) - 1) + 1) * ⟪x, gradient f x⟫_ℝ| ≤
      Real.sqrt t * (C₁ * (1 + ‖x‖) ^ M) := by
    rw [abs_mul]; exact mul_le_mul he1 hgr (abs_nonneg _) (Real.sqrt_nonneg _)
  have h2' : |(t⁻¹ * ((1 / 2 : ℝ) * (1 - Real.exp (-2 * t))) - 1) * Δ f x| ≤
      (2 * Real.sqrt t) * ((Module.finrank ℝ (OUSpace n) : ℝ) * C₂ * (1 + ‖x‖) ^ M) := by
    rw [abs_mul]; exact mul_le_mul he2 hΔ (abs_nonneg _) (by positivity)
  have h3' : |(t⁻¹ * ((1 / 2 : ℝ) * (Real.exp (-t) - 1) ^ 2)) * fderiv ℝ (fderiv ℝ f) x x x| ≤
      Real.sqrt t * (C₂ * (1 + ‖x‖) ^ M) := by
    rw [abs_mul]; exact mul_le_mul he3 hH (abs_nonneg _) (Real.sqrt_nonneg _)
  have h4' : |t⁻¹ * rem| ≤ 4 * C₃ * I₃ * Real.sqrt t * (1 + ‖x‖) ^ M := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]; exact hT4
  calc |_ + _ + _ + _| ≤ |_| + |_| + |_| + |_| := htri _ _ _ _
    _ ≤ Real.sqrt t * (C₁ * (1 + ‖x‖) ^ M) +
        (2 * Real.sqrt t) * ((Module.finrank ℝ (OUSpace n) : ℝ) * C₂ * (1 + ‖x‖) ^ M) +
        Real.sqrt t * (C₂ * (1 + ‖x‖) ^ M) +
        4 * C₃ * I₃ * Real.sqrt t * (1 + ‖x‖) ^ M := by linarith [h1', h2', h3', h4']
    _ = K * Real.sqrt t * (1 + ‖x‖) ^ M := by dsimp only [K]; ring

private lemma ouSemigroup_tendsto_generator_pointwise {f : OUSpace n → ℝ} (hf : f ∈ ouCore n)
    (x : OUSpace n) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (ouSemigroup n t f x - f x)) (𝓝[>] 0) (𝓝 (ouGenerator n f x)) := by
  obtain ⟨K, M, _, hbd⟩ := ouCore_taylor_pointwise_bound hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.sqrt t * (1 + ‖x‖) ^ M)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨ht0, ht1⟩
    simpa only [Real.norm_eq_abs] using hbd ht0 ht1 x
  · have hlim : Tendsto (fun t : ℝ ↦ K * Real.sqrt t * (1 + ‖x‖) ^ M) (𝓝[>] 0)
        (𝓝 (K * Real.sqrt 0 * (1 + ‖x‖) ^ M)) :=
      ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.const_mul K).mul_const _
    simpa using hlim

private lemma ouCore_l2Generator_tendsto {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    Tendsto
      (fun t : ℝ ↦
        t⁻¹ • (ouL2Semigroup n t ((ouCore_memLp hf).toLp f) - (ouCore_memLp hf).toLp f))
      (𝓝[>] 0) (𝓝 ((ouCore_memLp (ouCore_generator hf)).toLp (ouGenerator n f))) := by
  obtain ⟨K, M, _, hbd⟩ := ouCore_taylor_pointwise_bound hf
  set u := (ouCore_memLp hf).toLp f
  set v := (ouCore_memLp (ouCore_generator hf)).toLp (ouGenerator n f)
  set J := ∫ x, (1 + ‖x‖) ^ (2 * M) ∂(ouMeasure n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t⁻¹ • (ouL2Semigroup n t u - u) - v‖ ^ 2 ≤ K ^ 2 * J * t := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨ht0, ht1⟩
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ x, ‖(t⁻¹ • (ouL2Semigroup n t u - u) - v) x‖ ^ 2 ∂(ouMeasure n) =
        ∫ x, (t⁻¹ * (ouSemigroup n t f x - f x) - ouGenerator n f x) ^ 2 ∂(ouMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (t⁻¹ • (ouL2Semigroup n t u - u)) v,
        Lp.coeFn_smul t⁻¹ (ouL2Semigroup n t u - u),
        Lp.coeFn_sub (ouL2Semigroup n t u) u,
        ouL2Semigroup_ae_eq ht0.le (ouCore_memLp hf),
        (ouCore_memLp hf).coeFn_toLp,
        (ouCore_memLp (ouCore_generator hf)).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6,
        Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    calc ∫ x, (t⁻¹ * (ouSemigroup n t f x - f x) - ouGenerator n f x) ^ 2 ∂(ouMeasure n)
        ≤ ∫ x, (K ^ 2 * t) * (1 + ‖x‖) ^ (2 * M) ∂(ouMeasure n) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            ((polyBound_integrable_ou n (2 * M)).const_mul _) (ae_of_all _ fun x ↦ ?_)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbd ht0 ht1 x) 2
          rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ht0.le, ← pow_mul, mul_comm M 2] at hsq
          exact hsq
      _ = K ^ 2 * J * t := by rw [integral_const_mul]; ring
  have hsq_tendsto :
      Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (ouL2Semigroup n t u - u) - v‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le ?_
    have hlim : Tendsto (fun t : ℝ ↦ K ^ 2 * J * t) (𝓝[>] 0) (𝓝 (K ^ 2 * J * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (K ^ 2 * J)
    simpa using hlim
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt

/-- Every function in `ouCore n` lies in the `L^2(ouMeasure n)` generator domain of
`ouL2Semigroup n`. -/
theorem ouCore_inDomain {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    inL2GeneratorDomain (ouL2Semigroup n) ((ouCore_memLp hf).toLp f) :=
  (inL2GeneratorDomain_def _ _).mpr
    ⟨(ouCore_memLp (ouCore_generator hf)).toLp (ouGenerator n f), ouCore_l2Generator_tendsto hf⟩

/-- Almost-everywhere agreement between the `L^2` generator of `ouL2Semigroup n` and `ouGenerator n`
on `ouCore n`. -/
theorem ouCore_l2Generator_ae {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    (l2Generator (ouL2Semigroup n) ((ouCore_memLp hf).toLp f) : OUSpace n → ℝ) =ᵐ[ouMeasure n]
      ouGenerator n f := by
  rw [l2Generator_eq_of_tendsto (ouCore_l2Generator_tendsto hf)]
  exact (ouCore_memLp (ouCore_generator hf)).coeFn_toLp

/-- Leibniz rule for the Euclidean gradient of a product of smooth functions. -/
theorem gradient_mul_apply {f g : OUSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : OUSpace n) :
    gradient (f * g) x = f x • gradient g x + g x • gradient f x := by
  have hmul : HasFDerivAt (f * g)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.mul
      (hg.differentiable (by simp) x).hasFDerivAt
  have hgrad : HasGradientAt (f * g) (f x • gradient g x + g x • gradient f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hmul using 1
    ext v; simp
  exact hgrad.gradient

/-- Pointwise semigroup carré du champ limit `\eqref{eq:Gamma-semigroup}` on `ouCore n`. -/
theorem ouGamma_tendsto_core {f g : OUSpace n → ℝ} (hf : f ∈ ouCore n) (hg : g ∈ ouCore n) :
    semigroupCarreDuChampTendsto (ouSemigroup n) f g (ouGamma n f g) := by
  rw [semigroupCarreDuChampTendsto_def]
  intro x
  have hLfg := ouSemigroup_tendsto_generator_pointwise (ouCore_mul hf hg) x
  have hLf := ouSemigroup_tendsto_generator_pointwise hf x
  have hLg := ouSemigroup_tendsto_generator_pointwise hg x
  have hPf : Tendsto (fun t : ℝ ↦ ouSemigroup n t f x) (𝓝[>] 0) (𝓝 (f x)) := by
    have h0 : Tendsto (fun t : ℝ ↦ ouSemigroup n t f x - f x) (𝓝[>] 0) (𝓝 0) := by
      have hev : (fun t : ℝ ↦ t * (t⁻¹ * (ouSemigroup n t f x - f x))) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ ouSemigroup n t f x - f x := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        field_simp [ht.ne']
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hLf).congr' hev
    simpa using h0.add_const (f x)
  have hcomb : Tendsto
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        (t⁻¹ * (ouSemigroup n t (f * g) x - (f * g) x) -
          ouSemigroup n t f x * (t⁻¹ * (ouSemigroup n t g x - g x)) -
          (t⁻¹ * (ouSemigroup n t f x - f x)) * g x))
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) *
        (ouGenerator n (f * g) x - f x * ouGenerator n g x - ouGenerator n f x * g x))) :=
    ((hLfg.sub (hPf.mul hLg)).sub (hLf.mul_const (g x))).const_mul (1 / 2)
  have hev : (fun t : ℝ ↦ (1 / 2 : ℝ) *
      (t⁻¹ * (ouSemigroup n t (f * g) x - (f * g) x) -
        ouSemigroup n t f x * (t⁻¹ * (ouSemigroup n t g x - g x)) -
        (t⁻¹ * (ouSemigroup n t f x - f x)) * g x)) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ (1 / (2 * t)) *
        (ouSemigroup n t (f * g) x - ouSemigroup n t f x * ouSemigroup n t g x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Pi.mul_apply]; field_simp [ht.ne']; ring
  have hlim_val : (1 / 2 : ℝ) *
      (ouGenerator n (f * g) x - f x * ouGenerator n g x - ouGenerator n f x * g x) =
      ouGamma n f g x := by
    have hΔ : Δ (f * g) x = f x * Δ g x + 2 * ⟪gradient f x, gradient g x⟫_ℝ + g x * Δ f x :=
      ContDiffAt.laplacian_fun_mul ((mem_ouCore_iff.mp hf).1.contDiffAt.of_le (by simp))
        ((mem_ouCore_iff.mp hg).1.contDiffAt.of_le (by simp))
    have hgr : ⟪x, gradient (f * g) x⟫_ℝ =
        f x * ⟪x, gradient g x⟫_ℝ + g x * ⟪x, gradient f x⟫_ℝ := by
      rw [gradient_mul_apply (mem_ouCore_iff.mp hf).1 (mem_ouCore_iff.mp hg).1 x,
        inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [ouGenerator_apply, ouGamma_apply, hΔ, hgr]; ring
  rw [← hlim_val]
  exact hcomb.congr' hev

end GeneratorAndGammaLimit

/-! ### 3. Gaussian integration by parts and `L^2` contraction -/

section GaussianIBPAndContraction

variable {n : ℕ}

/-- Every function in `ouCore n` is integrable against `ouMeasure n`. -/
theorem ouCore_integrable {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    Integrable f (ouMeasure n) :=
  (ouCore_memLp hf).integrable (by norm_num)

/-- Coordinate projections belong to `ouCore n`. -/
theorem coord_mem_ouCore (i : Fin (n + 2)) :
    (fun x : OUSpace n ↦ x i) ∈ ouCore n := by
  have heq : (fun x : OUSpace n ↦ x i) = fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact ouCore_clm (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))

/-- Gaussian Stein integration-by-parts identity on `ouCore n`. -/
theorem ouCore_stein {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) (i : Fin (n + 2)) :
    ∫ x, x i * f x ∂(ouMeasure n) =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) ∂(ouMeasure n) := by
  let e := Equiv.piSplitAt i (fun _ : Fin (n + 2) ↦ ℝ)
  let μpi : Measure (Fin (n + 2) → ℝ) := Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
  let νrest : Measure ({j : Fin (n + 2) // j ≠ i} → ℝ) :=
    Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
  let Φ : ℝ × ({j : Fin (n + 2) // j ≠ i} → ℝ) → OUSpace n := fun p ↦ WithLp.toLp 2 (e.symm p)
  have hΦ_cont : Continuous Φ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simpa [e, Equiv.piSplitAt_symm_apply] using continuous_fst
    · have hfn : (fun p : ℝ × ({k : Fin (n + 2) // k ≠ i} → ℝ) ↦ e.symm p j) =
          fun p ↦ p.2 ⟨j, hji⟩ := by
        ext p; simp [e, Equiv.piSplitAt_symm_apply, hji]
      rw [hfn]
      exact (continuous_apply (⟨j, hji⟩ : {k : Fin (n + 2) // k ≠ i})).comp continuous_snd
  have hmp_split : MeasurePreserving e μpi ((gaussianReal 0 1).prod νrest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) i
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin (n + 2) → ℝ) → OUSpace n) μpi
      (ouMeasure n) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hsplit_int : ∀ {G : OUSpace n → ℝ}, Continuous G → Integrable G (ouMeasure n) →
      Integrable (G ∘ Φ) ((gaussianReal 0 1).prod νrest) ∧
        ∫ x, G x ∂(ouMeasure n) =
          ∫ r, ∫ s, G (Φ (s, r)) ∂(gaussianReal 0 1) ∂νrest := by
    intro G hGc hGi
    have hmapΦ : ((gaussianReal 0 1).prod νrest).map Φ = ouMeasure n := by
      rw [← hmp_split.map_eq, Measure.map_map hΦ_cont.measurable hmp_split.measurable]
      have hcomp : Φ ∘ e = WithLp.toLp 2 := by ext y j; simp [Φ]
      rw [hcomp, hmp_toLp.map_eq]
    have hmpΦ : MeasurePreserving Φ ((gaussianReal 0 1).prod νrest) (ouMeasure n) :=
      ⟨hΦ_cont.measurable, hmapΦ⟩
    have hGi' : Integrable (G ∘ Φ) ((gaussianReal 0 1).prod νrest) :=
      hmpΦ.integrable_comp_of_integrable hGi
    refine ⟨hGi', ?_⟩
    rw [← hmpΦ.map_eq, integral_map hΦ_cont.measurable.aemeasurable hGc.aestronglyMeasurable]
    exact integral_prod_symm (G ∘ Φ) hGi'
  have hG1_mem : (fun x : OUSpace n ↦ x i * f x) ∈ ouCore n :=
    ouCore_mul (coord_mem_ouCore i) hf
  have hG2_mem : (fun x : OUSpace n ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) ∈ ouCore n :=
    fderiv_apply_mem_ouCore hf (EuclideanSpace.single i (1 : ℝ))
  obtain ⟨hI1, heq1⟩ := hsplit_int (mem_ouCore_iff.mp hG1_mem).1.continuous
    (ouCore_integrable hG1_mem)
  obtain ⟨hI2, heq2⟩ := hsplit_int (mem_ouCore_iff.mp hG2_mem).1.continuous
    (ouCore_integrable hG2_mem)
  rw [heq1, heq2]
  refine integral_congr_ae ?_
  filter_upwards [hI1.prod_left_ae, hI2.prod_left_ae] with r hr1 hr2
  have hline : ∀ s : ℝ, Φ (s, r) = Φ (0, r) + s • EuclideanSpace.single i (1 : ℝ) := by
    intro s; ext j
    simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    by_cases hji : j = i
    · subst hji; simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, hji]
  have hcoord : ∀ s : ℝ, (Φ (s, r)) i = s := fun s ↦ by
    simp [Φ, e, Equiv.piSplitAt_symm_apply]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ f (Φ (t, r)))
      (fderiv ℝ f (Φ (s, r)) (EuclideanSpace.single i (1 : ℝ))) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ Φ (t, r)) (EuclideanSpace.single i (1 : ℝ)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Φ (0, r) + t • EuclideanSpace.single i (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) s :=
        ((hasDerivAt_id s).smul_const _).const_add _
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hline)
    exact ((mem_ouCore_iff.mp hf).1.differentiable (by simp) (Φ (s, r))).hasFDerivAt.comp_hasDerivAt
      s hlin
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ f (Φ (s, r))) := fun s ↦ (hderiv s).differentiableAt
  have hdeq : deriv (fun s : ℝ ↦ f (Φ (s, r))) =
      fun s ↦ fderiv ℝ f (Φ (s, r)) (EuclideanSpace.single i (1 : ℝ)) := funext fun s ↦
    (hderiv s).deriv
  have h1d := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ f (Φ (s, r))) hdiff (by simpa [Function.comp_apply, hcoord] using hr1)
    (by simpa [Function.comp_apply, hdeq] using hr2)
  simpa [hcoord, hdeq] using h1d

/-- Coordinatewise Gaussian integration by parts on `ouCore n`. -/
theorem ouCore_ibp_coord {f g : OUSpace n → ℝ} (hf : f ∈ ouCore n) (hg : g ∈ ouCore n)
    (i : Fin (n + 2)) :
    ∫ x, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) * g x ∂(ouMeasure n) =
      -∫ x, f x * (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) - x i * g x)
        ∂(ouMeasure n) := by
  have hstein := ouCore_stein (ouCore_mul hf hg) i
  have hprod : ∀ x : OUSpace n,
      fderiv ℝ (f * g) x (EuclideanSpace.single i (1 : ℝ)) =
        f x * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) +
          g x * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := fun x ↦ by
    have hfd := ((mem_ouCore_iff.mp hf).1.differentiable (by simp) x).hasFDerivAt.mul
      ((mem_ouCore_iff.mp hg).1.differentiable (by simp) x).hasFDerivAt
    rw [hfd.fderiv]; simp [smul_eq_mul]
  simp_rw [hprod] at hstein
  have hi1 : Integrable (fun x : OUSpace n ↦ f x * fderiv ℝ g x (EuclideanSpace.single i 1))
      (ouMeasure n) :=
    ouCore_integrable (ouCore_mul hf (fderiv_apply_mem_ouCore hg (EuclideanSpace.single i 1)))
  have hi2 : Integrable (fun x : OUSpace n ↦ g x * fderiv ℝ f x (EuclideanSpace.single i 1))
      (ouMeasure n) :=
    ouCore_integrable (ouCore_mul hg (fderiv_apply_mem_ouCore hf (EuclideanSpace.single i 1)))
  have hi3 : Integrable (fun x : OUSpace n ↦ x i * (f x * g x)) (ouMeasure n) :=
    ouCore_integrable (ouCore_mul (coord_mem_ouCore i) (ouCore_mul hf hg))
  rw [integral_add hi1 hi2] at hstein
  have hsub : ∫ x, f x * (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) - x i * g x)
        ∂(ouMeasure n) =
      ∫ x, f x * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) ∂(ouMeasure n) -
        ∫ x, x i * (f x * g x) ∂(ouMeasure n) := by
    have heq : (fun x : OUSpace n ↦ f x * (fderiv ℝ g x (EuclideanSpace.single i 1) - x i * g x)) =
        fun x ↦ f x * fderiv ℝ g x (EuclideanSpace.single i 1) - x i * (f x * g x) := by
      ext x; ring
    rw [heq, integral_sub hi1 hi3]
  have hcomm : ∫ x, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) * g x ∂(ouMeasure n) =
      ∫ x, g x * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) ∂(ouMeasure n) := by
    congr 1; ext x; ring
  have hmul : ∫ x, x i * (f * g) x ∂(ouMeasure n) = ∫ x, x i * (f x * g x) ∂(ouMeasure n) := rfl
  linarith

/-- Generator integration-by-parts identity on `ouCore n`. -/
theorem ouCore_ibp_generator {f g : OUSpace n → ℝ} (hf : f ∈ ouCore n) (hg : g ∈ ouCore n) :
    -∫ x, ouGenerator n f x * g x ∂(ouMeasure n) =
      ∫ x, ⟪gradient f x, gradient g x⟫_ℝ ∂(ouMeasure n) := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hb_eq : ∀ i : Fin (n + 2), b i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    ext j; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hgen_sum : ∀ x : OUSpace n,
      ouGenerator n f x * g x =
        ∑ i : Fin (n + 2),
          (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single i (1 : ℝ)) * g x -
            x i * (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) * g x)) := by
    intro x
    have hΔ : Δ f x = ∑ i : Fin (n + 2),
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ)) := by
      have h1 := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        (((mem_ouCore_iff.mp hf).1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      simpa only [hb_eq] using h1
    have hdrift : ⟪x, gradient f x⟫_ℝ =
        ∑ i : Fin (n + 2), x i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
      have hx : x = ∑ i : Fin (n + 2), x i • b i := by
        simpa [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
          (b.sum_repr' x).symm
      calc ⟪x, gradient f x⟫_ℝ
          = ⟪∑ i, x i • b i, gradient f x⟫_ℝ := by rw [← hx]
        _ = ∑ i, x i * ⟪b i, gradient f x⟫_ℝ := by
            rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
        _ = ∑ i, x i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; rw [hb_eq, real_inner_comm, inner_gradient_apply]
    simp only [ouGenerator_apply, hΔ, hdrift, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad_sum : ∀ x : OUSpace n,
      ⟪gradient f x, gradient g x⟫_ℝ =
        ∑ i : Fin (n + 2), fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
    intro x
    have hgf : gradient f x = ∑ i, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) • b i := by
      have h1 := (b.sum_repr' (gradient f x)).symm
      refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hb_eq, real_inner_comm, inner_gradient_apply]
    calc ⟪gradient f x, gradient g x⟫_ℝ
        = ⟪∑ i, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) • b i, gradient g x⟫_ℝ := by
            rw [← hgf]
      _ = ∑ i, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) * ⟪b i, gradient g x⟫_ℝ := by
            rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
      _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; rw [hb_eq, real_inner_comm, inner_gradient_apply]
  simp_rw [hgen_sum, hgrad_sum]
  have hintL : ∀ i : Fin (n + 2), Integrable (fun x : OUSpace n ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) * g x -
      x i * (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) * g x)) (ouMeasure n) := fun i ↦
    (ouCore_integrable (ouCore_mul
      (fderiv_apply_mem_ouCore (fderiv_apply_mem_ouCore hf _) _) hg)).sub
      (ouCore_integrable (ouCore_mul (coord_mem_ouCore i)
        (ouCore_mul (fderiv_apply_mem_ouCore hf _) hg)))
  have hintR : ∀ i : Fin (n + 2), Integrable (fun x : OUSpace n ↦
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) (ouMeasure n) := fun i ↦
    ouCore_integrable (ouCore_mul (fderiv_apply_mem_ouCore hf _) (fderiv_apply_mem_ouCore hg _))
  rw [(integrable_and_integral_sum_ou Finset.univ fun i _ ↦ hintL i).2,
    (integrable_and_integral_sum_ou Finset.univ fun i _ ↦ hintR i).2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := ouCore_ibp_coord (fderiv_apply_mem_ouCore hf (EuclideanSpace.single i (1 : ℝ))) hg i
  have hi_a : Integrable (fun x : OUSpace n ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) *
        g x) (ouMeasure n) :=
    ouCore_integrable (ouCore_mul
      (fderiv_apply_mem_ouCore (fderiv_apply_mem_ouCore hf (EuclideanSpace.single i 1)) _) hg)
  have hi_b : Integrable (fun x : OUSpace n ↦
      x i * (fderiv ℝ f x (EuclideanSpace.single i 1) * g x)) (ouMeasure n) :=
    ouCore_integrable (ouCore_mul (coord_mem_ouCore i)
      (ouCore_mul (fderiv_apply_mem_ouCore hf (EuclideanSpace.single i 1)) hg))
  have hi_c : Integrable (fun x : OUSpace n ↦
      fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ g x (EuclideanSpace.single i 1))
      (ouMeasure n) :=
    ouCore_integrable (ouCore_mul (fderiv_apply_mem_ouCore hf (EuclideanSpace.single i 1))
      (fderiv_apply_mem_ouCore hg (EuclideanSpace.single i 1)))
  rw [integral_sub hi_a hi_b, hibp]
  have hsub2 : ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) *
        (fderiv ℝ g x (EuclideanSpace.single i 1) - x i * g x) ∂(ouMeasure n) =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ g x (EuclideanSpace.single i 1)
          ∂(ouMeasure n) -
        ∫ x, x i * (fderiv ℝ f x (EuclideanSpace.single i 1) * g x) ∂(ouMeasure n) := by
    have heq : (fun x : OUSpace n ↦ fderiv ℝ f x (EuclideanSpace.single i 1) *
          (fderiv ℝ g x (EuclideanSpace.single i 1) - x i * g x)) =
        fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ g x (EuclideanSpace.single i 1) -
          x i * (fderiv ℝ f x (EuclideanSpace.single i 1) * g x) := by ext x; ring
    rw [heq, integral_sub hi_c hi_b]
  linarith

/-- Identification of the Ornstein–Uhlenbeck Dirichlet form with the gradient inner product
on `ouCore n`. -/
theorem dirichletForm_ouCore {f g : OUSpace n → ℝ} (hf : f ∈ ouCore n) (hg : g ∈ ouCore n) :
    dirichletForm (ouL2Semigroup n) ((ouCore_memLp hf).toLp f) ((ouCore_memLp hg).toLp g) =
      ∫ x, ⟪gradient f x, gradient g x⟫_ℝ ∂(ouMeasure n) := by
  rw [(dirichletForm_eq_neg_inner_l2Generator (ouCore_inDomain hf) _).2, L2.inner_def,
    ← ouCore_ibp_generator hf hg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ouCore_l2Generator_ae hf, (ouCore_memLp hg).coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

/-- `L^2(ouMeasure n)` contraction property `‖ouL2Semigroup n t u‖ ≤ ‖u‖` for `t ≥ 0`. -/
theorem ouL2Semigroup_norm_le {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 (ouMeasure n)) :
    ‖ouL2Semigroup n t u‖ ≤ ‖u‖ := by
  have hcore : ∀ {f : OUSpace n → ℝ} (hf : f ∈ ouCore n),
      ‖ouL2Semigroup n t ((ouCore_memLp hf).toLp f)‖ ≤ ‖(ouCore_memLp hf).toLp f‖ := by
    intro f hf
    have hff : f * f ∈ ouCore n := ouCore_mul hf hf
    have h1 : (fun _ : OUSpace n ↦ (1 : ℝ)) ∈ ouCore n := ouCore_const 1
    have hsq_le : ∀ x : OUSpace n, (ouSemigroup n t f x) ^ 2 ≤ ouSemigroup n t (f * f) x := by
      intro x
      set a := Real.exp (-t)
      set b := Real.sqrt (1 - Real.exp (-2 * t))
      have ha1 : |a| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
      have hb1 : |b| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
        linarith [Real.exp_pos (-2 * t)]
      obtain ⟨C₀, N₀, hC₀, hbd₀⟩ := (mem_ouCore_iff.mp hf).2 0
      have hg_cont : Continuous (fun y : OUSpace n ↦ f (a • x + b • y)) :=
        (mem_ouCore_iff.mp hf).1.continuous.comp (continuous_affine_ou (a • x) b)
      have hg_mem : MemLp (fun y : OUSpace n ↦ f (a • x + b • y)) 2 (ouMeasure n) := by
        rw [memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
        refine ((polyBound_integrable_ou n (2 * N₀)).const_mul
          ((C₀ * (1 + ‖x‖) ^ N₀) ^ 2)).mono' (hg_cont.pow 2).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        have h0 := hbd₀ (a • x + b • y); rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        have habs : |f (a • x + b • y)| ≤ (C₀ * (1 + ‖x‖) ^ N₀) * (1 + ‖y‖) ^ N₀ :=
          h0.trans (by
            calc C₀ * (1 + ‖a • x + b • y‖) ^ N₀
                ≤ C₀ * ((1 + ‖x‖) ^ N₀ * (1 + ‖y‖) ^ N₀) :=
                  mul_le_mul_of_nonneg_left (polyBound_affine_le ha1 hb1 x y N₀) hC₀
              _ = _ := by ring)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc f (a • x + b • y) ^ 2 = |f (a • x + b • y)| ^ 2 := (sq_abs _).symm
          _ ≤ ((C₀ * (1 + ‖x‖) ^ N₀) * (1 + ‖y‖) ^ N₀) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (C₀ * (1 + ‖x‖) ^ N₀) ^ 2 * (1 + ‖y‖) ^ (2 * N₀) := by
            rw [mul_pow, ← pow_mul, mul_comm N₀ 2]
      have hcs := abs_real_inner_le_norm (hg_mem.toLp _) ((ouCore_memLp h1).toLp _)
      have hcs2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hinner : ⟪hg_mem.toLp _, (ouCore_memLp h1).toLp _⟫_ℝ = ouSemigroup n t f x := by
        rw [L2.inner_def, ouSemigroup_apply]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp, (ouCore_memLp h1).coeFn_toLp] with y hy1 hy2
        rw [RCLike.inner_apply, conj_trivial, hy1, hy2, one_mul]
      have hn1 : ‖(ouCore_memLp h1).toLp (fun _ : OUSpace n ↦ (1 : ℝ))‖ ^ 2 = 1 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have heq : ∫ y, ‖((ouCore_memLp h1).toLp (fun _ ↦ (1 : ℝ))) y‖ ^ 2 ∂(ouMeasure n) =
            ∫ _ : OUSpace n, (1 : ℝ) ∂(ouMeasure n) := by
          refine integral_congr_ae ?_
          filter_upwards [(ouCore_memLp h1).coeFn_toLp] with y hy; rw [hy]; norm_num
        rw [heq, integral_const, probReal_univ, one_smul]
      have hng : ‖hg_mem.toLp _‖ ^ 2 = ouSemigroup n t (f * f) x := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ouSemigroup_apply]
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with y hy
        rw [hy, Real.norm_eq_abs, sq_abs, Pi.mul_apply, sq]
      rw [hinner, sq_abs, mul_pow, hn1, mul_one, hng] at hcs2
      exact hcs2
    have hsq : ‖ouL2Semigroup n t ((ouCore_memLp hf).toLp f)‖ ^ 2 ≤
        ‖(ouCore_memLp hf).toLp f‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      have hL : ∫ x, ‖(ouL2Semigroup n t ((ouCore_memLp hf).toLp f)) x‖ ^ 2 ∂(ouMeasure n) =
          ∫ x, (ouSemigroup n t f x) ^ 2 ∂(ouMeasure n) := by
        refine integral_congr_ae ?_
        filter_upwards [ouL2Semigroup_ae_eq ht (ouCore_memLp hf)] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      have hR : ∫ x, ‖((ouCore_memLp hf).toLp f) x‖ ^ 2 ∂(ouMeasure n) =
          ∫ x, ouSemigroup n t (f * f) x ∂(ouMeasure n) := by
        have hsym := ouL2Semigroup_symm ht ((ouCore_memLp hff).toLp (f * f))
          ((ouCore_memLp h1).toLp (fun _ ↦ 1))
        rw [L2.inner_def, L2.inner_def] at hsym
        have h1' : ∫ x, ⟪(ouL2Semigroup n t ((ouCore_memLp hff).toLp (f * f))) x,
            ((ouCore_memLp h1).toLp (fun _ ↦ 1)) x⟫_ℝ ∂(ouMeasure n) =
            ∫ x, ouSemigroup n t (f * f) x ∂(ouMeasure n) := by
          refine integral_congr_ae ?_
          filter_upwards [ouL2Semigroup_ae_eq ht (ouCore_memLp hff),
            (ouCore_memLp h1).coeFn_toLp] with x hx1 hx2
          rw [RCLike.inner_apply, conj_trivial, hx1, hx2, one_mul]
        have h2' : ∫ x, ⟪((ouCore_memLp hff).toLp (f * f)) x,
            (ouL2Semigroup n t ((ouCore_memLp h1).toLp (fun _ ↦ 1))) x⟫_ℝ ∂(ouMeasure n) =
            ∫ x, ‖((ouCore_memLp hf).toLp f) x‖ ^ 2 ∂(ouMeasure n) := by
          refine integral_congr_ae ?_
          filter_upwards [(ouCore_memLp hff).coeFn_toLp, ouL2Semigroup_ae_eq ht (ouCore_memLp h1),
            (ouCore_memLp hf).coeFn_toLp] with x hx1 hx2 hx3
          rw [RCLike.inner_apply, conj_trivial, hx1, hx2, ouSemigroup_conservative t, Pi.mul_apply,
            one_mul, hx3, Real.norm_eq_abs, sq_abs, sq]
        linarith
      rw [hL, hR]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (ouCore_integrable (ouCore_semigroup ht hff)) (ae_of_all _ hsq_le)
    nlinarith [norm_nonneg (ouL2Semigroup n t ((ouCore_memLp hf).toLp f)),
      norm_nonneg ((ouCore_memLp hf).toLp f)]
  have hcl : IsClosed {v : Lp ℝ 2 (ouMeasure n) | ‖ouL2Semigroup n t v‖ ≤ ‖v‖} :=
    isClosed_le ((ouL2Semigroup n t).continuous.norm) continuous_norm
  have hsub : Set.range (fun f : ouCore n ↦ (ouCore_memLp f.2).toLp f.1) ⊆
      {v : Lp ℝ 2 (ouMeasure n) | ‖ouL2Semigroup n t v‖ ≤ ‖v‖} := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩; exact hcore hf
  exact (hcl.closure_subset_iff.mpr hsub) (by rw [(ouCore_dense_l2 n).closure_eq]; trivial)


end GaussianIBPAndContraction

end Papers.arxiv_2601_17166

end
