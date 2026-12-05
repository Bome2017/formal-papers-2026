module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.GaussianClosedForms

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.GaussianIdentifiability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Counterexample to the Literal $p > 1$ Bound in Remark 5.10

This module formalizes the Jensen-direction counterexample refuting the literal $p > 1$ upper
bound stated in Remark 5.10 (`ex_article_my.tex`, line 1174) of Luo and Zhang (*Minkowski-Type
Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
Adaptation*, `arXiv:2606.26482v1`), proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- `Papers.«arxiv-2606.26482».erratum_remark510_p_power_jensen`: explicit 1-dimensional diagonal
  Gaussian mixtures $\nu_0, \nu_1 \in \mathcal{M}(\mathcal{DLS}(\mu_{g_1}))$ at $p = 2$ for which
  $W_2(\nu_0, \nu_1) + 2^{3/2} \pi^{-1/4} \Gamma(3/2)^{1/2} \sum_{i \in \{0, 1\}} \sum_{j_i}
  \lambda_{i, j_i} s_{i, j_i} < MW_{\mathcal{DLS}(\mu_{g_1}), 2}(\nu_0, \nu_1)$.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5.2,
  Remark 5.10 (line 1174).
-/

public section

namespace Papers.arxiv_2606_26482

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti
open scoped ENNReal NNReal BigOperators Matrix MatrixOrder Ring

section Remark510Erratum

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def vec1 (x : ℝ) : E1 := WithLp.toLp 2 ![x]

private def mat1 (v : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![v]

private lemma measurable_vec1 : Measurable vec1 :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i : Fin 1 ↦ by fin_cases i; exact continuous_id)).measurable

private lemma mat1_posDef {v : ℝ} (hv : 0 < v) : (mat1 v).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h)
    have hval : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * mat1 v i j * xj) =
        v * (x 0) ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner : ∀ i : Fin 1,
          (x.sum fun j xj ↦ star (x i) * mat1 v i j * xj) = star (x i) * mat1 v i 0 * x 0 :=
        fun i ↦ by rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one]
      simp_rw [hinner, Fin.sum_univ_one, mat1, Matrix.of_apply, Matrix.cons_val_zero, star_trivial]
      ring
    rw [hval]
    exact mul_pos hv (sq_pos_of_ne_zero hx0)

private lemma map_eval0_multivariateGaussian (a : ℝ) {s : ℝ} (hs : 0 < s) :
    (multivariateGaussian (vec1 a) (mat1 (s ^ 2))).map (fun x : E1 ↦ x.ofLp 0) =
      gaussianReal a ⟨s ^ 2, sq_nonneg s⟩ := by
  have hS := mat1_posDef (sq_pos_of_pos hs)
  have heval := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := vec1 a) hS.posSemidef (i := (0 : Fin 1))
  have hv : (mat1 (s ^ 2) 0 0).toNNReal = ⟨s ^ 2, sq_nonneg s⟩ := by
    apply Subtype.ext
    change ((mat1 (s ^ 2) 0 0).toNNReal : ℝ) = s ^ 2
    exact Real.coe_toNNReal (s ^ 2) (sq_nonneg s)
  simpa only [vec1, Matrix.cons_val_zero, hv] using heval.map_eq

private lemma map_vec1_gaussianReal (a : ℝ) {s : ℝ} (hs : 0 < s) :
    (gaussianReal a ⟨s ^ 2, sq_nonneg s⟩).map vec1 =
      multivariateGaussian (vec1 a) (mat1 (s ^ 2)) := by
  have hmeas_ev : Measurable (fun x : E1 ↦ x.ofLp 0) := by fun_prop
  rw [← map_eval0_multivariateGaussian a hs, Measure.map_map measurable_vec1 hmeas_ev]
  have hid : vec1 ∘ (fun x : E1 ↦ x.ofLp 0) = id := by
    ext x i; fin_cases i; rfl
  rw [hid, Measure.map_id]

private lemma diagLocationScaleFamily_fin1_eq :
    diagLocationScaleFamily (multivariateGaussian (0 : E1) (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      {μ : Measure E1 | ∃ (m : E1) (S : Matrix (Fin 1) (Fin 1) ℝ),
        S.PosDef ∧ μ = multivariateGaussian m S} := by
  ext μ
  rw [mem_diagLocationScaleFamily_iff]
  constructor
  · rintro ⟨d, b, hd, rfl⟩
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : E1) h1 (Matrix.diagonal d) b
    have hfn : affineMap (Matrix.diagonal d) b =
        fun x : E1 ↦ (Matrix.toEuclideanLin (Matrix.diagonal d)) x + b := by
      ext x i; simp [affineMap_apply]
    rw [hfn]
    refine ⟨b, Matrix.diagonal d * 1 * (Matrix.diagonal d)ᵀ, ?_, ?_⟩
    · have hmat : Matrix.diagonal d * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Matrix.diagonal d)ᵀ =
          mat1 ((d 0) ^ 2) := by
        ext i j; fin_cases i; fin_cases j
        simp [mat1, Matrix.mul_apply, pow_two]
      rw [hmat]
      exact mat1_posDef (sq_pos_of_pos (hd 0))
    · simpa only [map_zero, zero_add] using haff
  · rintro ⟨m, S, hS, rfl⟩
    have hS00 : 0 < S 0 0 := by
      have h := hS.2 (x := Finsupp.single 0 (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
      simpa [Matrix.mulVec, dotProduct, Finsupp.single_apply] using h
    refine ⟨fun _ ↦ √(S 0 0), m, fun _ ↦ Real.sqrt_pos.mpr hS00, ?_⟩
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : E1) h1 (Matrix.diagonal (fun _ : Fin 1 ↦ √(S 0 0))) m
    have hfn : affineMap (Matrix.diagonal (fun _ : Fin 1 ↦ √(S 0 0))) m =
        fun x : E1 ↦
          (Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ √(S 0 0)))) x + m := by
      ext x i; simp [affineMap_apply]
    have hmat : Matrix.diagonal (fun _ : Fin 1 ↦ √(S 0 0)) * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (Matrix.diagonal (fun _ : Fin 1 ↦ √(S 0 0)))ᵀ = S := by
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Real.mul_self_sqrt hS00.le]
    rw [hfn, haff, map_zero, zero_add, hmat]

private lemma weightedPhiDist_fin1_sq (x y : E1) :
    weightedPhiDist (fun t : ℝ ↦ t ^ (2 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ (1 : ℝ)) x y = |x.ofLp 0 - y.ofLp 0| := by
  have hφ := Real.isMatkowskiMinkowski_rpow (p := (2 : ℝ)) (by norm_num)
  rw [weightedPhiDist_apply]
  simp only [Fin.sum_univ_one, one_mul]
  exact Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (abs_nonneg _)

private lemma integral_sq_sub_mean_gaussianReal (a : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, (x - a) ^ 2 ∂gaussianReal a v = v := by
  have hv := ProbabilityTheory.variance_id_gaussianReal (μ := a) (v := v)
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)] at hv
  simpa only [id_eq, ProbabilityTheory.integral_id_gaussianReal] using hv

private lemma integrable_sq_gaussianReal (a : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal a v) := by
  have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := a) (v := v) (p := 2)).integrable_sq
  exact h

private lemma phiWassersteinDist_gaussian1D_sq_ge (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let hφ := Real.isMatkowskiMinkowski_rpow (p := (2 : ℝ)) (by norm_num)
    let hlam : IsPosWeightVec (fun _ : Fin 1 ↦ (1 : ℝ)) :=
      (isPosWeightVec_iff _).mpr ⟨fun _ ↦ one_pos, by simp⟩
    let heta : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ one_pos
    (a - b) ^ 2 + (s - t) ^ 2 ≤
      (weightedPhiWassersteinDist hφ hlam heta
        (multivariateGaussian (vec1 a) (mat1 (s ^ 2)))
        (multivariateGaussian (vec1 b) (mat1 (t ^ 2)))) ^ 2 := by
  intro hφ hlam heta
  let μ₀ := multivariateGaussian (vec1 a) (mat1 (s ^ 2))
  let μ₁ := multivariateGaussian (vec1 b) (mat1 (t ^ 2))
  have hcost_ge : ENNReal.ofReal ((a - b) ^ 2 + (s - t) ^ 2) ≤
      @phiTransportCost E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace
        (fun x : ℝ ↦ x ^ (2 : ℝ)) μ₀ μ₁ := by
    rw [@phiTransportCost_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
    refine le_iInf₂ fun γ hγ ↦ ?_
    have hprob_γ : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      have h1 : γ Set.univ = γ.fst Set.univ := by
        change γ (Prod.fst ⁻¹' Set.univ) = γ.map Prod.fst Set.univ
        rw [Measure.map_apply measurable_fst MeasurableSet.univ]
      rw [h1, hγ.1, measure_univ]
    have hmap_x : γ.map (fun p : E1 × E1 ↦ p.1.ofLp 0) = gaussianReal a ⟨s ^ 2, sq_nonneg s⟩ := by
      have hcomp : (fun p : E1 × E1 ↦ p.1.ofLp 0) = (fun x : E1 ↦ x.ofLp 0) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst]
      change γ.fst.map (fun x : E1 ↦ x.ofLp 0) = _
      rw [hγ.1]
      exact map_eval0_multivariateGaussian a hs
    have hmap_y : γ.map (fun p : E1 × E1 ↦ p.2.ofLp 0) = gaussianReal b ⟨t ^ 2, sq_nonneg t⟩ := by
      have hcomp : (fun p : E1 × E1 ↦ p.2.ofLp 0) = (fun y : E1 ↦ y.ofLp 0) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd]
      change γ.snd.map (fun y : E1 ↦ y.ofLp 0) = _
      rw [hγ.2]
      exact map_eval0_multivariateGaussian b ht
    have hint_x : Integrable (fun p : E1 × E1 ↦ p.1.ofLp 0) γ := by
      have h1 := ProbabilityTheory.memLp_id_gaussianReal (μ := a) (v := ⟨s ^ 2, sq_nonneg s⟩)
        (p := 1)
      have h2 : Integrable (fun z : ℝ ↦ z) (gaussianReal a ⟨s ^ 2, sq_nonneg s⟩) :=
        memLp_one_iff_integrable.mp h1
      rw [← hmap_x] at h2
      exact (integrable_map_measure continuous_id.aestronglyMeasurable
        (by fun_prop : Measurable fun p : E1 × E1 ↦ p.1.ofLp 0).aemeasurable).mp h2
    have hint_y : Integrable (fun p : E1 × E1 ↦ p.2.ofLp 0) γ := by
      have h1 := ProbabilityTheory.memLp_id_gaussianReal (μ := b) (v := ⟨t ^ 2, sq_nonneg t⟩)
        (p := 1)
      have h2 : Integrable (fun z : ℝ ↦ z) (gaussianReal b ⟨t ^ 2, sq_nonneg t⟩) :=
        memLp_one_iff_integrable.mp h1
      rw [← hmap_y] at h2
      exact (integrable_map_measure continuous_id.aestronglyMeasurable
        (by fun_prop : Measurable fun p : E1 × E1 ↦ p.2.ofLp 0).aemeasurable).mp h2
    have hint_x2 : Integrable (fun p : E1 × E1 ↦ (p.1.ofLp 0) ^ 2) γ := by
      have h2 := integrable_sq_gaussianReal a ⟨s ^ 2, sq_nonneg s⟩
      rw [← hmap_x] at h2
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (by fun_prop : Measurable fun p : E1 × E1 ↦ p.1.ofLp 0).aemeasurable).mp h2
    have hint_y2 : Integrable (fun p : E1 × E1 ↦ (p.2.ofLp 0) ^ 2) γ := by
      have h2 := integrable_sq_gaussianReal b ⟨t ^ 2, sq_nonneg t⟩
      rw [← hmap_y] at h2
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (by fun_prop : Measurable fun p : E1 × E1 ↦ p.2.ofLp 0).aemeasurable).mp h2
    have hint_xa2 : Integrable (fun p : E1 × E1 ↦ (p.1.ofLp 0 - a) ^ 2) γ := by
      have hrew : (fun p : E1 × E1 ↦ (p.1.ofLp 0 - a) ^ 2) =
          fun p ↦ (p.1.ofLp 0) ^ 2 - 2 * a * (p.1.ofLp 0) + a ^ 2 := by ext p; ring
      rw [hrew]
      exact (hint_x2.sub (hint_x.const_mul (2 * a))).add (integrable_const _)
    have hint_yb2 : Integrable (fun p : E1 × E1 ↦ (p.2.ofLp 0 - b) ^ 2) γ := by
      have hrew : (fun p : E1 × E1 ↦ (p.2.ofLp 0 - b) ^ 2) =
          fun p ↦ (p.2.ofLp 0) ^ 2 - 2 * b * (p.2.ofLp 0) + b ^ 2 := by ext p; ring
      rw [hrew]
      exact (hint_y2.sub (hint_y.const_mul (2 * b))).add (integrable_const _)
    have hint_diff2 : Integrable (fun p : E1 × E1 ↦ (p.1.ofLp 0 - p.2.ofLp 0) ^ 2) γ := by
      have hcont : Continuous (fun p : E1 × E1 ↦ (p.1.ofLp 0 - p.2.ofLp 0) ^ 2) := by fun_prop
      refine ((hint_x2.add hint_y2).const_mul 2).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (p.1.ofLp 0 + p.2.ofLp 0)]
    have hpt_ge : ∀ p : E1 × E1,
        (a - b) ^ 2 + (s - t) ^ 2 +
            2 * (a - b) * ((p.1.ofLp 0 - a) - (p.2.ofLp 0 - b)) +
            (1 - t / s) * ((p.1.ofLp 0 - a) ^ 2 - s ^ 2) +
            (1 - s / t) * ((p.2.ofLp 0 - b) ^ 2 - t ^ 2) ≤
          (p.1.ofLp 0 - p.2.ofLp 0) ^ 2 := fun p ↦ by
      have hsq : 0 ≤ (t / s) * ((p.1.ofLp 0 - a) - (s / t) * (p.2.ofLp 0 - b)) ^ 2 :=
        mul_nonneg (div_nonneg ht.le hs.le) (sq_nonneg _)
      have hid : (p.1.ofLp 0 - p.2.ofLp 0) ^ 2 -
          ((a - b) ^ 2 + (s - t) ^ 2 +
            2 * (a - b) * ((p.1.ofLp 0 - a) - (p.2.ofLp 0 - b)) +
            (1 - t / s) * ((p.1.ofLp 0 - a) ^ 2 - s ^ 2) +
            (1 - s / t) * ((p.2.ofLp 0 - b) ^ 2 - t ^ 2)) =
          (t / s) * ((p.1.ofLp 0 - a) - (s / t) * (p.2.ofLp 0 - b)) ^ 2 := by
        field_simp [hs.ne', ht.ne']; ring
      linarith
    have hf0 : Integrable (fun _ : E1 × E1 ↦ (a - b) ^ 2 + (s - t) ^ 2) γ := integrable_const _
    have hf1 : Integrable
        (fun p : E1 × E1 ↦ 2 * (a - b) * ((p.1.ofLp 0 - a) - (p.2.ofLp 0 - b))) γ :=
      ((hint_x.sub (integrable_const a)).sub (hint_y.sub (integrable_const b))).const_mul _
    have hf2 : Integrable (fun p : E1 × E1 ↦ (1 - t / s) * ((p.1.ofLp 0 - a) ^ 2 - s ^ 2)) γ :=
      (hint_xa2.sub (integrable_const _)).const_mul _
    have hf3 : Integrable (fun p : E1 × E1 ↦ (1 - s / t) * ((p.2.ofLp 0 - b) ^ 2 - t ^ 2)) γ :=
      (hint_yb2.sub (integrable_const _)).const_mul _
    have hint_lhs : Integrable (fun p : E1 × E1 ↦
        (a - b) ^ 2 + (s - t) ^ 2 +
          2 * (a - b) * ((p.1.ofLp 0 - a) - (p.2.ofLp 0 - b)) +
          (1 - t / s) * ((p.1.ofLp 0 - a) ^ 2 - s ^ 2) +
          (1 - s / t) * ((p.2.ofLp 0 - b) ^ 2 - t ^ 2)) γ :=
      ((hf0.add hf1).add hf2).add hf3
    have hEx : ∫ p : E1 × E1, (p.1.ofLp 0 - a) ∂γ = 0 := by
      have hm : Measurable (fun p : E1 × E1 ↦ p.1.ofLp 0) := by fun_prop
      have h1 : ∫ p : E1 × E1, p.1.ofLp 0 ∂γ = a := by
        change ∫ p : E1 × E1, id (p.1.ofLp 0) ∂γ = a
        rw [← integral_map hm.aemeasurable continuous_id.aestronglyMeasurable, hmap_x]
        exact ProbabilityTheory.integral_id_gaussianReal
      rw [integral_sub hint_x (integrable_const a), h1, integral_const, probReal_univ,
        one_smul, sub_self]
    have hEy : ∫ p : E1 × E1, (p.2.ofLp 0 - b) ∂γ = 0 := by
      have hm : Measurable (fun p : E1 × E1 ↦ p.2.ofLp 0) := by fun_prop
      have h1 : ∫ p : E1 × E1, p.2.ofLp 0 ∂γ = b := by
        change ∫ p : E1 × E1, id (p.2.ofLp 0) ∂γ = b
        rw [← integral_map hm.aemeasurable continuous_id.aestronglyMeasurable, hmap_y]
        exact ProbabilityTheory.integral_id_gaussianReal
      rw [integral_sub hint_y (integrable_const b), h1, integral_const, probReal_univ,
        one_smul, sub_self]
    have hVx : ∫ p : E1 × E1, ((p.1.ofLp 0 - a) ^ 2 - s ^ 2) ∂γ = 0 := by
      have hm : Measurable (fun p : E1 × E1 ↦ p.1.ofLp 0) := by fun_prop
      have hcont : Continuous (fun z : ℝ ↦ (z - a) ^ 2) := by fun_prop
      have h1 : ∫ p : E1 × E1, (p.1.ofLp 0 - a) ^ 2 ∂γ = s ^ 2 := by
        rw [← integral_map hm.aemeasurable hcont.aestronglyMeasurable, hmap_x]
        exact integral_sq_sub_mean_gaussianReal a ⟨s ^ 2, sq_nonneg s⟩
      rw [integral_sub hint_xa2 (integrable_const _), h1, integral_const, probReal_univ,
        one_smul, sub_self]
    have hVy : ∫ p : E1 × E1, ((p.2.ofLp 0 - b) ^ 2 - t ^ 2) ∂γ = 0 := by
      have hm : Measurable (fun p : E1 × E1 ↦ p.2.ofLp 0) := by fun_prop
      have hcont : Continuous (fun z : ℝ ↦ (z - b) ^ 2) := by fun_prop
      have h1 : ∫ p : E1 × E1, (p.2.ofLp 0 - b) ^ 2 ∂γ = t ^ 2 := by
        rw [← integral_map hm.aemeasurable hcont.aestronglyMeasurable, hmap_y]
        exact integral_sq_sub_mean_gaussianReal b ⟨t ^ 2, sq_nonneg t⟩
      rw [integral_sub hint_yb2 (integrable_const _), h1, integral_const, probReal_univ,
        one_smul, sub_self]
    have hint_ge : (a - b) ^ 2 + (s - t) ^ 2 ≤ ∫ p : E1 × E1, (p.1.ofLp 0 - p.2.ofLp 0) ^ 2 ∂γ := by
      have hmono := integral_mono hint_lhs hint_diff2 hpt_ge
      have hlhs_eq : ∫ p : E1 × E1,
          ((a - b) ^ 2 + (s - t) ^ 2 +
            2 * (a - b) * ((p.1.ofLp 0 - a) - (p.2.ofLp 0 - b)) +
            (1 - t / s) * ((p.1.ofLp 0 - a) ^ 2 - s ^ 2) +
            (1 - s / t) * ((p.2.ofLp 0 - b) ^ 2 - t ^ 2)) ∂γ =
          (a - b) ^ 2 + (s - t) ^ 2 := by
        have hadd3 := integral_add ((hf0.add hf1).add hf2) hf3
        have hadd2 := integral_add (hf0.add hf1) hf2
        have hadd1 := integral_add hf0 hf1
        have hsub := integral_sub (hint_x.sub (integrable_const a))
          (hint_y.sub (integrable_const b))
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd3 hadd2 hadd1 hsub
        rw [hadd3, hadd2, hadd1, integral_const, probReal_univ, one_smul,
          integral_const_mul, hsub, hEx, hEy,
          integral_const_mul, hVx, integral_const_mul, hVy]
        ring
      linarith
    have hpt_enn : ∀ p : E1 × E1,
        Real.applyENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
          (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist p.1 p.2) =
          ENNReal.ofReal ((p.1.ofLp 0 - p.2.ofLp 0) ^ 2) := fun p ↦ by
      rw [@edist_dist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
        weightedPhiMetricSpace_dist_eq, weightedPhiDist_fin1_sq,
        Real.applyENNReal_ofReal _ (abs_nonneg _), Real.rpow_two, sq_abs]
    simp_rw [hpt_enn]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hint_ge
  have hnn : 0 ≤ (a - b) ^ 2 + (s - t) ^ 2 := by positivity
  have hinv_rpow : ∀ y : ℝ, 0 ≤ y →
      Real.invNonneg (fun x : ℝ ↦ x ^ (2 : ℝ)) y = √y := fun y hy ↦ by
    have hval : (√y) ^ (2 : ℝ) = y := by rw [Real.rpow_two, Real.sq_sqrt hy]
    exact hφ.bijOn.injOn (Real.invNonneg_nonneg hφ.bijOn y) (Real.sqrt_nonneg y)
      (by rw [Real.apply_invNonneg hφ.bijOn hy, hval])
  have hfin : @phiTransportCost E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace
      (fun x : ℝ ↦ x ^ (2 : ℝ)) μ₀ μ₁ < ⊤ := by
    have hprod : IsCoupling (μ₀.prod μ₁) μ₀ μ₁ :=
      ⟨by simp [Measure.fst_prod], by simp [Measure.snd_prod]⟩
    rw [@phiTransportCost_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
    refine lt_of_le_of_lt (iInf₂_le (μ₀.prod μ₁) hprod) ?_
    have hpt_enn : ∀ p : E1 × E1,
        Real.applyENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
          (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist p.1 p.2) =
          ENNReal.ofReal ((p.1.ofLp 0 - p.2.ofLp 0) ^ 2) := fun p ↦ by
      rw [@edist_dist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
        weightedPhiMetricSpace_dist_eq, weightedPhiDist_fin1_sq,
        Real.applyENNReal_ofReal _ (abs_nonneg _), Real.rpow_two, sq_abs]
    simp_rw [hpt_enn]
    have hmap_x : (μ₀.prod μ₁).map (fun p : E1 × E1 ↦ p.1.ofLp 0) =
        gaussianReal a ⟨s ^ 2, sq_nonneg s⟩ := by
      have hcomp : (fun p : E1 × E1 ↦ p.1.ofLp 0) = (fun x : E1 ↦ x.ofLp 0) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst]
      change (μ₀.prod μ₁).fst.map (fun x : E1 ↦ x.ofLp 0) = _
      rw [hprod.1]
      exact map_eval0_multivariateGaussian a hs
    have hmap_y : (μ₀.prod μ₁).map (fun p : E1 × E1 ↦ p.2.ofLp 0) =
        gaussianReal b ⟨t ^ 2, sq_nonneg t⟩ := by
      have hcomp : (fun p : E1 × E1 ↦ p.2.ofLp 0) = (fun y : E1 ↦ y.ofLp 0) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd]
      change (μ₀.prod μ₁).snd.map (fun y : E1 ↦ y.ofLp 0) = _
      rw [hprod.2]
      exact map_eval0_multivariateGaussian b ht
    have hint_x2 : Integrable (fun p : E1 × E1 ↦ (p.1.ofLp 0) ^ 2) (μ₀.prod μ₁) := by
      have h2 := integrable_sq_gaussianReal a ⟨s ^ 2, sq_nonneg s⟩
      rw [← hmap_x] at h2
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (by fun_prop : Measurable fun p : E1 × E1 ↦ p.1.ofLp 0).aemeasurable).mp h2
    have hint_y2 : Integrable (fun p : E1 × E1 ↦ (p.2.ofLp 0) ^ 2) (μ₀.prod μ₁) := by
      have h2 := integrable_sq_gaussianReal b ⟨t ^ 2, sq_nonneg t⟩
      rw [← hmap_y] at h2
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (by fun_prop : Measurable fun p : E1 × E1 ↦ p.2.ofLp 0).aemeasurable).mp h2
    have hint_diff2 :
        Integrable (fun p : E1 × E1 ↦ (p.1.ofLp 0 - p.2.ofLp 0) ^ 2) (μ₀.prod μ₁) := by
      have hcont : Continuous (fun p : E1 × E1 ↦ (p.1.ofLp 0 - p.2.ofLp 0) ^ 2) := by fun_prop
      refine ((hint_x2.add hint_y2).const_mul 2).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (p.1.ofLp 0 + p.2.ofLp 0)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hinv_le := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_ge
  rw [Real.invENNReal_ofReal _ hnn, hinv_rpow _ hnn] at hinv_le
  have hinv_ne :
      Real.invENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
        (@phiTransportCost E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace
          (fun x : ℝ ↦ x ^ (2 : ℝ)) μ₀ μ₁) ≠ ⊤ :=
    ((invENNReal_lt_top_iff (φ := fun x : ℝ ↦ x ^ (2 : ℝ))).mpr hfin).ne
  have hsqrt_le : √((a - b) ^ 2 + (s - t) ^ 2) ≤
      weightedPhiWassersteinDist hφ hlam heta μ₀ μ₁ := by
    rw [weightedPhiWassersteinDist_def,
      @phiWassersteinDist_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
      @phiWassersteinEDist_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
    have hto := ENNReal.toReal_mono hinv_ne hinv_le
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hto
  have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((a - b) ^ 2 + (s - t) ^ 2)]) hsqrt_le
  rwa [Real.sq_sqrt hnn] at hsq

private lemma gaussianReal_zero_one_Ici_zero :
    gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ)) = 1 / 2 := by
  have hneg : (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x : ℝ ↦ -x) =
      gaussianReal (0 : ℝ) (1 : ℝ≥0) := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1)
    have hfn : (fun x : ℝ ↦ (-1 : ℝ) * x) = fun x : ℝ ↦ -x := by ext x; ring
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = (1 : ℝ≥0) := by
      ext; norm_num
    rw [hfn, mul_zero, hv] at h
    exact h
  have hsym : gaussianReal (0 : ℝ) (1 : ℝ≥0) (Iic (0 : ℝ)) =
      gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ)) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ici, hpre]
  have hzero : gaussianReal (0 : ℝ) (1 : ℝ≥0) ({0} : Set ℝ) = 0 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hIio : gaussianReal (0 : ℝ) (1 : ℝ≥0) (Iio (0 : ℝ)) =
      gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ)) := by
    rw [← hsym]
    have hdiff : Iio (0 : ℝ) = Iic (0 : ℝ) \ ({0} : Set ℝ) := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hdiff, measure_sdiff_null hzero]
  have hsum : gaussianReal (0 : ℝ) (1 : ℝ≥0) (Iio (0 : ℝ)) +
      gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ)) = 1 := by
    rw [← measure_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Iio_union_Ici, measure_univ]
  rw [hIio] at hsum
  have h2 : (2 : ℝ≥0∞) * gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ)) = 1 := by
    rw [two_mul, hsum]
  calc
    gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ))
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 1 / 2 := by rw [h2, mul_one, one_div]

private lemma gaussianReal_zero_one_Iio_zero :
    gaussianReal (0 : ℝ) (1 : ℝ≥0) (Iio (0 : ℝ)) = 1 / 2 := by
  have hsum : gaussianReal (0 : ℝ) (1 : ℝ≥0) (Iio (0 : ℝ)) +
      gaussianReal (0 : ℝ) (1 : ℝ≥0) (Ici (0 : ℝ)) = 1 := by
    rw [← measure_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Iio_union_Ici, measure_univ]
  rw [gaussianReal_zero_one_Ici_zero] at hsum
  have hne : ((1 : ℝ≥0∞) / 2) ≠ ⊤ := by simp
  exact (ENNReal.add_left_inj hne).mp (by rw [hsum, ENNReal.add_halves])

/-- **Erratum 3 (Counterexample to the literal $p > 1$ inequality in Remark 5.10)**
(`ex_article_my.tex`, line 1174). In dimension $n = 1$ with $p = 2$, $\lambda = 1$, $\eta = 1$,
and the diagonal Gaussian location-scale dictionary $\mathcal{A} = \mathcal{DLS}(\mu_{g_1})$,
the literal inequality in Remark 5.10 pulls $(\cdot)^{1/p}$ inside $\sum_{j_i} \lambda_{i, j_i}$,
reversing Jensen's inequality for $p > 1$. For $\varepsilon = 10^{-4}$ and $M = 10^3$, the mixtures
$\nu_0 = (1 - \varepsilon)\mathcal{N}(0, \varepsilon^2) + \varepsilon\mathcal{N}(0, M^2)$ and
$\nu_1 = (1 - \varepsilon)\mathcal{N}(0, \varepsilon^2) + \frac{\varepsilon}{2}
\mathcal{N}(-M, \varepsilon^2) + \frac{\varepsilon}{2}\mathcal{N}(M, \varepsilon^2)$ satisfy
$W_2(\nu_0, \nu_1) + 2^{3/2} \pi^{-1/4} \Gamma(3/2)^{1/2} \sum_{i, j_i} \lambda_{i, j_i}
s_{i, j_i} < MW_{\mathcal{A}, 2}(\nu_0, \nu_1)$. -/
theorem erratum_remark510_p_power_jensen :
    let hφ := Real.isMatkowskiMinkowski_rpow (p := (2 : ℝ)) (by norm_num)
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let eta : Fin 1 → ℝ := fun _ ↦ 1
    let hlam : IsPosWeightVec lam := (isPosWeightVec_iff lam).mpr ⟨fun _ ↦ one_pos, by simp [lam]⟩
    let heta : ∀ i : Fin 1, 0 < eta i := fun _ ↦ one_pos
    let A : Set (Measure (EuclideanSpace ℝ (Fin 1))) :=
      diagLocationScaleFamily
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let ε : ℝ := 1 / 10000
    let M : ℝ := 1000
    let lam₀ : Fin 2 → ℝ := ![1 - ε, ε]
    let lam₁ : Fin 3 → ℝ := ![1 - ε, ε / 2, ε / 2]
    let m₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![0]]
    let m₁ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![-M], WithLp.toLp 2 ![M]]
    let S₀ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![!![ε ^ 2], !![M ^ 2]]
    let S₁ : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := ![!![ε ^ 2], !![ε ^ 2], !![ε ^ 2]]
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ∑ j₀, ENNReal.ofReal (lam₀ j₀) • multivariateGaussian (m₀ j₀) (S₀ j₀)
    let ν₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ∑ j₁, ENNReal.ofReal (lam₁ j₁) • multivariateGaussian (m₁ j₁) (S₁ j₁)
    let rhs_lit : ℝ :=
      (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ (-(1 / (2 * (2 : ℝ)))) *
        Real.Gamma (((2 : ℝ) + 1) / 2) ^ (1 / (2 : ℝ)) *
        ((∑ j₀, lam₀ j₀ * (∑ i, lam i * eta i ^ (2 : ℝ) * (√(S₀ j₀ i i)) ^ (2 : ℝ)) ^
            (1 / (2 : ℝ))) +
         (∑ j₁, lam₁ j₁ * (∑ i, lam i * eta i ^ (2 : ℝ) * (√(S₁ j₁ i i)) ^ (2 : ℝ)) ^
            (1 / (2 : ℝ))))
    IsWeightVec lam₀ ∧ IsWeightVec lam₁ ∧
      (∀ j₀, (S₀ j₀).PosDef) ∧ (∀ j₁, (S₁ j₁).PosDef) ∧
      (∀ j₀, multivariateGaussian (m₀ j₀) (S₀ j₀) ∈ A) ∧
      (∀ j₁, multivariateGaussian (m₁ j₁) (S₁ j₁) ∈ A) ∧
      weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ + rhs_lit <
        weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ := by
  intro hφ lam eta hlam heta A ε M lam₀ lam₁ m₀ m₁ S₀ S₁ ν₀ ν₁ rhs_lit
  have hε_pos : 0 < ε := by norm_num [ε]
  have hM_pos : 0 < M := by norm_num [M]
  have hlam₀ : IsWeightVec lam₀ := by
    refine ⟨fun j₀ ↦ by fin_cases j₀ <;> norm_num [lam₀, ε], ?_⟩
    simp [Fin.sum_univ_two, lam₀, ε]
  have hlam₁ : IsWeightVec lam₁ := by
    refine ⟨fun j₁ ↦ by fin_cases j₁ <;> norm_num [lam₁, ε], ?_⟩
    simp [Fin.sum_univ_three, lam₁, ε]; norm_num
  have hS₀ : ∀ j₀, (S₀ j₀).PosDef := fun j₀ ↦ by
    fin_cases j₀
    · exact mat1_posDef (sq_pos_of_pos hε_pos)
    · exact mat1_posDef (sq_pos_of_pos hM_pos)
  have hS₁ : ∀ j₁, (S₁ j₁).PosDef := fun j₁ ↦ by
    fin_cases j₁ <;> exact mat1_posDef (sq_pos_of_pos hε_pos)
  have hμ₀_mem : ∀ j₀, multivariateGaussian (m₀ j₀) (S₀ j₀) ∈ A := fun j₀ ↦ by
    rw [show A = _ from diagLocationScaleFamily_fin1_eq]
    exact ⟨m₀ j₀, S₀ j₀, hS₀ j₀, rfl⟩
  have hμ₁_mem : ∀ j₁, multivariateGaussian (m₁ j₁) (S₁ j₁) ∈ A := fun j₁ ↦ by
    rw [show A = _ from diagLocationScaleFamily_fin1_eq]
    exact ⟨m₁ j₁, S₁ j₁, hS₁ j₁, rfl⟩
  refine ⟨hlam₀, hlam₁, hS₀, hS₁, hμ₀_mem, hμ₁_mem, ?_⟩
  -- Step 1: Identifiability and finite 2nd moments on `A`
  have hId : IsIdentifiableMixtureFamily A := by
    rw [show A = _ from diagLocationScaleFamily_fin1_eq]
    exact MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_posDef
  have hA_fin : ∀ μ ∈ A, @HasFinitePhiMoment E1 _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace (fun x : ℝ ↦ x ^ (2 : ℝ)) μ := by
    intro μ hμ
    rw [show A = _ from diagLocationScaleFamily_fin1_eq] at hμ
    rcases hμ with ⟨m, S, hS, rfl⟩
    rw [@hasFinitePhiMoment_iff E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
    refine ⟨inferInstance, 0, ?_⟩
    have hpt : ∀ x : E1,
        Real.applyENNReal (fun t : ℝ ↦ t ^ (2 : ℝ))
          (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist x 0) =
          ENNReal.ofReal ((x.ofLp 0) ^ 2) := fun x ↦ by
      rw [@edist_dist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
        weightedPhiMetricSpace_dist_eq, weightedPhiDist_fin1_sq, PiLp.zero_apply, sub_zero,
        Real.applyENNReal_ofReal _ (abs_nonneg _), Real.rpow_two, sq_abs]
    simp_rw [hpt]
    have hS00 : 0 < S 0 0 := by
      have h := hS.2 (x := Finsupp.single 0 (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
      simpa [Matrix.mulVec, dotProduct, Finsupp.single_apply] using h
    have hmap : (multivariateGaussian m S).map (fun x : E1 ↦ x.ofLp 0) =
        gaussianReal (m.ofLp 0) (S 0 0).toNNReal :=
      (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := m) hS.posSemidef (i := (0 : Fin 1))).map_eq
    have hint : Integrable (fun x : E1 ↦ (x.ofLp 0) ^ 2) (multivariateGaussian m S) := by
      have h2 := integrable_sq_gaussianReal (m.ofLp 0) (S 0 0).toNNReal
      rw [← hmap] at h2
      exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (by fun_prop : Measurable fun x : E1 ↦ x.ofLp 0).aemeasurable).mp h2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  -- Step 2: Lower bound `14 < MW₂(ν₀, ν₁)` via identifiability & exact discrete coupling cost
  have hMW_gt : (14 : ℝ) < weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ := by
    let μ₀A : Fin 2 → A := fun j₀ ↦ ⟨multivariateGaussian (m₀ j₀) (S₀ j₀), hμ₀_mem j₀⟩
    let μ₁A : Fin 3 → A := fun j₁ ↦ ⟨multivariateGaussian (m₁ j₁) (S₁ j₁), hμ₁_mem j₁⟩
    have hν₀_mem : ν₀ ∈ mixtureFamily A := by
      rw [mem_mixtureFamily_iff]
      exact ⟨2, inferInstance, fun j₀ ↦ (μ₀A j₀).1, lam₀, fun j₀ ↦ (μ₀A j₀).2, hlam₀, rfl⟩
    have hν₁_mem : ν₁ ∈ mixtureFamily A := by
      rw [mem_mixtureFamily_iff]
      exact ⟨3, inferInstance, fun j₁ ↦ (μ₁A j₁).1, lam₁, fun j₁ ↦ (μ₁A j₁).2, hlam₁, rfl⟩
    have hMW_eq : weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ =
        discreteMixtureDist
          (fun a b : A ↦ weightedPhiWassersteinDist hφ hlam heta a.1 b.1)
          (fun t : ℝ ↦ t ^ (2 : ℝ)) lam₀ μ₀A lam₁ μ₁A := by
      rw [weightedPhiAdmissibleMixtureDist_def]
      have h1 := @admissibleMixtureDist_eq_mixtureDist E1
        (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace
        (weightedPhiMetricSpace_polishSpace hφ hlam heta) inferInstance
        (weightedPhiMetricSpace_borelSpace hφ hlam heta) A hId _ hφ hA_fin
        ⟨ν₀, hν₀_mem⟩ ⟨ν₁, hν₁_mem⟩
      rw [h1, mixtureDist_eq_discreteMixtureDist hId _ _ ⟨ν₀, hν₀_mem⟩ ⟨ν₁, hν₁_mem⟩
        hlam₀ (μ₀ := μ₀A) rfl hlam₁ (μ₁ := μ₁A) rfl]
      congr 1
      ext a b
      exact (weightedPhiWassersteinDist_def hφ hlam heta a.1 b.1).symm
    rcases exists_isDiscreteCoupling_discreteMixtureDist_eq
      (fun a b : A ↦ weightedPhiWassersteinDist hφ hlam heta a.1 b.1)
      (fun t : ℝ ↦ t ^ (2 : ℝ)) hlam₀ hlam₁ μ₀A μ₁A with ⟨w, hw, _, hweq⟩
    have hpair : ∀ j₀ j₁,
        ((m₀ j₀).ofLp 0 - (m₁ j₁).ofLp 0) ^ 2 + (√(S₀ j₀ 0 0) - √(S₁ j₁ 0 0)) ^ 2 ≤
          (weightedPhiWassersteinDist hφ hlam heta (μ₀A j₀).1 (μ₁A j₁).1) ^ (2 : ℝ) := by
      intro j₀ j₁
      rw [Real.rpow_two]
      fin_cases j₀ <;> fin_cases j₁
      · simpa [μ₀A, μ₁A, m₀, m₁, S₀, S₁, vec1, mat1, Real.sqrt_sq hε_pos.le] using
          phiWassersteinDist_gaussian1D_sq_ge 0 0 hε_pos hε_pos
      · simpa [μ₀A, μ₁A, m₀, m₁, S₀, S₁, vec1, mat1, Real.sqrt_sq hε_pos.le] using
          phiWassersteinDist_gaussian1D_sq_ge 0 (-M) hε_pos hε_pos
      · simpa [μ₀A, μ₁A, m₀, m₁, S₀, S₁, vec1, mat1, Real.sqrt_sq hε_pos.le] using
          phiWassersteinDist_gaussian1D_sq_ge 0 M hε_pos hε_pos
      · simpa [μ₀A, μ₁A, m₀, m₁, S₀, S₁, vec1, mat1, Real.sqrt_sq hM_pos.le,
          Real.sqrt_sq hε_pos.le] using phiWassersteinDist_gaussian1D_sq_ge 0 0 hM_pos hε_pos
      · simpa [μ₀A, μ₁A, m₀, m₁, S₀, S₁, vec1, mat1, Real.sqrt_sq hM_pos.le,
          Real.sqrt_sq hε_pos.le] using phiWassersteinDist_gaussian1D_sq_ge 0 (-M) hM_pos hε_pos
      · simpa [μ₀A, μ₁A, m₀, m₁, S₀, S₁, vec1, mat1, Real.sqrt_sq hM_pos.le,
          Real.sqrt_sq hε_pos.le] using phiWassersteinDist_gaussian1D_sq_ge 0 M hM_pos hε_pos
    have hsum_ge : (14 : ℝ) ^ 2 <
        ∑ j₀, ∑ j₁, w j₀ j₁ *
          (weightedPhiWassersteinDist hφ hlam heta (μ₀A j₀).1 (μ₁A j₁).1) ^ (2 : ℝ) := by
      have h1 :
          ∑ j₀, ∑ j₁, w j₀ j₁ *
              (((m₀ j₀).ofLp 0 - (m₁ j₁).ofLp 0) ^ 2 + (√(S₀ j₀ 0 0) - √(S₁ j₁ 0 0)) ^ 2) ≤
            ∑ j₀, ∑ j₁, w j₀ j₁ *
              (weightedPhiWassersteinDist hφ hlam heta (μ₀A j₀).1 (μ₁A j₁).1) ^ (2 : ℝ) :=
        Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun j₁ _ ↦
          mul_le_mul_of_nonneg_left (hpair j₀ j₁) (hw.1 j₀ j₁)
      have hrow1 : w 1 0 + w 1 1 + w 1 2 = ε := by
        have := hw.2.1 1
        simp [Fin.sum_univ_three, lam₀] at this
        linarith
      have hcol1 : w 0 1 + w 1 1 = ε / 2 := by
        have := hw.2.2 1
        simp [Fin.sum_univ_two, lam₁] at this
        linarith
      have hcol2 : w 0 2 + w 1 2 = ε / 2 := by
        have := hw.2.2 2
        simp [Fin.sum_univ_two, lam₁] at this
        linarith
      have hexact :
          ∑ j₀, ∑ j₁, w j₀ j₁ *
              (((m₀ j₀).ofLp 0 - (m₁ j₁).ofLp 0) ^ 2 + (√(S₀ j₀ 0 0) - √(S₁ j₁ 0 0)) ^ 2) =
            ε * (M ^ 2 + (M - ε) ^ 2) := by
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, m₀, m₁, S₀, S₁,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
          Real.sqrt_sq hε_pos.le, Real.sqrt_sq hM_pos.le]
        have hsum_c : w 0 1 + w 1 1 + (w 0 2 + w 1 2) = ε := by
          rw [hcol1, hcol2]; ring
        calc
          w 0 0 * ((0 - 0) ^ 2 + (ε - ε) ^ 2) +
              w 0 1 * ((0 - -M) ^ 2 + (ε - ε) ^ 2) +
              w 0 2 * ((0 - M) ^ 2 + (ε - ε) ^ 2) +
            (w 1 0 * ((0 - 0) ^ 2 + (M - ε) ^ 2) +
              w 1 1 * ((0 - -M) ^ 2 + (M - ε) ^ 2) +
              w 1 2 * ((0 - M) ^ 2 + (M - ε) ^ 2))
            = (w 0 1 + w 1 1 + (w 0 2 + w 1 2)) * M ^ 2 +
                (w 1 0 + w 1 1 + w 1 2) * (M - ε) ^ 2 := by ring
          _ = ε * (M ^ 2 + (M - ε) ^ 2) := by rw [hsum_c, hrow1]; ring
      have hnum : (14 : ℝ) ^ 2 < ε * (M ^ 2 + (M - ε) ^ 2) := by norm_num [ε, M]
      linarith
    rw [hMW_eq, hweq]
    have hinv_rpow : ∀ y : ℝ, 0 ≤ y →
        Real.invNonneg (fun x : ℝ ↦ x ^ (2 : ℝ)) y = √y := fun y hy ↦ by
      have hval : (√y) ^ (2 : ℝ) = y := by rw [Real.rpow_two, Real.sq_sqrt hy]
      exact hφ.bijOn.injOn (Real.invNonneg_nonneg hφ.bijOn y) (Real.sqrt_nonneg y)
        (by rw [Real.apply_invNonneg hφ.bijOn hy, hval])
    rw [hinv_rpow _ (by linarith : (0 : ℝ) ≤ _)]
    have hlt := Real.sqrt_lt_sqrt (by norm_num) hsum_ge
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)] at hlt
  -- Step 3: Upper bound `W₂(ν₀, ν₁) < 8` via explicit coupling
  have hW_lt : weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ < 8 := by
    let μ_std : Measure ℝ := gaussianReal (0 : ℝ) (1 : ℝ≥0)
    let γ₀ : Measure (E1 × E1) := (multivariateGaussian (vec1 0) (mat1 (ε ^ 2))).map
      (fun x : E1 ↦ (x, x))
    let F : ℝ × ℝ → E1 × E1 := fun p ↦
      (vec1 (M * p.1), vec1 ((if 0 ≤ p.1 then M else -M) + ε * p.2))
    let γ₁ : Measure (E1 × E1) := (μ_std.prod μ_std).map F
    let γ : Measure (E1 × E1) := ENNReal.ofReal (1 - ε) • γ₀ + ENNReal.ofReal ε • γ₁
    have hmeas_vec1 : Measurable vec1 := measurable_vec1
    have hmeas_diag : Measurable (fun x : E1 ↦ (x, x)) := measurable_id.prodMk measurable_id
    have hmeas_sgn : Measurable (fun z : ℝ ↦ if 0 ≤ z then M else -M) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    have hmeas_F : Measurable F :=
      (hmeas_vec1.comp (measurable_const.mul measurable_fst)).prodMk
        (hmeas_vec1.comp ((hmeas_sgn.comp measurable_fst).add
          (measurable_const.mul measurable_snd)))
    have hγ₀_fst : γ₀.fst = multivariateGaussian (vec1 0) (mat1 (ε ^ 2)) := by
      change ((multivariateGaussian (vec1 0) (mat1 (ε ^ 2))).map (fun x : E1 ↦ (x, x))).map
        Prod.fst = _
      rw [Measure.map_map measurable_fst hmeas_diag]
      exact Measure.map_id
    have hγ₀_snd : γ₀.snd = multivariateGaussian (vec1 0) (mat1 (ε ^ 2)) := by
      change ((multivariateGaussian (vec1 0) (mat1 (ε ^ 2))).map (fun x : E1 ↦ (x, x))).map
        Prod.snd = _
      rw [Measure.map_map measurable_snd hmeas_diag]
      exact Measure.map_id
    have hγ₁_fst : γ₁.fst = multivariateGaussian (vec1 0) (mat1 (M ^ 2)) := by
      change ((μ_std.prod μ_std).map F).map Prod.fst = _
      rw [Measure.map_map measurable_fst hmeas_F]
      have hsc : Measurable (fun z : ℝ ↦ M * z) := measurable_const.mul measurable_id
      have hcomp : Prod.fst ∘ F = (vec1 ∘ (fun z : ℝ ↦ M * z)) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (hmeas_vec1.comp hsc) measurable_fst]
      change ((μ_std.prod μ_std).fst).map (vec1 ∘ (fun z : ℝ ↦ M * z)) = _
      rw [Measure.fst_prod, ← Measure.map_map hmeas_vec1 hsc]
      have hmul := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) M
      rw [hmul, mul_zero, mul_one]
      exact map_vec1_gaussianReal 0 hM_pos
    have hγ₁_snd : γ₁.snd =
        ENNReal.ofReal (1 / 2) • multivariateGaussian (vec1 (-M)) (mat1 (ε ^ 2)) +
        ENNReal.ofReal (1 / 2) • multivariateGaussian (vec1 M) (mat1 (ε ^ 2)) := by
      ext s hs
      change ((μ_std.prod μ_std).map F).map Prod.snd s = _
      rw [Measure.map_map measurable_snd hmeas_F,
        Measure.map_apply (measurable_snd.comp hmeas_F) hs]
      have hpre : (Prod.snd ∘ F) ⁻¹' s =
          ((Iic (0 : ℝ) \ {0}) ×ˢ ((fun z' : ℝ ↦ vec1 (-M + ε * z')) ⁻¹' s)) ∪
          (Ici (0 : ℝ) ×ˢ ((fun z' : ℝ ↦ vec1 (M + ε * z')) ⁻¹' s)) := by
        ext ⟨z, z'⟩
        simp only [mem_preimage, Function.comp_apply, F, mem_union, mem_prod, Set.mem_sdiff,
          mem_Iic, mem_singleton_iff, mem_Ici]
        by_cases hz : 0 ≤ z
        · simp only [hz, ↓reduceIte, true_and, iff_or_self]
          rintro ⟨⟨hle, hne⟩, _⟩
          exact absurd (le_antisymm hle hz) hne
        · have hlt : z < 0 := lt_of_not_ge hz
          simp only [hz, ↓reduceIte, false_and, or_false, hlt.le, hlt.ne, not_false_eq_true,
            and_self, true_and]
      have hdiff_eq : Iic (0 : ℝ) \ {0} = Iio (0 : ℝ) := by
        ext x; simp [lt_iff_le_and_ne]
      rw [hpre, hdiff_eq]
      have hm_neg : Measurable (fun z' : ℝ ↦ vec1 (-M + ε * z')) :=
        hmeas_vec1.comp (measurable_const.add (measurable_const.mul measurable_id))
      have hm_pos : Measurable (fun z' : ℝ ↦ vec1 (M + ε * z')) :=
        hmeas_vec1.comp (measurable_const.add (measurable_const.mul measurable_id))
      have hdisj : Disjoint (Iio (0 : ℝ) ×ˢ ((fun z' : ℝ ↦ vec1 (-M + ε * z')) ⁻¹' s))
          (Ici (0 : ℝ) ×ˢ ((fun z' : ℝ ↦ vec1 (M + ε * z')) ⁻¹' s)) :=
        Set.disjoint_left.mpr fun ⟨z, _⟩ h1 h2 ↦ not_le_of_gt h1.1 h2.1
      rw [measure_union hdisj (measurableSet_Ici.prod (hm_pos hs)), Measure.prod_prod,
        Measure.prod_prod, gaussianReal_zero_one_Iio_zero, gaussianReal_zero_one_Ici_zero]
      have hm_mul : Measurable (fun z' : ℝ ↦ ε * z') := measurable_const_mul ε
      have hlaw_neg : μ_std ((fun z' : ℝ ↦ vec1 (-M + ε * z')) ⁻¹' s) =
          multivariateGaussian (vec1 (-M)) (mat1 (ε ^ 2)) s := by
        rw [← Measure.map_apply hm_neg hs]
        have hcomp : (fun z' : ℝ ↦ vec1 (-M + ε * z')) =
            vec1 ∘ (fun y : ℝ ↦ y + (-M)) ∘ (fun z' : ℝ ↦ ε * z') := by
          ext z'; simp [add_comm]
        have hm_add : Measurable (fun y : ℝ ↦ y + (-M)) := measurable_add_const (-M)
        rw [hcomp, ← Measure.map_map hmeas_vec1 (hm_add.comp hm_mul),
          ← Measure.map_map hm_add hm_mul,
          ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one,
          ProbabilityTheory.gaussianReal_map_add_const, zero_add]
        exact congrArg (· s) (map_vec1_gaussianReal (-M) hε_pos)
      have hlaw_pos : μ_std ((fun z' : ℝ ↦ vec1 (M + ε * z')) ⁻¹' s) =
          multivariateGaussian (vec1 M) (mat1 (ε ^ 2)) s := by
        rw [← Measure.map_apply hm_pos hs]
        have hcomp : (fun z' : ℝ ↦ vec1 (M + ε * z')) =
            vec1 ∘ (fun y : ℝ ↦ y + M) ∘ (fun z' : ℝ ↦ ε * z') := by
          ext z'; simp [add_comm]
        have hm_add : Measurable (fun y : ℝ ↦ y + M) := measurable_add_const M
        rw [hcomp, ← Measure.map_map hmeas_vec1 (hm_add.comp hm_mul),
          ← Measure.map_map hm_add hm_mul,
          ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one,
          ProbabilityTheory.gaussianReal_map_add_const, zero_add]
        exact congrArg (· s) (map_vec1_gaussianReal M hε_pos)
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) / 2 := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, one_div]
      simp only [add_apply, smul_apply, smul_eq_mul, hhalf, hlaw_neg, hlaw_pos]
    have hγ_coup : IsCoupling γ ν₀ ν₁ := by
      refine ⟨?_, ?_⟩
      · have hfst : γ.fst = ENNReal.ofReal (1 - ε) • γ₀.fst + ENNReal.ofReal ε • γ₁.fst := by
          ext s hs
          simp [γ, Measure.fst, Measure.map_apply measurable_fst hs]
        rw [hfst, hγ₀_fst, hγ₁_fst]
        simp [ν₀, Fin.sum_univ_two, lam₀, m₀, S₀, vec1, mat1]
      · have hsnd : γ.snd = ENNReal.ofReal (1 - ε) • γ₀.snd + ENNReal.ofReal ε • γ₁.snd := by
          ext s hs
          simp [γ, Measure.snd, Measure.map_apply measurable_snd hs]
        rw [hsnd, hγ₀_snd, hγ₁_snd, smul_add, smul_smul, smul_smul,
          ← ENNReal.ofReal_mul hε_pos.le, show ε * (1 / 2) = ε / 2 by ring]
        simp [ν₁, Fin.sum_univ_three, lam₁, m₁, S₁, vec1, mat1, add_assoc]
    -- Compute transport cost of `γ`
    have hγ₀_cost : ∫⁻ p : E1 × E1, Real.applyENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
        (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist p.1 p.2)
        ∂γ₀ = 0 := by
      have hpt : ∀ p : E1 × E1,
          Real.applyENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
            (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist p.1 p.2) =
            ENNReal.ofReal ((p.1.ofLp 0 - p.2.ofLp 0) ^ 2) := fun p ↦ by
        rw [@edist_dist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
          weightedPhiMetricSpace_dist_eq, weightedPhiDist_fin1_sq,
          Real.applyENNReal_ofReal _ (abs_nonneg _), Real.rpow_two, sq_abs]
      simp_rw [hpt]
      have hm_obj : Measurable (fun p : E1 × E1 ↦ ENNReal.ofReal ((p.1.ofLp 0 - p.2.ofLp 0) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      dsimp only [γ₀]
      rw [lintegral_map hm_obj hmeas_diag]
      simp
    have hγ₁_cost : ∫⁻ p : E1 × E1, Real.applyENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
        (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist p.1 p.2)
        ∂γ₁ = ENNReal.ofReal (M ^ 2 * (2 - 2 * √(2 / π)) + ε ^ 2) := by
      have hpt : ∀ p : E1 × E1,
          Real.applyENNReal (fun x : ℝ ↦ x ^ (2 : ℝ))
            (@edist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist p.1 p.2) =
            ENNReal.ofReal ((p.1.ofLp 0 - p.2.ofLp 0) ^ 2) := fun p ↦ by
        rw [@edist_dist E1 (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
          weightedPhiMetricSpace_dist_eq, weightedPhiDist_fin1_sq,
          Real.applyENNReal_ofReal _ (abs_nonneg _), Real.rpow_two, sq_abs]
      simp_rw [hpt]
      have hm_obj : Measurable (fun p : E1 × E1 ↦ ENNReal.ofReal ((p.1.ofLp 0 - p.2.ofLp 0) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      rw [lintegral_map hm_obj hmeas_F]
      have hg_eq : ∀ q : ℝ × ℝ,
          ((F q).1.ofLp 0 - (F q).2.ofLp 0) ^ 2 =
            (M * (q.1 - (if 0 ≤ q.1 then (1 : ℝ) else -1)) - ε * q.2) ^ 2 := fun q ↦ by
        simp only [F, vec1, Matrix.cons_val_zero]
        split_ifs <;> ring
      simp_rw [hg_eq]
      have hint_g : Integrable
          (fun q : ℝ × ℝ ↦ (M * (q.1 - (if 0 ≤ q.1 then (1 : ℝ) else -1)) - ε * q.2) ^ 2)
          (μ_std.prod μ_std) := by
        have h1 : Integrable (fun q : ℝ × ℝ ↦ (q.1) ^ 2) (μ_std.prod μ_std) :=
          (integrable_sq_gaussianReal 0 1).comp_fst μ_std
        have h2 : Integrable (fun q : ℝ × ℝ ↦ (q.2) ^ 2) (μ_std.prod μ_std) :=
          (integrable_sq_gaussianReal 0 1).comp_snd μ_std
        have hmeas_g : Measurable
            (fun q : ℝ × ℝ ↦ (M * (q.1 - (if 0 ≤ q.1 then (1 : ℝ) else -1)) - ε * q.2) ^ 2) := by
          have hsgn : Measurable (fun z : ℝ ↦ if 0 ≤ z then (1 : ℝ) else -1) :=
            Measurable.ite measurableSet_Ici measurable_const measurable_const
          exact ((measurable_const.mul (measurable_fst.sub (hsgn.comp measurable_fst))).sub
            (measurable_const.mul measurable_snd)).pow_const 2
        refine (((h1.const_mul (4 * M ^ 2)).add (integrable_const (4 * M ^ 2))).add
          (h2.const_mul (2 * ε ^ 2))).mono' hmeas_g.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        split_ifs <;> nlinarith [sq_nonneg (M * (q.1 - 1) + ε * q.2),
          sq_nonneg (M * (q.1 + 1) + ε * q.2), sq_nonneg (q.1 + 1), sq_nonneg (q.1 - 1)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1
      rw [MeasureTheory.integral_prod _ hint_g]
      have hinner : ∀ z : ℝ,
          ∫ z' : ℝ, (M * (z - (if 0 ≤ z then (1 : ℝ) else -1)) - ε * z') ^ 2 ∂μ_std =
            M ^ 2 * (|z| - 1) ^ 2 + ε ^ 2 := fun z ↦ by
        let c : ℝ := M * (z - (if 0 ≤ z then (1 : ℝ) else -1))
        have h1 : Integrable (fun z' : ℝ ↦ z') μ_std :=
          memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal (p := 1))
        have h2 : Integrable (fun z' : ℝ ↦ z' ^ 2) μ_std := integrable_sq_gaussianReal 0 1
        have hexp : (fun z' : ℝ ↦ (c - ε * z') ^ 2) =
            fun z' ↦ c ^ 2 - (2 * c * ε) * z' + ε ^ 2 * z' ^ 2 := by ext z'; ring
        have ha1 := integral_add ((integrable_const (c ^ 2)).sub (h1.const_mul (2 * c * ε)))
          (h2.const_mul (ε ^ 2))
        have hs1 := integral_sub (integrable_const (c ^ 2)) (h1.const_mul (2 * c * ε))
        dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 hs1
        rw [show (fun z' : ℝ ↦ (M * (z - (if 0 ≤ z then (1 : ℝ) else -1)) - ε * z') ^ 2) =
            fun z' ↦ (c - ε * z') ^ 2 from rfl, hexp, ha1, hs1,
          integral_const, probReal_univ, one_smul, integral_const_mul,
          ProbabilityTheory.integral_id_gaussianReal, integral_const_mul]
        have hv : ∫ z' : ℝ, z' ^ 2 ∂μ_std = 1 := by
          simpa [μ_std] using integral_sq_sub_mean_gaussianReal 0 1
        rw [hv]
        have hc2 : c ^ 2 = M ^ 2 * (|z| - 1) ^ 2 := by
          dsimp only [c]
          split_ifs with hz
          · rw [abs_of_nonneg hz]; ring
          · rw [abs_of_neg (lt_of_not_ge hz)]; ring
        linarith
      simp_rw [hinner]
      have h1 : Integrable (fun z : ℝ ↦ |z|) μ_std :=
        (memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal (p := 1))).abs
      have h2 : Integrable (fun z : ℝ ↦ z ^ 2) μ_std := integrable_sq_gaussianReal 0 1
      have hrew : (fun z : ℝ ↦ M ^ 2 * (|z| - 1) ^ 2 + ε ^ 2) =
          fun z ↦ M ^ 2 * z ^ 2 - (2 * M ^ 2) * |z| + (M ^ 2 + ε ^ 2) := by
        ext z; rw [sub_sq, sq_abs]; ring
      have ha2 := integral_add ((h2.const_mul (M ^ 2)).sub (h1.const_mul (2 * M ^ 2)))
        (integrable_const (M ^ 2 + ε ^ 2))
      have hs2 := integral_sub (h2.const_mul (M ^ 2)) (h1.const_mul (2 * M ^ 2))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha2 hs2
      rw [hrew, ha2, hs2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      have hz2 : ∫ z : ℝ, z ^ 2 ∂μ_std = 1 := by
        simpa [μ_std] using integral_sq_sub_mean_gaussianReal 0 1
      have habs : ∫ z : ℝ, |z| ∂μ_std = √(2 / π) := by
        have hk := integral_abs_rpow_gaussianReal_eq_kummerM (p := 1) (by norm_num) one_pos 0
        simp only [Real.rpow_one, one_pow, zero_pow two_ne_zero, neg_zero, zero_div,
          Real.kummerM_zero_right, mul_one] at hk
        rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)] at hk
        exact hk
      rw [hz2, habs]; ring
    have hcost_le :
        @phiTransportCost E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace
            (fun x : ℝ ↦ x ^ (2 : ℝ)) ν₀ ν₁ ≤
          ENNReal.ofReal (ε * (M ^ 2 * (2 - 2 * √(2 / π)) + ε ^ 2)) := by
      rw [@phiTransportCost_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
      refine (iInf₂_le γ hγ_coup).trans (le_of_eq ?_)
      simp only [γ, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, hγ₀_cost, hγ₁_cost,
        mul_zero, zero_add, ENNReal.ofReal_mul hε_pos.le]
    have hnum_lt : ε * (M ^ 2 * (2 - 2 * √(2 / π)) + ε ^ 2) < 8 ^ 2 := by
      have hpi : π < 3.15 := Real.pi_lt_d2
      have hdiv : (0.79 : ℝ) ^ 2 < 2 / π := by
        rw [lt_div_iff₀ Real.pi_pos]
        nlinarith
      have hsqrt_gt : (0.79 : ℝ) < √(2 / π) := by
        have := Real.sqrt_lt_sqrt (by norm_num) hdiv
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.79)] at this
      nlinarith [show ε = 1 / 10000 from rfl, show M = 1000 from rfl]
    have hnn_cost : 0 ≤ ε * (M ^ 2 * (2 - 2 * √(2 / π)) + ε ^ 2) := by
      have hsqrt_le1 : √(2 / π) ≤ 1 := by
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have hle : 2 / π ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
        exact (Real.sqrt_le_sqrt hle).trans (by simp)
      nlinarith [sq_nonneg ε, sq_nonneg M]
    have hinv_rpow : ∀ y : ℝ, 0 ≤ y →
        Real.invNonneg (fun x : ℝ ↦ x ^ (2 : ℝ)) y = √y := fun y hy ↦ by
      have hval : (√y) ^ (2 : ℝ) = y := by rw [Real.rpow_two, Real.sq_sqrt hy]
      exact hφ.bijOn.injOn (Real.invNonneg_nonneg hφ.bijOn y) (Real.sqrt_nonneg y)
        (by rw [Real.apply_invNonneg hφ.bijOn hy, hval])
    have hW_le : weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ ≤
        √(ε * (M ^ 2 * (2 - 2 * √(2 / π)) + ε ^ 2)) := by
      rw [weightedPhiWassersteinDist_def,
        @phiWassersteinDist_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
        @phiWassersteinEDist_def E1 _ (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace]
      have hinv := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le
      rw [Real.invENNReal_ofReal _ hnn_cost, hinv_rpow _ hnn_cost] at hinv
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv).trans
        (by rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])
    have hsqrt_lt : √(ε * (M ^ 2 * (2 - 2 * √(2 / π)) + ε ^ 2)) < 8 := by
      have := Real.sqrt_lt_sqrt hnn_cost hnum_lt
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] at this
    linarith
  -- Step 4: Bound literal Remark 5.10 error term `rhs_lit < 1`
  have hrhs_lt : rhs_lit < 1 := by
    have hconst : (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ (-(1 / (2 * (2 : ℝ)))) *
        Real.Gamma (((2 : ℝ) + 1) / 2) ^ (1 / (2 : ℝ)) = 2 := by
      have hG : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * √π := by
        rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      rw [hG, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg π),
        Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
        show (1 / 2 : ℝ) * (1 / 2) = 1 / (2 * 2) by norm_num]
      simp_rw [one_div]
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
      have hpi_cancel : π ^ (-(2 * (2 : ℝ))⁻¹) * π ^ ((2 * (2 : ℝ))⁻¹) = 1 := by
        rw [← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
      have h2_val : (2 : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ ((2 : ℝ)⁻¹))⁻¹ = 2 := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      calc
        (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ (-(2 * (2 : ℝ))⁻¹) *
            (((2 : ℝ) ^ ((2 : ℝ)⁻¹))⁻¹ * π ^ ((2 * (2 : ℝ))⁻¹))
          = ((2 : ℝ) ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ ((2 : ℝ)⁻¹))⁻¹) *
              (π ^ (-(2 * (2 : ℝ))⁻¹) * π ^ ((2 * (2 : ℝ))⁻¹)) := by ring
        _ = 2 := by rw [h2_val, hpi_cancel, mul_one]
    have hpow_id : ∀ x : ℝ, 0 ≤ x → (x ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹ = x := fun x hx ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have hsum0 : ∑ j₀, lam₀ j₀ *
        (∑ i, lam i * eta i ^ (2 : ℝ) * (√(S₀ j₀ i i)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        (1 - ε) * ε + ε * M := by
      simp [Fin.sum_univ_two, lam, eta, lam₀, S₀,
        Real.sqrt_sq hε_pos.le, Real.sqrt_sq hM_pos.le, hpow_id ε hε_pos.le, hpow_id M hM_pos.le]
    have hsum1 : ∑ j₁, lam₁ j₁ *
        (∑ i, lam i * eta i ^ (2 : ℝ) * (√(S₁ j₁ i i)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ε := by
      simp [Fin.sum_univ_three, lam, eta, lam₁, S₁,
        Real.sqrt_sq hε_pos.le, hpow_id ε hε_pos.le]
      ring
    dsimp only [rhs_lit]
    rw [hconst, hsum0, hsum1]
    norm_num [ε, M]
  linarith

end Remark510Erratum

end Papers.arxiv_2606_26482

end
