module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.GradientEstimatorVariance

import all Papers.arxiv_2607_11460.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Ambient-Regularity Counterexamples for Smooth WDRO

Counterexamples showing why ambient `ℝ^d` regularity and uniform ambient bounds on `f`
(`HasAmbientGaussianBounds`) are needed beyond compact-`Xi` Assumptions 1–3 and `unifLossNorm`
in Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2607_11460.compact_assumptions_not_convex_not_differentiable_smoothedWDROObj`:
  failure of convexity and primal differentiability under compact-`Xi` Assumptions 1–3.
* `Papers.arxiv_2607_11460.compact_assumptions_x_variance_unbounded_refuted`:
  refutation of any parameter-independent `≲` bound on `mcMiniBatchGradX` variance.
* `Papers.arxiv_2607_11460.prop_lambda_max_unifLossNorm_refuted`:
  refutation of `lambdaMaxOf` and `lambdaMaxExplicit` using `unifLossNorm`.

## Source correspondence
* `wdro.tex:381-484`, `wdro.tex:636-681`, and `wdro.tex:734-922`.

## Formalization notes
* All counterexamples satisfy standing compact-`Xi` hypotheses on `1`-dim instances under standard
  Lean axioms.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2607_11460

/-! ### 1. One-dimensional Gaussian, closed-ball, and quadratic helpers -/
section Helpers

private lemma norm_euclidean_fin_one (ζ : EuclideanSpace ℝ (Fin 1)) : ‖ζ‖ = |ζ 0| := by
  have hsq : ‖ζ‖ ^ 2 = |ζ 0| ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg ζ, abs_nonneg (ζ 0)]

private lemma mem_closedBall_fin_one_iff {r : ℝ} (ζ : EuclideanSpace ℝ (Fin 1)) :
    ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ↔ ζ 0 ∈ Set.Icc (-r) r := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_fin_one, abs_le, Set.mem_Icc]

private lemma map_coord_gaussianCenterMeasure_zero_one :
    (gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1).map (fun ζ ↦ ζ 0) =
      ProbabilityTheory.gaussianReal 0 1 := by
  rw [gaussianCenterMeasure_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun ζ : EuclideanSpace ℝ (Fin 1) ↦ ζ 0) ∘
      fun z : Fin 1 → ℝ ↦ 0 + (1 : ℝ) • WithLp.toLp 2 z) = Function.eval 0 from by ext z; simp,
    (measurePreserving_eval (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) 0).map_eq]

private lemma gaussianCenterMeasure_closedBall_Icc (r : ℝ) :
    gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) =
      ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-r) r) := by
  rw [← show (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ ζ 0) ⁻¹' Set.Icc (-r) r = Metric.closedBall 0 r
      from Set.ext fun ζ ↦ (mem_closedBall_fin_one_iff ζ).symm,
    ← Measure.map_apply (by fun_prop) measurableSet_Icc, map_coord_gaussianCenterMeasure_zero_one]

private lemma gaussianReal_std_real_eq {s : Set ℝ} (hs : MeasurableSet s) :
    (ProbabilityTheory.gaussianReal 0 1).real s =
      ∫ x in s, (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [Measure.real_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  refine setIntegral_congr_fun hs fun x _ ↦ ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1; ring_nf

private lemma gaussianReal_std_real_Ioc_ge {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ x ∈ Set.Ioc a b, m ≤ (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))) :
    (b - a) * m ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc a b) := by
  rw [gaussianReal_std_real_eq measurableSet_Ioc, ← show ∫ _ in Set.Ioc a b, m = (b - a) * m by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]]
  exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc hm

private lemma gaussianCenterMeasure_closedBall_one_compl_ge :
    (1 / 33 : ℝ) ≤ (gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1).real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ := by
  let P₀ := gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
  let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let c₀ : ℝ := (√(2 * π))⁻¹; have hc₀ : 0 ≤ c₀ := by positivity
  have hP_le : P₀.real Xi ≤ 2 * c₀ := by
    rw [Measure.real_def, gaussianCenterMeasure_closedBall_Icc, ← Measure.real_def,
      gaussianReal_std_real_eq measurableSet_Icc, ← show ∫ _ in Set.Icc (-1 : ℝ) 1, c₀ = 2 * c₀
        by rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring]
    exact setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦
      mul_le_of_le_one_right hc₀ (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  have hreal_le : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (1 : ℝ) 2) ≤ P₀.real Xiᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (by
      have hc : P₀ Xiᶜ = ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)ᶜ := by
        rw [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top _ _),
          measure_compl measurableSet_Icc (measure_ne_top _ _),
          gaussianCenterMeasure_closedBall_Icc, measure_univ, measure_univ]
      exact hc ▸ measure_mono fun x hx hm ↦ by linarith [hx.1, hm.2])
  have hneg2 : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2)) 4
    rw [← Real.exp_nat_mul] at hp; norm_num at hp ⊢; exact hp
  have hIoc := gaussianReal_std_real_Ioc_ge (a := 1) (b := 2) (m := c₀ / 16) (by norm_num)
    fun x hx ↦ (by nlinarith : c₀ / 16 ≤ c₀ * Real.exp (-2)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) hc₀)
  have hsum := measureReal_compl (μ := P₀) (s := Xi) Metric.isClosed_closedBall.measurableSet
  rw [probReal_univ] at hsum; linarith

private lemma gaussianCenterMeasure_closedBall_one_pos :
    0 < (gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1).real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  let P₀ := gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
  let c₀ : ℝ := (√(2 * π))⁻¹; have hc₀_pos : 0 < c₀ * Real.exp (-1 / 2) := by positivity
  have hle : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc 0 1) ≤
      P₀.real (Metric.closedBall 0 1) := ENNReal.toReal_mono (measure_ne_top P₀ _) (by
    rw [gaussianCenterMeasure_closedBall_Icc]
    exact measure_mono (s := Set.Ioc (0 : ℝ) 1) fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  linarith [hle, gaussianReal_std_real_Ioc_ge (a := 0) (b := 1) (m := c₀ * Real.exp (-1 / 2))
    zero_le_one fun x hx ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) (by positivity)]

private lemma integral_ite_mem_eq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {S : Set α} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    (a b : ℝ) : ∫ ζ, (if ζ ∈ S then a else b) ∂P = P.real S * a + P.real Sᶜ * b := by
  rw [show (fun ζ ↦ if ζ ∈ S then a else b) = fun ζ ↦ S.indicator (fun _ ↦ a) ζ +
      Sᶜ.indicator (fun _ ↦ b) ζ from funext fun ζ ↦ by by_cases h : ζ ∈ S <;> simp [h],
    integral_add ((integrableOn_const (hs := measure_ne_top P S)).integrable_indicator hS)
      ((integrableOn_const (hs := measure_ne_top P Sᶜ)).integrable_indicator hS.compl),
    integral_indicator hS, integral_indicator hS.compl, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul]

private lemma maxCostOnXi_closedBall_sqNorm' {r : ℝ} (hr : 0 ≤ r) :
    maxCostOnXi (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)
      (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2) = 4 * r ^ 2 := by
  rw [maxCostOnXi_def]; let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_eq_of_L2]
  have hm : r • e0 ∈ B ∧ -(r • e0) ∈ B := by
    simp [B, dist_zero_right, norm_smul, Real.norm_of_nonneg hr, he0]
  have hc4 : ‖r • e0 - -(r • e0)‖ ^ 2 = 4 * r ^ 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ (r • e0), smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), he0, mul_one]; ring
  have hle : ∀ s ∈ {s : ℝ | ∃ ξ ∈ B, ∃ ζ ∈ B, s = ‖ξ - ζ‖ ^ 2}, s ≤ 4 * r ^ 2 := by
    rintro s ⟨ξ, hξ, ζ, hζ, rfl⟩
    have hnorm : ‖ξ - ζ‖ ≤ 2 * r := (norm_sub_le ξ ζ).trans (by
      have : ‖ξ‖ ≤ r := by simpa [B, dist_zero_right] using hξ
      have : ‖ζ‖ ≤ r := by simpa [B, dist_zero_right] using hζ
      linarith)
    nlinarith [norm_nonneg (ξ - ζ)]
  exact le_antisymm (csSup_le ⟨4 * r ^ 2, r • e0, hm.1, -(r • e0), hm.2, hc4.symm⟩ hle)
    (le_csSup ⟨4 * r ^ 2, hle⟩ ⟨r • e0, hm.1, -(r • e0), hm.2, hc4.symm⟩)

private lemma hasQuadraticCostBounds_sqNorm (S : Set (EuclideanSpace ℝ (Fin 1))) :
    HasQuadraticCostBounds S (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2) 1 1 :=
  ⟨one_pos, one_pos, fun _ _ _ _ ↦ sq_nonneg _, fun _ _ _ _ ↦ by rw [one_mul],
    fun _ _ _ _ ↦ by rw [one_mul], fun _ _ ↦ by simp⟩

private lemma gradient_quad_const (a x : ℝ) : gradient (fun y : ℝ ↦ y ^ 2 / 2 + a) x = x :=
  (by convert ((hasDerivAt_pow 2 x).div_const 2).add_const a using 1; ring :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + a) x x).hasGradientAt'.gradient

private lemma unifLossNorm_eq_of_bounds {X : Set ℝ} {Xi : Set (EuclideanSpace ℝ (Fin 1))}
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} {M : ℝ} (x₀ : ℝ) (ζ₀ : EuclideanSpace ℝ (Fin 1))
    (hx₀ : x₀ ∈ convexHull ℝ X) (hζ₀ : ζ₀ ∈ Xi) (hval : |f x₀ ζ₀| = M)
    (hle : ∀ x ∈ convexHull ℝ X, ∀ ζ ∈ Xi, |f x ζ| ≤ M) : unifLossNorm X Xi f = M := by
  rw [unifLossNorm_def]; exact le_antisymm
    (csSup_le ⟨M, x₀, hx₀, ζ₀, hζ₀, hval.symm⟩ fun _ ⟨x, hx, ζ, hζ, hr⟩ ↦ hr ▸ hle x hx ζ hζ)
    (le_csSup ⟨M, fun _ ⟨x, hx, ζ, hζ, hr⟩ ↦ hr ▸ hle x hx ζ hζ⟩ ⟨x₀, hx₀, ζ₀, hζ₀, hval.symm⟩)

private lemma isSmoothConvexObjective_half_sq_add {Xi : Set (EuclideanSpace ℝ (Fin 1))}
    (X : Set ℝ) (a : EuclideanSpace ℝ (Fin 1) → ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ∀ ζ ∈ Xi, ∀ y : ℝ, f y ζ = y ^ 2 / 2 + a ζ) :
    IsSmoothConvexObjective X Xi f := by
  have hf_sm : ∀ ζ ∈ Xi, (fun y : ℝ ↦ f y ζ) = fun y ↦ (1 / 2 : ℝ) • y ^ 2 + a ζ :=
    fun ζ hζ ↦ funext fun y ↦ by rw [hf ζ hζ y, smul_eq_mul]; ring
  refine ⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _,
    fun ζ hζ ↦ by rw [hf_sm ζ hζ]; exact (((contDiff_id.pow 2).const_smul
      (1 / 2 : ℝ)).add contDiff_const).contDiffOn,
    fun ζ hζ ↦ by rw [hf_sm ζ hζ]; exact (((Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (convexOn_const (a ζ) convex_univ)),
    fun x _ ↦ (continuousOn_const (c := x)).congr fun ζ hζ ↦ by
      dsimp only; rw [show (fun y : ℝ ↦ f y ζ) = fun y ↦ y ^ 2 / 2 + a ζ from
        funext (hf ζ hζ), gradient_quad_const]⟩

private lemma quad_compact_props {Xi : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Xi) (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ ζ ∈ Xi, ∀ y : ℝ, f y ζ = y ^ 2 / 2 + a) :
    IsSmoothConvexObjective (Set.Icc (-1 : ℝ) 1) Xi f ∧
      unifLossNorm (Set.Icc (-1 : ℝ) 1) Xi f = 1 / 2 + a ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ 1) := by
  have hconvX : convexHull ℝ (Set.Icc (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 :=
    (convex_Icc (-1 : ℝ) 1).convexHull_eq
  refine ⟨isSmoothConvexObjective_half_sq_add _ (fun _ ↦ a) hf,
    unifLossNorm_eq_of_bounds 1 0 (by rw [hconvX]; exact ⟨by norm_num, le_rfl⟩) h0
      (by rw [hf 0 h0 1, abs_of_nonneg (by positivity)]; norm_num) fun x hx ζ hζ ↦ by
        rw [hconvX] at hx; rw [hf ζ hζ x, abs_of_nonneg (by positivity)]; nlinarith [hx.1, hx.2],
    fun x hx ζ hζ ↦ by
      rw [show (fun y : ℝ ↦ f y ζ) = fun y ↦ y ^ 2 / 2 + a from funext (hf ζ hζ),
        gradient_quad_const, Real.norm_eq_abs, abs_le]; exact ⟨hx.1, hx.2⟩⟩

end Helpers

/-! ### 2. Counterexample 1: Failure of convexity and differentiability -/
section CounterexampleOne

/-- **Counterexample (`wdro.tex:453-484`)**: under compact-`Xi` Assumptions 1–3 alone,
`smoothedWDROObj` can fail both joint convexity on `X × [0, ∞)` (Part (a)) and primal
differentiability at `x = 0` (Part (b)). -/
theorem compact_assumptions_not_convex_not_differentiable_smoothedWDROObj :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
    let f₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ζ ↦ if dist ζ 0 ≤ 1 then x ^ 2 / 2 + 1 else 100 * (1 - x ^ 2)
    let f₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ζ ↦ if dist ζ 0 ≤ 1 then x ^ 2 / 2 + 1 else 100 * |x|
    IsCompactScenarioDecision X Xi ∧ Convex ℝ X ∧ HasQuadraticCostBounds Xi c 1 1 ∧
      (∀ k : Fin 2, ξHat k ∈ Xi) ∧ (1 : ℝ) * 1 ^ 2 * 1 < 2 ∧ 0 < maxCostOnXi Xi c ∧
      IsSmoothConvexObjective X Xi f₁ ∧ 0 < unifLossNorm X Xi f₁ ∧
      unifLossNorm X Xi f₁ = 3 / 2 ∧
      (∀ x ∈ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f₁ y ζ) x‖ ≤ 1) ∧
      ¬ ConvexOn ℝ (X ×ˢ Set.Ici (0 : ℝ))
        (fun p : ℝ × ℝ ↦ smoothedWDROObj f₁ c ξHat 1 1 2 p.1 p.2) ∧
      IsSmoothConvexObjective X Xi f₂ ∧ 0 < unifLossNorm X Xi f₂ ∧
      unifLossNorm X Xi f₂ = 3 / 2 ∧
      (∀ x ∈ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f₂ y ζ) x‖ ≤ 1) ∧
      ¬ DifferentiableAt ℝ (fun x ↦ smoothedWDROObj f₂ c ξHat 1 1 2 x 0) 0 ∧
      (∀ L : ℝ, ¬ HasGradientAt (fun x ↦ smoothedWDROObj f₂ c ξHat 1 1 2 x 0) L 0) := by
  intro X Xi ξHat c f₁ f₂; classical
  let P₀ := gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hXi_meas : MeasurableSet Xi := Metric.isClosed_closedBall.measurableSet
  have h0_Xi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Xi := Metric.mem_closedBall_self zero_le_one
  have hCc : 0 < maxCostOnXi Xi c := by rw [show maxCostOnXi Xi c = 4 from by
    simpa [Xi, c] using maxCostOnXi_closedBall_sqNorm' (r := 1) zero_le_one]; norm_num
  have hP1 := quad_compact_props h0_Xi f₁ zero_le_one fun ζ hζ y ↦ by
    simp only [f₁, show dist ζ 0 ≤ 1 from hζ, ↓reduceIte]
  have hP2 := quad_compact_props h0_Xi f₂ zero_le_one fun ζ hζ y ↦ by
    simp only [f₂, show dist ζ 0 ≤ 1 from hζ, ↓reduceIte]
  have hF_ite : ∀ (g₁ g₂ : ℝ → ℝ) (x : ℝ),
      smoothedWDROObj (fun x ζ ↦ if dist ζ 0 ≤ 1 then g₁ x else g₂ x) c ξHat 1 1 2 x 0 =
        Real.log (P₀.real Xi * Real.exp (g₁ x) + P₀.real Xiᶜ * Real.exp (g₂ x)) :=
    fun g₁ g₂ x ↦ by
    rw [smoothedWDROObj_def]; simp_rw [wdroInnerSmooth_def, wdroLogTilt_apply,
      show ∀ k : Fin 2, gaussianCenterMeasure (ξHat k) 1 = P₀ from fun _ ↦ rfl]
    simp only [zero_mul, zero_add, sub_zero, div_one, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [inv_mul_cancel_left₀ two_ne_zero, show (fun ζ ↦ Real.exp (if dist ζ 0 ≤ 1 then g₁ x else
        g₂ x)) = fun ζ ↦ if ζ ∈ Xi then Real.exp (g₁ x) else Real.exp (g₂ x) from funext fun ζ ↦
      by simp only [Xi, Metric.mem_closedBall]; split_ifs <;> rfl, integral_ite_mem_eq P₀ hXi_meas]
  have hnot_cvx : ¬ ConvexOn ℝ (X ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ smoothedWDROObj f₁ c ξHat 1 1 2 p.1 p.2) := by
    intro hcvx; have hF₁ := hF_ite (fun x ↦ x ^ 2 / 2 + 1) (fun x ↦ 100 * (1 - x ^ 2))
    have h1_val : smoothedWDROObj f₁ c ξHat 1 1 2 1 0 ≤ 3 / 2 := by
      rw [hF₁]; norm_num
      have hp : 0 ≤ P₀.real Xi := measureReal_nonneg
      have hq : 0 ≤ P₀.real Xiᶜ := measureReal_nonneg
      have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hsum := measureReal_compl (μ := P₀) hXi_meas; rw [probReal_univ] at hsum
      exact (Real.log_le_log (by nlinarith) (by nlinarith)).trans_eq (Real.log_exp _)
    have hm1_val : smoothedWDROObj f₁ c ξHat 1 1 2 (-1) 0 ≤ 3 / 2 := by
      rw [hF₁]; rw [hF₁] at h1_val; simpa using h1_val
    have h0_val : 90 < smoothedWDROObj f₁ c ξHat 1 1 2 0 0 := by
      rw [hF₁]; norm_num; have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 10
      rw [← Real.exp_nat_mul] at h2; norm_num at h2
      have hq : (1 / 33 : ℝ) ≤ P₀.real Xiᶜ := gaussianCenterMeasure_closedBall_one_compl_ge
      have hmul : Real.exp 90 < (1 / 33 : ℝ) * Real.exp 100 := by
        rw [show (100 : ℝ) = 90 + 10 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 90]
      have hnon : 0 ≤ P₀.real Xi * Real.exp 1 := mul_nonneg measureReal_nonneg (Real.exp_pos 1).le
      have hqexp := mul_le_mul_of_nonneg_right hq (Real.exp_pos 100).le
      exact (Real.log_exp 90).symm.trans_lt (Real.log_lt_log (Real.exp_pos 90) (by nlinarith))
    have hmid := hcvx.2 (x := ((-1 : ℝ), (0 : ℝ))) (y := ((1 : ℝ), (0 : ℝ)))
      ⟨⟨le_rfl, by norm_num⟩, le_rfl⟩ ⟨⟨by norm_num, le_rfl⟩, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hmid
    rw [show (1 / 2 : ℝ) * -1 + (1 / 2 : ℝ) * 1 = 0 by norm_num,
      show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0 by norm_num] at hmid; linarith
  have hnot_diff : ¬ DifferentiableAt ℝ (fun x ↦ smoothedWDROObj f₂ c ξHat 1 1 2 x 0) 0 := by
    intro hdiff; let p : ℝ := P₀.real Xi; let q : ℝ := P₀.real Xiᶜ
    have hq_pos : 0 < q := by dsimp [q]; linarith [gaussianCenterMeasure_closedBall_one_compl_ge]
    let H : ℝ → ℝ := fun x ↦ p * Real.exp (x ^ 2 / 2 + 1) + q * Real.exp (100 * |x|)
    have hH_pos : ∀ x : ℝ, 0 < H x := fun x ↦ by
      have : 0 ≤ p := measureReal_nonneg
      nlinarith [Real.exp_pos (x ^ 2 / 2 + 1), Real.exp_pos (100 * |x|)]
    have hH_eq : H = fun x ↦ Real.exp (smoothedWDROObj f₂ c ξHat 1 1 2 x 0) := funext fun x ↦ by
      rw [hF_ite (fun x ↦ x ^ 2 / 2 + 1) (fun x ↦ 100 * |x|) x, Real.exp_log (hH_pos x)]
    have hd := (show DifferentiableAt ℝ H 0 by rw [hH_eq]; exact hdiff.exp).hasDerivAt
    have hd_neg : HasDerivAt (fun x ↦ H (-x)) (-deriv H 0) 0 := ((by simpa using hd :
      HasDerivAt H (deriv H 0) (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
    rw [show (fun x ↦ H (-x)) = H from by ext x; simp [H, abs_neg]] at hd_neg
    have hd0 : deriv H 0 = 0 := by linarith [hd.unique hd_neg]
    rw [hd0] at hd
    have htend : Tendsto (fun x : ℝ ↦ (H x - H 0) / x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (s := Set.Ioi 0) 0
        fun _ hx ↦ hx.ne')).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field])
    have hge : ∀ᶠ x in 𝓝[>] (0 : ℝ), 100 * q ≤ (H x - H 0) / x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have : 0 ≤ p := measureReal_nonneg; dsimp [H]; rw [abs_of_pos hx]; norm_num
      have hexp := Real.exp_le_exp.mpr (by linarith [sq_nonneg x] : (1 : ℝ) ≤ x ^ 2 / 2 + 1)
      exact (le_div_iff₀ hx).mpr (by nlinarith [Real.add_one_le_exp (100 * x), hexp])
    linarith [ge_of_tendsto htend hge]
  refine ⟨⟨isCompact_closedBall 0 1, ⟨0, h0_Xi⟩, isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩,
    convex_Icc (-1 : ℝ) 1, hasQuadraticCostBounds_sqNorm Xi, fun _ ↦ h0_Xi, by norm_num, hCc,
    hP1.1, by rw [hP1.2.1]; norm_num, by rw [hP1.2.1]; norm_num, hP1.2.2, hnot_cvx, hP2.1,
    by rw [hP2.2.1]; norm_num, by rw [hP2.2.1]; norm_num, hP2.2.2, hnot_diff,
    fun L hL ↦ hnot_diff hL.differentiableAt⟩

end CounterexampleOne

/-! ### 3. Counterexample 2: Unbounded x-estimator variance -/
section CounterexampleTwo

private lemma variance_mcMiniBatchGradX_two_two_one (A : ℝ) :
    let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ζ ↦ if dist ζ 0 ≤ 1 then x ^ 2 / 2 else A * x
    let P₀ := gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    ∫ ω, ‖mcMiniBatchGradX f c ξHat 1 0 0 ω.1 ω.2 -
        ∫ ω', mcMiniBatchGradX f c ξHat 1 0 0 ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1‖ ^ 2
        ∂mcBatchMeasure 2 1 ξHat 1 =
      (1 / 2 : ℝ) * P₀.real Xi * P₀.real Xiᶜ * A ^ 2 := by
  intro Xi ξHat c f P₀; classical
  let P_loc := mcLocalSampleMeasure 1 (0 : EuclideanSpace ℝ (Fin 1)) 1
  let P_all := mcAllSamplesMeasure 1 ξHat 1; let P := mcBatchMeasure 2 1 ξHat 1
  let Y : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun ζk ↦ if ζk 0 ∈ Xi then 0 else A
  let p : ℝ := P₀.real Xi; let q : ℝ := P₀.real Xiᶜ
  have hXi_meas : MeasurableSet Xi := Metric.isClosed_closedBall.measurableSet
  have hm_ite : ∀ a b : ℝ, AEStronglyMeasurable (fun ζ ↦ if ζ ∈ Xi then a else b) P₀ :=
    fun _ _ ↦ (Measurable.ite hXi_meas measurable_const measurable_const).aestronglyMeasurable
  have hgrad : ∀ ζ : EuclideanSpace ℝ (Fin 1), gradient (fun y : ℝ ↦ f y ζ) 0 =
      if ζ ∈ Xi then 0 else A := fun ζ ↦ by
    by_cases hζ : ζ ∈ Xi
    · simp only [hζ, ↓reduceIte]; rw [show (fun y : ℝ ↦ f y ζ) = fun y ↦ y ^ 2 / 2 + 0 from
        funext fun y ↦ by simp only [f, show dist ζ 0 ≤ 1 from hζ, ↓reduceIte, add_zero],
        gradient_quad_const]
    · simp only [hζ, ↓reduceIte, show (fun y : ℝ ↦ f y ζ) = fun y ↦ A * y from funext fun y ↦ by
        simp only [f, show ¬ dist ζ 0 ≤ 1 from hζ, ↓reduceIte]]
      exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul A :
        HasDerivAt (fun y : ℝ ↦ A * y) A 0).hasGradientAt'.gradient
  have hloc_eq : ∀ (k : Fin 2) ζk, mcLocalGradX f c 1 0 0 (ξHat k) ζk = Y ζk := fun k ζk ↦ by
    rw [mcLocalGradX_def]; simp only [Fin.sum_univ_one, smul_eq_mul,
      inv_mul_cancel_left₀ (mcWeight_pos f c 1 0 0 (ξHat k) (ζk 0)).ne', hgrad]; rfl
  have hY_mem2 : MemLp Y 2 P_loc := MemLp.of_bound (Measurable.ite (hXi_meas.preimage
    (measurable_pi_apply 0)) measurable_const measurable_const).aestronglyMeasurable |A|
    (Filter.Eventually.of_forall fun ζk ↦ by dsimp [Y]; split_ifs <;> simp)
  have hY_mean : ∫ ζk, Y ζk ∂P_loc = q * A := by dsimp [P_loc, Y]; rw [mcLocalSampleMeasure_def,
    integral_eval_pi (fun _ ↦ P₀) 0 (hm_ite 0 A), integral_ite_mem_eq P₀ hXi_meas, mul_zero,
    zero_add]
  have hE : ∫ ω, mcMiniBatchGradX f c ξHat 1 0 0 ω.1 ω.2 ∂P = q * A := by
    rw [integral_mcMiniBatchGradX_eq (by norm_num : 1 ≤ 2) le_rfl f c ξHat 1 1 0 0 fun _ ↦ by
      simp_rw [hloc_eq]; exact hY_mem2.integrable one_le_two]
    simp_rw [hloc_eq, show ∀ k : Fin 2, mcLocalSampleMeasure 1 (ξHat k) 1 = P_loc from
      fun _ ↦ rfl, hY_mean]; simp [Finset.sum_const, smul_eq_mul]
  have hZ_mean : ∫ ζk, (Y ζk - q * A) ∂P_loc = 0 := by rw [integral_sub
    (hY_mem2.integrable one_le_two) (integrable_const _), hY_mean, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]
  have hZ_sq : ∫ ζk, (Y ζk - q * A) ^ 2 ∂P_loc = p * q * A ^ 2 := by
    dsimp [P_loc]; rw [show (fun ζk : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ (Y ζk - q * A) ^ 2) =
        fun ζk ↦ if ζk 0 ∈ Xi then (q * A) ^ 2 else ((1 - q) * A) ^ 2 from funext fun ζk ↦ by
        dsimp [Y]; split_ifs <;> ring, mcLocalSampleMeasure_def,
      integral_eval_pi (fun _ ↦ P₀) 0 (hm_ite _ _), integral_ite_mem_eq P₀ hXi_meas]
    have hpq : p + q = 1 := by dsimp [p, q]; rw [measureReal_compl hXi_meas, probReal_univ]; ring
    change p * (q * A) ^ 2 + q * ((1 - q) * A) ^ 2 = p * q * A ^ 2
    rw [show 1 - q = p by linarith, show p * (q * A) ^ 2 + q * (p * A) ^ 2 =
      (p + q) * p * q * A ^ 2 by ring, hpq, one_mul]
  have hY_all : ∀ k : Fin 2, MemLp (fun ζ ↦ Y (ζ k)) 2 P_all := fun k ↦ by
    dsimp [P_all, P_loc]; rw [mcAllSamplesMeasure_def]; exact hY_mem2.comp_measurePreserving
      (measurePreserving_eval _ k)
  change ∫ ω, ‖mcMiniBatchGradX f c ξHat 1 0 0 ω.1 ω.2 -
    ∫ ω', mcMiniBatchGradX f c ξHat 1 0 0 ω'.1 ω'.2 ∂P‖ ^ 2 ∂P = (1 / 2 : ℝ) * p * q * A ^ 2
  rw [hE, show P = mcBatchMeasure 2 1 ξHat 1 from rfl, integral_mcBatchMeasure
    (g := fun J ζ ↦ ‖mcMiniBatchGradX f c ξHat 1 0 0 J ζ - q * A‖ ^ 2) le_rfl ξHat 1 fun J ↦ by
      simp_rw [mcMiniBatchGradX_def, hloc_eq, smul_eq_mul]; exact (((memLp_finsetSum J fun k _ ↦
        hY_all k).const_mul _).sub (memLp_const (q * A))).norm.integrable_sq]
  have huniv : ∀ᵐ J ∂miniBatchMeasure 2 2, ∫ ζ, ‖mcMiniBatchGradX f c ξHat 1 0 0 J ζ - q * A‖ ^ 2
      ∂P_all = (1 / 2 : ℝ) * p * q * A ^ 2 := by
    filter_upwards [ae_card_miniBatchMeasure 2 2] with J hJ
    obtain rfl : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ)
    rw [show (fun ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ ‖mcMiniBatchGradX f c ξHat 1 0 0
        Finset.univ ζ - q * A‖ ^ 2) = fun ζ ↦ (2 : ℝ)⁻¹ ^ 2 * ‖∑ k : Fin 2, (Y (ζ k) - q * A)‖ ^ 2
        from funext fun ζ ↦ by rw [mcMiniBatchGradX_def]; simp_rw [hloc_eq]; simp only
          [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Real.norm_eq_abs,
            sq_abs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring,
      integral_const_mul]; dsimp [P_all]; rw [mcAllSamplesMeasure_def]
    have hpi := integral_norm_sq_finset_sum_pi (fun _ : Fin 2 ↦ P_loc) (fun _ ζk ↦ Y ζk - q * A)
      Finset.univ (fun _ _ ↦ hY_mem2.sub (memLp_const _)) (fun _ _ ↦ hZ_mean)
    simp only [Real.norm_eq_abs, sq_abs] at hpi ⊢
    rw [show (fun k : Fin 2 ↦ mcLocalSampleMeasure 1 (ξHat k) 1) = fun _ ↦ P_loc from rfl,
      hpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hZ_sq]; ring
  have := isProbabilityMeasure_miniBatchMeasure (by norm_num : 2 ≤ 2)
  rw [integral_congr_ae huniv, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Refutation (`wdro.tex:734-922`, `x`-component)**: compact-`Xi` Assumptions 1–3
alone cannot yield any parameter-independent `≲` bound on the variance of `mcMiniBatchGradX`,
even with `[FiniteDimensional ℝ E]`, `Convex ℝ X`, `0 < M`, `0 < C`, `0 < maxCostOnXi Xi c`,
and `lam ≤ lambdaMaxExplicit M ϱ Lc σ d`. -/
theorem compact_assumptions_x_variance_unbounded_refuted :
    ¬ (∃ K : ℝ, ∀ {d N b S : ℕ}, 1 ≤ b → b ≤ N → 1 ≤ S →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        [FiniteDimensional ℝ E]
      {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))}
      {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
      {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc ε σ ϱ lam : ℝ},
      0 < ε → 0 < σ → 0 ≤ lam → Lc * σ ^ 2 * d < ϱ → lam ≤ lambdaMaxExplicit M ϱ Lc σ d →
      IsSmoothConvexObjective X Xi f → IsCompactScenarioDecision X Xi → Convex ℝ X →
      HasQuadraticCostBounds Xi c μ Lc → (∀ k : Fin N, ξHat k ∈ Xi) →
      0 < M → M = unifLossNorm X Xi f →
      0 < C → (∀ x ∈ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C) →
      0 < maxCostOnXi Xi c → ∀ x ∈ X,
        ∫ ω, ‖mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 - ∫ ω',
          mcMiniBatchGradX f c ξHat ε x lam ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ‖ ^ 2
          ∂mcBatchMeasure b S ξHat σ ≤ K * mcVarFactor M C N b S d lam μ Lc σ ε) := by
  rintro ⟨K, hK⟩; classical
  let P₀ := gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
  let X : Set ℝ := Set.Icc (-1) 1
  let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
  have hp_pos : 0 < P₀.real Xi := gaussianCenterMeasure_closedBall_one_pos
  have hq_pos : 0 < P₀.real Xiᶜ := by
    dsimp [P₀, Xi]; linarith [gaussianCenterMeasure_closedBall_one_compl_ge]
  let v : ℝ := (1 / 2 : ℝ) * P₀.real Xi * P₀.real Xiᶜ; have hv_pos : 0 < v := by positivity
  let A : ℝ := max 1 ((|K| * (2 * Real.exp 2) + 1) / v)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun x ζ ↦ if dist ζ 0 ≤ 1 then x ^ 2 / 2 else A * x
  have h0_Xi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Xi := Metric.mem_closedBall_self zero_le_one
  have hP := quad_compact_props h0_Xi f le_rfl fun ζ hζ y ↦ by
    simp only [f, show dist ζ 0 ≤ 1 from hζ, ↓reduceIte, add_zero]
  have hCc : 0 < maxCostOnXi Xi c := by rw [show maxCostOnXi Xi c = 4 from by
    simpa [Xi, c] using maxCostOnXi_closedBall_sqNorm' (r := 1) zero_le_one]; norm_num
  have hbound := hK (d := 1) (N := 2) (b := 2) (S := 1) (by norm_num) le_rfl le_rfl (E := ℝ)
    (X := X) (Xi := Xi) (ξHat := ξHat) (f := f) (c := c) (M := 1 / 2) (C := 1) (μ := 1) (Lc := 1)
    (ε := 1) (σ := 1) (ϱ := 2) (lam := 0) one_pos one_pos le_rfl (by norm_num)
    (by rw [lambdaMaxExplicit_def]; norm_num) hP.1 ⟨isCompact_closedBall 0 1, ⟨0, h0_Xi⟩,
    isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩ (convex_Icc (-1 : ℝ) 1)
    (hasQuadraticCostBounds_sqNorm Xi) (fun _ ↦ h0_Xi) (by norm_num) (by rw [hP.2.1]; norm_num)
    one_pos hP.2.2 hCc 0 ⟨by norm_num, by norm_num⟩
  have hvf : mcVarFactor (1 / 2) 1 2 2 1 1 0 1 1 1 1 = 2 * Real.exp 2 := by
    rw [mcVarFactor_def]; split_ifs with h21
    · omega
    · simp only [Nat.cast_ofNat, Nat.cast_one, mul_zero, zero_div, add_zero, Real.one_rpow,
        one_pow, mul_one, sub_self, div_one]; ring
  rw [variance_mcMiniBatchGradX_two_two_one A, hvf] at hbound
  have hvA := (div_le_iff₀ hv_pos).mp (le_max_right (1 : ℝ) ((|K| * (2 * Real.exp 2) + 1) / v))
  have hA1 : 1 ≤ A := le_max_left _ _; change v * A ^ 2 ≤ K * (2 * Real.exp 2) at hbound
  linarith [mul_le_mul_of_nonneg_left (by nlinarith : A ≤ A ^ 2) hv_pos.le,
    mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity : (0 : ℝ) ≤ 2 * Real.exp 2)]

end CounterexampleTwo

/-! ### 4. Counterexample 3: Failure of `λ_max` using `unifLossNorm` -/
section CounterexampleThree

private lemma integral_exp_linear_sub_quad {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ζ : EuclideanSpace ℝ (Fin 1),
        Real.exp (20 * ζ 0 - lam * ‖(0 : EuclideanSpace ℝ (Fin 1)) - ζ‖ ^ 2)
        ∂gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      Real.exp (200 / (1 + 2 * lam)) / √(1 + 2 * lam) := by
  let a : ℝ := (1 + 2 * lam) / 2; have ha : 0 < a := by dsimp [a]; linarith
  have h12 : 0 < 1 + 2 * lam := by linarith
  simp_rw [show ∀ ζ : EuclideanSpace ℝ (Fin 1), ‖(0 : EuclideanSpace ℝ (Fin 1)) - ζ‖ ^ 2 =
    (ζ 0) ^ 2 from fun ζ ↦ by rw [zero_sub, norm_neg, norm_euclidean_fin_one, sq_abs]]
  have hmap : ∫ t : ℝ, Real.exp (20 * t - lam * t ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 =
      ∫ ζ : EuclideanSpace ℝ (Fin 1), Real.exp (20 * ζ 0 - lam * (ζ 0) ^ 2)
        ∂gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [← map_coord_gaussianCenterMeasure_zero_one]; exact integral_map
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aemeasurable (by fun_prop)
  rw [← hmap, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun t : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 t • Real.exp (20 * t - lam * t ^ 2)) =
      fun t ↦ ((√(2 * π))⁻¹ * Real.exp (200 / (1 + 2 * lam))) *
        Real.exp (-a * (t - 10 / a) ^ 2) from funext fun t ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def, smul_eq_mul]; simp only [NNReal.coe_one, mul_one,
        sub_zero]; rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2
      have h12_0 := h12.ne'; have ha0 := ha.ne'; dsimp [a]; field_simp; ring,
    integral_const_mul, integral_sub_right_eq_self (fun t ↦ Real.exp (-a * t ^ 2)) (10 / a),
    integral_gaussian, mul_right_comm _ (Real.exp _) _,
    show (√(2 * π))⁻¹ * √(π / a) = (√(1 + 2 * lam))⁻¹ from by
      rw [Real.sqrt_mul zero_le_two π, div_eq_mul_inv, Real.sqrt_mul Real.pi_pos.le]
      have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [show (√2 * √π)⁻¹ * (√π * √a⁻¹) = (√2)⁻¹ * √a⁻¹ by rw [mul_inv_rev]; field_simp,
        ← Real.sqrt_inv (2 : ℝ), ← Real.sqrt_inv (1 + 2 * lam), ← Real.sqrt_mul (by positivity)]
      congr 1; dsimp [a]; field_simp]
  rw [mul_comm, ← div_eq_mul_inv]

private lemma smoothedWDROObj_ex3_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    smoothedWDROObj (fun x (ζ : EuclideanSpace ℝ (Fin 1)) ↦ 20 * ζ 0 + x ^ 2 / 2)
      (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2) (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1 1 (3 / 2) 0 lam =
      (3 / 2 : ℝ) * lam + 200 / (1 + 2 * lam) - (1 / 2 : ℝ) * Real.log (1 + 2 * lam) := by
  have h12 : 0 < 1 + 2 * lam := by linarith
  rw [smoothedWDROObj_def, Fin.sum_univ_two]; dsimp only
  rw [wdroInnerSmooth_def, one_mul, show (fun ζ ↦ Real.exp (wdroLogTilt
      (fun x (ζ : EuclideanSpace ℝ (Fin 1)) ↦ 20 * ζ 0 + x ^ 2 / 2)
      (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2) 1 0 lam 0 ζ)) = fun ζ ↦ Real.exp (20 * ζ 0 -
      lam * ‖(0 : EuclideanSpace ℝ (Fin 1)) - ζ‖ ^ 2) from funext fun ζ ↦ by
      simp [wdroLogTilt_apply], integral_exp_linear_sub_quad hlam,
    Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr h12).ne', Real.log_exp,
    Real.log_sqrt h12.le]; ring

/-- **Refutation (`wdro.tex:636-681`)**: even under global `C^∞` convexity of `f` and
global quadratic cost bounds for `c` on all of `ℝ × ℝ¹` and `ℝ¹ × ℝ¹`, replacing an ambient
uniform bound on `f` with `unifLossNorm X Xi f` refutes both `lambdaMaxOf`
(`prop: upper bound on lambda max`) and `lambdaMaxExplicit` (`coro: bound on lambda_max`). -/
theorem prop_lambda_max_unifLossNorm_refuted :
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 200)
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun x ζ ↦ 20 * ζ 0 + x ^ 2 / 2
    IsSmoothConvexObjective Set.univ Set.univ f ∧ HasQuadraticCostBounds Set.univ c 1 1 ∧
      IsCompactScenarioDecision X Xi ∧ Convex ℝ X ∧ (∀ k : Fin 2, ξHat k ∈ Xi) ∧
      (1 : ℝ) * 1 ^ 2 * 1 < 3 / 2 ∧ 0 < unifLossNorm X Xi f ∧
      (∀ x ∈ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ 1) ∧ 0 < maxCostOnXi Xi c ∧
      (⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1 <
        ⨅ lam : Set.Icc (0 : ℝ) (lambdaMaxOf (unifLossNorm X Xi f) (3 / 2)
          (expectedCenterCost ξHat c 1)), smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1) ∧
      (⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1 <
        ⨅ lam : Set.Icc (0 : ℝ) (lambdaMaxExplicit (unifLossNorm X Xi f) (3 / 2) 1 1 1),
          smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1) := by
  intro X Xi ξHat c f
  have hf_grad : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)), gradient (fun y ↦ f y ζ) x = x :=
    fun x ζ ↦ (by convert ((hasDerivAt_pow 2 x).div_const 2).const_add (20 * ζ 0) using 1; ring :
      HasDerivAt (fun y : ℝ ↦ f y ζ) x x).hasGradientAt'.gradient
  have hsmooth : IsSmoothConvexObjective Set.univ Set.univ f :=
    isSmoothConvexObjective_half_sq_add Set.univ (fun ζ ↦ 20 * ζ 0) fun ζ _ y ↦ by
      dsimp [f]; ring
  have h0_Xi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Xi := Metric.mem_closedBall_self (by norm_num)
  have hCc : 0 < maxCostOnXi Xi c := by rw [show maxCostOnXi Xi c = 4 * (1 / 200 : ℝ) ^ 2 from
    by simpa [Xi, c] using maxCostOnXi_closedBall_sqNorm' (r := 1 / 200) (by norm_num)]; norm_num
  have hgb : ∀ x ∈ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ 1 := fun x hx ζ _ ↦ by
    rw [hf_grad x ζ, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
  have hconvX : convexHull ℝ X = Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).convexHull_eq
  let ζ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 200 : ℝ)
  have hM : unifLossNorm X Xi f = 3 / 5 := unifLossNorm_eq_of_bounds 1 ζ₁
    (by rw [hconvX]; exact ⟨zero_le_one, le_rfl⟩)
    (by rw [mem_closedBall_fin_one_iff]; dsimp [ζ₁]; norm_num) (by dsimp [f, ζ₁]; norm_num)
    fun x hx ζ hζ ↦ by
      rw [hconvX] at hx; rw [mem_closedBall_fin_one_iff] at hζ; dsimp [f]; rw [abs_le]
      have : 0 ≤ x ^ 2 / 2 ∧ x ^ 2 / 2 ≤ 1 / 2 := ⟨by positivity, by nlinarith [hx.1, hx.2]⟩
      constructor <;> linarith [hζ.1, hζ.2]
  have hmc : expectedCenterCost ξHat c 1 = 1 := by
    have hk : ∀ k : Fin 2, ∫ ζ, c (ξHat k) ζ ∂gaussianCenterMeasure (ξHat k) 1 = 1 := fun k ↦ by
      dsimp [c]; rw [integral_sq_norm_sub_gaussianCenterMeasure]; norm_num
    rw [expectedCenterCost_def]; simp_rw [hk, ciSup_const]
  have hlmax1 : lambdaMaxOf (unifLossNorm X Xi f) (3 / 2) (expectedCenterCost ξHat c 1) =
      12 / 5 := by rw [hM, hmc, lambdaMaxOf_def]; norm_num
  have hlmax2 : lambdaMaxExplicit (unifLossNorm X Xi f) (3 / 2) 1 1 1 = 12 / 5 := by
    rw [hM, lambdaMaxExplicit_def]; norm_num
  have hbdd : BddBelow (Set.range fun lam : Set.Ici (0 : ℝ) ↦
      smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1) := by
    refine ⟨0, ?_⟩; rintro _ ⟨⟨lam, hlam⟩, rfl⟩
    have hl0 : 0 ≤ lam := hlam; dsimp only [f, c, ξHat]; rw [smoothedWDROObj_ex3_zero hl0]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * lam),
      div_nonneg (by norm_num : (0 : ℝ) ≤ 200) (by linarith : 0 ≤ 1 + 2 * lam)]
  have hinf_lt : ⨅ lam : Set.Ici (0 : ℝ), smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1 < 25 := by
    have hle10 := ciInf_le hbdd ⟨10, by norm_num⟩; dsimp only [f, c, ξHat] at hle10 ⊢
    rw [smoothedWDROObj_ex3_zero (by norm_num : (0 : ℝ) ≤ 10)] at hle10
    norm_num at hle10; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 21)]
  have hIcc_ge : (33 : ℝ) ≤ ⨅ lam : Set.Icc (0 : ℝ) (12 / 5),
      smoothedWDROObj f c ξHat 1 1 (3 / 2) 0 lam.1 := by
    have : Nonempty (Set.Icc (0 : ℝ) (12 / 5)) := ⟨⟨0, le_rfl, by norm_num⟩⟩
    refine le_ciInf fun ⟨lam, hl0, hl12⟩ ↦ ?_
    dsimp only [f, c, ξHat]; rw [smoothedWDROObj_ex3_zero hl0]
    have h12_pos : 0 < 1 + 2 * lam := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)] : (5 / 4 : ℝ) ≤ Real.exp (1 / 4)) 8
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    linarith [(le_div_iff₀ h12_pos).mpr (by nlinarith : (1000 / 29 : ℝ) * (1 + 2 * lam) ≤ 200),
      (Real.log_lt_iff_lt_exp h12_pos).mpr (by linarith : 1 + 2 * lam < Real.exp 2)]
  refine ⟨hsmooth, hasQuadraticCostBounds_sqNorm Set.univ, ⟨isCompact_closedBall 0 _, ⟨0, h0_Xi⟩,
    isCompact_Icc, ⟨0, le_rfl, zero_le_one⟩⟩, convex_Icc (0 : ℝ) 1, fun _ ↦ h0_Xi, by norm_num,
    by rw [hM]; norm_num, hgb, hCc, by rw [hlmax1]; linarith, by rw [hlmax2]; linarith⟩

end CounterexampleThree
end Papers.arxiv_2607_11460
end
