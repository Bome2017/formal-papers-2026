module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.LovaszProperties
public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
public import PaperLib.Optimization.Minimax.SaddleOperator

import Papers.arxiv_2601_21243.NemirovskiAux
import PaperLib.Optimization.FirstOrder.StochasticVI
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Offline Zeroth-Order Extragradient Convergence and Oracle Analysis

Gaussian smoothing concavity/Jensen bounds, oracle unbiasedness and
`(m + 4)^2 L0y^2` variance, `ZO-EG` measurability and conditional
independence, unified one-step bound `one_step_expected_inner_le`,
offline theorem `\label{th:off}` (restricted gap `\label{eq:eqoff}`, ergodic-average duality
gap `\label{eq:eqoff1}`, and `\varepsilon`-saddle guarantee `\label{eq:eqoff2}` via
`NemirovskiAux`, `arXiv:2601.21243v5`), and Appendix C.1 oracle remarks.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open GameTheory (hilbertProjection continuous_hilbertProjection
  lipschitzWith_one_hilbertProjection hilbertProjection_eq_self)
open NonsmoothOptimization (gaussianSmoothedFun gaussianOnePointEst gaussianTwoPointEst
  integrable_pow_norm_stdGaussian)
open Optimization (prodSetLp stochasticVIStep ergodicAvg mem_prodSetLp_iff convex_prodSetLp
  isClosed_prodSetLp nonempty_prodSetLp isComplete_prodSetLp)
open scoped BigOperators InnerProductSpace NNReal Papers.arxiv_2601_21243

namespace Papers.arxiv_2601_21243

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ZSp (n m : ℕ) := WithLp 2 (Vec n × Vec m)
private abbrev ProdZ {n m : ℕ} (Y : Set (Vec m)) := prodSetLp (unitHypercube n) Y
private abbrev SFun (n m : ℕ) := Finset (Fin n) → Vec m → ℝ
private abbrev StepS (m : ℕ) (t : ℕ → ℕ) (k : ℕ) := ∀ i : Fin k, ZoegStepSample m (t i)
private noncomputable abbrev gaussPi (m t : ℕ) := Measure.pi fun _ : Fin t ↦ stdGaussian (Vec m)
private abbrev PreDom (m : ℕ) (t : ℕ → ℕ) (k : ℕ) := StepS m t k × (Fin (t k) → Vec m)

private lemma integrable_integral_of_map {Ω Ω' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmφ : Measurable φ) (hmap : P.map φ = Q) {g : Ω' → F} (hg : Integrable g Q) :
    Integrable (fun ω ↦ g (φ ω)) P ∧ ∫ ω, g (φ ω) ∂P = ∫ q, g q ∂Q :=
  have hsm : AEStronglyMeasurable g (P.map φ) := hmap ▸ hg.aestronglyMeasurable
  ⟨(integrable_map_measure hsm hmφ.aemeasurable).mp (hmap ▸ hg),
    by rw [← hmap]; exact (integral_map hmφ.aemeasurable hsm).symm⟩

private lemma integrable_integral_eval_pi {t : ℕ} {E F : Type*} [MeasurableSpace E] {γ : Measure E}
    [IsProbabilityMeasure γ] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : Integrable g γ) (i : Fin t) :
    Integrable (fun u : Fin t → E ↦ g (u i)) (Measure.pi fun _ : Fin t ↦ γ) ∧
      ∫ u : Fin t → E, g (u i) ∂(Measure.pi fun _ : Fin t ↦ γ) = ∫ v, g v ∂γ :=
  integrable_integral_of_map (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : Fin t ↦ γ) i).map_eq hg

private lemma integral_map_prod_le {Ω Q U : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] {P : Measure Ω} {P₀ : Measure Q} {ν : Measure U}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν] {φ : Ω → Q} {ψ : Ω → U}
    (hmφ : Measurable φ) (hmψ : Measurable ψ) (hmap : P.map (fun ω ↦ (φ ω, ψ ω)) = P₀.prod ν)
    (F : Q → U → ℝ) (hmF : Measurable (fun p : Q × U ↦ F p.1 p.2)) {M : U → ℝ} (hM : Integrable M ν)
    (C : ℝ) (hbd : ∀ q u, |F q u| ≤ M u) (hF_le : ∀ q, ∫ u, F q u ∂ν ≤ C) :
    Integrable (fun ω ↦ F (φ ω) (ψ ω)) P ∧ ∫ ω, F (φ ω) (ψ ω) ∂P ≤ C := by
  have hint : Integrable (fun p : Q × U ↦ F p.1 p.2) (P₀.prod ν) := (hM.comp_snd P₀).mono'
    hmF.aestronglyMeasurable (Eventually.of_forall fun p ↦ by simpa using hbd p.1 p.2)
  have ⟨h1, h2⟩ := integrable_integral_of_map (hmφ.prodMk hmψ) hmap hint
  refine ⟨h1, h2.symm ▸ ?_⟩; rw [integral_prod _ hint]
  exact (integral_mono hint.integral_prod_left (integrable_const _) hF_le).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

private lemma integral_map_prod_eq {Ω Q U : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] {P : Measure Ω} {ν : Measure U} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] {φ : Ω → Q} {ψ : Ω → U} (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (hmap : P.map (fun ω ↦ (φ ω, ψ ω)) = (P.map φ).prod ν) (F : Q → U → ℝ) (G : Q → ℝ)
    (hmF : Measurable (fun p : Q × U ↦ F p.1 p.2)) (hmG : Measurable G) {M : U → ℝ}
    (hM : Integrable M ν) (C : ℝ) (hbdF : ∀ᵐ q ∂(P.map φ), ∀ u, |F q u| ≤ M u)
    (hbdG : ∀ᵐ q ∂(P.map φ), |G q| ≤ C) (heq : ∀ q, ∫ u, F q u ∂ν = G q) :
    Integrable (fun ω ↦ F (φ ω) (ψ ω)) P ∧ ∫ ω, F (φ ω) (ψ ω) ∂P = ∫ ω, G (φ ω) ∂P := by
  have : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hmφ.aemeasurable).mpr inferInstance
  have hint : Integrable (fun p : Q × U ↦ F p.1 p.2) ((P.map φ).prod ν) := (hM.comp_snd _).mono'
    hmF.aestronglyMeasurable ((Measure.quasiMeasurePreserving_fst.ae hbdF).mono fun p hp ↦ by
      simpa using hp p.2)
  have ⟨h1, h2⟩ := integrable_integral_of_map (hmφ.prodMk hmψ) hmap hint
  have hintG : Integrable G (P.map φ) := (integrable_const C).mono' hmG.aestronglyMeasurable
    (hbdG.mono fun q hq ↦ by simpa using hq)
  refine ⟨h1, ?_⟩; rw [h2, integral_prod _ hint]; simp_rw [heq]
  exact (integrable_integral_of_map hmφ rfl hintG).2.symm

private lemma integrable_nonneg_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g M : Ω → ℝ} (hm : AEStronglyMeasurable g P) (hM : Integrable M P)
    (hnn : ∀ ω, 0 ≤ g ω) (hle : ∀ ω, g ω ≤ M ω) : Integrable g P :=
  hM.mono' hm (Eventually.of_forall fun ω ↦ by simpa [abs_of_nonneg (hnn ω)] using hle ω)

private lemma integrable_bounded_of_measurable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {g : Ω → E} (hm : Measurable g) {C : ℝ}
    (hbd : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hbd ω))] using hbd ω)

private lemma prodSetLp_bounded_norm {n m : ℕ} {Y : Set (Vec m)} (hbd : Bornology.IsBounded Y) :
    ∃ R : ℝ, ∀ z ∈ ProdZ (n := n) Y, ‖z‖ ≤ R := by
  obtain ⟨rY, hrY⟩ := hbd.subset_closedBall 0
  obtain ⟨rX, hrX⟩ := (isCompact_unitHypercube n).isBounded.subset_closedBall 0
  refine ⟨Real.sqrt (max rX 0 ^ 2 + max rY 0 ^ 2), fun z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [mem_prodSetLp_iff] at hz; rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((by
    simpa [dist_zero_right] using hrX hz.1 : ‖z.fst‖ ≤ rX).trans (le_max_left _ _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((by
      simpa [dist_zero_right] using hrY hz.2 : ‖z.snd‖ ≤ rY).trans (le_max_left _ _)) 2)

private lemma integrable_sqrt_poly_pi {m tk : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun u : Fin tk → Vec m ↦ Real.sqrt (a + b * ∑ i : Fin tk, ‖u i‖ ^ 4))
      (gaussPi m tk) := by
  have hu4 (i : Fin tk) :=
    (integrable_integral_eval_pi (t := tk) (integrable_pow_norm_stdGaussian (E := Vec m) 4) i).1
  refine integrable_nonneg_of_le (Real.continuous_sqrt.measurable.comp (measurable_const.add
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).norm.pow_const 4).const_mul
      b))).aestronglyMeasurable ((integrable_const (1 + a)).add ((integrable_finsetSum
    Finset.univ fun i _ ↦ hu4 i).const_mul b)) (fun _ ↦ Real.sqrt_nonneg _) fun u ↦ ?_
  have hnn : 0 ≤ a + b * ∑ i : Fin tk, ‖u i‖ ^ 4 :=
    add_nonneg ha (mul_nonneg hb (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4))
  change Real.sqrt (a + b * ∑ i : Fin tk, ‖u i‖ ^ 4) ≤ 1 + a + b * ∑ i : Fin tk, ‖u i‖ ^ 4
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-! ### 1. Gaussian Smoothing Concavity, Jensen Bound, and Saddle Operator Moments -/

section ConcaveSmoothing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Jensen's inequality for Gaussian smoothing of a concave Lipschitz function. -/
theorem gaussianSmoothedFun_le_of_concaveOn {g : E → ℝ} {L : ℝ≥0} (hg : ConcaveOn ℝ Set.univ g)
    (hlip : LipschitzWith L g) (μ : ℝ) (y : E) :
    NonsmoothOptimization.gaussianSmoothedFun μ g y ≤ g y := by
  rw [NonsmoothOptimization.gaussianSmoothedFun_def]; let φ : E → E := fun u ↦ y + μ • u
  have hid : Integrable (id : E → E) (stdGaussian E) := (integrable_pow_norm_stdGaussian 1).mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall fun u ↦ by simp)
  have hφ : Integrable φ (stdGaussian E) := (integrable_const y).add (hid.smul μ)
  have hjen := hg.le_map_average hlip.continuous.continuousOn isClosed_univ (Eventually.of_forall
    fun _ ↦ Set.mem_univ _) hφ (NonsmoothOptimization.integrable_comp_add_smul_stdGaussian hlip μ y)
  have havg : ⨍ u, φ u ∂stdGaussian E = y := by
    rw [average_eq_integral]; change ∫ u, (y + (μ • (id : E → E)) u) ∂stdGaussian E = y
    rw [integral_add (integrable_const y) (hid.smul μ), integral_const, probReal_univ, one_smul]
    simp_rw [Pi.smul_apply]; rw [integral_smul μ (id : E → E)]
    change y + μ • (∫ u : E, u ∂stdGaussian E) = y
    rw [integral_id_stdGaussian, smul_zero, add_zero]
  rwa [havg, average_eq_integral] at hjen

/-- Gaussian smoothing preserves global concavity on `Set.univ` for Lipschitz functions. -/
theorem concaveOn_gaussianSmoothedFun {g : E → ℝ} {L : ℝ≥0} (hg : ConcaveOn ℝ Set.univ g)
    (hlip : LipschitzWith L g) (μ : ℝ) :
    ConcaveOn ℝ Set.univ (NonsmoothOptimization.gaussianSmoothedFun μ g) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [NonsmoothOptimization.gaussianSmoothedFun_apply, smul_eq_mul]
  have h1 := NonsmoothOptimization.integrable_comp_add_smul_stdGaussian hlip μ y₁
  have h2 := NonsmoothOptimization.integrable_comp_add_smul_stdGaussian hlip μ y₂
  have hle := integral_mono ((h1.const_mul a).add (h2.const_mul b))
    (NonsmoothOptimization.integrable_comp_add_smul_stdGaussian hlip μ (a • y₁ + b • y₂)) fun u ↦ by
      have hc := hg.2 (Set.mem_univ (y₁ + μ • u)) (Set.mem_univ (y₂ + μ • u)) ha hb hab
      rwa [show a • (y₁ + μ • u) + b • (y₂ + μ • u) = (a • y₁ + b • y₂) + μ • u by
        rw [smul_add, smul_add, add_add_add_comm, smul_smul, smul_smul, ← add_smul, ← add_mul,
          hab, one_mul]] at hc
  change ∫ u, (a * g (y₁ + μ • u) + b * g (y₂ + μ • u)) ∂stdGaussian E ≤ _ at hle
  rwa [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul,
    integral_const_mul] at hle

/-- First-order Gaussian-smoothed supergradient inequality. -/
theorem concave_sub_le_neg_gradient_smoothed_add {g : E → ℝ} {L : ℝ≥0}
    (hg : ConcaveOn ℝ Set.univ g) (hlip : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y yStar : E) :
    g yStar - g y ≤ ⟪-gradient (NonsmoothOptimization.gaussianSmoothedFun μ g) y, y - yStar⟫_ℝ +
      μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) := by
  let gμ := gaussianSmoothedFun μ g
  have hgrad : HasGradientAt gμ (gradient gμ y) y := by
    have h := NonsmoothOptimization.hasGradientAt_gaussianSmoothedFun hlip hμ y
    rwa [← NonsmoothOptimization.gradient_gaussianSmoothedFun hlip hμ y] at h
  have htan := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (strongConcaveOn_zero.mpr (concaveOn_gaussianSmoothedFun hg hlip μ)) (Set.mem_univ y)
    (Set.mem_univ yStar) (by convert hgrad.hasFDerivAt using 1; ext v; rfl)
  simp only [zero_div, zero_mul, sub_zero] at htan
  have hinner : ⟪gradient gμ y, yStar - y⟫_ℝ = ⟪-gradient gμ y, y - yStar⟫_ℝ := by
    rw [inner_neg_left, ← inner_neg_right, neg_sub]
  have habs := NonsmoothOptimization.abs_gaussianSmoothedFun_sub_le_of_nonneg hlip hμ.le yStar
  rw [abs_sub_comm] at habs
  linarith [gaussianSmoothedFun_le_of_concaveOn hg hlip μ y, (le_abs_self _).trans habs]
end ConcaveSmoothing

private lemma continuous_onePoint_lovaszKernel {n m : ℕ} {f : SFun n m}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) (μ : ℝ) :
    Continuous (fun p : ZSp n m × Vec m ↦
      gaussianOnePointEst (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2) := by
  have hf : Continuous (fun p : ZSp n m × Vec m ↦ p.1.fst) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hs : Continuous (fun p : ZSp n m × Vec m ↦ p.1.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  simp_rw [NonsmoothOptimization.gaussianOnePointEst_def]
  exact (((continuous_lovaszKernel hcont).comp (hf.prodMk (hs.add (continuous_snd.const_smul
    μ)))).sub ((continuous_lovaszKernel hcont).comp (hf.prodMk hs))).smul
    continuous_snd |>.const_smul μ⁻¹

private lemma norm_onePoint_lovasz_le {n m : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {x : Vec n} (hx : x ∈ unitHypercube n) {μ : ℝ} (hμ : 0 < μ)
    (y u : Vec m) :
    ‖gaussianOnePointEst (fun y' ↦ lovaszKernel f x y') μ y u‖ ≤ (L0y : ℝ) * ‖u‖ ^ 2 := by
  have hd := (lipschitzWith_lovaszKernel_snd hlip hx).dist_le_mul (y + μ • u) y
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    at hd
  rw [NonsmoothOptimization.gaussianOnePointEst_apply, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hμ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (inv_nonneg.mpr hμ.le)).trans_eq (by field_simp [hμ.ne'])

private lemma cont_onePoint_fixed {n m : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) (μ : ℝ) (x : Vec n) (y : Vec m) :
    Continuous (gaussianOnePointEst (fun y' ↦ lovaszKernel f x y') μ y) :=
  (continuous_onePoint_lovaszKernel (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ).comp
    ((continuous_const (y := WithLp.toLp 2 (x, y))).prodMk continuous_id)

private noncomputable def sndProdCLM (n m : ℕ) : Vec m →L[ℝ] ZSp n m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec n) (Vec m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Vec n) (Vec m))

private lemma zoegOracle_eq_add_sndProdCLM {n m t : ℕ} (f : SFun n m) (μ : ℝ) (z : ZSp n m)
    (u : Fin t → Vec m) : zoegOracle f μ z u = WithLp.toLp 2 (canonicalGreedySubgrad
      (fun S ↦ f S z.snd) z.fst, 0) + sndProdCLM n m (-((t : ℝ)⁻¹ • ∑ i : Fin t,
      gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))) := by
  apply WithLp.ofLp_injective 2; ext <;> simp [zoegOracle_def, sndProdCLM]

private lemma cont_zoegOracle {n m t : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) (μ : ℝ) (z : ZSp n m) :
    Continuous (fun u : Fin t → Vec m ↦ zoegOracle f μ z u) := by
  simp_rw [zoegOracle_eq_add_sndProdCLM]
  exact continuous_const.add ((sndProdCLM n m).continuous.comp ((continuous_finsetSum Finset.univ
    fun i _ ↦ (cont_onePoint_fixed hlip μ z.fst z.snd).comp (continuous_apply i)).const_smul
    (t : ℝ)⁻¹).neg)

/-- Pointwise Lovász saddle-gap inequality via `zoegSmoothField` (`\label{eq:th1eq7}`–`9`). -/
theorem lovaszKernel_sub_le_inner_zoegSmoothField {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} (hf : IsSubmodularConcave f)
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    lovaszKernel f z.fst w.snd - lovaszKernel f w.fst z.snd ≤
      ⟪zoegSmoothField f μ z, z - w⟫_ℝ + μ * (L0y : ℝ) * Real.sqrt m := by
  have hx := Optimization.mem_hilbertSubdiff_iff.mp (canonicalGreedySubgrad_mem_hilbertSubdiff
    ((isSubmodularConcave_iff.mp hf).1 z.snd) z.fst) w.fst
  rw [← lovaszKernel_def f z.fst z.snd, ← lovaszKernel_def f w.fst z.snd, show w.fst - z.fst =
    -(z.fst - w.fst) by abel, inner_neg_right, ← zoegSmoothField_fst (μ := μ)] at hx
  have hy := concave_sub_le_neg_gradient_smoothed_add (concaveOn_lovaszKernel hf hz)
    (lipschitzWith_lovaszKernel_snd hlip hz) hμ z.snd w.snd
  rw [finrank_euclideanSpace_fin, ← zoegSmoothField_snd] at hy; rw [WithLp.prod_inner_apply]
  change lovaszKernel f z.fst w.snd - lovaszKernel f w.fst z.snd ≤ ⟪(zoegSmoothField f μ z).fst,
    (z - w).fst⟫_ℝ + ⟪(zoegSmoothField f μ z).snd, (z - w).snd⟫_ℝ + μ * (L0y : ℝ) * Real.sqrt m
  rw [WithLp.sub_fst, WithLp.sub_snd]; linarith

/-- Restricted-gap specialization of `lovaszKernel_sub_le_inner_zoegSmoothField`. -/
theorem lovaszRestrictedGap_le_inner_zoegSmoothField {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} (hf : IsSubmodularConcave f)
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n)
    (zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    lovaszRestrictedGap f zStar z ≤
      ⟪zoegSmoothField f μ z, z - zStar⟫_ℝ + μ * (L0y : ℝ) * Real.sqrt m := by
  rw [lovaszRestrictedGap_def]; exact lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ hz zStar

private lemma integrable_onePoint_lovasz {n m : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {x : Vec n} (hx : x ∈ unitHypercube n) {μ : ℝ} (hμ : 0 < μ)
    (y : Vec m) :
    Integrable (gaussianOnePointEst (fun y' ↦ lovaszKernel f x y') μ y) (stdGaussian (Vec m)) :=
  ((integrable_pow_norm_stdGaussian 2).const_mul (L0y : ℝ)).mono'
    (cont_onePoint_fixed hlip μ x y).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg L0y.coe_nonneg (sq_nonneg _))] using
        norm_onePoint_lovasz_le hlip hx hμ y u)

private lemma integrable_zoegOracle {n m t : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) {z : ZSp n m}
    (hz : z.fst ∈ unitHypercube n) :
    Integrable (fun u : Fin t → Vec m ↦ zoegOracle f μ z u) (gaussPi m t) := by
  have hi (i : Fin t) :=
    (integrable_integral_eval_pi (t := t) (integrable_onePoint_lovasz hlip hz hμ z.snd) i).1
  simp_rw [zoegOracle_eq_add_sndProdCLM]; exact (integrable_const _).add
    ((sndProdCLM n m).integrable_comp ((integrable_finsetSum Finset.univ fun i _ ↦
      hi i).smul (t : ℝ)⁻¹).neg)

/-- Unbiasedness of the batch zeroth-order oracle (`E[G(z)] = F̂(z)`). -/
theorem integral_zoegOracle_eq_zoegSmoothField {n m t : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), zoegOracle f μ z u
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) =
      zoegSmoothField f μ z := by
  have h1 := integrable_onePoint_lovasz hlip hz hμ z.snd
  have hint_i (i : Fin t) := (integrable_integral_eval_pi (t := t) h1 i).1
  have hint_sum : Integrable (fun u : Fin t → Vec m ↦ -((t : ℝ)⁻¹ • ∑ i : Fin t,
      gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))) (gaussPi m t) :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).smul (t : ℝ)⁻¹).neg
  have hsum_eq : ∫ u, -((t : ℝ)⁻¹ • ∑ i : Fin t, gaussianOnePointEst (fun y ↦ lovaszKernel f
      z.fst y) μ z.snd (u i)) ∂(gaussPi m t) = -(gradient (gaussianSmoothedFun μ (fun y ↦
      lovaszKernel f z.fst y)) z.snd) := by
    rw [integral_neg, integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hev (i : Fin t) : ∫ u, gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd
        (u i) ∂(gaussPi m t) = gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y))
        z.snd := by rw [(integrable_integral_eval_pi h1 i).2,
      ← NonsmoothOptimization.gradient_gaussianSmoothedFun (lipschitzWith_lovaszKernel_snd hlip hz)
        hμ z.snd]
    rw [Finset.sum_congr rfl fun i _ ↦ hev i, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_smul]
  simp_rw [zoegOracle_eq_add_sndProdCLM]
  rw [integral_add (integrable_const _) ((sndProdCLM n m).integrable_comp hint_sum), integral_const,
    probReal_univ, one_smul, (sndProdCLM n m).integral_comp_comm hint_sum, hsum_eq]
  apply WithLp.ofLp_injective 2; ext <;> simp [zoegSmoothField_def, sndProdCLM]

private lemma norm_zoegOracle_sq_le_bound {n m t : ℕ} {f : SFun n m} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) {z : ZSp n m}
    (hz : z.fst ∈ unitHypercube n) (hgx : ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    (u : Fin t → Vec m) :
    ‖zoegOracle f μ z u‖ ^ 2 ≤ L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, zoegOracle_fst, zoegOracle_snd, norm_neg]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hgx 2) ?_
  have havg := norm_finset_avg_sq_le Finset.univ (fun i : Fin t ↦
    gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))
  simp only [Finset.card_univ, Fintype.card_fin] at havg
  have hsum : ∑ i : Fin t, ‖gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd
      (u i)‖ ^ 2 ≤ (L0y : ℝ) ^ 2 * ∑ i : Fin t, ‖u i‖ ^ 4 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (norm_onePoint_lovasz_le hlip hz hμ z.snd (u i)) 2).trans_eq (by ring)
  exact havg.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

private lemma integrable_norm_zoegOracle_sq {n m t : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) {z : ZSp n m}
    (hz : z.fst ∈ unitHypercube n) :
    Integrable (fun u : Fin t → Vec m ↦ ‖zoegOracle f μ z u‖ ^ 2) (gaussPi m t) :=
  have hu4 (i : Fin t) :=
    (integrable_integral_eval_pi (t := t) (integrable_pow_norm_stdGaussian (E := Vec m) 4) i).1
  integrable_nonneg_of_le ((cont_zoegOracle hlip μ z).norm.pow 2).aestronglyMeasurable
    ((integrable_const (‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ^ 2)).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hu4 i).const_mul ((L0y : ℝ) ^ 2 *
        (t : ℝ)⁻¹))) (fun _ ↦ sq_nonneg _) (norm_zoegOracle_sq_le_bound hlip hμ hz le_rfl)

/-- Tight second-moment bound: `E[‖zoegOracle f μ z u‖^2] ≤ L0^2 + (m^2 + 2m) * L0y^2`. -/
theorem integral_norm_zoegOracle_sq_le_tight {n m t : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) (hgx : ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖zoegOracle f μ z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      L0 ^ 2 + ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (L0y : ℝ) ^ 2 := by
  let g1 := gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd
  have hint_v : Integrable (fun v : Vec m ↦ ‖g1 v‖ ^ 2) (stdGaussian (Vec m)) :=
    integrable_nonneg_of_le
      ((cont_onePoint_fixed hlip μ z.fst z.snd).norm.pow 2).aestronglyMeasurable
      ((integrable_pow_norm_stdGaussian 4).const_mul ((L0y : ℝ) ^ 2)) (fun _ ↦ sq_nonneg _) fun v ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_onePoint_lovasz_le hlip hz hμ z.snd v) 2).trans_eq
          (by ring)
  have hint_i (i : Fin t) := (integrable_integral_eval_pi (t := t) hint_v i).1
  have hpt : ∀ u : Fin t → Vec m, ‖zoegOracle f μ z u‖ ^ 2 ≤
      L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, ‖g1 (u i)‖ ^ 2 := fun u ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2, zoegOracle_fst, zoegOracle_snd, norm_neg]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hgx 2) ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_finset_avg_sq_le Finset.univ (fun i : Fin t ↦ g1 (u i))
  calc ∫ u, ‖zoegOracle f μ z u‖ ^ 2 ∂(gaussPi m t)
      ≤ ∫ u, (L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, ‖g1 (u i)‖ ^ 2) ∂(gaussPi m t) :=
        integral_mono (integrable_norm_zoegOracle_sq hlip hμ hz) ((integrable_const _).add
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _)) hpt
    _ = L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, ∫ u, ‖g1 (u i)‖ ^ 2 ∂(gaussPi m t) := by
        rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun i _ ↦
          hint_i i).const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    _ ≤ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ _i : Fin t, (((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (L0y : ℝ) ^ 2) := by
        gcongr with i _; rw [(integrable_integral_eval_pi hint_v i).2]
        simpa only [finrank_euclideanSpace_fin] using
          NonsmoothOptimization.integral_norm_gaussianOnePointEst_sq_le
            (lipschitzWith_lovaszKernel_snd hlip hz) hμ z.snd
    _ = L0 ^ 2 + ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (L0y : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr (by omega : t ≠ 0)]

/-- Second-moment bound for `zoegOracle` in the `(m + 4)^2` form. -/
theorem integral_norm_zoegOracle_sq_le {n m t : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) (hgx : ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖zoegOracle f μ z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 := by
  have ht0 := integral_norm_zoegOracle_sq_le_tight hlip hμ ht hz hgx
  nlinarith [sq_nonneg (L0y : ℝ), Nat.cast_nonneg (α := ℝ) m]

/-- Uniform norm bound on `zoegSmoothField`. -/
theorem norm_zoegSmoothField_le {n m : ℕ} {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {L0y : ℝ≥0} {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (μ : ℝ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) (hgx : ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) :
    ‖zoegSmoothField f μ z‖ ≤ Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, zoegSmoothField_fst, zoegSmoothField_snd, norm_neg]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hgx 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (NonsmoothOptimization.norm_gradient_gaussianSmoothedFun_le
      (lipschitzWith_lovaszKernel_snd hlip hz) μ z.snd) 2
  exact (add_le_add h1 h2).trans (add_le_add le_rfl
    (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))

/-- Expected norm bound for `zoegOracle` via Jensen's inequality. -/
theorem integral_norm_zoegOracle_le {n m t : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) (hgx : ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖zoegOracle f μ z u‖
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) := by
  have hint_sq := integrable_norm_zoegOracle_sq hlip hμ hz (t := t)
  have hint_n : Integrable (fun u : Fin t → Vec m ↦ ‖zoegOracle f μ z u‖) (gaussPi m t) :=
    integrable_nonneg_of_le (cont_zoegOracle hlip μ z).norm.aestronglyMeasurable
      ((integrable_const (1 : ℝ)).add hint_sq) (fun _ ↦ norm_nonneg _) fun u ↦ by
        change ‖zoegOracle f μ z u‖ ≤ 1 + ‖zoegOracle f μ z u‖ ^ 2
        nlinarith [sq_nonneg (‖zoegOracle f μ z u‖ - 1)]
  exact Real.le_sqrt_of_sq_le (((convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn
    isClosed_Ici (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_n hint_sq).trans
    (integral_norm_zoegOracle_sq_le hlip hμ ht hz hgx))

/-! ### 2. Measurability, Prefix Factorization, Independence, and One-Step Bound -/

/-- Joint Borel measurability of `(z, u) ↦ zoegOracle f μ z u`. -/
theorem measurable_zoegOracle_uncurry {n m t : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) (μ : ℝ) :
    Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
        (Fin t → EuclideanSpace ℝ (Fin m)) ↦ zoegOracle f μ p.1 p.2) := by
  let D := ZSp n m × (Fin t → Vec m)
  have hm1 := (measurable_canonicalGreedySubgrad_uncurry hcont).comp
    (measurable_fst : Measurable (Prod.fst : D → _))
  have hm2 := ((continuous_finsetSum Finset.univ fun (i : Fin t) _ ↦
    (continuous_onePoint_lovaszKernel hcont μ).comp ((continuous_fst : Continuous (Prod.fst : D →
      _)).prodMk ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : D →
      _))))).const_smul (t : ℝ)⁻¹).neg.measurable
  rw [show (fun p : D ↦ zoegOracle f μ p.1 p.2) = fun p ↦ WithLp.toLp 2
      (canonicalGreedySubgrad (fun S ↦ f S p.1.snd) p.1.fst, -((t : ℝ)⁻¹ • ∑ i : Fin t,
        gaussianOnePointEst (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd (p.2 i)))
    from funext fun p ↦ zoegOracle_def f μ p.1 p.2]
  exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hm1.prodMk hm2)

/-- Borel measurability of `u ↦ zoegOracle f μ z u` for fixed `z`. -/
theorem measurable_zoegOracle {n m t : ℕ} {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Measurable (zoegOracle f μ z (t := t)) :=
  (measurable_zoegOracle_uncurry hcont μ).comp (measurable_const.prodMk measurable_id)

private lemma exists_lipschitzWith_lovaszKernel_snd {n m : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) (x : Vec n) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ lovaszKernel f x y) := by
  let σ := Tuple.sortDesc (WithLp.ofLp x)
  have hxσ : Antitone (fun i ↦ x (σ i)) := Tuple.antitone_sortDesc (WithLp.ofLp x)
  refine ⟨L0y + ∑ i : Fin n, ‖x i‖₊ * (2 * L0y), LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, lovaszKernel_def, lovaszKernel_def, setFnLovasz_eq_on_permCone
    (fun S ↦ f S y₁) hxσ, setFnLovasz_eq_on_permCone (fun S ↦ f S y₂) hxσ]
  have h0 : |f ∅ y₁ - f ∅ y₂| ≤ (L0y : ℝ) * ‖y₁ - y₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using (isLipschitzInSecond_iff.mp hlip ∅).dist_le_mul y₁ y₂
  have hi (i : Fin n) : |x i * (WithLp.toLp 2 (greedyVec (fun S ↦ f S y₁) σ) i -
      WithLp.toLp 2 (greedyVec (fun S ↦ f S y₂) σ) i)| ≤ ‖x i‖ * (2 * (L0y : ℝ)) * ‖y₁ - y₂‖ := by
    rw [abs_mul, Real.norm_eq_abs, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    change |greedyVec (fun S ↦ f S y₁) σ i - greedyVec (fun S ↦ f S y₂) σ i| ≤ _
    simp_rw [greedyVec_apply, marginalReturn_def]; let P := chainPrefix σ (σ.symm i).castSucc
    have ha := (isLipschitzInSecond_iff.mp hlip (insert i P)).dist_le_mul y₁ y₂
    have hb := (isLipschitzInSecond_iff.mp hlip P).dist_le_mul y₁ y₂
    rw [Real.dist_eq, dist_eq_norm] at ha hb
    rw [show ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) by intros; ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ ↦ (mul_sub (x i) _ _).symm]; push_cast
  calc |f ∅ y₁ - f ∅ y₂ + ∑ i : Fin n, x i * (WithLp.toLp 2 (greedyVec (fun S ↦ f S y₁) σ) i -
          WithLp.toLp 2 (greedyVec (fun S ↦ f S y₂) σ) i)|
      ≤ |f ∅ y₁ - f ∅ y₂| + ∑ i : Fin n, |x i * (WithLp.toLp 2 (greedyVec (fun S ↦ f S y₁) σ) i -
          WithLp.toLp 2 (greedyVec (fun S ↦ f S y₂) σ) i)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (L0y : ℝ) * ‖y₁ - y₂‖ + ∑ i : Fin n, ‖x i‖ * (2 * (L0y : ℝ)) * ‖y₁ - y₂‖ :=
        add_le_add h0 (Finset.sum_le_sum fun i _ ↦ hi i)
    _ = ((L0y : ℝ) + ∑ i : Fin n, (‖x i‖₊ : ℝ) * (2 * (L0y : ℝ))) * ‖y₁ - y₂‖ := by
        rw [← Finset.sum_mul, add_mul]; rfl

/-- Borel measurability of `zoegSmoothField f μ` under `IsLipschitzInSecond f L0y` and `0 < μ`. -/
theorem measurable_zoegSmoothField {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {μ : ℝ} (hμ : 0 < μ) : Measurable (zoegSmoothField f μ) := by
  have hcont : ∀ S, Continuous (fun y ↦ f S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous
  have hm2 : Measurable (fun z : ZSp n m ↦
      -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)) := by
    rw [show (fun z : ZSp n m ↦
        -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)) = fun z ↦
        -(∫ u : Vec m, gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
          ∂stdGaussian (Vec m)) from funext fun z ↦ by
        obtain ⟨L, hL⟩ := exists_lipschitzWith_lovaszKernel_snd hlip z.fst
        rw [NonsmoothOptimization.gradient_gaussianSmoothedFun hL hμ z.snd]]
    exact (continuous_onePoint_lovaszKernel hcont μ).stronglyMeasurable
      |>.integral_prod_right'.measurable.neg
  rw [show zoegSmoothField f μ = fun z ↦ WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f S z.snd)
      z.fst, -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd))
    from funext fun z ↦ zoegSmoothField_def f μ z]
  exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp
    ((measurable_canonicalGreedySubgrad_uncurry hcont).prodMk hm2)

/-- Prefix-plus-current-proposal coordinate map `(fun i : Fin k ↦ ω i, (ω k).1)`. -/
def zoegPreMap (m : ℕ) (t : ℕ → ℕ) (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    (∀ i : Fin k, ZoegStepSample m (t i)) × (Fin (t k) → EuclideanSpace ℝ (Fin m)) :=
  (fun i ↦ ω i.val, (ω k).1)

theorem zoegPreMap_def (m : ℕ) (t : ℕ → ℕ) (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    zoegPreMap m t k ω = (fun i : Fin k ↦ ω i.val, (ω k).1) := (rfl)

@[simp] theorem zoegPreMap_fst (m : ℕ) (t : ℕ → ℕ) (k : ℕ)
    (ω : ∀ j : ℕ, ZoegStepSample m (t j)) (i : Fin k) : (zoegPreMap m t k ω).1 i = ω i.val := (rfl)

@[simp] theorem zoegPreMap_snd (m : ℕ) (t : ℕ → ℕ) (k : ℕ)
    (ω : ∀ j : ℕ, ZoegStepSample m (t j)) : (zoegPreMap m t k ω).2 = (ω k).1 := (rfl)

theorem measurable_zoegPreMap (m : ℕ) (t : ℕ → ℕ) (k : ℕ) : Measurable (zoegPreMap m t k) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k).fst

private noncomputable abbrev zStep {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) :=
  stochasticVIStep (ProdZ (n := n) Y) (nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (convex_prodSetLp (convex_unitHypercube n) hconv)

private noncomputable def zoegPrefixZ {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (f : ℕ → SFun n m) (h1 h2 : ℕ → ℝ) (μ : ℝ)
    (t : ℕ → ℕ) (z0 : ZSp n m) : (k : ℕ) → StepS m t k → ZSp n m
  | 0, _ => z0
  | k + 1, p =>
      let pz := zoegPrefixZ Y hne hcomp hconv f h1 h2 μ t z0 k (fun i ↦ p i.castSucc)
      let pzHat := zStep Y hne hcomp hconv (h1 k) pz (zoegOracle (f k) μ pz (p (Fin.last k)).1)
      zStep Y hne hcomp hconv (h2 k) pz (zoegOracle (f k) μ pzHat (p (Fin.last k)).2)

private noncomputable def zoegPrefixZHat {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (f : ℕ → SFun n m) (h1 h2 : ℕ → ℝ) (μ : ℝ)
    (t : ℕ → ℕ) (z0 : ZSp n m) (k : ℕ) (q : PreDom m t k) : ZSp n m :=
  let zk := zoegPrefixZ Y hne hcomp hconv f h1 h2 μ t z0 k q.1
  zStep Y hne hcomp hconv (h1 k) zk (zoegOracle (f k) μ zk q.2)

private lemma measurable_zStep {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Set (Vec m))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (η : ℝ) {z g : Ω → ZSp n m}
    (hmz : Measurable z) (hmg : Measurable g) :
    Measurable (fun ω ↦ zStep Y hne hcomp hconv η (z ω) (g ω)) := by
  simp_rw [zStep, Optimization.stochasticVIStep_def]
  exact (continuous_hilbertProjection _ _ _ _).measurable.comp (hmz.sub (hmg.const_smul η))

private lemma measurable_zoegPrefixZ {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) {f : ℕ → SFun n m}
    (hcont : ∀ k S, Continuous (fun y ↦ f k S y)) (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : ZSp n m) (k : ℕ) : Measurable (zoegPrefixZ Y hne hcomp hconv f h1 h2 μ t z0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hpre := ih.comp (show Measurable (fun (p : StepS m t (k + 1)) (i : Fin k) ↦ p i.castSucc)
      from measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have hlast : Measurable (fun p : StepS m t (k + 1) ↦ p (Fin.last k)) := measurable_pi_apply _
    have hm_o := measurable_zoegOracle_uncurry (t := t k) (hcont k) μ
    exact measurable_zStep Y hne hcomp hconv (h2 k) hpre (hm_o.comp
      ((measurable_zStep Y hne hcomp hconv (h1 k) hpre (hm_o.comp (hpre.prodMk hlast.fst))).prodMk
        hlast.snd))

private lemma measurable_zoegPrefixZHat {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) {f : ℕ → SFun n m}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y)) (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : ZSp n m) (k : ℕ) : Measurable (zoegPrefixZHat Y hne hcomp hconv f h1 h2 μ t z0 k) := by
  have hzk := (measurable_zoegPrefixZ Y hne hcomp hconv hcont h1 h2 μ t z0 k).comp
    (measurable_fst : Measurable (Prod.fst : PreDom m t k → _))
  unfold zoegPrefixZHat
  exact measurable_zStep Y hne hcomp hconv (h1 k) hzk
    ((measurable_zoegOracle_uncurry (t := t k) (hcont k) μ).comp (hzk.prodMk measurable_snd))

private lemma zoegOnlineStates_eq_prefix {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (f : ℕ → SFun n m) (h1 h2 : ℕ → ℝ) (μ : ℝ)
    (t : ℕ → ℕ) (z0 : ZSp n m) (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).1 =
        zoegPrefixZ Y hne hcomp hconv f h1 h2 μ t z0 k (fun i : Fin k ↦ ω i.val) ∧
      (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).2 =
        zoegPrefixZHat Y hne hcomp hconv f h1 h2 μ t z0 k (zoegPreMap m t k ω) := by
  induction k with
  | zero => exact ⟨by rw [zoegOnlineStates_zero_fst]; rfl, by rw [zoegOnlineStates_zero_snd]; rfl⟩
  | succ k ih =>
    have hfst : (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω (k + 1)).1 =
        zoegPrefixZ Y hne hcomp hconv f h1 h2 μ t z0 (k + 1) (fun i ↦ ω i.val) := by
      rw [zoegOnlineStates_succ_fst, ih.1, ih.2]; rfl
    exact ⟨hfst, by rw [zoegOnlineStates_succ_snd, hfst]; rfl⟩

/-- Prefix factorization of `(zoegOnlineStates ... ω k).2` through `zoegPreMap m t k`. -/
theorem zoegOnlineStates_snd_factors_through_zoegPreMap {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m))) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ k S, Continuous (fun y ↦ f k S y)) (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) × (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).2 =
        g (zoegPreMap m t k ω) :=
  ⟨zoegPrefixZHat Y hne hcomp hconv f h1 h2 μ t z0 k,
    measurable_zoegPrefixZHat Y hne hcomp hconv hcont h1 h2 μ t z0 k,
    fun ω ↦ (zoegOnlineStates_eq_prefix Y hne hcomp hconv f h1 h2 μ t z0 ω k).2⟩

/-- Measurability of `ω ↦ zoegOnlineStates ... ω k` on the infinite-product Gaussian space. -/
theorem measurable_zoegOnlineStates {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ k S, Continuous (fun y ↦ f k S y)) (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    Measurable (fun ω : ∀ j : ℕ, ZoegStepSample m (t j) ↦
      zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k) :=
  Measurable.prodMk
    (by simp_rw [fun ω ↦ (zoegOnlineStates_eq_prefix Y hne hcomp hconv f h1 h2 μ t z0 ω k).1]
        exact (measurable_zoegPrefixZ Y hne hcomp hconv hcont h1 h2 μ t z0 k).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val))
    (by simp_rw [fun ω ↦ (zoegOnlineStates_eq_prefix Y hne hcomp hconv f h1 h2 μ t z0 ω k).2]
        exact (measurable_zoegPrefixZHat Y hne hcomp hconv hcont h1 h2 μ t z0 k).comp
          (measurable_zoegPreMap m t k))

private lemma indepFun_prefix_step {m : ℕ} (t : ℕ → ℕ) (k : ℕ) :
    IndepFun (fun ω : ∀ j : ℕ, ZoegStepSample m (t j) ↦ fun i : Fin k ↦ ω i.val) (fun ω ↦ ω k)
      (zoegMeasure m t) := by
  rw [zoegMeasure_def]
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun j ↦ zoegStepMeasure m (t j))
    (S := Set.Iio k) (T := {k}) (Set.disjoint_singleton_right.2 Set.self_notMem_Iio)).comp
    (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (⟨i.val, i.isLt⟩ : Set.Iio k))
    (measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : ({k} : Set ℕ)))

private lemma zoegMeasure_map_prefix_pair (m : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    (zoegMeasure m t).map (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) =
      ((zoegMeasure m t).map (fun ω ↦ fun i : Fin k ↦ ω i.val)).prod
        ((gaussPi m (t k)).prod (gaussPi m (t k))) := by
  have hm_pre : Measurable (fun ω : ∀ j, ZoegStepSample m (t j) ↦ fun i : Fin k ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [(indepFun_prefix_step t k).map_prod_eq_prod_map_map hm_pre.aemeasurable
    (measurable_pi_apply k).aemeasurable]
  congr 1; rw [zoegMeasure_def, Measure.infinitePi_map_eval, zoegStepMeasure_def]

private lemma zoegMeasure_map_prefix_fst_prod (m : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    (zoegMeasure m t).map (fun ω ↦ (fun i : Fin k ↦ ω i.val, (ω k).1)) =
      ((zoegMeasure m t).map (fun ω ↦ fun i : Fin k ↦ ω i.val)).prod (gaussPi m (t k)) := by
  have hm := (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k)
  rw [show (fun ω : ∀ j, ZoegStepSample m (t j) ↦ (fun i : Fin k ↦ ω i.val, (ω k).1)) =
      (Prod.map id Prod.fst) ∘ (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) from rfl,
    ← Measure.map_map (measurable_id.prodMap measurable_fst) hm, zoegMeasure_map_prefix_pair,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Joint product law of `zoegPreMap m t k` and `(ω k).2` under `zoegMeasure m t`. -/
theorem zoegMeasure_map_zoegPreMap_prod (m : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    (zoegMeasure m t).map (fun ω ↦ (zoegPreMap m t k ω, (ω k).2)) =
      ((zoegMeasure m t).map (zoegPreMap m t k)).prod
        (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  let e := (MeasurableEquiv.prodAssoc : PreDom m t k × (Fin (t k) → Vec m) ≃ᵐ _).symm
  have hm := (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k)
  rw [show (fun ω ↦ (zoegPreMap m t k ω, (ω k).2)) =
      e ∘ (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) from rfl,
    ← Measure.map_map e.measurable hm, zoegMeasure_map_prefix_pair,
    (measurePreserving_prodAssoc _ _ _).symm.map_eq, ← zoegMeasure_map_prefix_fst_prod]; rfl

/-- Conditional independence of `zoegPreMap m t k` and `(ω k).2` under `zoegMeasure m t`. -/
theorem indepFun_past_step (m : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    IndepFun (zoegPreMap m t k) (fun ω ↦ (ω k).2) (zoegMeasure m t) := by
  have hm1 := (measurable_zoegPreMap m t k).aemeasurable (μ := zoegMeasure m t)
  have hm2 := (measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k).snd.aemeasurable
    (μ := zoegMeasure m t)
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1 hm2, zoegMeasure_map_zoegPreMap_prod]; congr 1
  rw [show (zoegMeasure m t).map (fun ω ↦ (ω k).2) = ((zoegMeasure m t).map (fun ω ↦ ω k)).map
      Prod.snd by rw [Measure.map_map measurable_snd (measurable_pi_apply k)]; rfl,
    zoegMeasure_def, Measure.infinitePi_map_eval, zoegStepMeasure_def, Measure.map_snd_prod,
    measure_univ, one_smul]

private lemma integrable_inner_zoegSmoothField {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Set (Vec m)} {f : SFun n m} {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ ProdZ (n := n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {μ : ℝ} (hμ : 0 < μ) {zHat v : Ω → ZSp n m} (hm_zHat : Measurable zHat) (hm_v : Measurable v)
    (hzHat_mem : ∀ ω, zHat ω ∈ ProdZ (n := n) Y) {C : ℝ} (hv_bd : ∀ ω, ‖v ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪zoegSmoothField f μ (zHat ω), v ω⟫_ℝ) P :=
  integrable_bounded_of_measurable (C := Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) * C)
    (continuous_inner.measurable.comp (((measurable_zoegSmoothField hlip hμ).comp hm_zHat).prodMk
      hm_v)) fun ω ↦ by
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (norm_zoegSmoothField_le hlip μ (hzHat_mem ω).1 (hgreedy _ (hzHat_mem ω)))
      (hv_bd ω) (norm_nonneg _) (Real.sqrt_nonneg _))

private lemma norm_sub_zStep_le {n m : ℕ} {Y : Set (Vec m)} (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) {η : ℝ} (hη : 0 ≤ η) {z : ZSp n m}
    (hz : z ∈ ProdZ (n := n) Y) (g : ZSp n m) :
    ‖z - zStep Y hne hcomp hconv η z g‖ ≤ η * ‖g‖ := by
  have hl := (lipschitzWith_one_hilbertProjection (ProdZ (n := n) Y)
    (nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (convex_prodSetLp (convex_unitHypercube n) hconv)).dist_le_mul z (z - η • g)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hilbertProjection_eq_self _ _ _ hz,
    ← Optimization.stochasticVIStep_def] at hl
  change ‖z - zStep Y hne hcomp hconv η z g‖ ≤ _ at hl
  rwa [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη] at hl

/-- Unified one-step expected extragradient inequality for arbitrary time-varying `f`, step `k`,
and ANY bounded-domain random reference point `zRef` factoring measurably through
`zoegPreMap m t k`. -/
theorem one_step_expected_inner_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hbd : Bornology.IsBounded Y)
    {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y)) (k : ℕ) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (h1 h2 : ℕ → ℝ) (hh1 : 0 < h1 k) (hh2 : 0 < h2 k) {μ : ℝ} (hμ : 0 < μ) (t : ℕ → ℕ)
    (ht : 1 ≤ t k) {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zRef : (∀ j : ℕ, ZoegStepSample m (t j)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzRef_fac : ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) ×
        (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, zRef ω = g (zoegPreMap m t k ω))
    (hzRef_mem : ∀ ω, zRef ω ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m t
    let z := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).1
    let zHat := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).2
    2 * h2 k * ∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), zHat ω k - zRef ω⟫_ℝ ∂P ≤
      (∫ ω, ‖z ω k - zRef ω‖ ^ 2 ∂P - ∫ ω, ‖z ω (k + 1) - zRef ω‖ ^ 2 ∂P) +
        2 * h2 k * (h2 k / 2 + h1 k) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) := by
  dsimp only; let P := zoegMeasure m t
  let z := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).1
  let zHat := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).2
  let zPre := zoegPrefixZ Y hne hcomp hconv f h1 h2 μ t z0 k
  let zHatPre := zoegPrefixZHat Y hne hcomp hconv f h1 h2 μ t z0 k
  obtain ⟨gRef, hgRef_meas, hgRef_eq⟩ := hzRef_fac
  have hm_st := measurable_zoegOnlineStates Y hne hcomp hconv hcont h1 h2 μ t z0
  have hm_preMap := measurable_zoegPreMap m t k
  have hm_zRef : Measurable zRef :=
    (show zRef = gRef ∘ zoegPreMap m t k from funext hgRef_eq) ▸ hgRef_meas.comp hm_preMap
  have hm_zPre := measurable_zoegPrefixZ Y hne hcomp hconv hcont h1 h2 μ t z0 k
  have hm_zHatPre := measurable_zoegPrefixZHat Y hne hcomp hconv hcont h1 h2 μ t z0 k
  have : IsProbabilityMeasure (P.map (zoegPreMap m t k)) :=
    (Measure.isProbabilityMeasure_map_iff hm_preMap.aemeasurable).mpr inferInstance
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm (n := n) hbd
  have hz_mem (j) (ω) := zoegOnlineStates_fst_mem Y hne hcomp hconv f h1 h2 μ t hz0 ω j
  have hzHat_mem (ω) := zoegOnlineStates_snd_mem Y hne hcomp hconv f h1 h2 μ t z0 ω k
  have hzPre_mem (p) : zPre p ∈ ProdZ (n := n) Y := by
    cases k <;> [exact hz0; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _]
  have hzH_mem (q) : zHatPre q ∈ ProdZ (n := n) Y := Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2; let S : ℝ := Real.sqrt Q
  have hS_sq : S * S = Q := Real.mul_self_sqrt (by positivity)
  have hbd2 : ∀ a ∈ ProdZ (n := n) Y, ∀ b ∈ ProdZ (n := n) Y, ‖a - b‖ ≤ 2 * R := fun _ ha _ hb ↦
    (norm_sub_le _ _).trans (by linarith [hR _ ha, hR _ hb])
  have hint_sq {v : (∀ j, ZoegStepSample m (t j)) → ZSp n m} (hm : Measurable v)
      (hb : ∀ ω, ‖v ω‖ ≤ 2 * R) : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P :=
    integrable_bounded_of_measurable (C := (2 * R) ^ 2) (hm.norm.pow_const 2) fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v ω‖)] using
        pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2
  have hint_rk : Integrable (fun ω ↦ ‖z ω k - zRef ω‖ ^ 2) P :=
    hint_sq ((hm_st k).fst.sub hm_zRef) fun ω ↦ hbd2 _ (hz_mem k ω) _ (hzRef_mem ω)
  have hint_rnext : Integrable (fun ω ↦ ‖z ω (k + 1) - zRef ω‖ ^ 2) P :=
    hint_sq ((hm_st (k + 1)).fst.sub hm_zRef) fun ω ↦ hbd2 _ (hz_mem (k + 1) ω) _ (hzRef_mem ω)
  have hint_in_hat : Integrable (fun ω ↦ ⟪zoegSmoothField (f k) μ (zHat ω k),
      zHat ω k - zRef ω⟫_ℝ) P := integrable_inner_zoegSmoothField hlip hgreedy hμ (hm_st k).snd
    ((hm_st k).snd.sub hm_zRef) hzHat_mem (C := 2 * R) fun ω ↦ hbd2 _ (hzHat_mem ω) _ (hzRef_mem ω)
  have hint_in_diff : Integrable (fun ω ↦ ⟪zoegSmoothField (f k) μ (zHat ω k),
      z ω k - zHat ω k⟫_ℝ) P := integrable_inner_zoegSmoothField hlip hgreedy hμ (hm_st k).snd
    ((hm_st k).fst.sub (hm_st k).snd) hzHat_mem (C := 2 * R) fun ω ↦
      hbd2 _ (hz_mem k ω) _ (hzHat_mem ω)
  have hgRef_ae : ∀ᵐ q ∂(P.map (zoegPreMap m t k)), gRef q ∈ ProdZ (n := n) Y :=
    (ae_map_iff hm_preMap.aemeasurable ((isClosed_prodSetLp
      (isClosed_unitHypercube n) hcomp.isClosed).measurableSet.preimage hgRef_meas)).mpr
      (Eventually.of_forall fun ω ↦ by rw [← hgRef_eq]; exact hzRef_mem ω)
  let hm_O := measurable_zoegOracle_uncurry (t := t k) (hcont k) μ
  let mk := measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k
  let hMp := integrable_sqrt_poly_pi (m := m) (tk := t k) (sq_nonneg L0)
    (by positivity : 0 ≤ (L0y : ℝ) ^ 2 * (t k : ℝ)⁻¹)
  let diff : PreDom m t k → ZSp n m := fun q ↦ zPre q.1 - gRef q
  have hm_diff : Measurable diff := (hm_zPre.comp measurable_fst).sub hgRef_meas
  obtain ⟨hint_G_in0, hcond_in0⟩ := integral_map_prod_eq hm_preMap mk.snd
    (zoegMeasure_map_zoegPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin (t k) → Vec m) ↦ ⟪zoegOracle (f k) μ (zHatPre q) u, diff q⟫_ℝ)
    (fun q ↦ ⟪zoegSmoothField (f k) μ (zHatPre q), diff q⟫_ℝ)
    (continuous_inner.measurable.comp ((hm_O.comp ((hm_zHatPre.comp measurable_fst).prodMk
      measurable_snd)).prodMk (hm_diff.comp measurable_fst)))
    (continuous_inner.measurable.comp
      (((measurable_zoegSmoothField hlip hμ).comp hm_zHatPre).prodMk hm_diff))
    (hMp.const_mul (2 * R)) (S * (2 * R))
    (hgRef_ae.mono fun q hq u ↦ (abs_real_inner_le_norm _ _).trans ((mul_le_mul
      (Real.le_sqrt_of_sq_le (norm_zoegOracle_sq_le_bound hlip hμ (hzH_mem q).1
        (hgreedy _ (hzH_mem q)) u)) (hbd2 _ (hzPre_mem q.1) _ hq) (norm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)))
    (hgRef_ae.mono fun q hq ↦ (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (norm_zoegSmoothField_le hlip μ (hzH_mem q).1 (hgreedy _ (hzH_mem q)))
      (hbd2 _ (hzPre_mem q.1) _ hq) (norm_nonneg _) (Real.sqrt_nonneg _)))
    (fun q ↦ by
      have hp := (innerSL ℝ (diff q)).integral_comp_comm
        (integrable_zoegOracle (t := t k) hlip hμ (hzH_mem q).1)
      simp only [innerSL_apply_apply] at hp
      rw [show (fun u ↦ ⟪zoegOracle (f k) μ (zHatPre q) u, diff q⟫_ℝ) = fun u ↦
        ⟪diff q, zoegOracle (f k) μ (zHatPre q) u⟫_ℝ from funext fun _ ↦ real_inner_comm _ _,
        hp, real_inner_comm, integral_zoegOracle_eq_zoegSmoothField hlip hμ ht (hzH_mem q).1])
  have hpre (ω) := zoegOnlineStates_eq_prefix Y hne hcomp hconv f h1 h2 μ t z0 ω k
  have heq1 : (fun ω ↦ ⟪zoegOracle (f k) μ (zHat ω k) (ω k).2, z ω k - zRef ω⟫_ℝ) = fun ω ↦
      ⟪zoegOracle (f k) μ (zHatPre (zoegPreMap m t k ω)) (ω k).2, diff (zoegPreMap m t k ω)⟫_ℝ :=
    funext fun ω ↦ by dsimp only [z, zHat, diff]; rw [(hpre ω).1, (hpre ω).2, hgRef_eq]; rfl
  have heq2 : (fun ω ↦ ⟪zoegSmoothField (f k) μ (zHat ω k), z ω k - zRef ω⟫_ℝ) = fun ω ↦
      ⟪zoegSmoothField (f k) μ (zHatPre (zoegPreMap m t k ω)), diff (zoegPreMap m t k ω)⟫_ℝ :=
    funext fun ω ↦ by dsimp only [z, zHat, diff]; rw [(hpre ω).1, (hpre ω).2, hgRef_eq]; rfl
  have hu4 (i : Fin (t k)) :=
    (integrable_integral_eval_pi (t := t k) (integrable_pow_norm_stdGaussian (E := Vec m) 4) i).1
  obtain ⟨hint_sq0, hcond_sq0⟩ := integral_map_prod_le hm_preMap mk.snd
    (zoegMeasure_map_zoegPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin (t k) → Vec m) ↦ ‖zoegOracle (f k) μ (zHatPre q) u‖ ^ 2)
    ((hm_O.comp ((hm_zHatPre.comp measurable_fst).prodMk measurable_snd)).norm.pow_const 2)
    ((integrable_const (L0 ^ 2)).add ((integrable_finsetSum Finset.univ fun i _ ↦
      hu4 i).const_mul ((L0y : ℝ) ^ 2 * (t k : ℝ)⁻¹))) Q
    (fun q u ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (norm_zoegOracle_sq_le_bound hlip hμ
      (hzH_mem q).1 (hgreedy _ (hzH_mem q)) u))
    (fun q ↦ integral_norm_zoegOracle_sq_le hlip hμ ht (hzH_mem q).1 (hgreedy _ (hzH_mem q)))
  have hsq_eq : (fun ω ↦ ‖zoegOracle (f k) μ (zHat ω k) (ω k).2‖ ^ 2) = fun ω ↦
      ‖zoegOracle (f k) μ (zHatPre (zoegPreMap m t k ω)) (ω k).2‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [zHat]; rw [(hpre ω).2]
  have hm_pre0 : Measurable (fun ω : ∀ j, ZoegStepSample m (t j) ↦ fun i : Fin k ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have : IsProbabilityMeasure (P.map (fun ω ↦ fun i : Fin k ↦ ω i.val)) :=
    (Measure.isProbabilityMeasure_map_iff hm_pre0.aemeasurable).mpr inferInstance
  obtain ⟨hint_Gk0, hE_Gk0⟩ := integral_map_prod_le hm_pre0 mk.fst
    (zoegMeasure_map_prefix_fst_prod m t k)
    (fun (p : StepS m t k) (u : Fin (t k) → Vec m) ↦ ‖zoegOracle (f k) μ (zPre p) u‖)
    (hm_O.comp ((hm_zPre.comp measurable_fst).prodMk measurable_snd)).norm hMp S
    (fun p u ↦ (abs_of_nonneg (norm_nonneg _)).trans_le (Real.le_sqrt_of_sq_le
      (norm_zoegOracle_sq_le_bound hlip hμ (hzPre_mem p).1 (hgreedy _ (hzPre_mem p)) u)))
    (fun p ↦ integral_norm_zoegOracle_le hlip hμ ht (hzPre_mem p).1 (hgreedy _ (hzPre_mem p)))
  have hGk_eq : (fun ω ↦ ‖zoegOracle (f k) μ (z ω k) (ω k).1‖) = fun ω ↦
      ‖zoegOracle (f k) μ (zPre fun i : Fin k ↦ ω i.val) (ω k).1‖ :=
    funext fun ω ↦ by dsimp only [z]; rw [(hpre ω).1]
  have herr : (-∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), z ω k - zHat ω k⟫_ℝ ∂P) ≤ h1 k * Q := by
    have hpt : ∀ ω, -⟪zoegSmoothField (f k) μ (zHat ω k), z ω k - zHat ω k⟫_ℝ ≤
        (S * h1 k) * ‖zoegOracle (f k) μ (z ω k) (ω k).1‖ := fun ω ↦ by
      have hzH_eq : zHat ω k = zStep Y hne hcomp hconv (h1 k) (z ω k)
          (zoegOracle (f k) μ (z ω k) (ω k).1) := by
        dsimp only [z, zHat]; cases k
        · rw [zoegOnlineStates_zero_fst, zoegOnlineStates_zero_snd]
        · rw [zoegOnlineStates_succ_snd]
      exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans ((mul_le_mul
        (norm_zoegSmoothField_le hlip μ (hzHat_mem ω).1 (hgreedy _ (hzHat_mem ω)))
        (hzH_eq ▸ norm_sub_zStep_le hne hcomp hconv hh1.le (hz_mem k ω)
          (zoegOracle (f k) μ (z ω k) (ω k).1)) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (by ring))
    rw [← integral_neg]; refine (integral_mono hint_in_diff.neg ((hGk_eq ▸ hint_Gk0).const_mul _)
      hpt).trans ?_
    rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left (hGk_eq ▸ hE_Gk0)
      (mul_nonneg (Real.sqrt_nonneg _) hh1.le)).trans_eq
      (by rw [show (S * h1 k) * S = h1 k * (S * S) by ring, hS_sq])
  have hint_t2 := (heq1 ▸ hint_G_in0).const_mul (2 * h2 k)
  have hint_t3 := (hsq_eq ▸ hint_sq0).const_mul ((h2 k) ^ 2)
  have hint_12 : Integrable (fun ω ↦ ‖z ω k - zRef ω‖ ^ 2 -
      2 * h2 k * ⟪zoegOracle (f k) μ (zHat ω k) (ω k).2, z ω k - zRef ω⟫_ℝ) P := hint_rk.sub hint_t2
  have hE_proj := integral_mono hint_rnext (hint_12.add hint_t3) fun ω ↦ by
    dsimp only [Pi.add_apply, z]; rw [zoegOnlineStates_succ_fst]
    exact Optimization.norm_stochasticVIStep_sub_sq_le _ _ _ (hzRef_mem ω) (h2 k)
      (z ω k) (zoegOracle (f k) μ (zHat ω k) (ω k).2)
  dsimp only [Pi.add_apply] at hE_proj
  rw [integral_add hint_12 hint_t3, integral_sub hint_rk hint_t2, integral_const_mul,
    integral_const_mul, show ∫ ω, ⟪zoegOracle (f k) μ (zHat ω k) (ω k).2, z ω k - zRef ω⟫_ℝ ∂P =
      ∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), z ω k - zRef ω⟫_ℝ ∂P by
      rw [heq1, heq2]; exact hcond_in0,
    show ∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), z ω k - zRef ω⟫_ℝ ∂P =
      ∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), zHat ω k - zRef ω⟫_ℝ ∂P +
      ∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), z ω k - zHat ω k⟫_ℝ ∂P by
      rw [← integral_add hint_in_hat hint_in_diff]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [← inner_add_right]; congr 1; abel)] at hE_proj
  linarith [mul_le_mul_of_nonneg_left (hsq_eq ▸ hcond_sq0) (sq_nonneg (h2 k)),
    mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * h2 k)]

/-- One-step expected Lovász saddle-gap bound for arbitrary `f k` and adapted `zRef`. -/
theorem one_step_expected_lovaszGap_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hbd : Bornology.IsBounded Y)
    {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y)) (k : ℕ) (hf : IsSubmodularConcave (f k))
    {L0y : ℝ≥0} {L0 : ℝ} (hlip : IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (h1 h2 : ℕ → ℝ) (hh1 : 0 < h1 k) (hh2 : 0 < h2 k) {μ : ℝ} (hμ : 0 < μ) (t : ℕ → ℕ)
    (ht : 1 ≤ t k) {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zRef : (∀ j : ℕ, ZoegStepSample m (t j)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzRef_fac : ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) ×
        (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, zRef ω = g (zoegPreMap m t k ω))
    (hzRef_mem : ∀ ω, zRef ω ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m t
    let z := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).1
    let zHat := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).2
    2 * h2 k * ∫ ω, (lovaszKernel (f k) (zHat ω k).fst (zRef ω).snd -
        lovaszKernel (f k) (zRef ω).fst (zHat ω k).snd) ∂P ≤
      (∫ ω, ‖z ω k - zRef ω‖ ^ 2 ∂P - ∫ ω, ‖z ω (k + 1) - zRef ω‖ ^ 2 ∂P) +
        2 * h2 k * ((h2 k / 2 + h1 k) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
          μ * (L0y : ℝ) * Real.sqrt m) := by
  dsimp only; let P := zoegMeasure m t
  let zHat := fun ω j ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω j).2
  have hinner := one_step_expected_inner_le hne hcomp hconv hbd hcont k hlip hgreedy
    h1 h2 hh1 hh2 hμ t ht hz0 hzRef_fac hzRef_mem
  obtain ⟨gRef, hgRef_meas, hgRef_eq⟩ := hzRef_fac
  have hm_zRef : Measurable zRef :=
    (show zRef = gRef ∘ zoegPreMap m t k from funext hgRef_eq) ▸
      hgRef_meas.comp (measurable_zoegPreMap m t k)
  have hm_zHat := (measurable_zoegOnlineStates Y hne hcomp hconv hcont h1 h2 μ t z0 k).snd
  have hzHat_mem (ω) := zoegOnlineStates_snd_mem Y hne hcomp hconv f h1 h2 μ t z0 ω k
  have hlov_cont := continuous_lovaszKernel (hcont k)
  obtain ⟨M, hM⟩ := ((isCompact_unitHypercube n).prod
    hbd.isCompact_closure).exists_bound_of_continuousOn hlov_cont.continuousOn
  have hm_fst : Measurable (fun z : ZSp n m ↦ z.fst) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hm_snd : Measurable (fun z : ZSp n m ↦ z.snd) :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hint_gap : Integrable (fun ω ↦ lovaszKernel (f k) (zHat ω k).fst (zRef ω).snd -
      lovaszKernel (f k) (zRef ω).fst (zHat ω k).snd) P :=
    integrable_bounded_of_measurable (C := M + M)
      ((hlov_cont.measurable.comp ((hm_fst.comp hm_zHat).prodMk (hm_snd.comp hm_zRef))).sub
        (hlov_cont.measurable.comp ((hm_fst.comp hm_zRef).prodMk (hm_snd.comp hm_zHat)))) fun ω ↦ by
      rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · simpa [Real.norm_eq_abs] using hM ((zHat ω k).fst, (zRef ω).snd)
          ⟨(hzHat_mem ω).1, subset_closure (hzRef_mem ω).2⟩
      · simpa [Real.norm_eq_abs] using hM ((zRef ω).fst, (zHat ω k).snd)
          ⟨(hzRef_mem ω).1, subset_closure (hzHat_mem ω).2⟩
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm (n := n) hbd
  have hint_in := integrable_inner_zoegSmoothField hlip hgreedy hμ (P := P)
    (zHat := fun ω ↦ zHat ω k) (v := fun ω ↦ zHat ω k - zRef ω) hm_zHat (hm_zHat.sub hm_zRef)
    hzHat_mem (C := 2 * R) fun ω ↦
      (norm_sub_le _ _).trans (by linarith [hR _ (hzHat_mem ω), hR _ (hzRef_mem ω)])
  have hE_gap : ∫ ω, (lovaszKernel (f k) (zHat ω k).fst (zRef ω).snd -
      lovaszKernel (f k) (zRef ω).fst (zHat ω k).snd) ∂P ≤
      (∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), zHat ω k - zRef ω⟫_ℝ ∂P) +
        μ * (L0y : ℝ) * Real.sqrt m := by
    have hle := integral_mono hint_gap (hint_in.add (integrable_const _)) fun ω ↦
      lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ (hzHat_mem ω).1 (zRef ω)
    change _ ≤ ∫ ω, ⟪zoegSmoothField (f k) μ (zHat ω k), zHat ω k - zRef ω⟫_ℝ +
      μ * (L0y : ℝ) * Real.sqrt m ∂P at hle
    rwa [integral_add hint_in (integrable_const _), integral_const, probReal_univ, one_smul] at hle
  linarith [mul_le_mul_of_nonneg_left hE_gap (by positivity : 0 ≤ 2 * h2 k)]

/-! ### 3. Offline ZO-EG Convergence Theorem -/

private noncomputable abbrev offState {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (f : SFun n m) (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : ZSp n m) :=
  zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0

/-- Every discrete saddle point `(S*, y*)` lifts to `(indicatorLp S*, y*)`. -/
theorem isSaddlePointOn_indicatorLp_of_isDiscreteSaddlePoint {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {SStar : Finset (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hs : IsDiscreteSaddlePoint Y f SStar yStar) :
    IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) (indicatorLp SStar) yStar := by
  rw [isDiscreteSaddlePoint_iff] at hs; intro x hx y hy
  have hy_le : lovaszKernel f (indicatorLp SStar) y ≤ lovaszKernel f (indicatorLp SStar) yStar := by
    simp only [lovaszKernel_indicator]; exact (hs.2 SStar y hy).1
  have hmin : IsMinOn (fun S ↦ f S yStar) Set.univ SStar := fun S _ ↦ (hs.2 S y hy).2
  exact hy_le.trans (by
    rw [lovaszKernel_indicator, lovaszKernel_def]; exact map_le_setFnLovasz_of_isMinOn hmin hx)

/-- `tauDualityGap Y f (levelSet z.fst) z.snd = lovaszDualityGap Y f z` on `unitHypercube n`. -/
theorem tauDualityGap_levelSet_eq_lovaszDualityGap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) :
    tauDualityGap Y f (levelSet z.fst) z.snd = lovaszDualityGap Y f z := by
  rw [tauDualityGap_def, lovaszDualityGap_def,
    sSup_lovaszKernel_eq_sSup_intervalIntegral f hz Y, discretePhiUnder_eq_sInf_lovaszKernel]

/-- Convenience bridge from `L_0 = min {L_{0x}, 4M}`. -/
theorem norm_canonicalGreedySubgrad_le_min_of_lovaszKernel {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f) {L0x : ℝ≥0} {M : ℝ}
    (hlip_x : ∀ y ∈ Y, LipschitzOnWith L0x (fun x ↦ lovaszKernel f x y) (unitHypercube n))
    (hM : ∀ x ∈ unitHypercube n, ∀ y ∈ Y, |lovaszKernel f x y| ≤ M)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ min (L0x : ℝ) (4 * M) := by
  rw [mem_prodSetLp_iff] at hz
  exact norm_canonicalGreedySubgrad_le_min ((isSubmodularConcave_iff.mp hf).1 z.snd)
    (by simpa only [lovaszKernel_def] using hlip_x z.snd hz.2)
    (fun x hx ↦ by rw [← lovaszKernel_def]; exact hM x hx z.snd hz.2) z.fst

/-- Pointwise weak expected-iterate gap for offline `ZO-EG`. -/
theorem th_off_weakDualityGap_pointwise {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) (N : ℕ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1)
      (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2
    ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd -
      lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤ ‖z0 - z‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) +
        (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
        μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only; let P := zoegMeasure m (fun _ ↦ t)
  let traj := offState Y hne hcomp hconv f h1 h2 μ t z0
  let C : ℝ := (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
    μ * (L0y : ℝ) * Real.sqrt m
  have hstep (k : ℕ) := one_step_expected_lovaszGap_le hne hcomp hconv hY_comp.isBounded
    (fun _ S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) k hf hlip hgreedy (fun _ ↦ h1)
    (fun _ ↦ h2) hh1 hh2 hμ (fun _ ↦ t) ht hz0 ⟨fun _ ↦ z, measurable_const, fun _ ↦ rfl⟩
    (fun _ ↦ hz)
  have hsum : 2 * h2 * ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (traj ω k).2.fst z.snd -
      lovaszKernel f z.fst (traj ω k).2.snd) ∂P ≤ ‖z0 - z‖ ^ 2 + (N + 1 : ℝ) * (2 * h2 * C) := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖(traj ω k).1 - z‖ ^ 2 ∂P)
      (N + 1), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0 : ∫ ω, ‖(traj ω 0).1 - z‖ ^ 2 ∂P = ‖z0 - z‖ ^ 2 := by
      simp_rw [traj, offState, zoegOnlineStates_zero_fst, integral_const, probReal_univ, one_smul]
    have hnn : 0 ≤ ∫ ω, ‖(traj ω (N + 1)).1 - z‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C]; push_cast; linarith
  have hne0 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2 * h2 * (N + 1 : ℝ))
  rw [show (2 * h2 * ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (traj ω k).2.fst z.snd -
      lovaszKernel f z.fst (traj ω k).2.snd) ∂P) / (2 * h2 * (N + 1 : ℝ)) = ((N + 1 : ℝ)⁻¹) *
      ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (traj ω k).2.fst z.snd - lovaszKernel f
        z.fst (traj ω k).2.snd) ∂P by field_simp [hh2.ne', hne0],
    show (‖z0 - z‖ ^ 2 + (N + 1 : ℝ) * (2 * h2 * C)) / (2 * h2 * (N + 1 : ℝ)) =
      ‖z0 - z‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) + C by field_simp [hh2.ne', hne0]] at hdiv
  simpa only [C, add_assoc] using hdiv

/-- Theorem `th:off`: expected restricted Lovász gap for offline `ZO-EG`. -/
theorem th_off_restrictedGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {z0 zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hzStar : zStar ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hsaddle : IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) zStar.fst zStar.snd) (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1)
      (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, lovaszRestrictedGap f zStar (zHat k ω) ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          ∫ ω, lovaszRestrictedGap f zStar (zHat k ω) ∂P ≤
        ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) + (h2 / 2 + h1) *
          (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) + μ * (L0y : ℝ) * Real.sqrt m := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ ?_), ?_⟩
  · have hzH := zoegOnlineStates_snd_mem Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2) μ
      (fun _ ↦ t) z0 ω k
    rw [lovaszRestrictedGap_def]; exact sub_nonneg.mpr (hsaddle _ hzH.1 _ hzH.2)
  · simpa only [← lovaszRestrictedGap_def] using th_off_weakDualityGap_pointwise hne hcomp hconv
      hY_comp hf hlip hgreedy hh1 hh2 hμ ht hz0 N hzStar

/-- Uniform weak expected-iterate gap for offline `ZO-EG`. -/
theorem th_off_weakDualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1)
      (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2
    ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd - lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤
      barR0 ^ 2 / (2 * h2 * (N + 1 : ℝ)) + (h2 / 2 + h1) *
        (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) + μ * (L0y : ℝ) * Real.sqrt m := fun z hz ↦ by
  have hpt := th_off_weakDualityGap_pointwise hne hcomp hconv hY_comp hf hlip hgreedy
    hh1 hh2 hμ ht hz0 N hz
  linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbarR0 z hz) 2)
    (by positivity : 0 ≤ 2 * h2 * (N + 1 : ℝ))]

private lemma measurable_integrable_ergodicAvg_zHat {n m : ℕ} {Y : Set (Vec m)} (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y) {f : SFun n m}
    (hcont : ∀ S, Continuous (fun y ↦ f S y)) (h1 h2 μ : ℝ) (t : ℕ) (z0 : ZSp n m) (N : ℕ) :
    let zErg := fun ω ↦ ergodicAvg (fun k ↦ (offState Y hne hcomp hconv f h1 h2 μ t z0 ω k).2)
      (N + 1)
    Measurable zErg ∧ Integrable zErg (zoegMeasure m (fun _ ↦ t)) := by
  have hm : Measurable (fun ω ↦ ergodicAvg (fun k ↦ (offState Y hne hcomp hconv f h1 h2 μ t z0
      ω k).2) (N + 1)) := by
    simp_rw [Optimization.ergodicAvg_def]
    exact (Finset.measurable_sum _ fun k _ ↦ (measurable_zoegOnlineStates Y hne hcomp hconv
      (fun _ ↦ hcont) (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k).snd).const_smul
      (((N + 1 : ℕ) : ℝ)⁻¹)
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm (n := n) hY_comp.isBounded
  refine ⟨hm, integrable_bounded_of_measurable (C := R) hm fun ω ↦ hR _
    (Optimization.ergodicAvg_mem_convex (convex_prodSetLp (convex_unitHypercube n) hconv)
      (Nat.succ_le_succ (Nat.zero_le N)) fun k _ ↦ zoegOnlineStates_snd_mem Y hne hcomp hconv
        (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k)⟩

/-- Feasibility of the expected ergodic-average iterate:
`E[ergodicAvg zHat (N + 1)] ∈ unitHypercube n × Y`. -/
theorem th_off_ergodicAvg_mem {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S, Continuous (fun y ↦ f S y)) (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    (∫ ω, Optimization.ergodicAvg (fun k ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f)
      (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2) (N + 1)
      ∂zoegMeasure m (fun _ ↦ t)) ∈ Optimization.prodSetLp (unitHypercube n) Y :=
  (convex_prodSetLp (convex_unitHypercube n) hconv).integral_mem
    (isClosed_prodSetLp (isClosed_unitHypercube n) hY_comp.isClosed)
    (Eventually.of_forall fun ω ↦ Optimization.ergodicAvg_mem_convex
      (convex_prodSetLp (convex_unitHypercube n) hconv) (Nat.succ_le_succ (Nat.zero_le N))
      fun k _ ↦ zoegOnlineStates_snd_mem Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2)
        μ (fun _ ↦ t) z0 ω k)
    (measurable_integrable_ergodicAvg_zHat hne hcomp hconv hY_comp hcont h1 h2 μ t z0 N).2

private lemma offState_eq_nemirovskiTraj {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (f : SFun n m) (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : ZSp n m) (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    offState Y hne hcomp hconv f h1 h2 μ t z0 ω k =
      nemirovskiTraj Y hne hcomp hconv (zoegOracle f μ) (zoegOracle f μ) h1 h2 z0 ω k := by
  induction k with
  | zero =>
    exact Prod.ext (by rw [offState, zoegOnlineStates_zero_fst, nemirovskiTraj_zero_fst])
      (by rw [offState, zoegOnlineStates_zero_snd, nemirovskiTraj_zero_snd])
  | succ k ih =>
    have h1' : (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2) μ
        (fun _ ↦ t) z0 ω (k + 1)).1 =
        (nemirovskiTraj Y hne hcomp hconv (zoegOracle f μ) (zoegOracle f μ)
          h1 h2 z0 ω (k + 1)).1 := by
      rw [zoegOnlineStates_succ_fst, nemirovskiTraj_succ_fst,
        congrArg Prod.fst ih, congrArg Prod.snd ih]
    exact Prod.ext h1' (by rw [offState, zoegOnlineStates_succ_snd, nemirovskiTraj_succ_snd, h1'])

private lemma integrable_zoegOracle_sq_majorant {m t : ℕ} (L0 : ℝ) (L0y : ℝ≥0) :
    Integrable (fun u : Fin t → Vec m ↦
      L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4) (gaussPi m t) := by
  have hu4 (i : Fin t) :=
    (integrable_integral_eval_pi (t := t) (integrable_pow_norm_stdGaussian (E := Vec m) 4) i).1
  exact (integrable_const (L0 ^ 2)).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ hu4 i).const_mul ((L0y : ℝ) ^ 2 * (t : ℝ)⁻¹))

/-- Theorem `th:off`: expected ergodic-average Lovász duality gap via
Nemirovski's auxiliary sequence (`mm_subm_conc.tex:573-580`, `arXiv:2601.21243v5`). -/
theorem th_off_ergodicAvg_dualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ (zoegOnlineStates Y hne hcomp hconv
      (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2) (N + 1)
    0 ≤ ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ barR0 ^ 2 / (h2 * ((N : ℝ) + 1)) +
        (h2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
        μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only
  have hcont : ∀ S, Continuous (fun y ↦ f S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous
  have hm_G := measurable_zoegOracle_uncurry (t := t) hcont μ
  have hmF := measurable_zoegSmoothField hlip hμ
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  have hM_int := integrable_zoegOracle_sq_majorant (m := m) (t := t) L0 L0y
  have hM_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m,
      ‖zoegOracle f μ z u‖ ^ 2 ≤ L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4 :=
    fun z hz u ↦ norm_zoegOracle_sq_le_bound hlip hμ hz.1 (hgreedy z hz) u
  have hG_sq : ∀ z ∈ ProdZ (n := n) Y,
      ∫ u : Fin t → Vec m, ‖zoegOracle f μ z u‖ ^ 2 ∂(gaussPi m t) ≤ Q :=
    fun z hz ↦ integral_norm_zoegOracle_sq_le hlip hμ ht hz.1 (hgreedy z hz)
  have hres := nemirovski_ergodicAvg_dualityGap_le hne hcomp hconv hY_comp hf hcont hm_G hm_G hmF
    (Real.sqrt_nonneg Q) (by positivity : 0 ≤ Q)
    (fun z hz ↦ norm_zoegSmoothField_le hlip μ hz.1 (hgreedy z hz))
    (fun z hz ↦ integral_zoegOracle_eq_zoegSmoothField hlip hμ ht hz.1)
    hM_int hM_pt hG_sq hM_int hM_pt hG_sq
    (fun z hz w _ ↦ lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ hz.1 w)
    hh1 hh2 hz0 hbarR0 N
  have hzAv (ω : ℕ → ZoegStepSample m t) :
      ergodicAvg (fun k ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1)
        (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2) (N + 1) =
      ergodicAvg (fun k ↦ (nemirovskiTraj Y hne hcomp hconv (zoegOracle f μ) (zoegOracle f μ)
        h1 h2 z0 ω k).2) (N + 1) :=
    congrArg (fun seq ↦ ergodicAvg seq (N + 1)) (funext fun k ↦ congrArg Prod.snd
      (offState_eq_nemirovskiTraj Y hne hcomp hconv f h1 h2 μ t z0 ω k))
  simp_rw [hzAv]
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- Theorem `th:off`: expected ergodic-average `ε`-saddle guarantee
(`mm_subm_conc.tex:580-594`, `arXiv:2601.21243v5`), with positivity guards `0 < m`, `0 < L0y`,
`0 < barR0`. -/
theorem th_off_ergodicAvg_eps_saddle {n m : ℕ} (hm : 0 < m)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hL0y : (0 : ℝ) < L0y) (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) {t : ℕ} (ht : 1 ≤ t)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {barR0 : ℝ}
    (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (hbarR0_pos : 0 < barR0) {ε μ h1 h2 : ℝ} (hε : 0 < ε) (N : ℕ) (hμ_pos : 0 < μ)
    (hμ_le : μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m)) (hh1_pos : 0 < h1)
    (hh1_le : h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hh2_eq : h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hN : Nat.ceil (4 * (2 * barR0 + 1) ^ 2 *
      (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) / ε ^ 2 - 1) ≤ N) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ (zoegOnlineStates Y hne hcomp hconv
      (fun _ ↦ f) (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ Optimization.prodSetLp (unitHypercube n) Y) ∧
      (∫ ω, zAv ω ∂P) ∈ Optimization.prodSetLp (unitHypercube n) Y ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ ε ∧
      ∫ ω, tauDualityGap Y f (levelSet (zAv ω).fst) (zAv ω).snd ∂P ≤ ε := by
  dsimp only
  have hcont : ∀ S, Continuous (fun y ↦ f S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous
  have hm_G := measurable_zoegOracle_uncurry (t := t) hcont μ
  have hmF := measurable_zoegSmoothField hlip hμ_pos
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hM_int := integrable_zoegOracle_sq_majorant (m := m) (t := t) L0 L0y
  have hM_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m,
      ‖zoegOracle f μ z u‖ ^ 2 ≤ L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4 :=
    fun z hz u ↦ norm_zoegOracle_sq_le_bound hlip hμ_pos hz.1 (hgreedy z hz) u
  have hG_sq : ∀ z ∈ ProdZ (n := n) Y,
      ∫ u : Fin t → Vec m, ‖zoegOracle f μ z u‖ ^ 2 ∂(gaussPi m t) ≤ Q :=
    fun z hz ↦ integral_norm_zoegOracle_sq_le hlip hμ_pos ht hz.1 (hgreedy z hz)
  have hres := nemirovski_ergodicAvg_eps_saddle hm hne hcomp hconv hY_comp hf hcont hm_G hm_G hmF
    (Real.sqrt_nonneg Q) hQ_pos
    (fun z hz ↦ norm_zoegSmoothField_le hlip μ hz.1 (hgreedy z hz))
    (fun z hz ↦ integral_zoegOracle_eq_zoegSmoothField hlip hμ_pos ht hz.1)
    hM_int hM_pt hG_sq hM_int hM_pt hG_sq hL0y hε hμ_pos hμ_le
    (fun z hz w _ ↦ lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ_pos hz.1 w)
    hh1_pos hz0 hbarR0 hbarR0_pos N hh1_le hh2_eq hN
  have hzAv (ω : ℕ → ZoegStepSample m t) :
      ergodicAvg (fun k ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f) (fun _ ↦ h1)
        (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2) (N + 1) =
      ergodicAvg (fun k ↦ (nemirovskiTraj Y hne hcomp hconv (zoegOracle f μ) (zoegOracle f μ)
        h1 h2 z0 ω k).2) (N + 1) :=
    congrArg (fun seq ↦ ergodicAvg seq (N + 1)) (funext fun k ↦ congrArg Prod.snd
      (offState_eq_nemirovskiTraj Y hne hcomp hconv f h1 h2 μ t z0 ω k))
  simp_rw [hzAv]
  exact hres

/-! ### 4. Appendix C.1 Oracle Remarks -/

/-- Backward-difference Gaussian gradient estimator (`\label{app:rem}`,
`mm_subm_conc.tex:1308`). -/
noncomputable def gaussianBackwardEst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (μ : ℝ) (y u : E) : E := μ⁻¹ • (g y - g (y - μ • u)) • u

theorem gaussianBackwardEst_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (μ : ℝ) (y u : E) :
    gaussianBackwardEst g μ y u = μ⁻¹ • (g y - g (y - μ • u)) • u := (rfl)

theorem gaussianBackwardEst_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (μ : ℝ) (y u : E) :
    gaussianBackwardEst g μ y u = μ⁻¹ • (g y - g (y - μ • u)) • u := (rfl)

/-- Evaluating `gaussianBackwardEst` at `-u` coincides with `gaussianOnePointEst` at `u`. -/
theorem gaussianBackwardEst_neg_dir {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → ℝ) (μ : ℝ) (y u : E) :
    gaussianBackwardEst g μ y (-u) = NonsmoothOptimization.gaussianOnePointEst g μ y u := by
  simp only [gaussianBackwardEst_apply, NonsmoothOptimization.gaussianOnePointEst_apply,
    smul_neg, sub_neg_eq_add]; rw [← smul_neg, ← neg_smul, neg_sub]

private lemma integral_neg_stdGaussian {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) :
    ∫ u : E, φ (-u) ∂stdGaussian E = ∫ u : E, φ u ∂stdGaussian E := by
  let e : E ≃ᵐ E := (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.toMeasurableEquiv
  conv_rhs => rw [← stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))]
  change _ = ∫ u : E, φ u ∂((stdGaussian E).map e)
  rw [integral_map_equiv e φ]; rfl

/-- Unbiasedness of the backward-difference Gaussian oracle. -/
theorem integral_gaussianBackwardEst_eq_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y : E) :
    ∫ u : E, gaussianBackwardEst g μ y u ∂stdGaussian E =
      gradient (NonsmoothOptimization.gaussianSmoothedFun μ g) y := by
  rw [← integral_neg_stdGaussian (gaussianBackwardEst g μ y)]
  simp_rw [gaussianBackwardEst_neg_dir,
    ← NonsmoothOptimization.gradient_gaussianSmoothedFun hg hμ y]

/-- Second-moment bound `(d^2 + 2d) L^2` and `(d + 4)^2 L^2` for `gaussianBackwardEst`. -/
theorem integral_norm_gaussianBackwardEst_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y : E) :
    ∫ u : E, ‖gaussianBackwardEst g μ y u‖ ^ 2 ∂stdGaussian E ≤
        ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 ∧
      ∫ u : E, ‖gaussianBackwardEst g μ y u‖ ^ 2 ∂stdGaussian E ≤
        ((Module.finrank ℝ E : ℝ) + 4) ^ 2 * (L : ℝ) ^ 2 := by
  have h1 := (by
    rw [← integral_neg_stdGaussian (fun u ↦ ‖gaussianBackwardEst g μ y u‖ ^ 2)]
    simp_rw [gaussianBackwardEst_neg_dir] :
    ∫ u, ‖gaussianBackwardEst g μ y u‖ ^ 2 ∂stdGaussian E =
      ∫ u, ‖gaussianOnePointEst g μ y u‖ ^ 2 ∂stdGaussian E) ▸
    NonsmoothOptimization.integral_norm_gaussianOnePointEst_sq_le hg hμ y
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) (sq_nonneg _))⟩

/-- Unbiasedness of the central-difference Gaussian oracle. -/
theorem integral_gaussianTwoPointEst_eq_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y : E) :
    ∫ u : E, NonsmoothOptimization.gaussianTwoPointEst g μ y u ∂stdGaussian E =
      gradient (NonsmoothOptimization.gaussianSmoothedFun μ g) y :=
  (NonsmoothOptimization.gradient_gaussianSmoothedFun_eq_twoPoint hg hμ y).symm

/-- Second-moment bound `(d + 4)^2 L^2` for the central-difference Gaussian oracle. -/
theorem integral_norm_gaussianTwoPointEst_sq_le_add_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y : E) :
    ∫ u : E, ‖NonsmoothOptimization.gaussianTwoPointEst g μ y u‖ ^ 2 ∂stdGaussian E ≤
      ((Module.finrank ℝ E : ℝ) + 4) ^ 2 * (L : ℝ) ^ 2 :=
  (NonsmoothOptimization.integral_norm_gaussianTwoPointEst_sq_le hg hμ y).trans
    (mul_le_mul_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) (sq_nonneg _))

/-- Specialization of backward- and central-difference bounds to `lovaszKernel f x`. -/
theorem integral_norm_altGaussianEst_lovaszKernel_sq_le {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n)
    {μ : ℝ} (hμ : 0 < μ) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ u : EuclideanSpace ℝ (Fin m), ‖gaussianBackwardEst
        (fun y' ↦ lovaszKernel f x y') μ y u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
        ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2 ∧
      ∫ u : EuclideanSpace ℝ (Fin m), ‖NonsmoothOptimization.gaussianTwoPointEst
        (fun y' ↦ lovaszKernel f x y') μ y u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
        ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2 := by
  simpa only [finrank_euclideanSpace_fin] using And.intro
    (integral_norm_gaussianBackwardEst_sq_le (lipschitzWith_lovaszKernel_snd hlip hx) hμ y).2
    (integral_norm_gaussianTwoPointEst_sq_le_add_four
      (lipschitzWith_lovaszKernel_snd hlip hx) hμ y)

/-- Query-count remark (`\label{app:rem}`, `mm_subm_conc.tex:625–634, 1296–1302`): computing
`canonicalGreedySubgrad f x` depends solely on the `n + 1` chain prefixes `chainPrefix σ k`. -/
theorem canonicalGreedySubgrad_eq_of_eqOn_chainPrefix {n : ℕ} (f₁ f₂ : Finset (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (heq : ∀ k : Fin (n + 1), f₁ (chainPrefix (Tuple.sortDesc (WithLp.ofLp x)) k) =
      f₂ (chainPrefix (Tuple.sortDesc (WithLp.ofLp x)) k)) :
    canonicalGreedySubgrad f₁ x = canonicalGreedySubgrad f₂ x ∧
      (Finset.univ.image (chainPrefix (Tuple.sortDesc (WithLp.ofLp x)))).card ≤ n + 1 := by
  refine ⟨?_, (Finset.card_image_le).trans_eq (Fintype.card_fin (n + 1))⟩
  ext e; let σ := Tuple.sortDesc (WithLp.ofLp x)
  rw [← σ.apply_symm_apply e, canonicalGreedySubgrad_apply_perm, canonicalGreedySubgrad_apply_perm,
    heq (σ.symm e).succ, heq (σ.symm e).castSucc]

/-- Joint-hypothesis non-degenerate (`n = 2`, `m = 2`, `t = 2`) witness for `th_off_restrictedGap`,
`th_off_ergodicAvg_dualityGap`, and `th_off_ergodicAvg_eps_saddle`. -/
theorem exists_th_off_witness :
    ∃ (n m t N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin m))) (hne : Y.Nonempty)
      (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
      (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (L0y : ℝ≥0)
      (L0 h1 h2 μ barR0 ε : ℝ)
      (z0 zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))),
      let Z := Optimization.prodSetLp (unitHypercube n) Y
      let Q := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
      let P := zoegMeasure m (fun _ ↦ t)
      let zHat := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv (fun _ ↦ f)
        (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k).2
      let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ zHat k ω) (N + 1)
      let rgap := ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, lovaszRestrictedGap f zStar (zHat k ω) ∂P
      let dgap := ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P
      2 ≤ n ∧ 2 ≤ m ∧ 1 ≤ t ∧ IsCompact Y ∧ IsSubmodularConcave f ∧ (0 : ℝ) < L0y ∧
        IsLipschitzInSecond f L0y ∧
        (∀ z ∈ Z, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) ∧
        0 < h1 ∧ 0 < h2 ∧ 0 < μ ∧ 0 < barR0 ∧ 0 < ε ∧ z0 ∈ Z ∧ zStar ∈ Z ∧
        IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) zStar.fst zStar.snd ∧
        (∀ z ∈ Z, ‖z0 - z‖ ≤ barR0) ∧ μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m) ∧
        h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) * Real.sqrt Q) ∧
        h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) * Real.sqrt Q) ∧
        Nat.ceil (4 * (2 * barR0 + 1) ^ 2 * Q / ε ^ 2 - 1) ≤ N ∧
        (0 ≤ rgap ∧ rgap ≤ ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) + (h2 / 2 + h1) * Q +
          μ * (L0y : ℝ) * Real.sqrt m) ∧
        (0 ≤ dgap ∧ dgap ≤ barR0 ^ 2 / (h2 * ((N : ℝ) + 1)) + (h2 + h1) * Q +
          μ * (L0y : ℝ) * Real.sqrt m) ∧
        ((∀ ω, zAv ω ∈ Z) ∧ (∫ ω, zAv ω ∂P) ∈ Z ∧ dgap ≤ ε ∧
          ∫ ω, tauDualityGap Y f (levelSet (zAv ω).fst) (zAv ω).snd ∂P ≤ ε) := by
  let Y : Set (Vec 2) := Metric.closedBall 0 1
  have hne : Y.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcomp : IsComplete Y := Metric.isClosed_closedBall.isComplete
  have hconv : Convex ℝ Y := convex_closedBall 0 1
  have hY_comp : IsCompact Y := isCompact_closedBall 0 1
  let f : SFun 2 2 := fun S y ↦
    (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) - 2 * ‖y‖
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 30000 := ⟨30000, rfl⟩
  let μ : ℝ := 1 / 8
  let denom : ℝ := Real.sqrt ((N : ℝ) + 1) *
    Real.sqrt ((3 : ℝ) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 4) ^ 2)
  let h1 : ℝ := 1 / denom; let h2 : ℝ := 3 / denom
  have hf : IsSubmodularConcave f := isSubmodularConcave_iff.mpr ⟨fun y ↦ by
    rw [TauCeti.isSubmodular_def]; intro S T
    have hif (e : Fin 2) (c : ℝ) : (if e ∈ S ∪ T then c else 0) + (if e ∈ S ∩ T then c else 0) =
        (if e ∈ S then c else 0) + (if e ∈ T then c else 0) := by
      by_cases ha : e ∈ S <;> by_cases hb : e ∈ T <;> simp [ha, hb]
    dsimp only [f]; linarith [hif 0 1, hif 1 2],
    fun S ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have htr := (norm_add_le (a • y₁) (b • y₂)).trans
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      let c := (if (0 : Fin 2) ∈ S then (1 : ℝ) else 0) + (if (1 : Fin 2) ∈ S then 2 else 0)
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      dsimp only [f]; simp only [smul_eq_mul]; linarith⟩⟩
  have hlip : IsLipschitzInSecond f 2 := isLipschitzInSecond_iff.mpr fun S ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have h2 := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y₂ y₁) (by norm_num : (0 : ℝ) ≤ 2)
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev]; dsimp only [f]
      simpa [sub_sub_sub_cancel_left, ← mul_sub, abs_mul] using h2
  have hgreedy : ∀ z ∈ ProdZ (n := 2) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ 3 := fun z _ ↦ by
    have hval (e : Fin 2) :
        canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst e = if e = 0 then 1 else 2 := by
      rw [canonicalGreedySubgrad_apply, greedyVec_apply, marginalReturn_def]
      fin_cases e <;> dsimp only [f] <;> simp [Finset.mem_insert]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hval 0, hval 1]; norm_num
  have hz0 : (0 : ZSp 2 2) ∈ ProdZ (n := 2) Y :=
    ⟨zero_mem_unitHypercube 2, Metric.mem_closedBall_self zero_le_one⟩
  have hsaddle : IsSaddlePointOn (unitHypercube 2) Y (lovaszKernel f) (0 : ZSp 2 2).fst
      (0 : ZSp 2 2).snd := fun x hx y _ ↦ by
    change lovaszKernel f 0 y ≤ lovaszKernel f x 0; rw [lovaszKernel_zero_left]
    have hmin : IsMinOn (fun S ↦ f S 0) Set.univ ∅ := fun S _ ↦ by
      dsimp only [f]; simp; split_ifs <;> norm_num
    exact (by dsimp only [f]; simp : f ∅ y ≤ f ∅ 0).trans
      (by rw [lovaszKernel_def]; exact map_le_setFnLovasz_of_isMinOn hmin hx)
  have hbarR0 : ∀ z ∈ ProdZ (n := 2) Y, ‖(0 : ZSp 2 2) - z‖ ≤ 3 := fun z hz ↦ by
    rw [mem_prodSetLp_iff] at hz; refine le_of_sq_le_sq ?_ (by norm_num)
    rw [zero_sub, norm_neg, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hc (i : Fin 2) : (z.fst i) ^ 2 ≤ 1 := by
      have hi := mem_unitHypercube_iff.mp hz.1 i; nlinarith [hi.1, hi.2]
    have hy : ‖z.snd‖ ≤ 1 := by simpa [Y, Metric.mem_closedBall, dist_zero_right] using hz.2
    linarith [hc 0, hc 1, (pow_le_one₀ (norm_nonneg z.snd) hy : ‖z.snd‖ ^ 2 ≤ 1)]
  have hμ_le : μ ≤ 1 / (2 * (2 : ℝ) * Real.sqrt 2) := by
    rw [one_div_le_one_div (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hN : Nat.ceil (4 * (2 * (3 : ℝ) + 1) ^ 2 *
      ((3 : ℝ) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 4) ^ 2) / (1 : ℝ) ^ 2 - 1) ≤ N :=
    hN_eq ▸ Nat.ceil_le.mpr (by norm_num)
  refine ⟨2, 2, 2, N, Y, hne, hcomp, hconv, f, 2, 3, h1, h2, μ, 3, 1, 0, 0, ?_⟩
  exact ⟨le_rfl, le_rfl, by omega, hY_comp, hf, by norm_num, hlip, hgreedy, by positivity,
    by positivity, by norm_num [μ], by norm_num, by norm_num, hz0, hz0, hsaddle, hbarR0, hμ_le,
    (le_rfl : h1 ≤ 1 / denom), (rfl : h2 = 3 / denom), hN,
    th_off_restrictedGap hne hcomp hconv hY_comp hf hlip hgreedy (h1 := h1) (h2 := h2) (μ := μ)
      (by positivity) (by positivity) (by norm_num [μ]) (t := 2) (by decide) hz0 hz0 hsaddle N,
    th_off_ergodicAvg_dualityGap hne hcomp hconv hY_comp hf hlip hgreedy (h1 := h1) (h2 := h2)
      (μ := μ) (by positivity) (by positivity) (by norm_num [μ]) (t := 2) (by decide) hz0 hbarR0 N,
    th_off_ergodicAvg_eps_saddle (m := 2) (by decide) hne hcomp hconv hY_comp hf (by norm_num)
      hlip hgreedy (t := 2) (by decide) hz0 hbarR0 (by norm_num) (ε := 1) (by norm_num) N (μ := μ)
      (by norm_num [μ]) hμ_le (h1 := h1) (by positivity) (le_rfl : h1 ≤ 1 / denom) (h2 := h2)
      (rfl : h2 = 3 / denom) hN⟩

end Papers.arxiv_2601_21243
