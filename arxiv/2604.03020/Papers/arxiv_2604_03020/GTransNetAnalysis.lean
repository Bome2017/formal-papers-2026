/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping
   Zhang, "Generalized Transferable Neural Networks for Steady-State Partial Differential
   Equations", arXiv:2604.03020v1, https://arxiv.org/abs/2604.03020v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03020.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import PaperLib.Probability.Distributions.UniformSphere

import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Generalized Transferable Neural Networks: Zero-Mean and Variance-Controlled Propagation

This module formalizes the stochastic initialization analysis of Generalized Transferable Neural
Networks (GTransNet) from Section 3.1 of `arXiv:2604.03020` under standard Lean axioms.

## Main declarations

- **Pointwise `Real.tanh` bounds**:
  `Papers.arxiv_2604_03020.abs_tanh_le_one`, `Papers.arxiv_2604_03020.tanh_sq_le_one`,
  `Papers.arxiv_2604_03020.abs_tanh_le_abs`, `Papers.arxiv_2604_03020.tanh_sq_le_sq`.
- **Central symmetry**:
  `Papers.arxiv_2604_03020.IsCentrallySymmetric`,
  `Papers.arxiv_2604_03020.IsCentrallySymmetric.odd_comp`,
  `Papers.arxiv_2604_03020.IsCentrallySymmetric.integral_eq_zero`,
  `Papers.arxiv_2604_03020.IsCentrallySymmetric.integral_eq_zero_of_bdd`,
  `Papers.arxiv_2604_03020.isCentrallySymmetric_id_gaussianReal_zero`,
  `Papers.arxiv_2604_03020.isCentrallySymmetric_coe_uniformSphereMeasure`,
  `Papers.arxiv_2604_03020.isCentrallySymmetric_id_uniformMeasure_symm`.
- **First hidden layer zero mean and bounded variance (Lemma 1)**:
  `Papers.arxiv_2604_03020.firstLayerPreAct_centrallySymmetric`,
  `Papers.arxiv_2604_03020.firstLayerAct_centrallySymmetric`,
  `Papers.arxiv_2604_03020.firstLayerAct_integral_eq_zero`,
  `Papers.arxiv_2604_03020.firstLayerAct_variance_le_one`.
- **Zero-mean propagation across hidden layers (Theorem 2)**:
  `Papers.arxiv_2604_03020.layerPreAct_centrallySymmetric`,
  `Papers.arxiv_2604_03020.layerAct_centrallySymmetric`,
  `Papers.arxiv_2604_03020.layerPreAct_integral_eq_zero`,
  `Papers.arxiv_2604_03020.layerAct_integral_eq_zero`.
- **Controlled variance propagation (Theorem 3)**:
  `Papers.arxiv_2604_03020.layerPreAct_variance_eq_sum`,
  `Papers.arxiv_2604_03020.layerAct_variance_le`.
- **Canonical product-measure instantiation**:
  `Papers.arxiv_2604_03020.GTransNetStageSpace`,
  `Papers.arxiv_2604_03020.GTransNetParamSpace`,
  `Papers.arxiv_2604_03020.canonicalGTransNetMeasure`,
  `Papers.arxiv_2604_03020.canonicalGTransNet`,
  `Papers.arxiv_2604_03020.canonicalGTransNet_satisfies_hypotheses`.

## Source correspondence

`GTransNet.tex` (`arXiv:2604.03020v1`, Section 3.1):
- Lemma 1 (`\label{lem:1}`, `\eqref{eq:CS_psi}`): `firstLayerAct_centrallySymmetric`,
  `firstLayerAct_integral_eq_zero`.
- Theorem 2 (`\label{lem:CS}`, `\eqref{eq:E_phi}`, `\eqref{eq:E_psi}`):
  `layerPreAct_integral_eq_zero`, `layerAct_integral_eq_zero`.
- Theorem 3 (`\label{thm:1}`, `\eqref{eq:var_phi}`, `\eqref{eq:var_psi}`):
  `layerPreAct_variance_eq_sum`, `layerAct_variance_le`.
-/

public section

namespace Papers.arxiv_2604_03020

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

/-! ### Pointwise Bounds for `Real.tanh` -/

section TanhBounds

private lemma measurable_tanh : Measurable Real.tanh := by
  have hcont : Continuous (fun x ↦ Real.sinh x / Real.cosh x) :=
    Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have hfn : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  rw [hfn] at hcont
  exact hcont.measurable

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := by
  have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hfn : Real.sinh / Real.cosh = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  rw [hfn] at hdiv
  convert hdiv using 1
  have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  have hne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hne]
  linarith

/-- Hyperbolic tangent is bounded in magnitude by `1`: `|tanh x| ≤ 1`. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  ShallowNetwork.abs_tanh_le_one x

/-- Squared hyperbolic tangent is bounded by `1`: `tanh x ^ 2 ≤ 1`. -/
theorem tanh_sq_le_one (x : ℝ) : Real.tanh x ^ 2 ≤ 1 := by
  have h := abs_tanh_le_one x
  nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x)]

/-- Hyperbolic tangent is a `1`-Lipschitz contraction at the origin: `|tanh x| ≤ |x|`. -/
theorem abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖(Real.cosh t ^ 2)⁻¹‖ ≤ (1 : ℝ) := by
    intro t _
    have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hsq : 1 ≤ Real.cosh t ^ 2 := by nlinarith
    have hpos : 0 ≤ (Real.cosh t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact inv_le_one_of_one_le₀ hsq
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_tanh t).hasDerivWithinAt) hbound convex_univ (Set.mem_univ 0)
    (Set.mem_univ x)
  simpa [Real.tanh_zero] using hmv

/-- Squared hyperbolic tangent is bounded by the squared input: `tanh x ^ 2 ≤ x ^ 2`. -/
theorem tanh_sq_le_sq (x : ℝ) : Real.tanh x ^ 2 ≤ x ^ 2 := by
  have h := abs_tanh_le_abs x
  nlinarith [abs_nonneg (Real.tanh x), abs_nonneg x, sq_abs (Real.tanh x), sq_abs x]

end TanhBounds

/-! ### Central Symmetry and Odd Pushforwards -/

section CentralSymmetry

/-- A random element `X : Ω → F` under `P` is centrally symmetric about zero when it is
a.e.-measurable and `P.map (fun ω ↦ -X ω) = P.map X`. -/
def IsCentrallySymmetric {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [Neg F]
    (P : Measure Ω) (X : Ω → F) : Prop :=
  AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X

lemma isCentrallySymmetric_def {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [Neg F]
    (P : Measure Ω) (X : Ω → F) :
    IsCentrallySymmetric P X ↔ AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X :=
  Iff.rfl

@[simp, grind =]
lemma isCentrallySymmetric_iff {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [Neg F]
    (P : Measure Ω) (X : Ω → F) :
    IsCentrallySymmetric P X ↔ AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X :=
  Iff.rfl

/-- Odd measurable transformations preserve central symmetry. -/
theorem IsCentrallySymmetric.odd_comp {Ω F G : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    [MeasurableSpace G] [Neg F] [Neg G] [MeasurableNeg F] {P : Measure Ω} {X : Ω → F}
    (hX : IsCentrallySymmetric P X) {g : F → G} (hg : Measurable g)
    (hg_odd : ∀ y, g (-y) = -g y) :
    IsCentrallySymmetric P (fun ω ↦ g (X ω)) := by
  rcases (isCentrallySymmetric_def P X).mp hX with ⟨hXm, hXsym⟩
  rw [isCentrallySymmetric_def]
  refine ⟨hg.comp_aemeasurable hXm, ?_⟩
  have hneg : (fun ω ↦ -g (X ω)) = g ∘ (fun ω ↦ -X ω) := by
    ext ω
    simp [hg_odd]
  have hXm_neg : AEMeasurable (fun ω ↦ -X ω) P := hXm.neg
  change Measure.map (fun ω ↦ -g (X ω)) P = Measure.map (g ∘ X) P
  rw [hneg, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hXm_neg,
    ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hXm, hXsym]

/-- A centrally symmetric real-valued random variable has zero Bochner expectation. -/
theorem IsCentrallySymmetric.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : IsCentrallySymmetric P X) :
    ∫ ω, X ω ∂P = 0 := by
  rcases (isCentrallySymmetric_def P X).mp hX with ⟨hXm, hXsym⟩
  have hint1 : ∫ y, y ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hXm aestronglyMeasurable_id
  have hint2 : ∫ y, y ∂(P.map (fun ω ↦ -X ω)) = ∫ ω, -X ω ∂P :=
    integral_map hXm.neg aestronglyMeasurable_id
  have heq : ∫ ω, -X ω ∂P = ∫ ω, X ω ∂P := by
    rw [← hint2, hXsym, hint1]
  rw [integral_neg] at heq
  linarith

/-- A bounded centrally symmetric real-valued random variable on a finite measure space has
zero expectation. -/
theorem IsCentrallySymmetric.integral_eq_zero_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : IsCentrallySymmetric P X)
    {C : ℝ} (_hbdd : ∀ ω, |X ω| ≤ C) :
    ∫ ω, X ω ∂P = 0 :=
  hX.integral_eq_zero

/-- If `X` is centrally symmetric and independent of `Y`, then `(-X, Y)` and `(X, Y)` have the
same joint distribution. -/
theorem IsCentrallySymmetric.fst_neg_prod_of_indepFun {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [Neg E₁] [MeasurableNeg E₁] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂} (hX : IsCentrallySymmetric P X)
    (hYm : AEMeasurable Y P) (hindep : IndepFun X Y P) :
    P.map (fun ω ↦ (-X ω, Y ω)) = P.map (fun ω ↦ (X ω, Y ω)) := by
  rcases (isCentrallySymmetric_def P X).mp hX with ⟨hXm, hXsym⟩
  have hXm_neg : AEMeasurable (fun ω ↦ -X ω) P := hXm.neg
  have hindep_neg : IndepFun (fun ω ↦ -X ω) Y P :=
    hindep.comp measurable_neg measurable_id
  rw [(indepFun_iff_map_prod_eq_prod_map_map hXm_neg hYm).mp hindep_neg,
    (indepFun_iff_map_prod_eq_prod_map_map hXm hYm).mp hindep, hXsym]

/-- If `X` and `Y` are independent and both centrally symmetric, then `(X, Y)` is centrally
symmetric. -/
theorem IsCentrallySymmetric.prod_of_indepFun {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [Neg E₁] [Neg E₂] [MeasurableNeg E₁]
    [MeasurableNeg E₂] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂}
    (hX : IsCentrallySymmetric P X) (hY : IsCentrallySymmetric P Y) (hindep : IndepFun X Y P) :
    IsCentrallySymmetric P (fun ω ↦ (X ω, Y ω)) := by
  rcases (isCentrallySymmetric_def P X).mp hX with ⟨hXm, hXsym⟩
  rcases (isCentrallySymmetric_def P Y).mp hY with ⟨hYm, hYsym⟩
  rw [isCentrallySymmetric_def]
  refine ⟨hXm.prodMk hYm, ?_⟩
  have hXm_neg : AEMeasurable (fun ω ↦ -X ω) P := hXm.neg
  have hYm_neg : AEMeasurable (fun ω ↦ -Y ω) P := hYm.neg
  have hneg_indep : IndepFun (fun ω ↦ -X ω) (fun ω ↦ -Y ω) P :=
    hindep.comp measurable_neg measurable_neg
  have hneg_pair : (fun ω ↦ -(X ω, Y ω)) = (fun ω ↦ (-X ω, -Y ω)) := rfl
  rw [hneg_pair, (indepFun_iff_map_prod_eq_prod_map_map hXm_neg hYm_neg).mp hneg_indep,
    (indepFun_iff_map_prod_eq_prod_map_map hXm hYm).mp hindep, hXsym, hYsym]

/-- Centered real Gaussian `gaussianReal 0 v` is centrally symmetric. -/
theorem isCentrallySymmetric_id_gaussianReal_zero (v : ℝ≥0) :
    IsCentrallySymmetric (ProbabilityTheory.gaussianReal 0 v) id := by
  rw [isCentrallySymmetric_def]
  refine ⟨aemeasurable_id, ?_⟩
  simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)

/-- Uniform spherical vectors `u : Metric.sphere (0 : E) 1` under `uniformSphereMeasure E` are
centrally symmetric in `E`. -/
theorem isCentrallySymmetric_coe_uniformSphereMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsCentrallySymmetric (TauCeti.Probability.uniformSphereMeasure E)
      (fun u : Metric.sphere (0 : E) 1 ↦ (u : E)) := by
  rw [isCentrallySymmetric_def]
  refine ⟨measurable_subtype_coe.aemeasurable, ?_⟩
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let negSphere : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map negIso fun x hx ↦ by simpa [negIso] using hx
  have hmeas_negSphere : Measurable negSphere :=
    ((negIso.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hmap_sphere :
      (TauCeti.Probability.uniformSphereMeasure E).map negSphere =
        TauCeti.Probability.uniformSphereMeasure E :=
    LinearIsometryEquiv.map_uniformSphereMeasure negIso
  have hcomp : (fun u : Metric.sphere (0 : E) 1 ↦ -(u : E)) =
      (fun u : Metric.sphere (0 : E) 1 ↦ (u : E)) ∘ negSphere := by
    ext u
    rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe hmeas_negSphere, hmap_sphere]

/-- Symmetric uniform distribution `uniformMeasure (-R) R` on `(-R, R]` is centrally symmetric. -/
theorem isCentrallySymmetric_id_uniformMeasure_symm (R : ℝ) :
    IsCentrallySymmetric (TauCeti.Probability.uniformMeasure (-R) R) id := by
  rw [isCentrallySymmetric_def]
  refine ⟨aemeasurable_id, ?_⟩
  by_cases hR : 0 < R
  · have hmeas_neg : Measurable (fun x : ℝ ↦ -x) := measurable_neg
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (-R) R = Set.Ico (-R) R := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hrm := Measure.restrict_map hmeas_neg (measurableSet_Ioc (a := -R) (b := R))
      (μ := (volume : Measure ℝ))
    rw [Measure.map_neg_eq_self, hpre] at hrm
    have hrestrict_eq : volume.restrict (Set.Ico (-R) R) = volume.restrict (Set.Ioc (-R) R) :=
      Measure.restrict_congr_set Ico_ae_eq_Ioc
    rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.map_id]
    change Measure.map (fun x : ℝ ↦ -x)
        ((ENNReal.ofReal (R - -R))⁻¹ • volume.restrict (Set.Ioc (-R) R)) =
      (ENNReal.ofReal (R - -R))⁻¹ • volume.restrict (Set.Ioc (-R) R)
    rw [Measure.map_smul _ measurable_neg.aemeasurable, ← hrestrict_eq, ← hrm]
    exact congrArg ((ENNReal.ofReal (R - -R))⁻¹ • ·) hrestrict_eq.symm
  · push Not at hR
    have hle : R ≤ -R := by linarith
    simp [TauCeti.Probability.uniformMeasure_eq_zero_of_le hle]

end CentralSymmetry

/-! ### Lemma 1: Zero Mean and Bounded Variance of the First Hidden Layer -/

section FirstLayer

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {L : ℕ} [NeZero L] {widths : Fin L → ℕ}

/-- **Lemma 1 (Pre-activation central symmetry)**: If `center`, `radius`, and `shape` are
deterministic and `(dir m, offset m)` is jointly centrally symmetric under `P`, then the first
hidden-layer pre-activation `φ^{(1)}_m(x)` is centrally symmetric for every `x : E`. -/
theorem firstLayerPreAct_centrallySymmetric (net : Ω → GTransNet E widths)
    (center : E) (radius : ℝ) (shape : Fin (widths 0) → ℝ)
    (hcenter : ∀ ω, (net ω).center = center) (hradius : ∀ ω, (net ω).radius = radius)
    (hshape : ∀ ω, (net ω).shape = shape) (m : Fin (widths 0))
    (hmeas : AEMeasurable (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)) P)
    (hsym : P.map (fun ω ↦ (-((net ω).dir m : E), -(net ω).offset m)) =
      P.map (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)))
    (x : E) :
    IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m) := by
  let g : E × ℝ → ℝ := fun p ↦ shape m * (⟪p.1, x - center⟫_ℝ + radius * p.2)
  have hg_meas : Measurable g := by
    have hlin : Continuous (fun p : E × ℝ ↦ ⟪p.1, x - center⟫_ℝ + radius * p.2) :=
      (continuous_fst.inner continuous_const).add (continuous_const.mul continuous_snd)
    exact (continuous_const.mul hlin).measurable
  have hg_odd : ∀ p : E × ℝ, g (-p) = -g p := by
    intro p
    simp only [g, Prod.fst_neg, Prod.snd_neg, inner_neg_left, mul_neg]
    ring
  have hcomp : (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m) =
      g ∘ (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)) := by
    ext ω
    simp [g, GTransNet.layerPreAct_zero, hcenter ω, hradius ω, hshape ω]
  rw [hcomp, isCentrallySymmetric_def]
  refine ⟨hg_meas.comp_aemeasurable hmeas, ?_⟩
  have hneg : (fun ω ↦ -(g (((net ω).dir m : E), (net ω).offset m))) =
      g ∘ (fun ω ↦ (-((net ω).dir m : E), -(net ω).offset m)) := by
    ext ω
    simpa using (hg_odd (((net ω).dir m : E), (net ω).offset m)).symm
  have hmeas_neg : AEMeasurable (fun ω ↦ (-((net ω).dir m : E), -(net ω).offset m)) P :=
    hmeas.neg
  change Measure.map (fun ω ↦ -(g (((net ω).dir m : E), (net ω).offset m))) P =
    Measure.map (g ∘ fun ω ↦ (((net ω).dir m : E), (net ω).offset m)) P
  rw [hneg, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hmeas_neg,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hmeas, hsym]

/-- **Lemma 1 (`\eqref{eq:CS_psi}` — Activation central symmetry)**: The first hidden-layer
activation `ψ^{(1)}_m(x) = tanh(φ^{(1)}_m(x))` is centrally symmetric for every `x : E`. -/
theorem firstLayerAct_centrallySymmetric (net : Ω → GTransNet E widths)
    (center : E) (radius : ℝ) (shape : Fin (widths 0) → ℝ)
    (hcenter : ∀ ω, (net ω).center = center) (hradius : ∀ ω, (net ω).radius = radius)
    (hshape : ∀ ω, (net ω).shape = shape) (m : Fin (widths 0))
    (hmeas : AEMeasurable (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)) P)
    (hsym : P.map (fun ω ↦ (-((net ω).dir m : E), -(net ω).offset m)) =
      P.map (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)))
    (x : E) :
    IsCentrallySymmetric P (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x m) := by
  have hpre := firstLayerPreAct_centrallySymmetric net center radius shape hcenter hradius hshape
    m hmeas hsym x
  exact hpre.odd_comp measurable_tanh Real.tanh_neg

/-- **Lemma 1 (Zero mean of first hidden layer)**: For every `x : E` and `m : Fin (widths 0)`,
`𝔼[ψ^{(1)}_m(x)] = 0`. -/
theorem firstLayerAct_integral_eq_zero (net : Ω → GTransNet E widths)
    (center : E) (radius : ℝ) (shape : Fin (widths 0) → ℝ)
    (hcenter : ∀ ω, (net ω).center = center) (hradius : ∀ ω, (net ω).radius = radius)
    (hshape : ∀ ω, (net ω).shape = shape) (m : Fin (widths 0))
    (hmeas : AEMeasurable (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)) P)
    (hsym : P.map (fun ω ↦ (-((net ω).dir m : E), -(net ω).offset m)) =
      P.map (fun ω ↦ (((net ω).dir m : E), (net ω).offset m)))
    (x : E) :
    ∫ ω, (net ω).layerAct 0 (NeZero.pos L) x m ∂P = 0 :=
  (firstLayerAct_centrallySymmetric net center radius shape hcenter hradius hshape
    m hmeas hsym x).integral_eq_zero

end FirstLayer

section FirstLayerVariance

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Measure Ω} {L : ℕ} [NeZero L] {widths : Fin L → ℕ}

/-- Unconditional upper bound `Var[ψ^{(1)}_m(x)] ≤ 1` for any `Real.tanh`-activated first-layer
unit on a probability space. -/
theorem firstLayerAct_variance_le_one [IsProbabilityMeasure P] (net : Ω → GTransNet E widths)
    (x : E) (m : Fin (widths 0))
    (hmeas : AEMeasurable (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x m) P) :
    ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x m) P ≤ 1 := by
  have hbound : ∀ ω, (net ω).layerAct 0 (NeZero.pos L) x m ∈ Set.Icc (-1 : ℝ) 1 :=
    fun ω ↦ abs_le.mp (abs_tanh_le_one _)
  have hvar := ProbabilityTheory.variance_le_sq_of_bounded
    (Filter.Eventually.of_forall hbound) hmeas
  norm_num at hvar
  exact hvar

end FirstLayerVariance

/-! ### Theorem 2: Zero Mean Propagation in GTransNet -/

section ZeroMeanPropagation

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Measure Ω} {L : ℕ} [NeZero L] {widths : Fin L → ℕ}

/-- **Theorem 2 (`\label{lem:CS}`, pre-activation central symmetry)**: If the first hidden layer
is centrally symmetric and at each subsequent layer `k + 1 < L` the joint law of
`(W_{k+2}, ψ_{k+1}(x))` is invariant under sign-flip of `W_{k+2}`, then `φ^{(k+1)}_i(x)` is
centrally symmetric for all `k < L`. -/
theorem layerPreAct_centrallySymmetric (net : Ω → GTransNet E widths) (x : E)
    (h0 : ∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L),
      AEMeasurable (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) P ∧
      P.map (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) =
        P.map (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x))) :
    ∀ (k : ℕ) (hk : k < L) (i : Fin (widths ⟨k, hk⟩)),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct k hk x i)
  | 0, _, i => h0 i
  | k + 1, hk, i => by
      rcases hstep k hk with ⟨hmeas, hsym⟩
      let N := widths ⟨k, by omega⟩
      let M := widths ⟨k + 1, hk⟩
      let f : Matrix (Fin M) (Fin N) ℝ × (Fin N → ℝ) → ℝ :=
        fun p ↦ ∑ j : Fin N, p.1 i j * p.2 j
      have hf_meas : Measurable f := by
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_pi_apply j).comp measurable_snd)
      have hf_odd : ∀ p : Matrix (Fin M) (Fin N) ℝ × (Fin N → ℝ),
          f (-p.1, p.2) = -f p := by
        intro p
        simp only [f, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have hcomp : (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) =
          f ∘ (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) := rfl
      rw [hcomp, isCentrallySymmetric_def]
      refine ⟨hf_meas.comp_aemeasurable hmeas, ?_⟩
      have hneg : (fun ω ↦ -(f ∘ fun ω ↦ ((net ω).weight ⟨k, by omega⟩,
          (net ω).layerAct k (by omega) x)) ω) =
          f ∘ (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) := by
        ext ω
        simpa using (hf_odd ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)).symm
      have hmeas_neg :
          AEMeasurable
            (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) P :=
        (measurable_neg.prodMap measurable_id).comp_aemeasurable hmeas
      rw [hneg, ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hmeas_neg,
        ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hmeas, hsym]

/-- **Theorem 2 (`\label{lem:CS}`, activation central symmetry)**: Under the hypotheses of
Theorem 2, every hidden-layer activation `ψ^{(k+1)}_i(x)` is centrally symmetric. -/
theorem layerAct_centrallySymmetric (net : Ω → GTransNet E widths) (x : E)
    (h0 : ∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L),
      AEMeasurable (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) P ∧
      P.map (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) =
        P.map (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)))
    (k : ℕ) (hk : k < L) (i : Fin (widths ⟨k, hk⟩)) :
    IsCentrallySymmetric P (fun ω ↦ (net ω).layerAct k hk x i) :=
  (layerPreAct_centrallySymmetric net x h0 hstep k hk i).odd_comp measurable_tanh Real.tanh_neg

/-- **Theorem 2 (`\eqref{eq:E_phi}` — Zero mean of pre-activations)**: Every pre-activation
`φ^{(k+1)}_i(x)` has zero Bochner expectation `𝔼[φ^{(k+1)}_i(x)] = 0`. -/
theorem layerPreAct_integral_eq_zero (net : Ω → GTransNet E widths) (x : E)
    (h0 : ∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L),
      AEMeasurable (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) P ∧
      P.map (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) =
        P.map (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)))
    (k : ℕ) (hk : k < L) (i : Fin (widths ⟨k, hk⟩)) :
    ∫ ω, (net ω).layerPreAct k hk x i ∂P = 0 :=
  (layerPreAct_centrallySymmetric net x h0 hstep k hk i).integral_eq_zero

/-- **Theorem 2 (`\eqref{eq:E_psi}` — Zero mean of hidden-layer activations)**: Every
hidden-layer activation `ψ^{(k+1)}_i(x)` has zero expectation `𝔼[ψ^{(k+1)}_i(x)] = 0`. -/
theorem layerAct_integral_eq_zero (net : Ω → GTransNet E widths) (x : E)
    (h0 : ∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < L),
      AEMeasurable (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) P ∧
      P.map (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) =
        P.map (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)))
    (k : ℕ) (hk : k < L) (i : Fin (widths ⟨k, hk⟩)) :
    ∫ ω, (net ω).layerAct k hk x i ∂P = 0 :=
  (layerAct_centrallySymmetric net x h0 hstep k hk i).integral_eq_zero

end ZeroMeanPropagation

/-! ### Theorem 3: Controlled Variance Propagation in GTransNet -/

section VariancePropagation

private lemma memLp_two_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P) {C : ℝ}
    (hbdd : ∀ ω, |X ω| ≤ C) :
    MemLp X 2 P :=
  MemLp.of_bound hXm.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hbdd ω)

private lemma memLp_two_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    MemLp X 2 P := by
  have hid : MemLp id (2 : ℝ≥0) (ProbabilityTheory.gaussianReal μ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  rw [← hX.map_eq] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 hid

private lemma integral_eq_zero_of_hasLaw_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 : ∫ y, (y : ℝ) ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable aestronglyMeasurable_id
  rw [← h1, hX.map_eq]
  simp

private lemma variance_eq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (ProbabilityTheory.gaussianReal μ v) P) :
    ProbabilityTheory.variance X P = v := by
  rw [← ProbabilityTheory.variance_id_map hX.aemeasurable, hX.map_eq]
  exact ProbabilityTheory.variance_id_gaussianReal

private lemma memLp_two_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W Z : Ω → ℝ} (hW : MemLp W 2 P) (hZ : MemLp Z 2 P)
    (hindep : IndepFun W Z P) :
    MemLp (fun ω ↦ W ω * Z ω) 2 P := by
  have hsqW : Integrable (fun ω ↦ W ω ^ 2) P := hW.integrable_sq
  have hsqZ : Integrable (fun ω ↦ Z ω ^ 2) P := hZ.integrable_sq
  have hindep_sq : IndepFun (fun ω ↦ W ω ^ 2) (fun ω ↦ Z ω ^ 2) P :=
    hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint_prod : Integrable (fun ω ↦ W ω ^ 2 * Z ω ^ 2) P :=
    hindep_sq.integrable_mul hsqW hsqZ
  refine (memLp_two_iff_integrable_sq
    (hW.aestronglyMeasurable.mul hZ.aestronglyMeasurable)).2 ?_
  refine hint_prod.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.mul_apply]
  ring

private lemma finset_sum_integrable_and_integral {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      rcases ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) with ⟨hs_int, hs_eq⟩
      simp only [Finset.sum_insert ha]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [integral_add ha_int hs_int, hs_eq]

private lemma finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hcross : 2 * f a * ∑ i ∈ s, f i ≤ ∑ i ∈ s, (f a ^ 2 + f i ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsq : 0 ≤ (f a - f i) ^ 2 := sq_nonneg _
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hcross
      have hsq_exp : (f a + ∑ i ∈ s, f i) ^ 2 =
          f a ^ 2 + 2 * f a * ∑ i ∈ s, f i + (∑ i ∈ s, f i) ^ 2 := by ring
      nlinarith

private lemma covariance_mul_eq_zero_of_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ι → Ω → ℝ} {Z : ι → Ω → ℝ}
    (hW_mem : ∀ j, MemLp (W j) 2 P) (hZ_mem : ∀ j, MemLp (Z j) 2 P)
    (hW_mean : ∀ j, ∫ ω, W j ω ∂P = 0)
    (h_row : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Z j ω) P)
    (h_indep : iIndepFun W P) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    ProbabilityTheory.covariance (fun ω ↦ W j₁ ω * Z j₁ ω) (fun ω ↦ W j₂ ω * Z j₂ ω) P = 0 := by
  have hindep1 : IndepFun (W j₁) (Z j₁) P :=
    h_row.comp (measurable_pi_apply j₁) (measurable_pi_apply j₁)
  have hindep2 : IndepFun (W j₂) (Z j₂) P :=
    h_row.comp (measurable_pi_apply j₂) (measurable_pi_apply j₂)
  have hWZ1_mem : MemLp (fun ω ↦ W j₁ ω * Z j₁ ω) 2 P :=
    memLp_two_mul_of_indepFun (hW_mem j₁) (hZ_mem j₁) hindep1
  have hWZ2_mem : MemLp (fun ω ↦ W j₂ ω * Z j₂ ω) 2 P :=
    memLp_two_mul_of_indepFun (hW_mem j₂) (hZ_mem j₂) hindep2
  have hmean1 : ∫ ω, W j₁ ω * Z j₁ ω ∂P = 0 := by
    have hmul := hindep1.integral_mul_eq_mul_integral
      (hW_mem j₁).aestronglyMeasurable (hZ_mem j₁).aestronglyMeasurable
    change ∫ ω, W j₁ ω * Z j₁ ω ∂P = (∫ ω, W j₁ ω ∂P) * (∫ ω, Z j₁ ω ∂P) at hmul
    rw [hmul, hW_mean j₁, zero_mul]
  have hmean2 : ∫ ω, W j₂ ω * Z j₂ ω ∂P = 0 := by
    have hmul := hindep2.integral_mul_eq_mul_integral
      (hW_mem j₂).aestronglyMeasurable (hZ_mem j₂).aestronglyMeasurable
    change ∫ ω, W j₂ ω * Z j₂ ω ∂P = (∫ ω, W j₂ ω ∂P) * (∫ ω, Z j₂ ω ∂P) at hmul
    rw [hmul, hW_mean j₂, zero_mul]
  rw [ProbabilityTheory.covariance_eq_sub hWZ1_mem hWZ2_mem]
  change ∫ ω, (W j₁ ω * Z j₁ ω) * (W j₂ ω * Z j₂ ω) ∂P -
    (∫ ω, W j₁ ω * Z j₁ ω ∂P) * (∫ ω, W j₂ ω * Z j₂ ω ∂P) = 0
  rw [hmean1, hmean2, mul_zero, sub_zero]
  have hrearr : (fun ω ↦ (W j₁ ω * Z j₁ ω) * (W j₂ ω * Z j₂ ω)) =
      (fun ω ↦ (W j₁ ω * W j₂ ω) * (Z j₁ ω * Z j₂ ω)) := by
    ext ω
    ring
  rw [hrearr]
  have hindep_WW_ZZ : IndepFun (fun ω ↦ W j₁ ω * W j₂ ω) (fun ω ↦ Z j₁ ω * Z j₂ ω) P :=
    h_row.comp ((measurable_pi_apply j₁).mul (measurable_pi_apply j₂))
      ((measurable_pi_apply j₁).mul (measurable_pi_apply j₂))
  have hmWW : AEStronglyMeasurable (fun ω ↦ W j₁ ω * W j₂ ω) P :=
    (hW_mem j₁).aestronglyMeasurable.mul (hW_mem j₂).aestronglyMeasurable
  have hmZZ : AEStronglyMeasurable (fun ω ↦ Z j₁ ω * Z j₂ ω) P :=
    (hZ_mem j₁).aestronglyMeasurable.mul (hZ_mem j₂).aestronglyMeasurable
  have hmul_outer := hindep_WW_ZZ.integral_mul_eq_mul_integral hmWW hmZZ
  change ∫ ω, (W j₁ ω * W j₂ ω) * (Z j₁ ω * Z j₂ ω) ∂P =
    (∫ ω, W j₁ ω * W j₂ ω ∂P) * (∫ ω, Z j₁ ω * Z j₂ ω ∂P) at hmul_outer
  have hindep_W12 : IndepFun (W j₁) (W j₂) P := h_indep.indepFun hne
  have hmul_W12 := hindep_W12.integral_mul_eq_mul_integral
    (hW_mem j₁).aestronglyMeasurable (hW_mem j₂).aestronglyMeasurable
  change ∫ ω, W j₁ ω * W j₂ ω ∂P = (∫ ω, W j₁ ω ∂P) * (∫ ω, W j₂ ω ∂P) at hmul_W12
  rw [hmul_outer, hmul_W12, hW_mean j₁, zero_mul, zero_mul]

private lemma variance_mul_eq_mul_variance_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W Z : Ω → ℝ}
    (hW_mem : MemLp W 2 P) (hZ_mem : MemLp Z 2 P)
    (hW_mean : ∫ ω, W ω ∂P = 0) (hZ_mean : ∫ ω, Z ω ∂P = 0)
    (hindep : IndepFun W Z P) :
    ProbabilityTheory.variance (fun ω ↦ W ω * Z ω) P =
      ProbabilityTheory.variance W P * ProbabilityTheory.variance Z P := by
  have hWZ_mem : MemLp (fun ω ↦ W ω * Z ω) 2 P := memLp_two_mul_of_indepFun hW_mem hZ_mem hindep
  have hWZ_mean : ∫ ω, W ω * Z ω ∂P = 0 := by
    have hmul := hindep.integral_mul_eq_mul_integral
      hW_mem.aestronglyMeasurable hZ_mem.aestronglyMeasurable
    change ∫ ω, W ω * Z ω ∂P = (∫ ω, W ω ∂P) * (∫ ω, Z ω ∂P) at hmul
    rw [hmul, hW_mean, zero_mul]
  rw [ProbabilityTheory.variance_of_integral_eq_zero hWZ_mem.aemeasurable hWZ_mean,
    ProbabilityTheory.variance_of_integral_eq_zero hW_mem.aemeasurable hW_mean,
    ProbabilityTheory.variance_of_integral_eq_zero hZ_mem.aemeasurable hZ_mean]
  have hindep_sq : IndepFun (fun ω ↦ W ω ^ 2) (fun ω ↦ Z ω ^ 2) P :=
    hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hsqW : AEStronglyMeasurable (fun ω ↦ W ω ^ 2) P := hW_mem.integrable_sq.aestronglyMeasurable
  have hsqZ : AEStronglyMeasurable (fun ω ↦ Z ω ^ 2) P := hZ_mem.integrable_sq.aestronglyMeasurable
  have hmul := hindep_sq.integral_mul_eq_mul_integral hsqW hsqZ
  change ∫ ω, W ω ^ 2 * Z ω ^ 2 ∂P = (∫ ω, W ω ^ 2 ∂P) * (∫ ω, Z ω ^ 2 ∂P) at hmul
  have hsq : (fun ω ↦ (W ω * Z ω) ^ 2) = (fun ω ↦ W ω ^ 2 * Z ω ^ 2) := by
    ext ω
    ring
  rw [hsq, hmul]

private lemma variance_sum_mul_eq_sum_mul_variance {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {W : ι → Ω → ℝ} {Z : ι → Ω → ℝ}
    (hW_mem : ∀ j, MemLp (W j) 2 P) (hZ_mem : ∀ j, MemLp (Z j) 2 P)
    (hW_mean : ∀ j, ∫ ω, W j ω ∂P = 0) (hZ_mean : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (h_row : IndepFun (fun ω j ↦ W j ω) (fun ω j ↦ Z j ω) P)
    (h_indep : iIndepFun W P) :
    ProbabilityTheory.variance (fun ω ↦ ∑ j : ι, W j ω * Z j ω) P =
      ∑ j : ι, ProbabilityTheory.variance (W j) P * ProbabilityTheory.variance (Z j) P := by
  classical
  have hWZ_mem : ∀ j : ι, MemLp (fun ω ↦ W j ω * Z j ω) 2 P := fun j ↦
    memLp_two_mul_of_indepFun (hW_mem j) (hZ_mem j)
      (h_row.comp (measurable_pi_apply j) (measurable_pi_apply j))
  rw [ProbabilityTheory.variance_fun_sum hWZ_mem]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_eq_single j₁]
  · rw [ProbabilityTheory.covariance_self (hWZ_mem j₁).aemeasurable]
    exact variance_mul_eq_mul_variance_of_indep (hW_mem j₁) (hZ_mem j₁)
      (hW_mean j₁) (hZ_mean j₁)
      (h_row.comp (measurable_pi_apply j₁) (measurable_pi_apply j₁))
  · intro j₂ _ hne
    exact covariance_mul_eq_zero_of_indep hW_mem hZ_mem hW_mean h_row h_indep hne.symm
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_univ j₁))

section LayerVariance

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} [NeZero L] {widths : Fin L → ℕ}

/-- **Theorem 3 (`\eqref{eq:var_phi}` — Pre-activation variance decomposition)**: For `k + 1 < L`,
if the row weights `W^{(k+2)}_{i, •}` are i.i.d. `𝒩(0, δ / N_{k+1})` and independent of the
zero-mean layer-`k` activations `ψ^{(k+1)}(x)`, then
`Var[φ^{(k+2)}_i(x)] = ∑_j Var[W^{(k+2)}_{ij}] Var[ψ^{(k+1)}_j(x)]`. -/
theorem layerPreAct_variance_eq_sum (net : Ω → GTransNet E widths) (x : E)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩))
    (hZ_meas : ∀ j : Fin (widths ⟨k, by omega⟩),
      AEMeasurable (fun ω ↦ (net ω).layerAct k (by omega) x j) P)
    (hZ_mean : ∀ j : Fin (widths ⟨k, by omega⟩),
      ∫ ω, (net ω).layerAct k (by omega) x j ∂P = 0)
    (hW_law : ∀ j : Fin (widths ⟨k, by omega⟩),
      HasLaw (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j)
        (ProbabilityTheory.gaussianReal 0
          ⟨δ / (widths ⟨k, by omega⟩ : ℝ), div_nonneg hδ (Nat.cast_nonneg _)⟩) P)
    (h_row : IndepFun (fun ω j ↦ (net ω).weight ⟨k, by omega⟩ i j)
      (fun ω j ↦ (net ω).layerAct k (by omega) x j) P)
    (h_indep : iIndepFun (fun j ω ↦ (net ω).weight ⟨k, by omega⟩ i j) P) :
    ProbabilityTheory.variance (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) P =
      ∑ j : Fin (widths ⟨k, by omega⟩),
        ProbabilityTheory.variance (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j) P *
          ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct k (by omega) x j) P := by
  have hfn : (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) =
      (fun ω ↦ ∑ j : Fin (widths ⟨k, by omega⟩),
        (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j) := by
    ext ω
    simp [GTransNet.layerPreAct_succ]
  rw [hfn]
  refine variance_sum_mul_eq_sum_mul_variance
    (fun j ↦ memLp_two_of_hasLaw_gaussianReal (hW_law j))
    (fun j ↦ memLp_two_of_bdd (hZ_meas j) fun ω ↦ by
      rw [GTransNet.layerAct_eq_tanh]; exact abs_tanh_le_one _)
    (fun j ↦ integral_eq_zero_of_hasLaw_gaussianReal_zero (hW_law j))
    hZ_mean h_row h_indep

/-- **Theorem 3 (`\label{thm:1}`, `\eqref{eq:var_psi}` — Controlled variance propagation)**: If
`0 ≤ δ`, every first-layer activation has variance at most `σ0 ^ 2`, and each subsequent layer
has zero-mean activations and i.i.d. `𝒩(0, δ / N_{l-1})` weights independent of the previous
layer, then `Var[ψ^{(k+1)}_i(x)] ≤ δ ^ k * σ0 ^ 2` for all `k < L` and
`i : Fin (widths ⟨k, hk⟩)`. -/
theorem layerAct_variance_le (net : Ω → GTransNet E widths) (x : E)
    {δ σ0 : ℝ} (hδ : 0 ≤ δ)
    (h0_meas : ∀ j : Fin (widths 0),
      AEMeasurable (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x j) P)
    (h0_var : ∀ j : Fin (widths 0),
      ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x j) P ≤ σ0 ^ 2)
    (hZ_mean : ∀ (k : ℕ) (hk : k < L) (j : Fin (widths ⟨k, hk⟩)),
      ∫ ω, (net ω).layerAct k hk x j ∂P = 0)
    (hW_law : ∀ (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩))
      (j : Fin (widths ⟨k, by omega⟩)),
      HasLaw (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j)
        (ProbabilityTheory.gaussianReal 0
          ⟨δ / (widths ⟨k, by omega⟩ : ℝ), div_nonneg hδ (Nat.cast_nonneg _)⟩) P)
    (h_row : ∀ (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩)),
      IndepFun (fun ω j ↦ (net ω).weight ⟨k, by omega⟩ i j)
        (fun ω j ↦ (net ω).layerAct k (by omega) x j) P)
    (h_indep : ∀ (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩)),
      iIndepFun (fun j ω ↦ (net ω).weight ⟨k, by omega⟩ i j) P) :
    ∀ (k : ℕ) (hk : k < L),
      (∀ i : Fin (widths ⟨k, hk⟩),
        AEMeasurable (fun ω ↦ (net ω).layerAct k hk x i) P) ∧
      (∀ i : Fin (widths ⟨k, hk⟩),
        ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct k hk x i) P ≤ δ ^ k * σ0 ^ 2)
  | 0, _ => by
      refine ⟨h0_meas, fun i ↦ ?_⟩
      simpa [pow_zero, one_mul] using h0_var i
  | k + 1, hk => by
      rcases layerAct_variance_le net x hδ h0_meas h0_var hZ_mean hW_law h_row h_indep
        k (by omega) with ⟨ih_meas, ih_var⟩
      have hpre_meas : ∀ i : Fin (widths ⟨k + 1, hk⟩),
          AEMeasurable (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) P := by
        intro i
        have hfn : (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) =
            (fun ω ↦ ∑ j : Fin (widths ⟨k, by omega⟩),
              (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j) := by
          ext ω; simp [GTransNet.layerPreAct_succ]
        rw [hfn]
        exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          (hW_law k hk i j).aemeasurable.mul (ih_meas j)
      have hact_meas : ∀ i : Fin (widths ⟨k + 1, hk⟩),
          AEMeasurable (fun ω ↦ (net ω).layerAct (k + 1) hk x i) P := fun i ↦
        measurable_tanh.comp_aemeasurable (hpre_meas i)
      refine ⟨hact_meas, fun i ↦ ?_⟩
      have hterm_mem : ∀ j : Fin (widths ⟨k, by omega⟩),
          MemLp
            (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j)
            2 P := fun j ↦
        memLp_two_mul_of_indepFun
          (memLp_two_of_hasLaw_gaussianReal (hW_law k hk i j))
          (memLp_two_of_bdd (ih_meas j) fun ω ↦ by
            rw [GTransNet.layerAct_eq_tanh]; exact abs_tanh_le_one _)
          ((h_row k hk i).comp (measurable_pi_apply j) (measurable_pi_apply j))
      have hfn : (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) =
          (fun ω ↦ ∑ j : Fin (widths ⟨k, by omega⟩),
            (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j) := by
        ext ω; simp [GTransNet.layerPreAct_succ]
      have hpre_mean : ∫ ω, (net ω).layerPreAct (k + 1) hk x i ∂P = 0 := by
        rcases finset_sum_integrable_and_integral Finset.univ
          (fun j ω ↦ (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j)
          (fun j _ ↦ (hterm_mem j).integrable one_le_two) with ⟨_, hsum_eq⟩
        rw [hfn, hsum_eq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hindep_j := (h_row k hk i).comp (measurable_pi_apply j) (measurable_pi_apply j)
        have hmW := (memLp_two_of_hasLaw_gaussianReal (hW_law k hk i j)).aestronglyMeasurable
        have hmZ := (memLp_two_of_bdd (ih_meas j) fun ω ↦ by
          rw [GTransNet.layerAct_eq_tanh]; exact abs_tanh_le_one _).aestronglyMeasurable
        have hmul := hindep_j.integral_mul_eq_mul_integral hmW hmZ
        change ∫ ω, (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j ∂P =
          (∫ ω, (net ω).weight ⟨k, by omega⟩ i j ∂P) *
            (∫ ω, (net ω).layerAct k (by omega) x j ∂P) at hmul
        rw [hmul, integral_eq_zero_of_hasLaw_gaussianReal_zero (hW_law k hk i j), zero_mul]
      have hpre_sq_int : Integrable (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i ^ 2) P := by
        rcases finset_sum_integrable_and_integral Finset.univ
          (fun j ω ↦ ((net ω).weight ⟨k, by omega⟩ i j *
            (net ω).layerAct k (by omega) x j) ^ 2)
          (fun j _ ↦ by
            simpa [Real.norm_eq_abs, sq_abs] using (hterm_mem j).integrable_sq) with ⟨hsum_int, _⟩
        have hscaled := hsum_int.const_mul (widths ⟨k, by omega⟩ : ℝ)
        refine hscaled.mono' ((hpre_meas i).aestronglyMeasurable.pow 2)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), congrFun hfn ω]
        simpa [Fintype.card_fin] using finset_sum_sq_le_card_mul_sum_sq Finset.univ
          (fun j : Fin (widths ⟨k, by omega⟩) ↦
            (net ω).weight ⟨k, by omega⟩ i j * (net ω).layerAct k (by omega) x j)
      have hpre_sum := layerPreAct_variance_eq_sum net x hδ k hk i
        ih_meas (hZ_mean k (by omega)) (hW_law k hk i) (h_row k hk i) (h_indep k hk i)
      have hpre_var_le :
          ProbabilityTheory.variance (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) P ≤
            δ ^ (k + 1) * σ0 ^ 2 := by
        rw [hpre_sum]
        have hterm : ∀ j : Fin (widths ⟨k, by omega⟩),
            ProbabilityTheory.variance (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j) P *
              ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct k (by omega) x j) P ≤
              (δ / (widths ⟨k, by omega⟩ : ℝ)) * (δ ^ k * σ0 ^ 2) := by
          intro j
          rw [variance_eq_of_hasLaw_gaussianReal (hW_law k hk i j)]
          exact mul_le_mul_of_nonneg_left (ih_var j)
            (div_nonneg hδ (Nat.cast_nonneg _))
        calc ∑ j : Fin (widths ⟨k, by omega⟩),
              ProbabilityTheory.variance (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j) P *
                ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct k (by omega) x j) P
            ≤ ∑ _j : Fin (widths ⟨k, by omega⟩),
                (δ / (widths ⟨k, by omega⟩ : ℝ)) * (δ ^ k * σ0 ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (widths ⟨k, by omega⟩ : ℝ) *
                ((δ / (widths ⟨k, by omega⟩ : ℝ)) * (δ ^ k * σ0 ^ 2)) := by
              simp
          _ ≤ δ ^ (k + 1) * σ0 ^ 2 := by
              rcases Nat.eq_zero_or_pos (widths ⟨k, by omega⟩) with hN0 | hNpos
              · simp only [hN0, Nat.cast_zero, zero_mul]
                exact mul_nonneg (pow_nonneg hδ _) (sq_nonneg σ0)
              · have hNne : (widths ⟨k, by omega⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
                have heq : (widths ⟨k, by omega⟩ : ℝ) *
                    ((δ / (widths ⟨k, by omega⟩ : ℝ)) * (δ ^ k * σ0 ^ 2)) =
                    δ ^ (k + 1) * σ0 ^ 2 := by
                  rw [pow_succ']
                  field_simp [hNne]
                  ring
                exact heq.le
      have hact_le_pre :
          ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct (k + 1) hk x i) P ≤
            ProbabilityTheory.variance (fun ω ↦ (net ω).layerPreAct (k + 1) hk x i) P := by
        rw [ProbabilityTheory.variance_of_integral_eq_zero (hact_meas i) (hZ_mean (k + 1) hk i),
          ProbabilityTheory.variance_of_integral_eq_zero (hpre_meas i) hpre_mean]
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
          hpre_sq_int
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [GTransNet.layerAct_eq_tanh]
        exact tanh_sq_le_sq _
      exact hact_le_pre.trans hpre_var_le

end LayerVariance

end VariancePropagation

/-! ### Canonical Joint Non-Vacuity Instantiation -/

section CanonicalInstantiation

/-- Stage-wise sample space indexed by `Option (Fin (L - 1))`: `none` holds the first-layer
directions and offsets `(a, r)`, while `some l` holds the `(l + 2)`-th hidden weight matrix. -/
abbrev GTransNetStageSpace (d L : ℕ) [NeZero L] (widths : Fin L → ℕ)
    (s : Option (Fin (L - 1))) : Type :=
  Option.rec
    ((Fin (widths 0) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ×
      (Fin (widths 0) → ℝ))
    (fun l : Fin (L - 1) ↦
      Fin (widths ⟨l.1 + 1, by omega⟩) → Fin (widths ⟨l.1, by omega⟩) → ℝ)
    s

instance instMeasurableSpaceGTransNetStageSpace (d L : ℕ) [NeZero L] (widths : Fin L → ℕ)
    (s : Option (Fin (L - 1))) :
    MeasurableSpace (GTransNetStageSpace d L widths s) :=
  match s with
  | none => inferInstance
  | some _ => inferInstance

/-- Canonical product parameter space
`(s : Option (Fin (L - 1))) → GTransNetStageSpace d L widths s` for an `L`-hidden-layer
`GTransNet` on `EuclideanSpace ℝ (Fin d)`. -/
abbrev GTransNetParamSpace (d L : ℕ) [NeZero L] (widths : Fin L → ℕ) : Type :=
  (s : Option (Fin (L - 1))) → GTransNetStageSpace d L widths s

private def canonicalStageMeasure (d L : ℕ) [NeZero L] (widths : Fin L → ℕ)
    (δ : ℝ) :
    (s : Option (Fin (L - 1))) → Measure (GTransNetStageSpace d L widths s)
  | none =>
      (Measure.pi fun _ : Fin (widths 0) ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin (widths 0) ↦
        TauCeti.Probability.uniformMeasure (-1) 1)
  | some l =>
      Measure.pi fun _ ↦ Measure.pi fun _ ↦
        ProbabilityTheory.gaussianReal 0
          (Real.toNNReal (δ / (widths ⟨l.1, by omega⟩ : ℝ)))

private instance instIsProbabilityMeasureCanonicalStage (d L : ℕ) [NeZero d] [NeZero L]
    (widths : Fin L → ℕ) (δ : ℝ) (s : Option (Fin (L - 1))) :
    IsProbabilityMeasure (canonicalStageMeasure d L widths δ s) := by
  cases s with
  | none =>
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        refine ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ ?_⟩⟩
        have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, NeZero.pos d⟩
        simp at h0
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
      dsimp only [canonicalStageMeasure]
      infer_instance
  | some l =>
      dsimp only [canonicalStageMeasure]
      infer_instance

/-- Canonical product probability measure `Measure.pi` across all hidden-layer parameter stages
of `GTransNet`. -/
def canonicalGTransNetMeasure (d L : ℕ) [NeZero L] (widths : Fin L → ℕ)
    (δ : ℝ) :
    Measure (GTransNetParamSpace d L widths) :=
  Measure.pi (canonicalStageMeasure d L widths δ)

instance instIsProbabilityMeasureCanonicalGTransNetMeasure (d L : ℕ) [NeZero d] [NeZero L]
    (widths : Fin L → ℕ) (δ : ℝ) :
    IsProbabilityMeasure (canonicalGTransNetMeasure d L widths δ) := by
  dsimp only [canonicalGTransNetMeasure]
  infer_instance

/-- Realize a parameter sample `ω : GTransNetParamSpace d L widths` as a `GTransNet` with
deterministic `center`, `radius`, and `shape`. -/
def canonicalGTransNet {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (shape : Fin (widths 0) → ℝ)
    (ω : GTransNetParamSpace d L widths) :
    GTransNet (EuclideanSpace ℝ (Fin d)) widths where
  dir := (ω none).1
  offset := (ω none).2
  shape := shape
  center := center
  radius := radius
  weight l := Matrix.of (ω (some l))
  outWeight := 0

private def StagePre (L : ℕ) (k : ℕ) : Set (Option (Fin (L - 1))) :=
  {s | match s with | none => True | some l => l.1 < k}

private lemma layerAct_factors_stagePre {d L : ℕ} [NeZero L] {widths : Fin L → ℕ}
    (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (shape : Fin (widths 0) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k < L),
      ∃ g : ((s : StagePre L k) → GTransNetStageSpace d L widths s.1) →
        Fin (widths ⟨k, hk⟩) → ℝ,
        Measurable g ∧
        ∀ ω : GTransNetParamSpace d L widths,
          (canonicalGTransNet center radius shape ω).layerAct k hk x =
            g (fun s ↦ ω s.1)
  | 0, hk => by
      let s0 : StagePre L 0 := ⟨none, trivial⟩
      refine ⟨fun q i ↦ Real.tanh (shape i *
          (⟪((q s0).1 i : EuclideanSpace ℝ (Fin d)), x - center⟫_ℝ +
            radius * (q s0).2 i)), ?_, ?_⟩
      · refine Measurable.of_eval fun i ↦ measurable_tanh.comp ?_
        have hq0 : Measurable (fun q : (s : StagePre L 0) → GTransNetStageSpace d L widths s.1 ↦
            q s0) :=
          measurable_pi_apply s0
        have hdir : Measurable (fun q : (s : StagePre L 0) → GTransNetStageSpace d L widths s.1 ↦
            ((q s0).1 i : EuclideanSpace ℝ (Fin d))) :=
          measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_fst.comp hq0))
        have hoff : Measurable (fun q : (s : StagePre L 0) → GTransNetStageSpace d L widths s.1 ↦
            (q s0).2 i) :=
          (measurable_pi_apply i).comp (measurable_snd.comp hq0)
        have hinner : Measurable (fun q : (s : StagePre L 0) → GTransNetStageSpace d L widths s.1 ↦
            ⟪((q s0).1 i : EuclideanSpace ℝ (Fin d)), x - center⟫_ℝ) :=
          Continuous.measurable2 continuous_inner hdir measurable_const
        exact measurable_const.mul (hinner.add (measurable_const.mul hoff))
      · intro ω
        ext i
        rfl
  | k + 1, hk => by
      rcases layerAct_factors_stagePre center radius shape x k (by omega) with
        ⟨g₀, hg₀_meas, hg₀_eq⟩
      let sl : StagePre L (k + 1) := ⟨some ⟨k, by omega⟩, Nat.lt_succ_self k⟩
      let stepStage (s : StagePre L k) : StagePre L (k + 1) :=
        ⟨s.1, by
          rcases s with ⟨_ | l, hs⟩
          · trivial
          · exact Nat.lt_succ_of_lt hs⟩
      let restrict :
          ((s : StagePre L (k + 1)) → GTransNetStageSpace d L widths s.1) →
          ((s : StagePre L k) → GTransNetStageSpace d L widths s.1) :=
        fun q s ↦ q (stepStage s)
      let g : ((s : StagePre L (k + 1)) → GTransNetStageSpace d L widths s.1) →
          Fin (widths ⟨k + 1, hk⟩) → ℝ :=
        fun q i ↦ Real.tanh (∑ j : Fin (widths ⟨k, by omega⟩),
          (q sl) i j * g₀ (restrict q) j)
      refine ⟨g, ?_, ?_⟩
      · refine Measurable.of_eval fun i ↦ measurable_tanh.comp ?_
        refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
        have hw : Measurable (fun q :
            (s : StagePre L (k + 1)) → GTransNetStageSpace d L widths s.1 ↦ (q sl) i j) :=
          (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply sl))
        have hrestrict : Measurable restrict :=
          Measurable.of_eval fun s ↦ measurable_pi_apply (stepStage s)
        exact hw.mul ((measurable_pi_apply j).comp (hg₀_meas.comp hrestrict))
      · intro ω
        ext i
        have hprev := congrFun (hg₀_eq ω)
        simp only [g, GTransNet.layerAct_eq_tanh, GTransNet.layerPreAct_succ, canonicalGTransNet,
          Matrix.of_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrArg (ω (some ⟨k, by omega⟩) i j * ·) (hprev j)

private lemma indepFun_canonical_weight_layerAct {d L : ℕ} [NeZero d] [NeZero L]
    {widths : Fin L → ℕ} (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ)
    (shape : Fin (widths 0) → ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k + 1 < L) :
    IndepFun (fun ω ↦ (canonicalGTransNet center radius shape ω).weight ⟨k, by omega⟩)
      (fun ω ↦ (canonicalGTransNet center radius shape ω).layerAct k (by omega) x)
      (canonicalGTransNetMeasure d L widths δ) := by
  let P := canonicalGTransNetMeasure d L widths δ
  have hindep_stages :
      iIndepFun (fun (s : Option (Fin (L - 1))) (ω : GTransNetParamSpace d L widths) ↦ ω s) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  let S : Set (Option (Fin (L - 1))) := {some ⟨k, by omega⟩}
  let T : Set (Option (Fin (L - 1))) := StagePre L k
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    simp only [S, Set.mem_singleton_iff] at hs1
    subst hs1
    simp only [T, StagePre, Set.mem_ofPred_eq] at hs2
    omega
  have hindep_ST :
      Indep (⨆ s ∈ S, MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω s)
        inferInstance)
        (⨆ s ∈ T, MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω s)
          inferInstance) P :=
    ProbabilityTheory.indep_iSup_of_disjoint
      (fun s ↦ (measurable_pi_apply s).comap_le) hindep_stages.iIndep hdisj
  have h_le1 :
      MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω (some ⟨k, by omega⟩))
        inferInstance ≤
      ⨆ s ∈ S, MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω s)
        inferInstance :=
    le_iSup₂ (f := fun s (_ : s ∈ S) ↦
      MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω s) inferInstance)
      (some ⟨k, by omega⟩) rfl
  have h_le2 :
      MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ fun s : T ↦ ω s.1)
        inferInstance ≤
      ⨆ s ∈ T, MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω s)
        inferInstance := by
    let mT := ⨆ s ∈ T, MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω s)
      inferInstance
    change MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ fun s : T ↦ ω s.1)
      inferInstance ≤ mT
    have hm :
        @Measurable (GTransNetParamSpace d L widths)
          ((s : T) → GTransNetStageSpace d L widths s.1) mT inferInstance
          (fun ω s ↦ ω s.1) :=
      @Measurable.of_eval _ _ _ mT _ (fun ω s ↦ ω s.1) fun s : T ↦
        measurable_iff_comap_le.mpr
          (le_iSup₂ (f := fun t (_ : t ∈ T) ↦
            MeasurableSpace.comap (fun ω : GTransNetParamSpace d L widths ↦ ω t) inferInstance)
            s.1 s.2)
    exact measurable_iff_comap_le.mp hm
  have hindep_coord_pre :
      IndepFun (fun ω : GTransNetParamSpace d L widths ↦ ω (some ⟨k, by omega⟩))
        (fun ω : GTransNetParamSpace d L widths ↦ fun s : T ↦ ω s.1) P := by
    rw [ProbabilityTheory.IndepFun_iff]
    intro t1 t2 ht1 ht2
    exact (ProbabilityTheory.Indep_iff _ _ _).1 hindep_ST t1 t2 (h_le1 t1 ht1) (h_le2 t2 ht2)
  rcases layerAct_factors_stagePre center radius shape x k (by omega) with ⟨g, hg_meas, hg_eq⟩
  have hact_eq : (fun ω ↦ (canonicalGTransNet center radius shape ω).layerAct k (by omega) x) =
      g ∘ (fun ω : GTransNetParamSpace d L widths ↦ fun s : T ↦ ω s.1) := by
    ext ω i
    exact congrFun (hg_eq ω) i
  have hmat :
      (fun ω ↦ (canonicalGTransNet center radius shape ω).weight ⟨k, by omega⟩) =
        Matrix.of ∘ (fun ω : GTransNetParamSpace d L widths ↦ ω (some ⟨k, by omega⟩)) := rfl
  rw [hmat, hact_eq]
  exact hindep_coord_pre.comp
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i))
    hg_meas

private lemma isCentrallySymmetric_canonical_weight_raw {d L : ℕ} [NeZero d] [NeZero L]
    {widths : Fin L → ℕ} (δ : ℝ) (k : ℕ) (hk : k + 1 < L) :
    IsCentrallySymmetric (F := Fin (widths ⟨k + 1, hk⟩) → Fin (widths ⟨k, by omega⟩) → ℝ)
      (canonicalGTransNetMeasure d L widths δ)
      (fun ω : GTransNetParamSpace d L widths ↦ ω (some ⟨k, by omega⟩)) := by
  let P := canonicalGTransNetMeasure d L widths δ
  let M := widths ⟨k + 1, hk⟩
  let N := widths ⟨k, by omega⟩
  let v : ℝ≥0 := Real.toNNReal (δ / (N : ℝ))
  have hmp_wl :
      MeasurePreserving (fun ω : GTransNetParamSpace d L widths ↦ ω (some ⟨k, by omega⟩)) P
        (canonicalStageMeasure d L widths δ (some ⟨k, by omega⟩)) :=
    measurePreserving_eval (canonicalStageMeasure d L widths δ) (some ⟨k, by omega⟩)
  have hlayer_symm :
      IsCentrallySymmetric (canonicalStageMeasure d L widths δ (some ⟨k, by omega⟩))
        (id : (Fin M → Fin N → ℝ) → Fin M → Fin N → ℝ) := by
    rw [isCentrallySymmetric_def]
    refine ⟨aemeasurable_id, ?_⟩
    have hneg_outer :
        (fun f : Fin M → Fin N → ℝ ↦ -id f) = (fun x i ↦ -x i) := rfl
    rw [Measure.map_id, hneg_outer]
    dsimp only [canonicalStageMeasure]
    rw [Measure.pi_map_pi (f := fun _ x ↦ -x) fun _ ↦ measurable_neg.aemeasurable]
    congr 1
    funext i
    have hneg_inner :
        (fun row : Fin N → ℝ ↦ -row) = (fun x j ↦ -x j) := rfl
    rw [hneg_inner, Measure.pi_map_pi (f := fun _ x ↦ -x) fun _ ↦ measurable_neg.aemeasurable]
    congr 1
    funext j
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  rw [isCentrallySymmetric_def]
  refine ⟨hmp_wl.measurable.aemeasurable, ?_⟩
  have hneg :
      P.map (fun ω : GTransNetParamSpace d L widths ↦ -ω (some ⟨k, by omega⟩)) =
        (P.map (fun ω ↦ ω (some ⟨k, by omega⟩))).map (fun f : Fin M → Fin N → ℝ ↦ -f) := by
    rw [Measure.map_map measurable_neg hmp_wl.measurable]
    rfl
  rw [hneg, hmp_wl.map_eq]
  rcases (isCentrallySymmetric_def _ _).mp hlayer_symm with ⟨_, hsym⟩
  simpa using hsym

/-- **Canonical Joint Non-Vacuity Theorem**: On the canonical product probability space
`canonicalGTransNetMeasure d L widths δ`, `canonicalGTransNet center radius shape` satisfies
every hypothesis of Lemma 1, Theorem 2, and Theorem 3 simultaneously (with `σ0 = 1`), yielding
zero-mean and geometrically bounded variance propagation `Var[ψ^{(k+1)}_i(x)] ≤ δ ^ k` for all
hidden layers `k < L`. -/
theorem canonicalGTransNet_satisfies_hypotheses {d L : ℕ} [NeZero d] [NeZero L]
    {widths : Fin L → ℕ} (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ)
    (shape : Fin (widths 0) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin d)) :
    let P := canonicalGTransNetMeasure d L widths δ
    let net := canonicalGTransNet center radius shape
    (∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x m) ∧
      ∫ ω, (net ω).layerAct 0 (NeZero.pos L) x m ∂P = 0) ∧
    (∀ (k : ℕ) (hk : k < L) (i : Fin (widths ⟨k, hk⟩)),
      ∫ ω, (net ω).layerPreAct k hk x i ∂P = 0 ∧
      ∫ ω, (net ω).layerAct k hk x i ∂P = 0) ∧
    (∀ (k : ℕ) (hk : k < L) (i : Fin (widths ⟨k, hk⟩)),
      ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct k hk x i) P ≤ δ ^ k) := by
  intro P net
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmp_none :
      MeasurePreserving (fun ω : GTransNetParamSpace d L widths ↦ ω none) P
        (canonicalStageMeasure d L widths δ none) :=
    measurePreserving_eval (canonicalStageMeasure d L widths δ) none
  have hmp_dir : ∀ m : Fin (widths 0),
      MeasurePreserving (fun ω : GTransNetParamSpace d L widths ↦ (net ω).dir m) P
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := fun m ↦
    (measurePreserving_eval _ m).comp (measurePreserving_fst.comp hmp_none)
  have hmp_off : ∀ m : Fin (widths 0),
      MeasurePreserving (fun ω : GTransNetParamSpace d L widths ↦ (net ω).offset m) P
        (TauCeti.Probability.uniformMeasure (-1) 1) := fun m ↦
    (measurePreserving_eval _ m).comp (measurePreserving_snd.comp hmp_none)
  have hdir_symm : ∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ ((net ω).dir m : EuclideanSpace ℝ (Fin d))) := by
    intro m
    rcases (isCentrallySymmetric_def _ _).mp
      (isCentrallySymmetric_coe_uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) with ⟨_, hsym⟩
    rw [isCentrallySymmetric_def]
    refine ⟨measurable_subtype_coe.comp_aemeasurable (hmp_dir m).measurable.aemeasurable, ?_⟩
    have h1 : P.map (fun ω ↦ ((net ω).dir m : EuclideanSpace ℝ (Fin d))) =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            (u : EuclideanSpace ℝ (Fin d))) := by
      rw [← (hmp_dir m).map_eq, Measure.map_map measurable_subtype_coe (hmp_dir m).measurable]
      rfl
    have h2 : P.map (fun ω ↦ -((net ω).dir m : EuclideanSpace ℝ (Fin d))) =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            -(u : EuclideanSpace ℝ (Fin d))) := by
      rw [← (hmp_dir m).map_eq]
      exact (Measure.map_map (Measurable.neg measurable_subtype_coe) (hmp_dir m).measurable).symm
    rw [h1, h2, hsym]
  have hoff_symm : ∀ m : Fin (widths 0), IsCentrallySymmetric P (fun ω ↦ (net ω).offset m) := by
    intro m
    rcases (isCentrallySymmetric_def _ _).mp
      (isCentrallySymmetric_id_uniformMeasure_symm 1) with ⟨_, hsym⟩
    rw [isCentrallySymmetric_def]
    refine ⟨(hmp_off m).measurable.aemeasurable, ?_⟩
    have h1 : P.map (fun ω ↦ (net ω).offset m) = TauCeti.Probability.uniformMeasure (-1) 1 :=
      (hmp_off m).map_eq
    have h2 : P.map (fun ω ↦ -(net ω).offset m) =
        (TauCeti.Probability.uniformMeasure (-1) 1).map (fun r : ℝ ↦ -r) := by
      rw [← (hmp_off m).map_eq]
      exact (Measure.map_map measurable_neg (hmp_off m).measurable).symm
    rw [h2, h1]
    simpa using hsym
  have hindep_dir_off :
      IndepFun (fun ω : GTransNetParamSpace d L widths ↦ (ω none).1)
        (fun ω : GTransNetParamSpace d L widths ↦ (ω none).2) P := by
    refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp hmp_none.measurable).aemeasurable
      (measurable_snd.comp hmp_none.measurable).aemeasurable).2 ?_
    have hmap1 : P.map (Prod.fst ∘ fun ω : GTransNetParamSpace d L widths ↦ ω none) =
        Measure.pi fun _ : Fin (widths 0) ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
      (measurePreserving_fst.comp hmp_none).map_eq
    have hmap2 : P.map (Prod.snd ∘ fun ω : GTransNetParamSpace d L widths ↦ ω none) =
        Measure.pi fun _ : Fin (widths 0) ↦
          TauCeti.Probability.uniformMeasure (-1) 1 :=
      (measurePreserving_snd.comp hmp_none).map_eq
    rw [hmap1, hmap2]
    exact hmp_none.map_eq
  have hpair_symm : ∀ m : Fin (widths 0),
      AEMeasurable (fun ω ↦ (((net ω).dir m : EuclideanSpace ℝ (Fin d)), (net ω).offset m)) P ∧
      P.map (fun ω ↦ (-((net ω).dir m : EuclideanSpace ℝ (Fin d)), -(net ω).offset m)) =
        P.map (fun ω ↦ (((net ω).dir m : EuclideanSpace ℝ (Fin d)), (net ω).offset m)) := by
    intro m
    have hindep_mo :
        IndepFun (fun ω ↦ ((net ω).dir m : EuclideanSpace ℝ (Fin d)))
          (fun ω ↦ (net ω).offset m) P :=
      hindep_dir_off.comp (measurable_subtype_coe.comp (measurable_pi_apply m))
        (measurable_pi_apply m)
    exact (isCentrallySymmetric_def _ _).mp
      ((hdir_symm m).prod_of_indepFun (hoff_symm m) hindep_mo)
  have h0_pre_symm : ∀ m : Fin (widths 0),
      IsCentrallySymmetric P (fun ω ↦ (net ω).layerPreAct 0 (NeZero.pos L) x m) := fun m ↦
    firstLayerPreAct_centrallySymmetric net center radius shape
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) m (hpair_symm m).1 (hpair_symm m).2 x
  have hstep : ∀ (k : ℕ) (hk : k + 1 < L),
      AEMeasurable (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) P ∧
      P.map (fun ω ↦ (-(net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) =
        P.map (fun ω ↦ ((net ω).weight ⟨k, by omega⟩, (net ω).layerAct k (by omega) x)) := by
    intro k hk
    let l : Fin (L - 1) := ⟨k, by omega⟩
    have hw_raw :=
      isCentrallySymmetric_canonical_weight_raw (d := d) (widths := widths) δ k hk
    rcases layerAct_factors_stagePre center radius shape x k (by omega) with
      ⟨g, hg_meas, hg_eq⟩
    have ha_meas_strict : Measurable (fun ω ↦ (net ω).layerAct k (by omega) x) := by
      have hfn : (fun ω ↦ (net ω).layerAct k (by omega) x) =
          g ∘ (fun ω : GTransNetParamSpace d L widths ↦ fun s : StagePre L k ↦ ω s.1) := by
        ext ω i; exact congrFun (hg_eq ω) i
      rw [hfn]
      exact hg_meas.comp (Measurable.of_eval fun s : StagePre L k ↦ measurable_pi_apply s.1)
    have ha_meas : AEMeasurable (fun ω ↦ (net ω).layerAct k (by omega) x) P :=
      ha_meas_strict.aemeasurable
    have hindep_wa := indepFun_canonical_weight_layerAct center radius shape δ x k hk
    have hmat_meas :
        Measurable
          (Matrix.of : (Fin (widths ⟨k + 1, hk⟩) → Fin (widths ⟨k, by omega⟩) → ℝ) →
            Matrix (Fin (widths ⟨k + 1, hk⟩)) (Fin (widths ⟨k, by omega⟩)) ℝ) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hw_meas_strict :
        Measurable (fun ω : GTransNetParamSpace d L widths ↦ (net ω).weight l) :=
      hmat_meas.comp (measurable_pi_apply (some l))
    refine ⟨hw_meas_strict.aemeasurable.prodMk ha_meas, ?_⟩
    have hindep_raw :
        IndepFun (fun ω : GTransNetParamSpace d L widths ↦ ω (some l))
          (fun ω ↦ (net ω).layerAct k (by omega) x) P := by
      have h_id : (fun ω ↦ (net ω).weight l) =
          Matrix.of ∘ (fun ω : GTransNetParamSpace d L widths ↦ ω (some l)) := rfl
      rw [h_id] at hindep_wa
      exact hindep_wa.comp hmat_meas measurable_id
    have hraw_pair := hw_raw.fst_neg_prod_of_indepFun ha_meas hindep_raw
    let liftMat :
        (Fin (widths ⟨k + 1, hk⟩) → Fin (widths ⟨k, by omega⟩) → ℝ) ×
          (Fin (widths ⟨k, by omega⟩) → ℝ) →
        Matrix (Fin (widths ⟨k + 1, hk⟩)) (Fin (widths ⟨k, by omega⟩)) ℝ ×
          (Fin (widths ⟨k, by omega⟩) → ℝ) :=
      fun p ↦ (Matrix.of p.1, p.2)
    have hlift_meas : Measurable liftMat :=
      (hmat_meas.comp measurable_fst).prodMk measurable_snd
    have h1 :
        P.map (fun ω ↦ (-(net ω).weight l, (net ω).layerAct k (by omega) x)) =
          (P.map (fun ω ↦ (-ω (some l), (net ω).layerAct k (by omega) x))).map
            liftMat := by
      have hf1 : Measurable (fun ω : GTransNetParamSpace d L widths ↦
          (-ω (some l), (net ω).layerAct k (by omega) x)) :=
        (measurable_neg.comp (measurable_pi_apply (some l))).prodMk ha_meas_strict
      rw [Measure.map_map hlift_meas hf1]
      rfl
    have h2 :
        P.map (fun ω ↦ ((net ω).weight l, (net ω).layerAct k (by omega) x)) =
          (P.map (fun ω ↦ (ω (some l), (net ω).layerAct k (by omega) x))).map
            liftMat := by
      rw [Measure.map_map hlift_meas
        ((measurable_pi_apply (some l)).prodMk ha_meas_strict)]
      rfl
    rw [h1, h2, hraw_pair]
  have h0_meas : ∀ j : Fin (widths 0),
      AEMeasurable (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x j) P := by
    intro j
    rcases layerAct_factors_stagePre center radius shape x 0 (NeZero.pos L) with
      ⟨g, hg_meas, hg_eq⟩
    have hfn : (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x j) =
        fun ω ↦ g (fun s : StagePre L 0 ↦ ω s.1) j := by
      ext ω; exact congrFun (hg_eq ω) j
    rw [hfn]
    exact ((measurable_pi_apply j).comp
      (hg_meas.comp (Measurable.of_eval fun s ↦ measurable_pi_apply s.1))).aemeasurable
  have h0_var : ∀ j : Fin (widths 0),
      ProbabilityTheory.variance (fun ω ↦ (net ω).layerAct 0 (NeZero.pos L) x j) P ≤ 1 ^ 2 := by
    intro j
    rw [one_pow]
    exact firstLayerAct_variance_le_one net x j (h0_meas j)
  have hW_law : ∀ (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩))
      (j : Fin (widths ⟨k, by omega⟩)),
      HasLaw (fun ω ↦ (net ω).weight ⟨k, by omega⟩ i j)
        (ProbabilityTheory.gaussianReal 0
          ⟨δ / (widths ⟨k, by omega⟩ : ℝ), div_nonneg hδ (Nat.cast_nonneg _)⟩) P := by
    intro k hk i j
    let l : Fin (L - 1) := ⟨k, by omega⟩
    let v : ℝ≥0 := Real.toNNReal (δ / (widths ⟨l.1, by omega⟩ : ℝ))
    have hv_eq : v = ⟨δ / (widths ⟨k, by omega⟩ : ℝ), div_nonneg hδ (Nat.cast_nonneg _)⟩ := by
      ext
      exact Real.coe_toNNReal _ (div_nonneg hδ (Nat.cast_nonneg _))
    have hmp : MeasurePreserving
        (fun ω : GTransNetParamSpace d L widths ↦ ω (some l) i j) P
        (ProbabilityTheory.gaussianReal 0 v) :=
      (measurePreserving_eval (fun _ : Fin (widths ⟨l.1, by omega⟩) ↦
          ProbabilityTheory.gaussianReal 0 v) j).comp
        ((measurePreserving_eval (fun _ : Fin (widths ⟨l.1 + 1, by omega⟩) ↦
            Measure.pi fun _ : Fin (widths ⟨l.1, by omega⟩) ↦
              ProbabilityTheory.gaussianReal 0 v) i).comp
          (measurePreserving_eval (canonicalStageMeasure d L widths δ) (some l)))
    rw [← hv_eq]
    exact hmp.hasLaw
  have h_row : ∀ (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩)),
      IndepFun (fun ω j ↦ (net ω).weight ⟨k, by omega⟩ i j)
        (fun ω j ↦ (net ω).layerAct k (by omega) x j) P := by
    intro k hk i
    exact (indepFun_canonical_weight_layerAct center radius shape δ x k hk).comp
      (measurable_pi_apply i) measurable_id
  have h_indep : ∀ (k : ℕ) (hk : k + 1 < L) (i : Fin (widths ⟨k + 1, hk⟩)),
      iIndepFun (fun j ω ↦ (net ω).weight ⟨k, by omega⟩ i j) P := by
    intro k hk i
    let l : Fin (L - 1) := ⟨k, by omega⟩
    let v : ℝ≥0 := Real.toNNReal (δ / (widths ⟨l.1, by omega⟩ : ℝ))
    let μ_row : Fin (widths ⟨l.1, by omega⟩) → Measure ℝ := fun _ ↦
      ProbabilityTheory.gaussianReal 0 v
    have hmp : MeasurePreserving
        (fun ω : GTransNetParamSpace d L widths ↦ ω (some l) i) P
        (Measure.pi μ_row) :=
      (measurePreserving_eval (fun _ : Fin (widths ⟨l.1 + 1, by omega⟩) ↦ Measure.pi μ_row) i).comp
        (measurePreserving_eval (canonicalStageMeasure d L widths δ) (some l))
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      fun j ↦ (hW_law k hk i j).aemeasurable).2 ?_
    change P.map (fun ω ↦ ω (some l) i) =
      Measure.pi fun j ↦ P.map (fun ω ↦ ω (some l) i j)
    rw [hmp.map_eq]
    congr 1
    ext j s
    exact congrFun (congrArg DFunLike.coe ((measurePreserving_eval μ_row j).comp hmp).map_eq.symm) s
  have hvar := layerAct_variance_le net x hδ h0_meas h0_var
    (fun k hk j ↦ layerAct_integral_eq_zero net x h0_pre_symm hstep k hk j)
    hW_law h_row h_indep
  refine ⟨fun m ↦ ⟨?_, ?_⟩, fun k hk i ↦ ⟨?_, ?_⟩, fun k hk i ↦ ?_⟩
  · exact firstLayerAct_centrallySymmetric net center radius shape
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) m (hpair_symm m).1 (hpair_symm m).2 x
  · exact firstLayerAct_integral_eq_zero net center radius shape
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) m (hpair_symm m).1 (hpair_symm m).2 x
  · exact layerPreAct_integral_eq_zero net x h0_pre_symm hstep k hk i
  · exact layerAct_integral_eq_zero net x h0_pre_symm hstep k hk i
  · simpa [one_pow, mul_one] using (hvar k hk).2 i

end CanonicalInstantiation

end

end Papers.arxiv_2604_03020
