module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28235.BivariateTwoBoundedBranches

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bivariate Normal Model with Two Bounded Dimensions: Branch Distributions and Limits

Formalization of Section 3.2.3 (`Both dimensions bounded`, Eqs. `eq:interior_integral`,
`eq:edge1_integral`, `eq:VandUprime`, and `eq:corner_CDF`) of Reiersrud–Bertinelli Salucci–De
Bin–Brazzale (*Likelihood-Based Confidence Curves for Bounded Parameters*, `arXiv:2610.28235v1`),
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `interiorAngle`, `interiorDensity2D`, `interiorBranchIntegral`,
  `branchProbI_eq_interiorBranchIntegral`, `interiorWeightCorner`, `interiorAngle_zero`,
  `branchProbI_zero_of_nonneg`, `tendsto_branchProbI_atTop`: polar-coordinate integral for `C_I`,
  corner boundary value `w_I F_{χ²_2}(t)` at `μ = 0`, and deep-interior limit `F_{χ²_2}(t)`.
* `delta1`, `gammaEdge1`, `delta2`, `gammaEdge2`, `edge1BranchIntegral`, `edge2BranchIntegral`,
  `branchProbE1_eq_edge1BranchIntegral`, `branchProbE2_eq_edge2BranchIntegral`,
  `branchProbE1_zero_of_nonneg`, `branchProbE2_zero_of_nonneg`, `tendsto_branchProbE1_atTop`,
  `tendsto_branchProbE2_atTop`: 1D normal integrals for `C_{E_1}`, `C_{E_2}`, corner values
  `(1/4) F_{χ²_1}(t)` at `μ = 0`, and deep-interior vanishing.
* `cornerTransformMat`, `cornerCov3`, `cornerCov3_det`, `branchProb0_eq_multivariateGaussian3`,
  `cornerWeight`, `branchProb0_zero_of_nonneg`, `tendsto_branchProb0_atTop`,
  `cdf_qTwoBounded_zero_of_nonneg`, `tendsto_cdf_qTwoBounded_atTop`: singular trivariate normal
  CDF for `C_0`, Self–Liang (1987) Case 7 mixture at `μ = 0`, and deep-interior Wilks `χ²_2` limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory TauCeti.Probability Matrix Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Interior Branch Polar Integral, Corner Value, and Deep-Interior Limit -/

/-- Total angular span `A_I(r) = ∫₀^{2π} 1{μ + L r ω(φ) ≥ 0} dφ` in polar coordinates for the
interior branch `C_I` (Eq. `eq:interior_integral`). -/
def interiorAngle (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), Set.indicator
    {φ : ℝ | 0 ≤ μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 ∧
      0 ≤ μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1} (fun _ ↦ 1) φ

theorem interiorAngle_def :
    interiorAngle = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) ↦
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Set.indicator
        {φ : ℝ | 0 ≤ μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 ∧
          0 ≤ μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1}
        (fun _ ↦ 1) φ := by rfl

@[simp] theorem interiorAngle_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    interiorAngle σ₁ σ₂ ρ μ r = ∫ φ in (0 : ℝ)..(2 * Real.pi), Set.indicator
      {φ : ℝ | 0 ≤ μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 ∧
        0 ≤ μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1}
      (fun _ ↦ 1) φ := by rfl

private def polarPosSet (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Set ℝ :=
  {φ : ℝ | 0 ≤ μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 ∧
    0 ≤ μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1}

private def polarStrictSet (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Set ℝ :=
  {φ : ℝ | 0 < μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 ∧
    0 < μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1}

theorem interiorAngle_nonneg (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    0 ≤ interiorAngle σ₁ σ₂ ρ μ r :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) φ

private lemma measurableSet_polarPosSet (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    MeasurableSet (polarPosSet σ₁ σ₂ ρ μ r) := by
  have hrow : ∀ i : Fin 2, Continuous fun φ : ℝ ↦
      μ i + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) i := fun i ↦ by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; fun_prop
  exact (isClosed_le continuous_const (hrow 0)).measurableSet.inter
    (isClosed_le continuous_const (hrow 1)).measurableSet

theorem interiorAngle_le_two_pi (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    interiorAngle σ₁ σ₂ ρ μ r ≤ 2 * Real.pi := by
  change ∫ φ in (0 : ℝ)..(2 * Real.pi), (polarPosSet σ₁ σ₂ ρ μ r).indicator (fun _ ↦ (1 : ℝ)) φ ≤ _
  have hint1 : IntervalIntegrable ((polarPosSet σ₁ σ₂ ρ μ r).indicator (fun _ : ℝ ↦ (1 : ℝ)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator
      (measurableSet_polarPosSet σ₁ σ₂ ρ μ r))
  calc ∫ φ in (0 : ℝ)..(2 * Real.pi), (polarPosSet σ₁ σ₂ ρ μ r).indicator (fun _ ↦ (1 : ℝ)) φ
    _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 intervalIntegrable_const
          fun φ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    _ = 2 * Real.pi := by simp

/-- Isotropic 2D standard normal density `f_Y(r) = exp(-r² / 2) / (2π)` written in radial form. -/
def interiorDensity2D (r : ℝ) : ℝ := Real.exp (-r ^ 2 / 2) / (2 * Real.pi)
theorem interiorDensity2D_def :
    interiorDensity2D = fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) / (2 * Real.pi) := by rfl
@[simp] theorem interiorDensity2D_apply (r : ℝ) :
    interiorDensity2D r = Real.exp (-r ^ 2 / 2) / (2 * Real.pi) := by rfl

/-- Polar-coordinate radial integral `I_I(t; μ) = ∫₀^{√t} f_Y(r) A_I(r) r dr`
(Eq. `eq:interior_integral`). -/
def interiorBranchIntegral (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..Real.sqrt t, interiorDensity2D r * interiorAngle σ₁ σ₂ ρ μ r * r

theorem interiorBranchIntegral_def :
    interiorBranchIntegral = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      ∫ r in (0 : ℝ)..Real.sqrt t, interiorDensity2D r * interiorAngle σ₁ σ₂ ρ μ r * r := by rfl

@[simp] theorem interiorBranchIntegral_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : interiorBranchIntegral σ₁ σ₂ ρ μ t =
      ∫ r in (0 : ℝ)..Real.sqrt t, interiorDensity2D r * interiorAngle σ₁ σ₂ ρ μ r * r := by rfl

private lemma measurableSet_qTwoBounded_le {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    MeasurableSet {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t} :=
  measurableSet_le (measurable_qTwoBounded hσ₁ hσ₂ hρ μ) (measurable_const (a := t))

private lemma measurable_euclideanAffine {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin x + b :=
  (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable

private lemma measureReal_eq_preimage_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {Q : Measure β} {f : α → β} (hf : Measurable f) (hlaw : P.map f = Q)
    {s : Set β} {t : Set α} (hs : MeasurableSet s) (hpre : f ⁻¹' s = t) :
    Q.real s = P.real t := by rw [← hlaw, map_measureReal_apply hf hs, hpre]

private lemma mahalanobisForm_bivarCov_bivarCholesky {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (y : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) ((bivarCholesky σ₁ σ₂ ρ).toEuclideanLin y) =
      (y 0) ^ 2 + (y 1) ^ 2 := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hρ
  have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have h0 : ((bivarCholesky σ₁ σ₂ ρ).toEuclideanLin y) 0 = σ₁ * y 0 := by
    simp [Matrix.toLpLin_apply, mulVec, dotProduct]
  have h1' : ((bivarCholesky σ₁ σ₂ ρ).toEuclideanLin y) 1 =
      ρ * σ₂ * y 0 + σ₂ * √(1 - ρ ^ 2) * y 1 := by simp [Matrix.toLpLin_apply, mulVec, dotProduct]
  rw [mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ, h0, h1', precA_apply, precB_apply, precC_apply]
  field_simp [hσ₁.ne', hσ₂.ne', h1.ne']; linear_combination (y 1) ^ 2 * hsq

private lemma trig_linear_eq_zero_countable {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {φ : ℝ | a * Real.cos φ + b * Real.sin φ = c}.Countable := by
  have hquad_ne : a ^ 2 + b ^ 2 ≠ 0 := by rcases hab with ha | hb <;> positivity
  let P : Polynomial ℝ := Polynomial.C (a ^ 2 + b ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C (2 * a * c) * Polynomial.X + Polynomial.C (c ^ 2 - b ^ 2)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval 1 + p.eval (-1) - 2 * p.eval 0) h0
    simp only [P, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
    exact hquad_ne (by linarith)
  let R : Set ℝ := {x : ℝ | (a ^ 2 + b ^ 2) * x ^ 2 - 2 * a * c * x + (c ^ 2 - b ^ 2) = 0}
  have hroots : R.Finite :=
    (P.roots.toFinset.finite_toSet).subset fun x (hx : _ = 0) ↦ by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; exact hx
  have hsub : {φ : ℝ | a * Real.cos φ + b * Real.sin φ = c} ⊆ ⋃ x ∈ R, Real.cos ⁻¹' {x} := by
    intro φ (hφ : a * Real.cos φ + b * Real.sin φ = c)
    refine Set.mem_iUnion₂.mpr ⟨Real.cos φ, ?_, Set.mem_preimage.mpr (Set.mem_singleton _)⟩
    change (a ^ 2 + b ^ 2) * Real.cos φ ^ 2 - 2 * a * c * Real.cos φ + (c ^ 2 - b ^ 2) = 0
    have hsq : (b * Real.sin φ) ^ 2 = (c - a * Real.cos φ) ^ 2 := by
      rw [show b * Real.sin φ = c - a * Real.cos φ by linarith]
    calc (a ^ 2 + b ^ 2) * Real.cos φ ^ 2 - 2 * a * c * Real.cos φ + (c ^ 2 - b ^ 2)
      _ = (c - a * Real.cos φ) ^ 2 - (b * Real.sin φ) ^ 2 +
            b ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2 - 1) := by ring
      _ = 0 := by rw [hsq, Real.cos_sq_add_sin_sq]; ring
  refine Set.Countable.mono hsub (hroots.countable.biUnion fun x _ ↦ ?_)
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · have hcos_eq : Real.cos ⁻¹' {x} =
        (⋃ k : ℤ, {2 * k * Real.pi + Real.arccos x}) ∪
          (⋃ k : ℤ, {2 * k * Real.pi - Real.arccos x}) := by
      ext φ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion]
      conv_lhs => rw [← Real.cos_arccos hx.1 hx.2, eq_comm, Real.cos_eq_cos_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ hk.elim (fun h ↦ Or.inl ⟨k, h⟩) (fun h ↦ Or.inr ⟨k, h⟩),
        fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ ⟨k, Or.inl hk⟩) (fun ⟨k, hk⟩ ↦ ⟨k, Or.inr hk⟩)⟩
    rw [hcos_eq]; exact (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
      (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  · exact (Set.eq_empty_of_forall_notMem (s := Real.cos ⁻¹' {x}) fun φ (hφ : Real.cos φ = x) ↦
      hx ⟨(Real.neg_one_le_cos φ).trans_eq hφ, hφ.symm.trans_le (Real.cos_le_one φ)⟩) ▸
      Set.countable_empty

private lemma polarStrict_ae_eq_polarPos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ φ : ℝ, φ ∈ polarStrictSet σ₁ σ₂ ρ μ r ↔ φ ∈ polarPosSet σ₁ σ₂ ρ μ r := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hρ
  have hrow0 : {φ : ℝ | μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 = 0} =
      {φ : ℝ | (σ₁ * r) * Real.cos φ + 0 * Real.sin φ = -μ 0} := by
    ext φ; simp only [Set.mem_ofPred_eq, mulVec, dotProduct, Fin.sum_univ_two, bivarCholesky_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hrow1 : {φ : ℝ | μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1 = 0} =
      {φ : ℝ | (ρ * σ₂ * r) * Real.cos φ + (σ₂ * √(1 - ρ ^ 2) * r) * Real.sin φ = -μ 1} := by
    ext φ; simp only [Set.mem_ofPred_eq, mulVec, dotProduct, Fin.sum_univ_two, bivarCholesky_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hunion : volume
      ({φ : ℝ | μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 0 = 0} ∪
        {φ : ℝ | μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ !₂[r * Real.cos φ, r * Real.sin φ]) 1 = 0}) = 0 :=
    measure_union_null
      (hrow0 ▸ (trig_linear_eq_zero_countable (Or.inl (mul_pos hσ₁ hr).ne')).measure_zero _)
      (hrow1 ▸ (trig_linear_eq_zero_countable
        (Or.inr (mul_pos (mul_pos hσ₂ (Real.sqrt_pos.mpr h1)) hr).ne')).measure_zero _)
  filter_upwards [compl_mem_ae_iff.mpr hunion] with φ hφ
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hφ
  simp only [polarStrictSet, polarPosSet, Set.mem_ofPred_eq, le_iff_lt_or_eq,
    eq_comm (a := (0 : ℝ)), hφ.1, hφ.2, or_false]

private lemma integrable_stdGaussianDensity2 :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) volume := by
  have hprob : IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin 2))) := inferInstance
  rw [TauCeti.Probability.stdGaussian_eq_withDensity] at hprob
  have hlt : (volume.withDensity fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) Set.univ < ⊤ := IsFiniteMeasure.measure_univ_lt_top
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hlt
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hlt
  refine ⟨(by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (by positivity)]; exact hlt

/-- Exact polar-coordinate integral representation of the interior branch contribution `I_I(t; μ)`
for `σ₁ > 0`, `σ₂ > 0`, `|ρ| < 1`, and `t ≥ 0` (Eq. `eq:interior_integral`). -/
theorem branchProbI_eq_interiorBranchIntegral {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    branchProbI σ₁ σ₂ ρ μ t = interiorBranchIntegral σ₁ σ₂ ρ μ t := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {y | (y 0) ^ 2 + (y 1) ^ 2 ≤ t ∧
    0 < μ 0 + (bivarCholesky σ₁ σ₂ ρ *ᵥ y) 0 ∧ 0 < μ 1 + (bivarCholesky σ₁ σ₂ ρ *ᵥ y) 1}
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    (bivarCholesky σ₁ σ₂ ρ).toEuclideanLin y + μ
  have hpre : T ⁻¹' {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchInterior} = A := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_branchInterior_iff, A, T]
    have hc : ∀ i : Fin 2, ((bivarCholesky σ₁ σ₂ ρ).toEuclideanLin y + μ) i =
        μ i + (bivarCholesky σ₁ σ₂ ρ *ᵥ y) i := fun i ↦ by simp [Matrix.toLpLin_apply, add_comm]
    rw [hc 0, hc 1]; refine ⟨fun ⟨hq, hx0, hx1⟩ ↦ ?_, fun ⟨hsq, hx0, hx1⟩ ↦ ?_⟩
    · rw [qTwoBounded_eq_of_mem_branchInterior σ₁ σ₂ ρ μ
        ((mem_branchInterior_iff _).mpr ⟨by rw [hc 0]; exact hx0, by rw [hc 1]; exact hx1⟩),
        add_sub_cancel_right, mahalanobisForm_bivarCov_bivarCholesky hσ₁ hσ₂ hρ] at hq
      exact ⟨hq, hx0, hx1⟩
    · rw [qTwoBounded_eq_of_mem_branchInterior σ₁ σ₂ ρ μ
        ((mem_branchInterior_iff _).mpr ⟨by rw [hc 0]; exact hx0, by rw [hc 1]; exact hx1⟩),
        add_sub_cancel_right, mahalanobisForm_bivarCov_bivarCholesky hσ₁ hσ₂ hρ]
      exact ⟨hsq, hx0, hx1⟩
  have hA_meas : MeasurableSet A := by
    have hcont : ∀ i : Fin 2, Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
        μ i + (bivarCholesky σ₁ σ₂ ρ *ᵥ y) i := fun i ↦ by
      simp only [mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
    exact ((isClosed_le ((PiLp.continuous_apply 2 _ 0).pow 2 |>.add
        ((PiLp.continuous_apply 2 _ 1).pow 2)) continuous_const).measurableSet).inter
      ((isOpen_lt continuous_const (hcont 0)).measurableSet.inter
        (isOpen_lt continuous_const (hcont 1)).measurableSet)
  have hstep1 : branchProbI σ₁ σ₂ ρ μ t =
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real A := by
    rw [branchProbI_apply]
    exact measureReal_eq_preimage_of_map (measurable_euclideanAffine _ _)
      (map_bivarCholesky_multivariateGaussian σ₁ σ₂ hρ.le μ)
      ((measurableSet_qTwoBounded_le hσ₁ hσ₂ hρ μ t).inter measurableSet_branchInterior) hpre
  have hdens : (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real A =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        A.indicator (fun y ↦ (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) y := by
    rw [multivariateGaussian_zero_one, TauCeti.Probability.stdGaussian_eq_withDensity,
      measureReal_def, withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hl_eq : (∫⁻ y : EuclideanSpace ℝ (Fin 2), A.indicator (fun y ↦ ENNReal.ofReal
        ((2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))) y) =
        ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (A.indicator (fun y ↦
          (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) y) :=
      lintegral_congr fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]
    rw [hl_eq,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_stdGaussianDensity2.indicator hA_meas)
        (Filter.Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) y),
      ENNReal.toReal_ofReal
        (integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) y)]
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_eq : ∀ p : ℝ × ℝ, e p = !₂[p.1, p.2] := fun p ↦ by
    ext i; fin_cases i <;> simp [e, MeasurableEquiv.finTwoArrow]
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  let f2 : ℝ × ℝ → ℝ := fun p ↦ ((fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) ⁻¹' A).indicator
      (fun q ↦ (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖!₂[q.1, q.2]‖ ^ 2 / 2)) p
  have hcomp_f2 : ∀ p : ℝ × ℝ, f2 p =
      A.indicator (fun y ↦ (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) (e p) := by
    intro p; dsimp only [f2]; rw [he_eq p]; by_cases hp : !₂[p.1, p.2] ∈ A <;> simp [hp]
  have hf2_int : Integrable f2 volume := by
    rw [show f2 = (A.indicator fun y ↦
        (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)) ∘ e from funext hcomp_f2]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (integrable_stdGaussianDensity2.indicator hA_meas)
  have hf2_meas : Measurable f2 :=
    ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖!₂[q.1, q.2]‖ ^ 2 / 2)).measurable).indicator
      ((funext fun p ↦ (he_eq p).symm : (fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) = e) ▸
        hA_meas.preimage e.measurable)
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f2 (polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← polarCoord_target]
    refine ⟨(continuous_fst.measurable.mul
      (hf2_meas.comp continuous_polarCoord_symm.measurable)).aestronglyMeasurable, ?_⟩
    have hlin : ∫⁻ p : ℝ × ℝ in polarCoord.target, ‖p.1 • f2 (polarCoord.symm p)‖ₑ =
        ∫⁻ p : ℝ × ℝ in polarCoord.target,
          ENNReal.ofReal p.1 • ENNReal.ofReal (f2 (polarCoord.symm p)) :=
      setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ by
        rw [smul_eq_mul, Real.eNorm_eq_ofReal (mul_nonneg hp.1.le
          (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)),
          ENNReal.ofReal_mul hp.1.le, smul_eq_mul]
    change (∫⁻ p : ℝ × ℝ in polarCoord.target, ‖p.1 • f2 (polarCoord.symm p)‖ₑ) < ⊤
    rw [hlin, lintegral_comp_polarCoord_symm (fun q ↦ ENNReal.ofReal (f2 q)),
      lintegral_congr fun q ↦ (Real.eNorm_eq_ofReal
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)).symm]; exact hf2_int.2
  rw [hstep1, hdens, ← hmp.integral_comp',
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hcomp_f2 p).symm),
    ← integral_comp_polarCoord_symm f2, polarCoord_target,
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hpol_int]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ φ in Ioo (-Real.pi) Real.pi, r • f2 (polarCoord.symm (r, φ))) =
        (Ioc (0 : ℝ) (Real.sqrt t)).indicator
          (fun s ↦ interiorDensity2D s * interiorAngle σ₁ σ₂ ρ μ s * s) r := fun r hr ↦ by
    rw [mem_Ioi] at hr
    have hnorm : ∀ φ : ℝ, ‖!₂[r * Real.cos φ, r * Real.sin φ]‖ ^ 2 = r ^ 2 := fun φ ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    have hconst : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      norm_num [Real.rpow_neg_one]
    have hpoint : ∀ φ : ℝ, r • f2 (polarCoord.symm (r, φ)) =
        (if r ≤ Real.sqrt t then interiorDensity2D r * r else 0) *
          (polarStrictSet σ₁ σ₂ ρ μ r).indicator (fun _ ↦ 1) φ := fun φ ↦ by
      have hsq_iff : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 ≤ t ↔ r ≤ Real.sqrt t := by
        have hcs : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
        rw [hcs]; exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h,
          fun h ↦ (sq_le_sq' (by linarith) h).trans (Real.sq_sqrt ht).le⟩
      simp only [polarCoord_symm_apply, smul_eq_mul]; dsimp only [f2]
      by_cases hrt : r ≤ Real.sqrt t
      · by_cases hφ : φ ∈ polarStrictSet σ₁ σ₂ ρ μ r
        · have hmem : (r * Real.cos φ, r * Real.sin φ) ∈ (fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) ⁻¹' A :=
            ⟨hsq_iff.mpr hrt, hφ.1, hφ.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hφ,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hrt),
            hnorm, hconst, interiorDensity2D_apply, div_eq_mul_inv]; ring
        · have hnmem : (r * Real.cos φ, r * Real.sin φ) ∉ (fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) ⁻¹' A :=
            fun hm ↦ hφ ⟨hm.2.1, hm.2.2⟩
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hφ, mul_zero, mul_zero]
      · have hnmem : (r * Real.cos φ, r * Real.sin φ) ∉ (fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) ⁻¹' A :=
          fun hm ↦ hrt (hsq_iff.mp hm.1)
        rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr fun h ↦ False.elim (hrt h),
          mul_zero, zero_mul]
    simp_rw [hpoint, integral_const_mul]
    by_cases hrt : r ≤ Real.sqrt t
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hrt),
        Set.indicator_of_mem (s := Ioc (0 : ℝ) (Real.sqrt t)) ⟨hr, hrt⟩]
      have hae : (polarStrictSet σ₁ σ₂ ρ μ r).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume]
          (polarPosSet σ₁ σ₂ ρ μ r).indicator (fun _ ↦ 1) := by
        filter_upwards [polarStrict_ae_eq_polarPos hσ₁ hσ₂ hρ μ hr] with φ hφ
        by_cases hm : φ ∈ polarStrictSet σ₁ σ₂ ρ μ r
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hφ.mp hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hφ.mpr hm)]
      rw [setIntegral_congr_ae measurableSet_Ioo (hae.mono fun _ h _ ↦ h),
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hper : Function.Periodic ((polarPosSet σ₁ σ₂ ρ μ r).indicator (fun _ ↦ (1 : ℝ)))
          (2 * Real.pi) := fun φ ↦ by
        simp only [Set.indicator_apply, polarPosSet, Set.mem_ofPred_eq,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
      rw [hshift]; change interiorDensity2D r * r * interiorAngle σ₁ σ₂ ρ μ r = _; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hrt h),
        Set.indicator_of_notMem (s := Ioc (0 : ℝ) (Real.sqrt t)) fun h ↦ hrt h.2, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg t), interiorBranchIntegral_apply]

/-- Corner interior weight `w_I(ρ) = 1 / 4 + arcsin(ρ) / (2π)` in Self & Liang (1987) Case 7. -/
def interiorWeightCorner (ρ : ℝ) : ℝ := 1 / 4 + Real.arcsin ρ / (2 * Real.pi)
theorem interiorWeightCorner_def :
    interiorWeightCorner = fun ρ : ℝ ↦ 1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by rfl
@[simp] theorem interiorWeightCorner_apply (ρ : ℝ) :
    interiorWeightCorner ρ = 1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by rfl

/-- At `μ = 0` and `r > 0`, `interiorAngle σ₁ σ₂ ρ 0 r = π / 2 + arcsin ρ`. -/
theorem interiorAngle_zero {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {r : ℝ} (hr : 0 < r) :
    interiorAngle σ₁ σ₂ ρ 0 r = Real.pi / 2 + Real.arcsin ρ := by
  have hρ_le := abs_le.mp hρ.le; have hρ_lt := abs_lt.mp hρ
  set α := Real.arcsin ρ
  have hα_gt : -(Real.pi / 2) < α := Real.neg_pi_div_two_lt_arcsin.mpr hρ_lt.1
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hρ_lt.2
  have hset : polarPosSet σ₁ σ₂ ρ 0 r = {φ : ℝ | 0 ≤ Real.cos φ ∧ 0 ≤ Real.sin (φ + α)} := by
    ext φ; simp only [polarPosSet, Set.mem_ofPred_eq, PiLp.zero_apply, zero_add, mulVec,
      dotProduct, Fin.sum_univ_two, bivarCholesky_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : σ₁ * (r * Real.cos φ) + 0 * (r * Real.sin φ) = (σ₁ * r) * Real.cos φ := by ring
    have h1 : ρ * σ₂ * (r * Real.cos φ) + σ₂ * √(1 - ρ ^ 2) * (r * Real.sin φ) =
        (σ₂ * r) * Real.sin (φ + α) := by
      rw [Real.sin_add, Real.sin_arcsin hρ_le.1 hρ_le.2, Real.cos_arcsin ρ]; ring
    rw [h0, h1, mul_nonneg_iff_of_pos_left (mul_pos hσ₁ hr),
      mul_nonneg_iff_of_pos_left (mul_pos hσ₂ hr)]
  change ∫ φ in (0 : ℝ)..(2 * Real.pi), (polarPosSet σ₁ σ₂ ρ 0 r).indicator (fun _ ↦ (1 : ℝ)) φ = _
  have hper : Function.Periodic
      (Set.indicator {φ : ℝ | 0 ≤ Real.cos φ ∧ 0 ≤ Real.sin (φ + α)} (fun _ ↦ (1 : ℝ)))
      (2 * Real.pi) := fun φ ↦ by
    have h2 : Real.sin (φ + 2 * Real.pi + α) = Real.sin (φ + α) := by
      rw [show φ + 2 * Real.pi + α = (φ + α) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.cos_add_two_pi, h2]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hshift
  rw [hset, hshift]
  have hae_int : Set.indicator {φ : ℝ | 0 ≤ Real.cos φ ∧ 0 ≤ Real.sin (φ + α)} (fun _ ↦ (1 : ℝ))
      =ᵐ[volume.restrict (Ioc (-Real.pi) Real.pi)]
      Set.indicator (Ioc (-α) (Real.pi / 2)) (fun _ ↦ 1) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-α))] with φ hne hφ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne; rw [mem_Ioc] at hφ
    have hcos_iff : 0 ≤ Real.cos φ ↔ -(Real.pi / 2) ≤ φ ∧ φ ≤ Real.pi / 2 := by
      refine ⟨fun hc ↦ ?_, fun ⟨h1, h2⟩ ↦ Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩⟩
      by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith : Real.pi / 2 < -φ)
          (by linarith : -φ < Real.pi + Real.pi / 2)
        rw [Real.cos_neg] at hneg; linarith
      · rcases eq_or_lt_of_le hφ.2 with rfl | hlt_pi
        · rw [Real.cos_pi] at hc; linarith
        · linarith
            [Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith : φ < Real.pi + Real.pi / 2)]
    have hiff : (0 ≤ Real.cos φ ∧ 0 ≤ Real.sin (φ + α)) ↔ φ ∈ Ioc (-α) (Real.pi / 2) := by
      rw [hcos_iff, mem_Ioc]
      refine ⟨fun ⟨⟨_, hhi⟩, hsin⟩ ↦ ⟨?_, hhi⟩, fun ⟨hlo, hhi⟩ ↦ ⟨⟨by linarith, hhi⟩, ?_⟩⟩
      · have hle : -α ≤ φ := by
          by_contra hlt; push Not at hlt
          linarith [Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : φ + α < 0)
            (by linarith : -Real.pi < φ + α)]
        exact lt_of_le_of_ne hle (fun h ↦ hne h.symm)
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    by_cases hm : φ ∈ Ioc (-α) (Real.pi / 2)
    · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
  rw [integral_congr_ae hae_int, setIntegral_indicator measurableSet_Ioc, setIntegral_const,
    smul_eq_mul, mul_one, Set.inter_eq_right.mpr (Ioc_subset_Ioc (by linarith) (by linarith)),
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ Real.pi / 2 - -α)]
  ring

/-- Boundary value of the interior branch at `μ = 0` for `t ≥ 0`:
`I_I(t; 0) = w_I(ρ) F_{χ²_2}(t)` (Self & Liang 1987, Case 7). -/
theorem branchProbI_zero_of_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    branchProbI σ₁ σ₂ ρ 0 t = interiorWeightCorner ρ * cdf (chiSquaredMeasure 2) t := by
  rw [branchProbI_eq_interiorBranchIntegral hσ₁ hσ₂ hρ 0 ht, interiorBranchIntegral_apply]
  have hcongr : Set.EqOn (fun r : ℝ ↦ interiorDensity2D r * interiorAngle σ₁ σ₂ ρ 0 r * r)
      (fun r : ℝ ↦ interiorWeightCorner ρ * (Real.exp (-r ^ 2 / 2) * r))
      (Set.uIoc 0 (Real.sqrt t)) := fun r hr ↦ by
    rw [Set.uIoc_of_le (Real.sqrt_nonneg t), mem_Ioc] at hr
    have ha := interiorAngle_zero hσ₁ hσ₂ hρ hr.1
    change interiorDensity2D r * interiorAngle σ₁ σ₂ ρ 0 r * r =
      interiorWeightCorner ρ * (Real.exp (-r ^ 2 / 2) * r)
    rw [ha, interiorDensity2D_apply, interiorWeightCorner_apply]
    field_simp [Real.two_pi_pos.ne']; ring
  have hftc : ∫ r in (0 : ℝ)..Real.sqrt t, Real.exp (-r ^ 2 / 2) * r = 1 - Real.exp (-t / 2) := by
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (Real.sqrt t),
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s ^ 2 / 2))
          (Real.exp (-r ^ 2 / 2) * r) r := fun r _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-r) r := by
        simpa [show -(2 * r) / 2 = -r by ring] using (hasDerivAt_pow 2 r).neg.div_const (2 : ℝ)
      convert (HasDerivAt.exp hd1).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r).intervalIntegrable _ _)]
    simp only [Real.sq_sqrt ht, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero]; ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul, hftc, TauCeti.Probability.chiSquaredMeasure_two,
    ProbabilityTheory.cdf_expMeasure_eq (by positivity : (0 : ℝ) < 1 / 2),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]; ring_nf

/-- Deep-interior limit of the interior branch: as `μ₁, μ₂ → ∞`, `I_I(t; μ) → F_{χ²_2}(t)`. -/
theorem tendsto_branchProbI_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ0 : Tendsto (fun n ↦ μ n 0) atTop atTop)
    (hμ1 : Tendsto (fun n ↦ μ n 1) atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ branchProbI σ₁ σ₂ ρ (μ n) t) atTop
      (nhds (cdf (chiSquaredMeasure 2) t)) := by
  let P₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivarCov σ₁ σ₂ ρ)
  let ones : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  have hind_real : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S →
      P₀.real S = ∫ z, S.indicator ones z ∂P₀ := fun S hS ↦ by
    dsimp only [ones]; rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]
  have hm_maha : MeasurableSet
      {z : EuclideanSpace ℝ (Fin 2) | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t} :=
    (isClosed_le (Continuous.inner continuous_id
      (bivarCov σ₁ σ₂ ρ)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous)
      continuous_const).measurableSet
  have hm_set : ∀ n : ℕ, MeasurableSet {z : EuclideanSpace ℝ (Fin 2) |
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t ∧ 0 < z 0 + μ n 0 ∧ 0 < z 1 + μ n 1} := fun n ↦
    hm_maha.inter ((isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).add continuous_const)).measurableSet.inter
      (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ 1).add continuous_const)).measurableSet)
  have hshift : ∀ n : ℕ, branchProbI σ₁ σ₂ ρ (μ n) t =
      ∫ z, {z | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t ∧
        0 < z 0 + μ n 0 ∧ 0 < z 1 + μ n 1}.indicator ones z ∂P₀ := fun n ↦ by
    let Tₙ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z + μ n
    have hmap : P₀.map Tₙ = multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ) := by
      simpa [P₀, Tₙ] using map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (bivarCov_posDef hσ₁ hσ₂ hρ).posSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) (μ n)
    have hpre : Tₙ ⁻¹' {x | qTwoBounded σ₁ σ₂ ρ (μ n) x ≤ t ∧ x ∈ branchInterior} =
        {z | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t ∧ 0 < z 0 + μ n 0 ∧ 0 < z 1 + μ n 1} := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_branchInterior_iff, Tₙ,
        Matrix.toLpLin_one, LinearMap.id_coe, id_eq, PiLp.add_apply]
      refine ⟨fun ⟨hq, hz0, hz1⟩ ↦ ?_, fun ⟨hm, hz0, hz1⟩ ↦ ?_⟩
      · rw [qTwoBounded_eq_of_mem_branchInterior σ₁ σ₂ ρ (μ n)
          ((mem_branchInterior_iff _).mpr ⟨hz0, hz1⟩), add_sub_cancel_right] at hq
        exact ⟨hq, hz0, hz1⟩
      · rw [qTwoBounded_eq_of_mem_branchInterior σ₁ σ₂ ρ (μ n)
          ((mem_branchInterior_iff _).mpr ⟨hz0, hz1⟩), add_sub_cancel_right]
        exact ⟨hm, hz0, hz1⟩
    rw [branchProbI_apply, ← hmap, map_measureReal_apply (f := Tₙ) (measurable_euclideanAffine _ _)
      (s := {x | qTwoBounded σ₁ σ₂ ρ (μ n) x ≤ t ∧ x ∈ branchInterior})
      ((measurableSet_qTwoBounded_le hσ₁ hσ₂ hρ (μ n) t).inter measurableSet_branchInterior),
      hpre, hind_real _ (hm_set n)]
  have hlim : cdf (chiSquaredMeasure 2) t =
      ∫ z, {z | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t}.indicator ones z ∂P₀ := by
    have hpre0 : qTwoUnbounded (bivarCov σ₁ σ₂ ρ) 0 ⁻¹' Iic t =
        {z | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t} := by ext z; simp [qTwoUnbounded_apply]
    rw [← map_qTwoUnbounded_multivariateGaussian (bivarCov_posDef hσ₁ hσ₂ hρ) 0, cdf_eq_real,
      map_measureReal_apply (measurable_qTwoUnbounded _ 0) measurableSet_Iic, hpre0]
    exact hind_real _ hm_maha
  simp_rw [hshift]; rw [hlim]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ aestronglyMeasurable_const.indicator (hm_set n)) (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hmz : mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t
  · rw [Set.indicator_of_mem hmz]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hμ0.eventually (eventually_gt_atTop (-z 0)),
      hμ1.eventually (eventually_gt_atTop (-z 1))] with n hn0 hn1
    exact (Set.indicator_of_mem (⟨hmz, by linarith, by linarith⟩ : z ∈
      {z | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t ∧
        0 < z 0 + μ n 0 ∧ 0 < z 1 + μ n 1}) ones).symm
  · rw [Set.indicator_of_notMem hmz]
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦
      (Set.indicator_of_notMem (fun (h : z ∈
        {z | mahalanobisForm (bivarCov σ₁ σ₂ ρ) z ≤ t ∧ 0 < z 0 + μ n 0 ∧ 0 < z 1 + μ n 1}) ↦
          hmz h.1) ones).symm)

/-! ### 2. Edge Branches: One-Dimensional Integrals, Corner Values, and Deep-Interior Vanishing -/

/-- Standardized first boundary distance `δ = μ₁ / σ₁` for edge branch `C_{E_1}`. -/
def delta1 (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ := μ 0 / σ₁
theorem delta1_def : delta1 = fun (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦ μ 0 / σ₁ := by rfl
@[simp] theorem delta1_apply (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    delta1 σ₁ μ = μ 0 / σ₁ := by rfl

/-- Standardized orthogonal offset `γ = (b μ₁ + c μ₂) / √c` for edge branch `C_{E_1}`. -/
def gammaEdge1 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ)
theorem gammaEdge1_def : gammaEdge1 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦
    (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ) := by rfl
@[simp] theorem gammaEdge1_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    gammaEdge1 σ₁ σ₂ ρ μ =
      (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1) / √(precC σ₁ σ₂ ρ) := by rfl

/-- Standardized second boundary distance `δ' = μ₂ / σ₂` for edge branch `C_{E_2}`
(Eq. `eq:VandUprime`). -/
def delta2 (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ := μ 1 / σ₂
theorem delta2_def : delta2 = fun (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦ μ 1 / σ₂ := by rfl
@[simp] theorem delta2_apply (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    delta2 σ₂ μ = μ 1 / σ₂ := by rfl

/-- Standardized orthogonal offset `γ' = (a μ₁ + b μ₂) / √a` for edge branch `C_{E_2}`
(Eq. `eq:VandUprime`). -/
def gammaEdge2 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ)
theorem gammaEdge2_def : gammaEdge2 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦
    (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ) := by rfl
@[simp] theorem gammaEdge2_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    gammaEdge2 σ₁ σ₂ ρ μ =
      (precA σ₁ σ₂ ρ * μ 0 + precB σ₁ σ₂ ρ * μ 1) / √(precA σ₁ σ₂ ρ) := by rfl

private lemma delta1_swap (σ₂ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    delta1 σ₂ (swapCoord2 μ) = delta2 σ₂ μ := by
  simp only [delta1_apply, delta2_apply, swapCoord2_zero_coord]

private lemma gammaEdge1_swap (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    gammaEdge1 σ₂ σ₁ ρ (swapCoord2 μ) = gammaEdge2 σ₁ σ₂ ρ μ := by
  simp only [gammaEdge1_apply, gammaEdge2_apply, swapCoord2_zero_coord, swapCoord2_one_coord,
    precB_swap σ₁ σ₂ ρ, precC_swap σ₁ σ₂ ρ]; ring

/-- One-dimensional normal integral formula for the first edge branch `I_{E_1}(t; μ)`
(Eq. `eq:edge1_integral`). -/
def edge1BranchIntegral (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ u in max (-gammaEdge1 σ₁ σ₂ ρ μ) (-Real.sqrt (t - delta1 σ₁ μ ^ 2))..
      Real.sqrt (t - delta1 σ₁ μ ^ 2),
    gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (-delta1 σ₁ μ) -
      cdf (gaussianReal 0 1) ((u ^ 2 - delta1 σ₁ μ ^ 2 - t) / (2 * delta1 σ₁ μ)))

theorem edge1BranchIntegral_def :
    edge1BranchIntegral = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      ∫ u in max (-gammaEdge1 σ₁ σ₂ ρ μ) (-Real.sqrt (t - delta1 σ₁ μ ^ 2))..
          Real.sqrt (t - delta1 σ₁ μ ^ 2),
        gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (-delta1 σ₁ μ) -
          cdf (gaussianReal 0 1) ((u ^ 2 - delta1 σ₁ μ ^ 2 - t) / (2 * delta1 σ₁ μ))) := by rfl

@[simp] theorem edge1BranchIntegral_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    edge1BranchIntegral σ₁ σ₂ ρ μ t =
      ∫ u in max (-gammaEdge1 σ₁ σ₂ ρ μ) (-Real.sqrt (t - delta1 σ₁ μ ^ 2))..
          Real.sqrt (t - delta1 σ₁ μ ^ 2),
        gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (-delta1 σ₁ μ) -
          cdf (gaussianReal 0 1) ((u ^ 2 - delta1 σ₁ μ ^ 2 - t) / (2 * delta1 σ₁ μ))) := by rfl

/-- One-dimensional normal integral formula for the second edge branch `I_{E_2}(t; μ)`. -/
def edge2BranchIntegral (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ u in max (-gammaEdge2 σ₁ σ₂ ρ μ) (-Real.sqrt (t - delta2 σ₂ μ ^ 2))..
      Real.sqrt (t - delta2 σ₂ μ ^ 2),
    gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (-delta2 σ₂ μ) -
      cdf (gaussianReal 0 1) ((u ^ 2 - delta2 σ₂ μ ^ 2 - t) / (2 * delta2 σ₂ μ)))

theorem edge2BranchIntegral_def :
    edge2BranchIntegral = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      ∫ u in max (-gammaEdge2 σ₁ σ₂ ρ μ) (-Real.sqrt (t - delta2 σ₂ μ ^ 2))..
          Real.sqrt (t - delta2 σ₂ μ ^ 2),
        gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (-delta2 σ₂ μ) -
          cdf (gaussianReal 0 1) ((u ^ 2 - delta2 σ₂ μ ^ 2 - t) / (2 * delta2 σ₂ μ))) := by rfl

@[simp] theorem edge2BranchIntegral_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    edge2BranchIntegral σ₁ σ₂ ρ μ t =
      ∫ u in max (-gammaEdge2 σ₁ σ₂ ρ μ) (-Real.sqrt (t - delta2 σ₂ μ ^ 2))..
          Real.sqrt (t - delta2 σ₂ μ ^ 2),
        gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (-delta2 σ₂ μ) -
          cdf (gaussianReal 0 1) ((u ^ 2 - delta2 σ₂ μ ^ 2 - t) / (2 * delta2 σ₂ μ))) := by rfl

theorem edge1BranchIntegral_swap (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    edge1BranchIntegral σ₂ σ₁ ρ (swapCoord2 μ) t = edge2BranchIntegral σ₁ σ₂ ρ μ t := by
  rw [edge1BranchIntegral_apply, edge2BranchIntegral_apply, delta1_swap, gammaEdge1_swap]

/-- Exact one-dimensional normal integral formula for `I_{E_1}(t; μ)` when `μ₀ > 0`,
`(μ₀ / σ₁)^2 ≤ t`, and the integration interval is nonempty (Eq. `eq:edge1_integral`). -/
theorem branchProbE1_eq_edge1BranchIntegral {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : EuclideanSpace ℝ (Fin 2)} (hμ0 : 0 < μ 0)
    {t : ℝ} (ht : (μ 0 / σ₁) ^ 2 ≤ t)
    (hγ : -gammaEdge1 σ₁ σ₂ ρ μ ≤ Real.sqrt (t - delta1 σ₁ μ ^ 2)) :
    branchProbE1 σ₁ σ₂ ρ μ t = edge1BranchIntegral σ₁ σ₂ ρ μ t := by
  let δ := delta1 σ₁ μ; let γ := gammaEdge1 σ₁ σ₂ ρ μ
  have hδ : 0 < δ := div_pos hμ0 hσ₁
  let s := Real.sqrt (t - δ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = t - δ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht)
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ -δ ∧ -γ < p.2 ∧ p.2 ^ 2 - δ ^ 2 - 2 * δ * p.1 ≤ t}
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_fst continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isClosed_le ((continuous_snd.pow 2 |>.sub continuous_const).sub
          (continuous_const.mul continuous_fst)) continuous_const).measurableSet)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x)
  have hpre : φ ⁻¹' E = {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, φ,
      mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ μ x]
    refine ⟨fun ⟨hv, hu, hq⟩ ↦ ?_, fun ⟨hq, hv, hu⟩ ↦ ?_⟩
    · rw [qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ μ
        ((mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ μ x).mpr ⟨hv, hu⟩)]; exact ⟨hq, hv, hu⟩
    · rw [qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ μ
        ((mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ μ x).mpr ⟨hv, hu⟩)] at hq; exact ⟨hv, hu, hq⟩
  have hstep1 : branchProbE1 σ₁ σ₂ ρ μ t = ((gaussianReal 0 1).prod (gaussianReal 0 1)).real E := by
    rw [branchProbE1_apply]
    exact (measureReal_eq_preimage_of_map
      ((measurable_coordV σ₁ μ).prodMk (measurable_coordU σ₁ σ₂ ρ μ))
      (map_coordVU hσ₁ hσ₂ hρ μ) hE_meas hpre).symm
  have hstep2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real E =
      ∫ u : ℝ, ∫ v : ℝ, E.indicator (fun _ ↦ (1 : ℝ)) (v, u)
        ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
    rw [← integral_indicator_one hE_meas]
    exact MeasureTheory.integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hE_meas)
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, E.indicator (fun _ ↦ (1 : ℝ)) (v, u) ∂(gaussianReal 0 1)) =
        (Ioc (max (-γ) (-s)) s).indicator (fun w : ℝ ↦ cdf (gaussianReal 0 1) (-δ) -
          cdf (gaussianReal 0 1) ((w ^ 2 - δ ^ 2 - t) / (2 * δ))) u := fun u ↦ by
    by_cases hu : u ∈ Ioc (max (-γ) (-s)) s
    · rw [Set.indicator_of_mem hu]
      have hu_gt_γ : -γ < u := lt_of_le_of_lt (le_max_left _ _) hu.1
      have hu_gt_s : -s < u := lt_of_le_of_lt (le_max_right _ _) hu.1
      have hu_sq : u ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs u, ← sq_abs s, abs_of_nonneg hs]
        exact sq_le_sq' (by linarith [abs_nonneg u]) (abs_le.mpr ⟨hu_gt_s.le, hu.2⟩)
      have hlo_le : (u ^ 2 - δ ^ 2 - t) / (2 * δ) ≤ -δ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hδ]
      have hslice : {v : ℝ | (v, u) ∈ E} = Icc ((u ^ 2 - δ ^ 2 - t) / (2 * δ)) (-δ) := by
        ext v; simp only [Set.mem_ofPred_eq, E, hu_gt_γ, true_and, mem_Icc]
        exact ⟨fun ⟨hv1, hv2⟩ ↦ ⟨(div_le_iff₀ (by positivity)).mpr (by linarith), hv1⟩,
          fun ⟨hv1, hv2⟩ ↦ ⟨hv2, by have := (div_le_iff₀ (by positivity)).mp hv1; linarith⟩⟩
      have heq_ind : (fun v : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (v, u)) =
          {v : ℝ | (v, u) ∈ E}.indicator (fun _ ↦ 1) := by ext v; simp [Set.indicator_apply]
      rw [heq_ind, integral_indicator_const (1 : ℝ) (hslice ▸ measurableSet_Icc),
        smul_eq_mul, mul_one, hslice,
        ← measureReal_congr (Ioc_ae_eq_Icc (a := (u ^ 2 - δ ^ 2 - t) / (2 * δ)) (b := -δ)),
        Measure.measureReal_Ioc_eq_cdf_sub _ hlo_le]
    · rw [Set.indicator_of_notMem hu]
      have hslice_null : (gaussianReal 0 1) {v : ℝ | (v, u) ∈ E} = 0 := by
        by_cases hu_γ : u ≤ -γ
        · exact (Set.eq_empty_of_forall_notMem (s := {v : ℝ | (v, u) ∈ E})
            fun v (hv : (v, u) ∈ E) ↦ not_lt_of_ge hu_γ hv.2.1) ▸ measure_empty
        · push Not at hu_γ
          have hu_sq : t - δ ^ 2 ≤ u ^ 2 := by
            rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
            rcases hu with hle | hgt
            · have hle_s : u ≤ -s := by
                rcases max_choice (-γ) (-s) with hmax | hmax <;> rw [hmax] at hle
                · exfalso; linarith
                · exact hle
              have : s ^ 2 ≤ (-u) ^ 2 := sq_le_sq' (by linarith) (by linarith)
              rw [neg_sq] at this; linarith
            · linarith [sq_lt_sq' (by linarith) hgt]
          refine measure_mono_null (fun v hv ↦ ?_) (measure_singleton (-δ))
          simp only [Set.mem_ofPred_eq, E, Set.mem_singleton_iff] at hv ⊢
          have h1 : (u ^ 2 - δ ^ 2 - t) / (2 * δ) ≤ v := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have h2 : -δ ≤ (u ^ 2 - δ ^ 2 - t) / (2 * δ) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hδ]
          linarith
      have hae0 : (fun v : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (v, u)) =ᵐ[gaussianReal 0 1] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr hslice_null] with v hv
        exact Set.indicator_of_notMem (by simpa using hv) _
      rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, integral_zero]
  rw [hstep1, hstep2]; simp_rw [hinner]; rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcomp : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (Ioc (max (-γ) (-s)) s).indicator
      (fun w : ℝ ↦ cdf (gaussianReal 0 1) (-δ) -
        cdf (gaussianReal 0 1) ((w ^ 2 - δ ^ 2 - t) / (2 * δ))) x) =
      (Ioc (max (-γ) (-s)) s).indicator (fun u : ℝ ↦ gaussianPDFReal 0 1 u *
        (cdf (gaussianReal 0 1) (-δ) -
          cdf (gaussianReal 0 1) ((u ^ 2 - δ ^ 2 - t) / (2 * δ)))) := by
    ext u; by_cases hu : u ∈ Ioc (max (-γ) (-s)) s <;> simp [hu, smul_eq_mul]
  rw [hcomp, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (max_le hγ (by linarith)), edge1BranchIntegral_apply]

/-- Exact one-dimensional normal integral formula for `I_{E_2}(t; μ)` when `μ₁ > 0`,
`(μ₁ / σ₂)^2 ≤ t`, and the integration interval is nonempty. -/
theorem branchProbE2_eq_edge2BranchIntegral {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : EuclideanSpace ℝ (Fin 2)} (hμ1 : 0 < μ 1)
    {t : ℝ} (ht : (μ 1 / σ₂) ^ 2 ≤ t)
    (hγ : -gammaEdge2 σ₁ σ₂ ρ μ ≤ Real.sqrt (t - delta2 σ₂ μ ^ 2)) :
    branchProbE2 σ₁ σ₂ ρ μ t = edge2BranchIntegral σ₁ σ₂ ρ μ t := by
  have hμ0' : 0 < swapCoord2 μ 0 := by simpa only [swapCoord2_zero_coord] using hμ1
  have ht' : (swapCoord2 μ 0 / σ₂) ^ 2 ≤ t := by simpa only [swapCoord2_zero_coord] using ht
  have hγ' : -gammaEdge1 σ₂ σ₁ ρ (swapCoord2 μ) ≤
      Real.sqrt (t - delta1 σ₂ (swapCoord2 μ) ^ 2) := by
    rw [delta1_swap, gammaEdge1_swap]; exact hγ
  rw [← branchProbE1_swap hσ₁ hσ₂ hρ μ t,
    branchProbE1_eq_edge1BranchIntegral hσ₂ hσ₁ hρ hμ0' ht' hγ', edge1BranchIntegral_swap]

/-- For `μ₀ > 0` and `t < (μ₀ / σ₁)^2`, the first edge contribution vanishes:
`I_{E_1}(t; μ) = 0`. -/
theorem branchProbE1_eq_zero_of_lt_sq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : EuclideanSpace ℝ (Fin 2)} (hμ0 : 0 < μ 0)
    {t : ℝ} (ht : t < (μ 0 / σ₁) ^ 2) :
    branchProbE1 σ₁ σ₂ ρ μ t = 0 := by
  have hδ : 0 < μ 0 / σ₁ := div_pos hμ0 hσ₁
  have hempty : {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hq := qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ μ hx.2
    have hv := ((mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ μ x).mp hx.2).1
    nlinarith [sq_nonneg (coordU σ₁ σ₂ ρ μ x), hx.1]
  rw [branchProbE1_apply, hempty, measureReal_empty]

/-- For `μ₀ > 0`, `(μ₀ / σ₁)^2 ≤ t`, and `√(t - δ^2) ≤ -γ`, the first edge contribution
vanishes: `I_{E_1}(t; μ) = 0`. -/
theorem branchProbE1_eq_zero_of_sqrt_le_neg_gamma {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : EuclideanSpace ℝ (Fin 2)} (hμ0 : 0 < μ 0)
    {t : ℝ} (ht : (μ 0 / σ₁) ^ 2 ≤ t)
    (hγ : Real.sqrt (t - delta1 σ₁ μ ^ 2) ≤ -gammaEdge1 σ₁ σ₂ ρ μ) :
    branchProbE1 σ₁ σ₂ ρ μ t = 0 := by
  have hδ : 0 < μ 0 / σ₁ := div_pos hμ0 hσ₁
  have hempty : {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hq := qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ μ hx.2
    have huv := (mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ μ x).mp hx.2
    have hs_lt : Real.sqrt (t - delta1 σ₁ μ ^ 2) < coordU σ₁ σ₂ ρ μ x :=
      lt_of_le_of_lt hγ huv.2
    have hsq_lt : t - (μ 0 / σ₁) ^ 2 < coordU σ₁ σ₂ ρ μ x ^ 2 := by
      have hs_nn : 0 ≤ Real.sqrt (t - delta1 σ₁ μ ^ 2) := Real.sqrt_nonneg _
      simpa only [delta1_apply, Real.sq_sqrt (sub_nonneg.mpr ht)] using
        sq_lt_sq' (by linarith) hs_lt
    nlinarith [hx.1, huv.1]
  rw [branchProbE1_apply, hempty, measureReal_empty]

/-- For `μ₁ > 0` and `t < (μ₁ / σ₂)^2`, the second edge contribution vanishes:
`I_{E_2}(t; μ) = 0`. -/
theorem branchProbE2_eq_zero_of_lt_sq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : EuclideanSpace ℝ (Fin 2)} (hμ1 : 0 < μ 1)
    {t : ℝ} (ht : t < (μ 1 / σ₂) ^ 2) :
    branchProbE2 σ₁ σ₂ ρ μ t = 0 := by
  rw [← branchProbE1_swap hσ₁ hσ₂ hρ μ t]
  exact branchProbE1_eq_zero_of_lt_sq hσ₂ hσ₁ hρ
    (by simpa only [swapCoord2_zero_coord] using hμ1)
    (by simpa only [swapCoord2_zero_coord] using ht)

/-- For `μ₁ > 0`, `(μ₁ / σ₂)^2 ≤ t`, and `√(t - δ'^2) ≤ -γ'`, the second edge contribution
vanishes: `I_{E_2}(t; μ) = 0`. -/
theorem branchProbE2_eq_zero_of_sqrt_le_neg_gamma {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : EuclideanSpace ℝ (Fin 2)} (hμ1 : 0 < μ 1)
    {t : ℝ} (ht : (μ 1 / σ₂) ^ 2 ≤ t)
    (hγ : Real.sqrt (t - delta2 σ₂ μ ^ 2) ≤ -gammaEdge2 σ₁ σ₂ ρ μ) :
    branchProbE2 σ₁ σ₂ ρ μ t = 0 := by
  rw [← branchProbE1_swap hσ₁ hσ₂ hρ μ t]
  exact branchProbE1_eq_zero_of_sqrt_le_neg_gamma hσ₂ hσ₁ hρ
    (by simpa only [swapCoord2_zero_coord] using hμ1)
    (by simpa only [swapCoord2_zero_coord] using ht)
    (by rw [delta1_swap, gammaEdge1_swap]; exact hγ)

/-- Corner value of `I_{E_1}(t; 0)` at `μ = 0` for `t ≥ 0`: `(1 / 4) F_{χ²_1}(t)`
(Self & Liang 1987, Case 7). -/
theorem branchProbE1_zero_of_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    branchProbE1 σ₁ σ₂ ρ 0 t = (1 / 4 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let S : Set (ℝ × ℝ) := Set.Iic (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) (Real.sqrt t)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (coordV σ₁ 0 x, coordU σ₁ σ₂ ρ 0 x)
  have hpre : φ ⁻¹' S = {x | qTwoBounded σ₁ σ₂ ρ 0 x ≤ t ∧ x ∈ branchEdge1 σ₁ σ₂ ρ} := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, mem_Iic, mem_Ioc, Set.mem_ofPred_eq, S, φ]
    have hmem_iff : x ∈ branchEdge1 σ₁ σ₂ ρ ↔ coordV σ₁ 0 x ≤ 0 ∧ 0 < coordU σ₁ σ₂ ρ 0 x := by
      simpa using mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ 0 x
    refine ⟨fun ⟨hv, hu0, husqrt⟩ ↦ ?_, fun ⟨hq, hx⟩ ↦ ?_⟩
    · have hmem : x ∈ branchEdge1 σ₁ σ₂ ρ := hmem_iff.mpr ⟨hv, hu0⟩
      rw [qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ 0 hmem]
      simp only [PiLp.zero_apply, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, mul_zero, zero_mul]
      exact ⟨(sq_le_sq' (by linarith [Real.sqrt_nonneg t]) husqrt).trans (Real.sq_sqrt ht).le, hmem⟩
    · obtain ⟨hv, hu0⟩ := hmem_iff.mp hx
      rw [qTwoBounded_eq_coordUV_of_mem_branchEdge1 hσ₁ hσ₂ hρ 0 hx] at hq
      simp only [PiLp.zero_apply, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, mul_zero, zero_mul] at hq
      exact ⟨hv, hu0, Real.le_sqrt_of_sq_le hq⟩
  rw [branchProbE1_apply,
    (measureReal_eq_preimage_of_map ((measurable_coordV σ₁ 0).prodMk (measurable_coordU σ₁ σ₂ ρ 0))
      (map_coordVU hσ₁ hσ₂ hρ 0) (measurableSet_Iic.prod measurableSet_Ioc) hpre).symm,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← cdf_eq_real, Measure.measureReal_Ioc_eq_cdf_sub _ (Real.sqrt_nonneg t),
    cdf_gaussianReal_self 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    cdf_chiSquaredMeasure_one_of_nonneg ht]; ring

/-- Corner value of `I_{E_2}(t; 0)` at `μ = 0` for `t ≥ 0`: `(1 / 4) F_{χ²_1}(t)`
(Self & Liang 1987, Case 7). -/
theorem branchProbE2_zero_of_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    branchProbE2 σ₁ σ₂ ρ 0 t = (1 / 4 : ℝ) * cdf (chiSquaredMeasure 1) t := by
  have hswap0 : swapCoord2 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp
  rw [← branchProbE1_swap hσ₁ hσ₂ hρ 0 t, hswap0, branchProbE1_zero_of_nonneg hσ₂ hσ₁ hρ ht]

private lemma map_coordV_eq_gaussianReal {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map (coordV σ₁ μ) = gaussianReal 0 1 := by
  have hcomp : coordV σ₁ μ = Prod.fst ∘ fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst
    ((measurable_coordV σ₁ μ).prodMk (measurable_coordU σ₁ σ₂ ρ μ)),
    map_coordVU hσ₁ hσ₂ hρ μ, Measure.map_fst_prod, measure_univ, one_smul]

/-- Deep-interior vanishing of `I_{E_1}(t; μ)` as `μ₁ → ∞`. -/
theorem tendsto_branchProbE1_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ0 : Tendsto (fun n ↦ μ n 0) atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ branchProbE1 σ₁ σ₂ ρ (μ n) t) atTop (nhds 0) := by
  have hub : ∀ n : ℕ, branchProbE1 σ₁ σ₂ ρ (μ n) t ≤
      cdf (gaussianReal 0 1) (-(μ n 0 / σ₁)) := fun n ↦ by
    calc branchProbE1 σ₁ σ₂ ρ (μ n) t
      _ ≤ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real
            ((coordV σ₁ (μ n)) ⁻¹' Set.Iic (-(μ n 0 / σ₁))) := by
          rw [branchProbE1_apply]
          exact measureReal_mono fun x hx ↦
            ((mem_branchEdge1_iff_coordUV hσ₁ hσ₂ hρ (μ n) x).mp hx.2).1
      _ = cdf (gaussianReal 0 1) (-(μ n 0 / σ₁)) := by
          rw [cdf_eq_real, ← map_coordV_eq_gaussianReal hσ₁ hσ₂ hρ (μ n),
            map_measureReal_apply (measurable_coordV σ₁ (μ n)) measurableSet_Iic]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
      (tendsto_neg_atTop_atBot.comp (hμ0.atTop_div_const hσ₁)))
    (fun n ↦ by rw [branchProbE1_apply]; exact measureReal_nonneg) hub

/-- Deep-interior vanishing of `I_{E_2}(t; μ)` as `μ₂ → ∞`. -/
theorem tendsto_branchProbE2_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ1 : Tendsto (fun n ↦ μ n 1) atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ branchProbE2 σ₁ σ₂ ρ (μ n) t) atTop (nhds 0) := by
  have hswap : ∀ n : ℕ, branchProbE2 σ₁ σ₂ ρ (μ n) t =
      branchProbE1 σ₂ σ₁ ρ (swapCoord2 (μ n)) t := fun n ↦
    (branchProbE1_swap hσ₁ hσ₂ hρ (μ n) t).symm
  simp_rw [hswap]
  exact tendsto_branchProbE1_atTop hσ₂ hσ₁ hρ (by simpa only [swapCoord2_zero_coord] using hμ1) t

/-! ### 3. Corner Branch Singular Trivariate Normal CDF and Case 7 / Wilks Limits -/

/-- Linear transformation matrix `B` mapping `W = Σ⁻¹ (X - μ) ∈ ℝ²` to
`Z = (W₁, W₂, -μᵀ W)ᵀ ∈ ℝ³` (Eq. `eq:corner_CDF`). -/
def cornerTransformMat (μ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else 1)
    else (if j = 0 then -μ 0 else -μ 1)

theorem cornerTransformMat_def :
    cornerTransformMat = fun μ : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then (if j = 0 then 0 else 1)
        else (if j = 0 then -μ 0 else -μ 1) := by rfl

@[simp] theorem cornerTransformMat_apply (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) (j : Fin 2) :
    cornerTransformMat μ i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 0 then 0 else 1)
      else (if j = 0 then -μ 0 else -μ 1) := by rfl

/-- Singular `3 × 3` covariance matrix `B Σ⁻¹ Bᵀ` of `Z = (W₁, W₂, -μᵀ W)ᵀ`
(Eq. `eq:corner_CDF`). -/
def cornerCov3 (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  cornerTransformMat μ * bivarPrec σ₁ σ₂ ρ * (cornerTransformMat μ)ᵀ

theorem cornerCov3_def :
    cornerCov3 = fun (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) ↦
      cornerTransformMat μ * bivarPrec σ₁ σ₂ ρ * (cornerTransformMat μ)ᵀ := by rfl

@[simp] theorem cornerCov3_apply (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    cornerCov3 σ₁ σ₂ ρ μ i j =
      (cornerTransformMat μ * bivarPrec σ₁ σ₂ ρ * (cornerTransformMat μ)ᵀ) i j := by rfl

/-- Singularity of `cornerCov3`: `(B Σ⁻¹ Bᵀ).det = 0`. -/
theorem cornerCov3_det (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    (cornerCov3 σ₁ σ₂ ρ μ).det = 0 := by
  rw [cornerCov3_def, Matrix.det_fin_three]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cornerTransformMat_apply, bivarPrec_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]; ring

/-- Exact singular trivariate Gaussian orthant representation of the corner branch contribution
`I_0(t; μ)` (Eq. `eq:corner_CDF`). -/
theorem branchProb0_eq_multivariateGaussian3 {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    branchProb0 σ₁ σ₂ ρ μ t =
      (multivariateGaussian 0 (cornerCov3 σ₁ σ₂ ρ μ)).real
        {z : EuclideanSpace ℝ (Fin 3) |
          z 0 ≤ -precLambda σ₁ σ₂ ρ μ 0 ∧
            z 1 ≤ -precLambda σ₁ σ₂ ρ μ 1 ∧
            z 2 ≤ (t + mahalanobisForm (bivarCov σ₁ σ₂ ρ) μ) / 2} := by
  let P := bivarPrec σ₁ σ₂ ρ; let B := cornerTransformMat μ
  have hlawW : (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map (precW σ₁ σ₂ ρ μ) =
      multivariateGaussian 0 P := by
    have hfn : precW σ₁ σ₂ ρ μ = fun x ↦ P.toEuclideanLin x + (-P.toEuclideanLin μ) := by
      ext x i; simp only [precW_apply, P, Matrix.toLpLin_apply, mulVec, dotProduct,
        Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply]; ring
    have hcov : P * bivarCov σ₁ σ₂ ρ * Pᵀ = P := by
      rw [bivarPrec_transpose, bivarPrec_mul_bivarCov hσ₁ hσ₂ hρ, Matrix.one_mul]
    rw [hfn, map_affine_multivariateGaussian μ (bivarCov_posDef hσ₁ hσ₂ hρ).posSemidef P
      (-P.toEuclideanLin μ), add_neg_cancel, hcov]
  have hlawZ : (multivariateGaussian 0 P).map B.toEuclideanLin =
      multivariateGaussian 0 (cornerCov3 σ₁ σ₂ ρ μ) := by
    have hfn : B.toEuclideanLin = fun w : EuclideanSpace ℝ (Fin 2) ↦ B.toEuclideanLin w + 0 :=
      funext fun w ↦ (add_zero _).symm
    conv_lhs => rw [hfn]
    rw [map_affine_multivariateGaussian 0 (bivarPrec_posDef hσ₁ hσ₂ hρ).posSemidef B 0,
      add_zero, map_zero]; rfl
  have hmeasW : Measurable (precW σ₁ σ₂ ρ μ) := by
    rw [precW_def]
    exact (P.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const)).measurable
  have hmeasB : Measurable B.toEuclideanLin :=
    B.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  let S3 : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | z 0 ≤ -precLambda σ₁ σ₂ ρ μ 0 ∧ z 1 ≤ -precLambda σ₁ σ₂ ρ μ 1 ∧
      z 2 ≤ (t + mahalanobisForm (bivarCov σ₁ σ₂ ρ) μ) / 2}
  have hS3_meas : MeasurableSet S3 :=
    (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet.inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet.inter
        (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const).measurableSet)
  have hpre : (B.toEuclideanLin ∘ precW σ₁ σ₂ ρ μ) ⁻¹' S3 =
      {x | qTwoBounded σ₁ σ₂ ρ μ x ≤ t ∧ x ∈ branchCorner σ₁ σ₂ ρ} := by
    ext x; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, S3,
      mem_branchCorner_iff_precW σ₁ σ₂ ρ μ x]
    have hz0 : (B.toEuclideanLin (precW σ₁ σ₂ ρ μ x)) 0 = precW σ₁ σ₂ ρ μ x 0 := by
      simp only [B, Matrix.toLpLin_apply, mulVec, dotProduct, cornerTransformMat_apply,
        Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, one_mul, zero_mul, add_zero]
    have hz1 : (B.toEuclideanLin (precW σ₁ σ₂ ρ μ x)) 1 = precW σ₁ σ₂ ρ μ x 1 := by
      simp only [B, Matrix.toLpLin_apply, mulVec, dotProduct, cornerTransformMat_apply,
        Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, one_mul, zero_mul, zero_add]
    have hz2 : (B.toEuclideanLin (precW σ₁ σ₂ ρ μ x)) 2 = -⟪μ, precW σ₁ σ₂ ρ μ x⟫ := by
      simp only [B, Matrix.toLpLin_apply, mulVec, dotProduct, cornerTransformMat_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]; ring
    rw [hz0, hz1, hz2]
    refine ⟨fun ⟨hw0, hw1, hq⟩ ↦ ?_, fun ⟨hq, hw0, hw1⟩ ↦ ?_⟩
    · rw [qTwoBounded_eq_precW_of_mem_branchCorner hσ₁ hσ₂ hρ μ
        ((mem_branchCorner_iff_precW σ₁ σ₂ ρ μ x).mpr ⟨hw0, hw1⟩)]
      exact ⟨by linarith, hw0, hw1⟩
    · rw [qTwoBounded_eq_precW_of_mem_branchCorner hσ₁ hσ₂ hρ μ
        ((mem_branchCorner_iff_precW σ₁ σ₂ ρ μ x).mpr ⟨hw0, hw1⟩)] at hq
      exact ⟨hw0, hw1, by linarith⟩
  rw [branchProb0_apply, ← hlawZ, ← hlawW, Measure.map_map hmeasB hmeasW,
    map_measureReal_apply (hmeasB.comp hmeasW) hS3_meas, hpre]

/-- Corner point-mass weight `w_0(ρ) = 1 / 4 - arcsin(ρ) / (2π)` in Self & Liang (1987) Case 7. -/
def cornerWeight (ρ : ℝ) : ℝ := 1 / 4 - Real.arcsin ρ / (2 * Real.pi)
theorem cornerWeight_def :
    cornerWeight = fun ρ : ℝ ↦ 1 / 4 - Real.arcsin ρ / (2 * Real.pi) := by rfl
@[simp] theorem cornerWeight_apply (ρ : ℝ) :
    cornerWeight ρ = 1 / 4 - Real.arcsin ρ / (2 * Real.pi) := by rfl

/-- Exact sum of Self & Liang (1987) Case 7 weights `w_0(ρ) + 1 / 2 + w_I(ρ) = 1`. -/
theorem cornerWeight_add_half_add_interiorWeightCorner (ρ : ℝ) :
    cornerWeight ρ + 1 / 2 + interiorWeightCorner ρ = 1 := by
  simp only [cornerWeight_apply, interiorWeightCorner_apply]; ring

/-- Corner branch point-mass contribution at `μ = 0` for all `t ≥ 0`:
`I_0(t; 0) = w_0(ρ) = 1 / 4 - arcsin(ρ) / (2π)` (Self & Liang 1987, Case 7). -/
theorem branchProb0_zero_of_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    branchProb0 σ₁ σ₂ ρ 0 t = cornerWeight ρ := by
  let P₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivarCov σ₁ σ₂ ρ)
  have hconst : ∀ s : ℝ, 0 ≤ s → branchProb0 σ₁ σ₂ ρ 0 s = P₀.real (branchCorner σ₁ σ₂ ρ) := by
    intro s hs; rw [branchProb0_apply]; congr 1; ext x
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hx; rw [qTwoBounded_eq_of_mem_branchCorner hσ₁ hσ₂ hρ 0 hx, sub_zero, sub_self]; exact hs
  have hsum : ∀ s : ℝ, 0 ≤ s →
      cdf (P₀.map (qTwoBounded σ₁ σ₂ ρ 0)) s =
        interiorWeightCorner ρ * cdf (chiSquaredMeasure 2) s +
          (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) s + P₀.real (branchCorner σ₁ σ₂ ρ) := by
    intro s hs; rw [cdf_qTwoBounded_eq_branch_sum hσ₁ hσ₂ hρ 0 s,
      branchProbI_zero_of_nonneg hσ₁ hσ₂ hρ hs, branchProbE1_zero_of_nonneg hσ₁ hσ₂ hρ hs,
      branchProbE2_zero_of_nonneg hσ₁ hσ₂ hρ hs, hconst s hs]; ring
  have hprob_q : IsProbabilityMeasure (P₀.map (qTwoBounded σ₁ σ₂ ρ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_qTwoBounded hσ₁ hσ₂ hρ 0).aemeasurable).mpr
      inferInstance
  have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hlim2 : Tendsto (fun s : ℝ ↦
      interiorWeightCorner ρ * cdf (chiSquaredMeasure 2) s +
        (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) s + P₀.real (branchCorner σ₁ σ₂ ρ))
      atTop (nhds (interiorWeightCorner ρ * 1 + (1 / 2 : ℝ) * 1 +
        P₀.real (branchCorner σ₁ σ₂ ρ))) :=
    ((tendsto_const_nhds.mul (tendsto_cdf_atTop (chiSquaredMeasure 2))).add
      (tendsto_const_nhds.mul (tendsto_cdf_atTop (chiSquaredMeasure 1)))).add tendsto_const_nhds
  have heq1 := tendsto_nhds_unique
    ((tendsto_cdf_atTop _).congr' (Filter.eventually_atTop.mpr ⟨0, hsum⟩)) hlim2
  rw [hconst t ht]; have hw := cornerWeight_add_half_add_interiorWeightCorner ρ; linarith

/-- Deep-interior vanishing of `I_0(t; μ)` as `μ₁, μ₂ → ∞`. -/
theorem tendsto_branchProb0_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ0 : Tendsto (fun n ↦ μ n 0) atTop atTop)
    (hμ1 : Tendsto (fun n ↦ μ n 1) atTop atTop)
    (t : ℝ) :
    Tendsto (fun n ↦ branchProb0 σ₁ σ₂ ρ (μ n) t) atTop (nhds 0) := by
  have hc := precC_pos σ₁ hσ₂ hρ; have hdet := precDet_pos hσ₁ hσ₂ hρ
  have hcorner_sub : branchCorner σ₁ σ₂ ρ ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} ∪
        {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0} := by
    intro x hx; rw [mem_branchCorner_iff] at hx
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    by_cases hb : 0 ≤ precB σ₁ σ₂ ρ
    · linarith [add_pos_of_pos_of_nonneg (mul_pos hc hnot.2) (mul_nonneg hb hnot.1.le)]
    · have hcomb : precC σ₁ σ₂ ρ * (precA σ₁ σ₂ ρ * x 0 + precB σ₁ σ₂ ρ * x 1) +
          (-precB σ₁ σ₂ ρ) * (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1) =
          (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) * x 0 := by ring
      have := mul_pos hdet hnot.1; have := mul_nonpos_of_nonneg_of_nonpos hc.le hx.2
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ -precB σ₁ σ₂ ρ) hx.1; linarith
  have hub : ∀ n : ℕ, branchProb0 σ₁ σ₂ ρ (μ n) t ≤
      cdf (gaussianReal 0 1) (-(μ n 0 / σ₁)) + cdf (gaussianReal 0 1) (-(μ n 1 / σ₂)) := fun n ↦ by
    have hcomp : coordV' σ₂ (μ n) = coordV σ₂ (swapCoord2 (μ n)) ∘ swapCoord2 := by ext x; simp
    have hmeasV' : Measurable (coordV' σ₂ (μ n)) :=
      hcomp ▸ (measurable_coordV σ₂ (swapCoord2 (μ n))).comp measurable_swapCoord2
    have hlawV' : (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).map (coordV' σ₂ (μ n)) =
        gaussianReal 0 1 := by
      rw [hcomp, ← Measure.map_map (measurable_coordV σ₂ (swapCoord2 (μ n))) measurable_swapCoord2,
        map_swapCoord2_multivariateGaussian hσ₁ hσ₂ hρ (μ n),
        map_coordV_eq_gaussianReal hσ₂ hσ₁ hρ (swapCoord2 (μ n))]
    have hpre0 : {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} =
        (coordV σ₁ (μ n)) ⁻¹' Set.Iic (-(μ n 0 / σ₁)) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_Iic, coordV_apply, ← neg_div,
        div_le_div_iff_of_pos_right hσ₁]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hpre1 : {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0} =
        (coordV' σ₂ (μ n)) ⁻¹' Set.Iic (-(μ n 1 / σ₂)) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_Iic, coordV'_apply, ← neg_div,
        div_le_div_iff_of_pos_right hσ₂]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    calc branchProb0 σ₁ σ₂ ρ (μ n) t
      _ ≤ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real (branchCorner σ₁ σ₂ ρ) := by
          rw [branchProb0_apply]; exact measureReal_mono fun _ hx ↦ hx.2
      _ ≤ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real
            ({x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} ∪
              {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0}) := measureReal_mono hcorner_sub
      _ ≤ (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real
            {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} +
          (multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).real
            {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0} := measureReal_union_le _ _
      _ = cdf (gaussianReal 0 1) (-(μ n 0 / σ₁)) +
          cdf (gaussianReal 0 1) (-(μ n 1 / σ₂)) := by
          congr 1
          · rw [hpre0, cdf_eq_real, ← map_coordV_eq_gaussianReal hσ₁ hσ₂ hρ (μ n),
              map_measureReal_apply (measurable_coordV σ₁ (μ n)) measurableSet_Iic]
          · rw [hpre1, cdf_eq_real, ← hlawV', map_measureReal_apply hmeasV' measurableSet_Iic]
  have hsum_lim : Tendsto (fun n ↦
      cdf (gaussianReal 0 1) (-(μ n 0 / σ₁)) + cdf (gaussianReal 0 1) (-(μ n 1 / σ₂)))
      atTop (nhds 0) := by
    have hlim0 := (tendsto_cdf_atBot (gaussianReal 0 1)).comp
      (tendsto_neg_atTop_atBot.comp (hμ0.atTop_div_const hσ₁))
    have hlim1 := (tendsto_cdf_atBot (gaussianReal 0 1)).comp
      (tendsto_neg_atTop_atBot.comp (hμ1.atTop_div_const hσ₂))
    simpa only [Function.comp_apply, add_zero] using hlim0.add hlim1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun n ↦ by rw [branchProb0_apply]; exact measureReal_nonneg) hub

/-- Self & Liang (1987) Case 7 boundary distribution at `μ = 0` for `t ≥ 0`:
`F_q(t; 0) = w_0(ρ) + (1 / 2) F_{χ²_1}(t) + w_I(ρ) F_{χ²_2}(t)`. -/
theorem cdf_qTwoBounded_zero_of_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {t : ℝ} (ht : 0 ≤ t) :
    cdf ((multivariateGaussian 0 (bivarCov σ₁ σ₂ ρ)).map (qTwoBounded σ₁ σ₂ ρ 0)) t =
      cornerWeight ρ + (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t +
        interiorWeightCorner ρ * cdf (chiSquaredMeasure 2) t := by
  rw [cdf_qTwoBounded_eq_branch_sum hσ₁ hσ₂ hρ 0 t,
    branchProbI_zero_of_nonneg hσ₁ hσ₂ hρ ht, branchProbE1_zero_of_nonneg hσ₁ hσ₂ hρ ht,
    branchProbE2_zero_of_nonneg hσ₁ hσ₂ hρ ht, branchProb0_zero_of_nonneg hσ₁ hσ₂ hρ ht]; ring

/-- Deep-interior Wilks limit (`μ₁, μ₂ → ∞`): the CDF of `qTwoBounded σ₁ σ₂ ρ μ` under
`N₂(μ, bivarCov σ₁ σ₂ ρ)` converges to `cdf (chiSquaredMeasure 2) t`. -/
theorem tendsto_cdf_qTwoBounded_atTop {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ0 : Tendsto (fun n ↦ μ n 0) atTop atTop)
    (hμ1 : Tendsto (fun n ↦ μ n 1) atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ cdf ((multivariateGaussian (μ n) (bivarCov σ₁ σ₂ ρ)).map
        (qTwoBounded σ₁ σ₂ ρ (μ n))) t)
      atTop (nhds (cdf (chiSquaredMeasure 2) t)) := by
  simp_rw [cdf_qTwoBounded_eq_branch_sum hσ₁ hσ₂ hρ]
  have hlim : Tendsto (fun n ↦
      branchProbI σ₁ σ₂ ρ (μ n) t + branchProbE1 σ₁ σ₂ ρ (μ n) t +
        branchProbE2 σ₁ σ₂ ρ (μ n) t + branchProb0 σ₁ σ₂ ρ (μ n) t)
      atTop (nhds (cdf (chiSquaredMeasure 2) t + 0 + 0 + 0)) :=
    (((tendsto_branchProbI_atTop hσ₁ hσ₂ hρ hμ0 hμ1 t).add
      (tendsto_branchProbE1_atTop hσ₁ hσ₂ hρ hμ0 t)).add
      (tendsto_branchProbE2_atTop hσ₁ hσ₂ hρ hμ1 t)).add
      (tendsto_branchProb0_atTop hσ₁ hσ₂ hρ hμ0 hμ1 t)
  simpa only [add_zero] using hlim

end Papers.arxiv_2610_28235
