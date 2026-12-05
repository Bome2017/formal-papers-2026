module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.ScaleFunction
public import Papers.arxiv_2604_08889.UnboundedVariationIter

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unbounded-Variation Scale Function Representation (Theorem 2.3 and Section 5.3)

This module completes the formalization of Theorem 2.3 (`teoScaleFnUV`) and Section 5.3 of
Angtuncio Hernández and Peralta, *Matrix Representations for Scale Functions of Spectrally
Negative Lévy Processes with Rational Jumps* (arXiv:2604.08889v1), proved under standard Lean
axioms. The limiting parameters, Ivanovs's coupled system, the Riccati equation, the Schur
factorization, and convergence of the linear Sylvester recursion are established in
`Papers.arxiv_2604_08889.UnboundedVariationIter` and re-exported here.

## Main declarations

* `Papers.arxiv_2604_08889.continuousOn_uvScaleFunction`: continuity of `uvScaleFunction` on
  `[0, ∞)`.
* `Papers.arxiv_2604_08889.isHurwitzStable_uvGenerator_sub_phi`: Hurwitz stability of
  `G - Φ_q I` whenever `ψ'(Φ_q) > 0`.
* `Papers.arxiv_2604_08889.integrableOn_exp_neg_mul_uvScaleFunction`,
  `integral_exp_neg_mul_uvScaleFunction`: exponential integrability and exact Laplace transform
  `∫_0^∞ e^{-θ x} W^(q)(x) dx = (ψ(θ) - q)⁻¹` for every `θ > Φ_q`.
* `Papers.arxiv_2604_08889.eq_uvScaleFunction_of_isScaleFunction`, `theorem_scaleFnUV`:
  uniqueness via Lerch's theorem and the full bundled Theorem 2.3 (`teoScaleFnUV`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. Continuity, Hurwitz Stability of `G - Φ_q I`, and Exact Laplace Transform -/

section HurwitzAndLaplace

private lemma neg_mulVec_one_eq' {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    -(T *ᵥ (1 : ι → ℝ)) = -T *ᵥ (fun _ ↦ (1 : ℝ)) := by
  rw [Matrix.neg_mulVec]; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isMatrixExponentialRep_of_std' {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) :
    IsMatrixExponentialRep α T (-(T *ᵥ (1 : ι → ℝ))) :=
  neg_mulVec_one_eq' T ▸ hME.isMatrixExponentialRep

private lemma isHurwitzStable_of_std' {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) : T.IsHurwitzStable :=
  (isStandardizedMatrixExponentialRep_iff.mp hME).1

private lemma resolvent_sub_resolvent_right {T : Matrix ι ι ℝ} {θ₁ θ₂ : ℝ}
    (h1 : IsUnit (θ₁ • (1 : Matrix ι ι ℝ) - T)) (h2 : IsUnit (θ₂ • (1 : Matrix ι ι ℝ) - T)) :
    (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ - (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ =
      (θ₂ - θ₁) • ((θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
  have hu1 : IsUnit (θ₁ • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp h1
  have hu2 : IsUnit (θ₂ • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp h2
  have hdiff : (θ₂ • (1 : Matrix ι ι ℝ) - T) - (θ₁ • (1 : Matrix ι ι ℝ) - T) =
      (θ₂ - θ₁) • (1 : Matrix ι ι ℝ) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  calc (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ - (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹
      = ((θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ₂ • (1 : Matrix ι ι ℝ) - T)) *
          (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ -
        (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ * ((θ₁ • (1 : Matrix ι ι ℝ) - T) *
          (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hu2, Matrix.mul_nonsing_inv _ hu1, Matrix.one_mul,
          Matrix.mul_one]
    _ = (θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ *
          ((θ₂ • (1 : Matrix ι ι ℝ) - T) - (θ₁ • (1 : Matrix ι ι ℝ) - T)) *
          (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹ := by noncomm_ring
    _ = (θ₂ - θ₁) • ((θ₂ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ₁ • (1 : Matrix ι ι ℝ) - T)⁻¹) := by
        rw [hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Continuity of `uvScaleFunction` on `[0, ∞)`. -/
theorem continuousOn_uvScaleFunction (d σ lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    ContinuousOn (uvScaleFunction d σ lam q α T) (Ici 0) := by
  let _ : NormedAlgebra ℚ (Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) := .restrictScalars ℚ ℝ _
  let ψ := meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))
  let Φq := laplaceRightInverse ψ q
  let G := uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T
  let V := uvVecV d σ lam q α T
  have hcont : Continuous (fun x : ℝ ↦
      (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) - uvBasisE1 ι ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ V))) := by
    have hexp : Continuous (fun x : ℝ ↦ NormedSpace.exp (x • G)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.dotProduct (hexp.matrix_mulVec continuous_const)))
  exact hcont.continuousOn.congr fun x hx ↦ uvScaleFunction_of_nonneg d σ lam q α T hx

private lemma isUnit_smul_one_sub_map_complex {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {w : ℂ} (hw : 0 ≤ w.re) :
    IsUnit (w • (1 : Matrix ι ι ℂ) - T.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hker : ∃ v : ι → ℂ, v ≠ 0 ∧ (w • (1 : Matrix ι ι ℂ) - T.map (algebraMap ℝ ℂ)) *ᵥ v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨v, hv, hmv⟩ := hker
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmv
  have hre := ((Matrix.isHurwitzStable_iff_forall_eigenvector T).mp hT) w v hv hmv.symm
  linarith

private lemma integral_Ioi_cexp_neg_mul_matrixExp {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {w : ℂ} (hw : 0 ≤ w.re) (u t : ι → ℝ) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (-w * (y : ℂ)) * ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ),
      Complex.exp (-w * (y : ℂ)) * ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ) =
      (fun i ↦ (u i : ℂ)) ⬝ᵥ
        ((w • (1 : Matrix ι ι ℂ) - T.map (algebraMap ℝ ℂ))⁻¹ *ᵥ (fun i ↦ (t i : ℂ))) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  set Tℂ : Matrix ι ι ℂ := T.map (algebraMap ℝ ℂ)
  set uℂ : ι → ℂ := fun i ↦ (u i : ℂ)
  set tℂ : ι → ℂ := fun i ↦ (t i : ℂ)
  set Aℂ : Matrix ι ι ℂ := Tℂ - w • (1 : Matrix ι ι ℂ)
  have hunitW : IsUnit (w • (1 : Matrix ι ι ℂ) - Tℂ) := isUnit_smul_one_sub_map_complex hT hw
  have hunitA : IsUnit Aℂ := by
    have hneg : Aℂ = -(w • (1 : Matrix ι ι ℂ) - Tℂ) := by dsimp [Aℂ]; abel
    exact hneg ▸ hunitW.neg
  have hdetA : IsUnit Aℂ.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitA
  obtain ⟨K, γ, _, hγ, hdecay⟩ := hT.exists_l2_opNorm_exp_smul_le
  let C : ℝ := (∑ i : ι, ∑ j : ι, |u i| * |t j|) * K
  have hcont_f : Continuous (fun y : ℝ ↦
      Complex.exp (-w * (y : ℂ)) * ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ)) := by
    have hexp : Continuous (fun y : ℝ ↦ NormedSpace.exp (y • T)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp
        (continuous_const.dotProduct (hexp.matrix_mulVec continuous_const)))
  have hint : IntegrableOn (fun y : ℝ ↦
      Complex.exp (-w * (y : ℂ)) * ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ)) (Ioi 0) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ C * Real.exp (-γ * y)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul C
    refine hdom.mono' hcont_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hcexp : ‖Complex.exp (-w * (y : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-w * (y : ℂ)).re = -w.re * y by simp]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hmat : |u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t)| ≤ C * Real.exp (-γ * y) := by
      have hval : u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) =
          ∑ i : ι, ∑ j : ι, u i * NormedSpace.exp (y • T) i j * t j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hval]
      calc |∑ i : ι, ∑ j : ι, u i * NormedSpace.exp (y • T) i j * t j|
          ≤ ∑ i : ι, ∑ j : ι, |u i * NormedSpace.exp (y • T) i j * t j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : ι, ∑ j : ι, (|u i| * |t j|) * (K * Real.exp (-γ * y)) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul,
              show |u i| * |NormedSpace.exp (y • T) i j| * |t j| =
                (|u i| * |t j|) * |NormedSpace.exp (y • T) i j| by ring]
            exact mul_le_mul_of_nonneg_left
              ((Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (y • T)) i j).trans
                (hdecay y hy.le)) (by positivity)
        _ = C * Real.exp (-γ * y) := by simp only [C, Finset.sum_mul, mul_assoc]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (-w * (y : ℂ))‖ * |u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t)|
        ≤ 1 * (C * Real.exp (-γ * y)) := mul_le_mul hcexp hmat (abs_nonneg _) zero_le_one
      _ = C * Real.exp (-γ * y) := one_mul _
  refine ⟨hint, ?_⟩
  let vℂ : ι → ℂ := Aℂ⁻¹ *ᵥ tℂ
  let L : Matrix ι ι ℝ →L[ℝ] ℂ :=
    { toFun := fun M ↦ uℂ ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ vℂ)
      map_add' := fun M N ↦ by
        rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        have hmap : (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by
          ext i j; simp
        rw [hmap, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      cont := by
        have hmap : Continuous (fun M : Matrix ι ι ℝ ↦ M.map (algebraMap ℝ ℂ)) :=
          continuous_pi fun i ↦ continuous_pi fun j ↦
            Complex.continuous_ofReal.comp (continuous_apply_apply i j)
        exact continuous_const.dotProduct (hmap.matrix_mulVec continuous_const) }
  let g : ℝ → ℂ := fun y ↦ Complex.exp (-w * (y : ℂ)) * L (NormedSpace.exp (y • T))
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt g
        (Complex.exp (-w * (y : ℂ)) * ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ)) y := by
    intro y _
    have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)))
        (-w * Complex.exp (-w * (y : ℂ))) y := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -w * (s : ℂ)) (-w) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-w)
      exact (hlin.cexp).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ L (NormedSpace.exp (s • T)))
        (L (NormedSpace.exp (y • T) * T)) y :=
      L.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_exp_smul_const T y)
    refine (hd1.mul hd2).congr_deriv ?_
    have hmap_mul : (NormedSpace.exp (y • T) * T).map (algebraMap ℝ ℂ) =
        (NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ) * Tℂ := by
      ext i j; simp [Tℂ, Matrix.mul_apply]
    have hcoe : ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ) =
        uℂ ⬝ᵥ ((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ) *ᵥ tℂ) := by
      simp [uℂ, tℂ, dotProduct, Matrix.mulVec]
    have hAv : Aℂ *ᵥ vℂ = tℂ := by
      dsimp only [vℂ]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aℂ hdetA, Matrix.one_mulVec]
    rw [hcoe]
    dsimp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [hmap_mul, ← Matrix.mulVec_mulVec]
    have hcomb : -w * Complex.exp (-w * (y : ℂ)) *
          (uℂ ⬝ᵥ ((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ) *ᵥ vℂ)) +
        Complex.exp (-w * (y : ℂ)) *
          (uℂ ⬝ᵥ ((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ) *ᵥ (Tℂ *ᵥ vℂ))) =
        Complex.exp (-w * (y : ℂ)) *
          (uℂ ⬝ᵥ ((NormedSpace.exp (y • T)).map (algebraMap ℝ ℂ) *ᵥ (Aℂ *ᵥ vℂ))) := by
      have hsub_v : Aℂ *ᵥ vℂ = Tℂ *ᵥ vℂ - w • vℂ := by
        dsimp only [Aℂ]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hsub_v, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hcomb, hAv]
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hL_lim : Tendsto (fun y : ℝ ↦ L (NormedSpace.exp (y • T))) atTop (𝓝 0) := by
      simpa [Function.comp_def, map_zero] using
        (L.continuous.tendsto 0).comp hT.tendsto_exp_smul_atTop_zero
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun y hy ↦ ?_⟩)
      (by simpa only [norm_zero] using hL_lim.norm)
    rw [norm_mul]
    have hcexp : ‖Complex.exp (-w * (y : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-w * (y : ℂ)).re = -w.re * y by simp]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hcexp (norm_nonneg _)).trans_eq (one_mul _)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  have hneg_inv : -Aℂ⁻¹ = (w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have hneg : w • (1 : Matrix ι ι ℂ) - Tℂ = -Aℂ := by dsimp [Aℂ]; abel
    rw [hneg, neg_mul_neg, Matrix.mul_nonsing_inv Aℂ hdetA]
  simp only [g, L, vℂ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_smul, NormedSpace.exp_zero,
    zero_sub]
  rw [Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.one_mulVec,
    ← dotProduct_neg, ← Matrix.neg_mulVec, hneg_inv]

private lemma uv_resolvent_exp_nonneg {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hME : IsStandardizedMatrixExponentialRep α T) {Φq y : ℝ} (hΦ : 0 ≤ Φq) (hy : 0 < y) :
    0 ≤ (α ᵥ* (Φq • (1 : Matrix ι ι ℝ) - T)⁻¹) ⬝ᵥ
      (NormedSpace.exp (y • T) *ᵥ (-(T *ᵥ (1 : ι → ℝ)))) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hrep := isMatrixExponentialRep_of_std' hME
  have hT := isHurwitzStable_of_std' hME
  have hrep_def := isMatrixExponentialRep_iff.mp hrep
  set t := -(T *ᵥ (1 : ι → ℝ))
  rw [← Matrix.dotProduct_mulVec, ← matrixExpLST_apply,
    ← integral_Ioi_exp_neg_mul_matrixExp α hT (NormedSpace.exp (y • T) *ᵥ t) hΦ]
  refine setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hcomm : Commute (s • T) (y • T) := (Commute.refl T).smul_left s |>.smul_right y
  rw [Matrix.mulVec_mulVec, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  exact mul_nonneg (Real.exp_pos _).le (hrep_def.2.1 (s + y) (add_pos hs hy))

/-- **Hurwitz stability of `G - Φ_q I`**: when `σ > 0`, `λ > 0`, `q ≥ 0`, `(α, T)` is a
standardized matrix-exponential representation, and `ψ'(Φ_q) > 0`, every eigenvalue of
`uvGenerator (uvALim ...) (uvBLim ...) T - Φ_q I` has strictly negative real part. -/
theorem isHurwitzStable_uvGenerator_sub_phi {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv : 0 < deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q)) :
    (uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T -
      laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q •
        (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)).IsHurwitzStable := by
  have hrep := isMatrixExponentialRep_of_std' hME
  have hT := isHurwitzStable_of_std' hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set Φq := laplaceRightInverse (meLaplaceExponent d σ lam α T t) q
  set a := uvALim d σ lam q α T
  set b := uvBLim d σ lam q α T
  set G := uvGenerator a b T
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  by_contra hre_ge
  push Not at hre_ge
  set w : ℂ := z + (Φq : ℂ)
  have hw_re_ge_Φ : Φq ≤ w.re := by simp only [w, Complex.add_re, Complex.ofReal_re]; linarith
  have hw_re_nn : 0 ≤ w.re := hΦnn.trans hw_re_ge_Φ
  have hGmv : G.map (algebraMap ℝ ℂ) *ᵥ v = w • v := by
    have hmap : (G - Φq • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)).map (algebraMap ℝ ℂ) =
        G.map (algebraMap ℝ ℂ) - (Φq : ℂ) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) := by
      ext p q'; by_cases hpq : p = q' <;> simp [hpq]
    rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add,
      ← add_smul] at hmv
    exact hmv
  set v0 : ℂ := v (Sum.inl ())
  set v1 : ι → ℂ := fun j ↦ v (Sum.inr j)
  set Tℂ : Matrix ι ι ℂ := T.map (algebraMap ℝ ℂ)
  set tℂ : ι → ℂ := fun i ↦ (t i : ℂ)
  set bℂ : ι → ℂ := fun j ↦ (b j : ℂ)
  have hlower : (w • (1 : Matrix ι ι ℂ) - Tℂ) *ᵥ v1 = v0 • tℂ := by
    ext i
    have hi := congr_fun hGmv (Sum.inr i)
    dsimp only [G] at hi
    rw [uvGenerator_eq_fromBlocks] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Complex.coe_algebraMap] at hi
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Tℂ, tℂ, v0, v1, t, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Complex.coe_algebraMap] at hi ⊢
    linear_combination -hi
  have hunitW : IsUnit (w • (1 : Matrix ι ι ℂ) - Tℂ) := isUnit_smul_one_sub_map_complex hT hw_re_nn
  have hdetW : IsUnit (w • (1 : Matrix ι ι ℂ) - Tℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunitW
  have hv1_eq : v1 = v0 • ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ) := by
    calc v1 = (1 : Matrix ι ι ℂ) *ᵥ v1 := (Matrix.one_mulVec v1).symm
      _ = ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ * (w • (1 : Matrix ι ι ℂ) - Tℂ)) *ᵥ v1 := by
          rw [Matrix.nonsing_inv_mul _ hdetW]
      _ = (w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ (v0 • tℂ) := by
          rw [← Matrix.mulVec_mulVec, hlower]
      _ = v0 • ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ) := Matrix.mulVec_smul _ _ _
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    apply hv
    ext p; cases p with
    | inl u => simpa [v0] using h0
    | inr i =>
      have hi := congr_fun hv1_eq i
      simpa [v1, h0] using hi
  have hupper : w + (a : ℂ) - bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ) = 0 := by
    have h0 := congr_fun hGmv (Sum.inl ())
    dsimp only [G] at h0
    rw [uvGenerator_eq_fromBlocks] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Complex.coe_algebraMap, Complex.ofReal_neg] at h0
    have hdot : ∑ x : ι, (b x : ℂ) * v (Sum.inr x) =
        v0 * (bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)) := by
      have h1 : (∑ x : ι, (b x : ℂ) * v (Sum.inr x)) = bℂ ⬝ᵥ v1 := rfl
      rw [h1, hv1_eq, dotProduct_smul, smul_eq_mul]
    rw [hdot] at h0
    have hfac : v0 * (w + (a : ℂ) - bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)) = 0 := by
      have h0' : -(a : ℂ) * v0 + v0 * (bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)) =
          w * v0 := h0
      linear_combination -h0'
    exact (mul_eq_zero.mp hfac).resolve_left hv0_ne
  set u : ι → ℝ := α ᵥ* (Φq • (1 : Matrix ι ι ℝ) - T)⁻¹
  have hb_eq : b = (2 * lam / σ ^ 2) • u := uvBLim_def d σ lam q α T
  have hint_c := integral_Ioi_cexp_neg_mul_matrixExp hT hw_re_nn u t
  have hnorm_le : ‖bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)‖ ≤
      (2 * lam / σ ^ 2) * (α ⬝ᵥ ((((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t)) := by
    have hb_pull : bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ) =
        ((2 * lam / σ ^ 2 : ℝ) : ℂ) *
          ((fun i ↦ (u i : ℂ)) ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)) := by
      simp only [bℂ, hb_eq, Pi.smul_apply, smul_eq_mul, dotProduct, Complex.ofReal_mul,
        Finset.mul_sum, mul_assoc]
    rw [hb_pull, ← hint_c.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnorm_int : ‖∫ y in Ioi (0 : ℝ),
          Complex.exp (-w * (y : ℂ)) * ((u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) : ℝ) : ℂ)‖ ≤
        ∫ y in Ioi (0 : ℝ),
          Real.exp (-Φq * y) * (u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hint_c.1.norm
        (integrableOn_exp_neg_mul_matrixExp_Ioi u hT t hΦnn) measurableSet_Ioi
        fun y (hy : 0 < y) ↦ ?_
      have hunn : 0 ≤ u ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ t) := uv_resolvent_exp_nonneg hME hΦnn hy
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hunn,
        show (-w * (y : ℂ)).re = -w.re * y by simp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hunn
    refine hnorm_int.trans_eq ?_
    rw [integral_Ioi_exp_neg_mul_matrixExp u hT t hΦnn, matrixExpLST_apply]
    dsimp only [u]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, sq]
  have hre_zero : w.re + a - (bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)).re = 0 := by
    have h0 := congr_arg Complex.re hupper
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re] using h0
  have hre_le : (bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)).re ≤
      ‖bℂ ⬝ᵥ ((w • (1 : Matrix ι ι ℂ) - Tℂ)⁻¹ *ᵥ tℂ)‖ := Complex.re_le_norm _
  have hS_pos : 0 < uvSchur d σ lam q α T Φq := by
    rw [uvLim_schur_at_phi hσ hq hME]; positivity
  have hS_eq : uvSchur d σ lam q α T Φq =
      Φq + a - (2 * lam / σ ^ 2) * (α ⬝ᵥ ((((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t)) := by
    rw [uvSchur_apply, uvBLim_def, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← sq]
  linarith

/-- Integrability of `x ↦ e^{-θ x} uvScaleFunction ... x` on `(0, ∞)` for every `θ > Φ_q`. -/
theorem integrableOn_exp_neg_mul_uvScaleFunction {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv : 0 < deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {θ : ℝ} (hθ : laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q < θ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * uvScaleFunction d σ lam q α T x) (Ioi 0) := by
  set t := -(T *ᵥ (1 : ι → ℝ))
  set ψ := meLaplaceExponent d σ lam α T t
  set Φq := laplaceRightInverse ψ q
  set G := uvGenerator (uvALim d σ lam q α T) (uvBLim d σ lam q α T) T
  set V := uvVecV d σ lam q α T
  have hGΦ := isHurwitzStable_uvGenerator_sub_phi hσ hlam hq hME hderiv
  have hGθ : (G - θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)).IsHurwitzStable := by
    have hsplit : G - θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) =
        (G - Φq • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)) -
          (θ - Φq) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) := by
      ext p q'; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    exact hGΦ.isHurwitzStable_sub_smul_one (sub_pos.mpr hθ).le
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * Real.exp (Φq * x)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (show -(θ - Φq) < 0 by linarith) 0).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hint2 : IntegrableOn (fun x : ℝ ↦
      Real.exp (-θ * x) * (uvBasisE1 ι ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ V))) (Ioi 0) :=
    integrableOn_exp_neg_mul_matrixExp_Ioi_of_hurwitz_sub (uvBasisE1 ι) V hGθ
  refine IntegrableOn.congr_fun ((hint1.sub hint2).const_mul (deriv ψ Φq)⁻¹)
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [uvScaleFunction_of_nonneg d σ lam q α T hx.le]
  ring

/-- Exact Laplace transform of `uvScaleFunction` on `(Φ_q, ∞)`:
`∫_0^∞ e^{-θ x} uvScaleFunction d σ lam q α T x dx = (ψ(θ) - q)⁻¹`. -/
theorem integral_exp_neg_mul_uvScaleFunction {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv : 0 < deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {θ : ℝ} (hθ : laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q < θ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * uvScaleFunction d σ lam q α T x =
      (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))) θ - q)⁻¹ := by
  have hrep := isMatrixExponentialRep_of_std' hME
  have hT := isHurwitzStable_of_std' hME
  set t := -(T *ᵥ (1 : ι → ℝ))
  set ψ := meLaplaceExponent d σ lam α T t
  set Φq := laplaceRightInverse ψ q
  set a := uvALim d σ lam q α T
  set b := uvBLim d σ lam q α T
  set G := uvGenerator a b T
  set ν := uvNu d σ lam q α T
  set V := uvVecV d σ lam q α T
  have hΦnn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr hσ.ne') lam hrep hq
  have hθnn : 0 ≤ θ := hΦnn.trans hθ.le
  have hGΦ := isHurwitzStable_uvGenerator_sub_phi hσ hlam hq hME hderiv
  have hGθ : (G - θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)).IsHurwitzStable := by
    have hsplit : G - θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) =
        (G - Φq • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)) -
          (θ - Φq) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) := by
      ext p q'; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    exact hGΦ.isHurwitzStable_sub_smul_one (sub_pos.mpr hθ).le
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * Real.exp (Φq * x)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (show -(θ - Φq) < 0 by linarith) 0).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hint2 : IntegrableOn (fun x : ℝ ↦
      Real.exp (-θ * x) * (uvBasisE1 ι ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ V))) (Ioi 0) :=
    integrableOn_exp_neg_mul_matrixExp_Ioi_of_hurwitz_sub (uvBasisE1 ι) V hGθ
  have hval1 : ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * Real.exp (Φq * x) = (θ - Φq)⁻¹ := by
    have hcongr : ∀ x ∈ Ioi (0 : ℝ),
        Real.exp (-θ * x) * Real.exp (Φq * x) = Real.exp (-(θ - Φq) * x) := fun x _ ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_Ioi (show -(θ - Φq) < 0 by linarith) 0]
    have hne1 : θ - Φq ≠ 0 := (sub_pos.mpr hθ).ne'
    have hne2 : Φq - θ ≠ 0 := by linarith
    simp only [mul_zero, Real.exp_zero, neg_sub]
    field_simp [hne1, hne2]
    ring
  have hval2 : ∫ x in Ioi (0 : ℝ),
      Real.exp (-θ * x) * (uvBasisE1 ι ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ V)) =
      uvBasisE1 ι ⬝ᵥ ((θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - G)⁻¹ *ᵥ V) := by
    rw [← matrixExpLST_apply]
    exact integral_Ioi_exp_neg_mul_matrixExp_of_hurwitz_sub (uvBasisE1 ι) V hGθ
  have hsplit_int : ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * uvScaleFunction d σ lam q α T x =
      (deriv ψ Φq)⁻¹ * ((θ - Φq)⁻¹ -
        uvBasisE1 ι ⬝ᵥ ((θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - G)⁻¹ *ᵥ V)) := by
    have hcongr : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-θ * x) * uvScaleFunction d σ lam q α T x =
        (deriv ψ Φq)⁻¹ * (Real.exp (-θ * x) * Real.exp (Φq * x) -
          Real.exp (-θ * x) * (uvBasisE1 ι ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ V))) :=
      fun x (hx : 0 < x) ↦ by rw [uvScaleFunction_of_nonneg d σ lam q α T hx.le]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_sub hint1 hint2, hval1, hval2]
  rw [hsplit_int]
  set u : Unit ⊕ ι → ℝ := (θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - G)⁻¹ *ᵥ V
  have hdetG : IsUnit (θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - G).det := by
    have hneg : θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - G =
        (0 : ℝ) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) -
          (G - θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)) := by simp
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hneg ▸ hGθ.isUnit_smul_one_sub le_rfl)
  have hGu : (θ • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - G) *ᵥ u = V := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetG, Matrix.one_mulVec]
  set u0 : ℝ := u (Sum.inl ())
  set u1 : ι → ℝ := fun j ↦ u (Sum.inr j)
  have he1u : uvBasisE1 ι ⬝ᵥ u = u0 := uvBasisE1_dotProduct u
  have hunitTθ : IsUnit (θ • (1 : Matrix ι ι ℝ) - T) := hT.isUnit_smul_one_sub hθnn
  have hdetTθ : IsUnit (θ • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunitTθ
  have hlower : (θ • (1 : Matrix ι ι ℝ) - T) *ᵥ u1 = ν + u0 • t := by
    ext i
    have hi := congr_fun hGu (Sum.inr i)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    dsimp only [G, V] at hi
    rw [uvVecV_inr, uvGenerator_eq_fromBlocks] at hi
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply] at hi
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      u0, u1, t, ν] at hi ⊢
    linarith
  have hu1_eq : u1 = (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ ν +
      u0 • ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) := by
    calc u1 = (1 : Matrix ι ι ℝ) *ᵥ u1 := (Matrix.one_mulVec u1).symm
      _ = ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ * (θ • (1 : Matrix ι ι ℝ) - T)) *ᵥ u1 := by
          rw [Matrix.nonsing_inv_mul _ hdetTθ]
      _ = (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (ν + u0 • t) := by
          rw [← Matrix.mulVec_mulVec, hlower]
      _ = (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ ν +
            u0 • ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hupper : uvSchur d σ lam q α T θ * u0 =
      1 + b ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ ν) := by
    have h0 := congr_fun hGu (Sum.inl ())
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h0
    dsimp only [G, V] at h0
    rw [uvVecV_inl, uvGenerator_eq_fromBlocks] at h0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply] at h0
    have hdot : (∑ x : ι, b x * u (Sum.inr x)) = b ⬝ᵥ u1 := rfl
    rw [hdot, hu1_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
    rw [uvSchur_apply]
    dsimp only [u0, a, b, t] at h0 ⊢
    linarith
  have hres_nu : (θ - Φq) * (b ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ ν)) =
      b ⬝ᵥ ((Φq • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) -
        b ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) := by
    have hres := resolvent_sub_resolvent_right (hT.isUnit_smul_one_sub hΦnn) hunitTθ
    dsimp only [ν]
    rw [uvNu_def, Matrix.mulVec_mulVec, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec,
      ← hres, Matrix.sub_mulVec, dotProduct_sub]
  have hschur_eq : (θ - Φq) * uvSchur d σ lam q α T θ * u0 =
      uvSchur d σ lam q α T θ - uvSchur d σ lam q α T Φq := by
    have h1 := congr_arg ((θ - Φq) * ·) hupper
    rw [mul_add, hres_nu, ← mul_assoc] at h1
    rw [h1, uvSchur_apply, uvSchur_apply]
    dsimp only [a, b, t]
    ring
  have hfac := uvLim_schur_factorization (d := d) (lam := lam) hσ hq hME hunitTθ
  have hSΦ := uvLim_schur_at_phi (d := d) (lam := lam) hσ hq hME
  have hψ_gt : q < ψ θ := psi_gt_of_gt_laplaceRightInverse
    (IsMatrixExponentialRep.meLaplaceExponent_zero hrep d σ lam)
    (tendsto_meLaplaceExponent_atTop (Or.inr hσ.ne') lam α T t) hq hθ
  have hSθ_ne : uvSchur d σ lam q α T θ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    linarith
  have hθΦ_ne : θ - Φq ≠ 0 := (sub_pos.mpr hθ).ne'
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [he1u]
  have hu0_eq : u0 =
      (θ - Φq)⁻¹ - uvSchur d σ lam q α T Φq / ((θ - Φq) * uvSchur d σ lam q α T θ) := by
    field_simp [hθΦ_ne, hSθ_ne]
    linarith [hschur_eq]
  rw [hu0_eq, sub_sub_cancel]
  dsimp only [ψ, Φq, t] at hderiv hθΦ_ne ⊢
  rw [hSΦ, hfac]
  field_simp [hderiv.ne', hθΦ_ne, hSθ_ne, hσ2_ne]

end HurwitzAndLaplace

/-! ### 2. Main Theorem 2.3 (`teoScaleFnUV`) -/

section MainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First part of Theorem 2.3 (`teoScaleFnUV`, `eq:scale_ubv`): every `q`-scale function `W` for
the unbounded-variation matrix-exponential Laplace exponent `ψ` agrees on `[0, ∞)` with the
closed-form matrix representation `uvScaleFunction d σ lam q α T`. -/
theorem eq_uvScaleFunction_of_isScaleFunction {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv : 0 < deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {W : ℝ → ℝ} (hW : IsScaleFunction (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q W) :
    ∀ x ≥ (0 : ℝ), W x = uvScaleFunction d σ lam q α T x := by
  set t := -(T *ᵥ (1 : ι → ℝ))
  set ψ := meLaplaceExponent d σ lam α T t
  set Φq := laplaceRightInverse ψ q
  set s₀ : ℝ := Φq + 1
  have hs₀ : Φq < s₀ := lt_add_one Φq
  have hconv : ∀ (f : ℝ → ℝ) (s : ℝ),
      (fun y : ℝ ↦ Real.exp (-(s * y)) * f y) = fun y ↦ Real.exp (-s * y) * f y := fun _ _ ↦ by
    ext y; simp [neg_mul]
  have hEqOn : EqOn W (uvScaleFunction d σ lam q α T) (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn
      (hW.continuousOn.mono Ioi_subset_Ici_self)
      ((continuousOn_uvScaleFunction d σ lam q α T).mono Ioi_subset_Ici_self)
      (by simpa only [hconv] using hW.integrableOn_exp_mul hs₀)
      (by simpa only [hconv] using
        integrableOn_exp_neg_mul_uvScaleFunction hσ hlam hq hME hderiv hs₀)
      fun s hs ↦ by
        have hlt : Φq < s := hs₀.trans_le hs
        simpa only [hconv] using
          (hW.integral_exp_mul hlt).trans
            (integral_exp_neg_mul_uvScaleFunction hσ hlam hq hME hderiv hlt).symm
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have ht1 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)) :=
      (hW.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have ht2 : Tendsto (uvScaleFunction d σ lam q α T) (𝓝[>] (0 : ℝ))
        (𝓝 (uvScaleFunction d σ lam q α T 0)) :=
      ((continuousOn_uvScaleFunction d σ lam q α T) 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique ht1
      (ht2.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦ (hEqOn hy).symm))
  · exact hEqOn hx_pos

/-- **Theorem 2.3 (`teoScaleFnUV`)**: for a spectrally negative Lévy process with Brownian
coefficient `σ > 0`, drift `d ∈ ℝ`, jump rate `λ > 0`, standardized matrix-exponential jump
representation `(α, T)` with `t = -T 1`, and killing rate `q ≥ 0` with `ψ'(Φ_q) > 0`, every
`q`-scale function `W` satisfies:
1. the closed-form representation `(2.13)` (`eq:scale_ubv`) with `G = [[-a, b], [t, T]]` and
   `V = (1, ν)^T`;
2. the downward-record generator identity `G = C⁻ + D⁻⁺ Ψ` (`eq:G_ubv`, `eq:Psi_from_ab`);
3. Ivanovs's coupled system `(2.15)`–`(2.16)` (`eq:ivanovs_scalar`, `eq:ivanovs_vector`);
4. convergence of the linear Sylvester recursion `(2.17)`–`(2.18)` (`eq:b_recursion`,
   `eq:a_recursion`) to `(a, b)`. -/
theorem theorem_scaleFnUV {d σ lam q : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hq : 0 ≤ q)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T)
    (hderiv : 0 < deriv (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ))))
      (laplaceRightInverse (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q))
    {W : ℝ → ℝ} (hW : IsScaleFunction (meLaplaceExponent d σ lam α T (-(T *ᵥ (1 : ι → ℝ)))) q W) :
    let t := -(T *ᵥ (1 : ι → ℝ))
    let ψ := meLaplaceExponent d σ lam α T t
    let Φq := laplaceRightInverse ψ q
    let a := uvALim d σ lam q α T
    let b := uvBLim d σ lam q α T
    let ω := whOmega σ d lam q
    (∀ x ≥ (0 : ℝ), W x = (deriv ψ Φq)⁻¹ *
      (Real.exp (Φq * x) -
        uvBasisE1 ι ⬝ᵥ (NormedSpace.exp (x • uvGenerator a b T) *ᵥ uvVecV d σ lam q α T))) ∧
    uvGenerator a b T =
      downwardRecordGenerator (uvCMinus ω T) (uvDMinusPlus ω) (uvPsiFromAB ω a b) ∧
    (σ ^ 2 * a ^ 2 - 2 * d * a - 2 * (lam + q) + σ ^ 2 * (b ⬝ᵥ t) = 0 ∧
      σ ^ 2 • (b ᵥ* ((a - 2 * d / σ ^ 2) • (1 : Matrix ι ι ℝ) - T)) = (2 * lam) • α) ∧
    (Tendsto (fun n : ℕ ↦ (uvABIter σ d lam q α T n).1) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ (uvABIter σ d lam q α T n).2) atTop (𝓝 b)) := by
  refine ⟨fun x hx ↦ ?_, (uvLim_downwardRecordGenerator_eq hσ hlam hq α T).symm,
    ⟨uvLim_ivanovs_scalar hσ hq hME, uvLim_ivanovs_vector hσ hq hME⟩,
    ⟨tendsto_uvABIter_fst hσ hlam hq hME, tendsto_uvABIter_snd hσ hlam hq hME⟩⟩
  rw [eq_uvScaleFunction_of_isScaleFunction hσ hlam hq hME hderiv hW x hx,
    uvScaleFunction_of_nonneg d σ lam q α T hx]

end MainTheorem

end Papers.arxiv_2604_08889
