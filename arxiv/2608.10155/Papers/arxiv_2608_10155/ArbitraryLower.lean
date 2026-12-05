module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.Arbitrary

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adaptive Lower Bounds for Arbitrary Predictions (`arXiv:2608.10155`, Section 5.1 & Appendix E.2)

This module formalizes the information-theoretic minimax lower bounds for adaptive testing with
arbitrary black-box predictions from Section 5.1 and Appendix E.2 of `arXiv:2608.10155`: the
pointwise Rademacher × uniform-sphere mixture lower bound (Lemma E.1) and the repaired separation
curve lower bound (Lemma 7), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.lemma_alt_point_lb_union_multiple_gaussian_seq_l2_testing`: Lemma E.1
  (`\label{lemma:alt_point_lb_union_multiple_gaussian_seq_l2_testing}`, `guess.tex:1373-1426`).
* `Papers.arxiv_2608_10155.lemma_lb_union_multiple_gaussian_seq_l2_testing`: repaired Lemma 7
  (`\label{lemma:lb_union_multiple_gaussian_seq_l2_testing}`, `guess.tex:758-760,1351-1369`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Orthonormal-Column Isometry and Rademacher Exponential-Moment Helpers -/

private lemma inner_toEuclideanLin_of_orthCols {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ}
    (hM : Mᵀ * M = 1) (u v : EuclideanSpace ℝ (Fin b)) :
    ⟪M.toEuclideanLin u, M.toEuclideanLin v⟫ = ⟪u, v⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  change ⟪u, (Matrix.toLpLin 2 2 Mᵀ ∘ₗ Matrix.toLpLin 2 2 M) v⟫ = ⟪u, v⟫
  rw [← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one, LinearMap.id_apply]

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacher_sum_exp_le {q : ℕ} (t : Fin q → ℝ) (w₁ : Fin q → Bool) :
    (Fintype.card (Fin q → Bool) : ℝ≥0∞)⁻¹ *
        ∑ w₂ : Fin q → Bool, ENNReal.ofReal
          (Real.exp (∑ l : Fin q, t l * (rademacherSign (w₁ l) * rademacherSign (w₂ l)))) ≤
      ENNReal.ofReal (Real.exp (∑ l : Fin q, t l ^ 2 / 2)) := by
  have hBoolSum : ∀ l : Fin q,
      (∑ b : Bool, Real.exp (t l * (rademacherSign (w₁ l) * rademacherSign b))) =
        2 * Real.cosh (t l) := fun l ↦ by
    rw [Fintype.sum_bool]
    cases w₁ l
    · simp only [rademacherSign, ↓reduceIte, Bool.false_eq_true, Real.cosh_eq]; ring
    · simp only [rademacherSign, ↓reduceIte, Bool.false_eq_true, Real.cosh_eq]; ring
  have hRealLe : (∑ w₂ : Fin q → Bool,
        Real.exp (∑ l : Fin q, t l * (rademacherSign (w₁ l) * rademacherSign (w₂ l)))) ≤
      (2 : ℝ) ^ q * Real.exp (∑ l : Fin q, t l ^ 2 / 2) := by
    conv_lhs => arg 2; ext w₂; rw [Real.exp_sum]
    have hFlip := (Fintype.prod_sum (fun (l : Fin q) (b : Bool) ↦
      Real.exp (t l * (rademacherSign (w₁ l) * rademacherSign b)))).symm
    rw [hFlip]
    calc
      (∏ l : Fin q, ∑ b : Bool, Real.exp (t l * (rademacherSign (w₁ l) * rademacherSign b)))
        = ∏ l : Fin q, (2 * Real.cosh (t l)) := Finset.prod_congr rfl fun l _ ↦ hBoolSum l
      _ ≤ ∏ l : Fin q, (2 * Real.exp (t l ^ 2 / 2)) :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity)
            (fun l _ ↦ mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (t l)) zero_le_two)
      _ = (2 : ℝ) ^ q * Real.exp (∑ l : Fin q, t l ^ 2 / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.exp_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  have hCard : (Fintype.card (Fin q → Bool) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ q) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have h2q_ne0 : ENNReal.ofReal ((2 : ℝ) ^ q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos zero_lt_two q)).ne'
  have h2q_top : ENNReal.ofReal ((2 : ℝ) ^ q) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    (Fintype.card (Fin q → Bool) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (∑ w₂ : Fin q → Bool,
          Real.exp (∑ l : Fin q, t l * (rademacherSign (w₁ l) * rademacherSign (w₂ l))))
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ q))⁻¹ *
          ENNReal.ofReal ((2 : ℝ) ^ q * Real.exp (∑ l : Fin q, t l ^ 2 / 2)) := by
        rw [hCard]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hRealLe) zero_le
    _ = ENNReal.ofReal (Real.exp (∑ l : Fin q, t l ^ 2 / 2)) := by
        rw [ENNReal.ofReal_mul (pow_nonneg zero_le_two q), ← mul_assoc,
          ENNReal.inv_mul_cancel h2q_ne0 h2q_top, one_mul]

private lemma ennreal_natCast_lt_mul_div_imp {C a q : ℝ} {n : ℕ}
    (hC : 0 < C) (ha : 0 < a) (hq : 0 ≤ q)
    (h : (n : ℝ≥0∞) < ENNReal.ofReal C * (ENNReal.ofReal a / ENNReal.ofReal q)) :
    (n : ℝ) * q ≤ C * a := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [mul_zero]; exact mul_nonneg hC.le ha.le
  · rw [← ENNReal.ofReal_div_of_pos hq_pos, ← ENNReal.ofReal_mul hC.le, ← mul_div_assoc,
      ← ENNReal.ofReal_natCast] at h
    have hRealLt : (n : ℝ) < C * a / q :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)).mp h
    exact ((lt_div_iff₀ hq_pos).mp hRealLt).le

/-! ### 2. Lemma E.1 and Repaired Lemma 7 -/

private lemma lintegral_prod_rademacher_sphere_le
    {E S W : Type*} [MeasurableSpace E] [MeasurableSpace S] [Fintype W] [Nonempty W]
    (G : E × E → ℝ≥0∞) (hG_meas : Measurable G)
    (φ : E × S → E) (hφ_meas : Measurable φ)
    (σ : Measure S) [IsProbabilityMeasure σ]
    (x_w : W → E)
    (radExp : W → W → ℝ) (sphExp : S → S → ℝ)
    (hSphExp_meas : ∀ u₁ : S, Measurable fun u₂ : S ↦ sphExp u₁ u₂)
    (B_rad B_sph : ℝ≥0∞)
    (hDecomp : ∀ w₁ w₂ u₁ u₂,
      G (φ (x_w w₁, u₁), φ (x_w w₂, u₂)) =
        ENNReal.ofReal (Real.exp (radExp w₁ w₂)) * ENNReal.ofReal (Real.exp (sphExp u₁ u₂)))
    (hSphInt : ∀ u₁ : S, (∫⁻ u₂ : S, ENNReal.ofReal (Real.exp (sphExp u₁ u₂)) ∂σ) ≤ B_sph)
    (hRadSum : ∀ w₁ : W,
      (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w₂ : W, ENNReal.ofReal (Real.exp (radExp w₁ w₂)) ≤ B_rad) :
    let μ := ((uniformFinMeasure x_w).prod σ).map φ
    ∫⁻ q, G q ∂(μ.prod μ) ≤ B_rad * B_sph := by
  intro μ
  let μ_rad := uniformFinMeasure x_w
  have : IsProbabilityMeasure μ_rad := isProbabilityMeasure_uniformFinMeasure x_w
  let ν := μ_rad.prod σ
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [lintegral_prod G hG_meas.aemeasurable]
  have hMap2 : ∀ x : E, ∫⁻ y, G (x, y) ∂μ = ∫⁻ p₂, G (x, φ p₂) ∂ν := fun x ↦
    lintegral_map (hG_meas.comp (measurable_const.prodMk measurable_id)) hφ_meas
  simp_rw [hMap2]
  have hMeasOuter : Measurable (fun x ↦ ∫⁻ p₂, G (x, φ p₂) ∂ν) :=
    (hG_meas.comp (measurable_fst.prodMk (hφ_meas.comp measurable_snd))).lintegral_prod_right'
  rw [lintegral_map hMeasOuter hφ_meas]
  have hF_meas : Measurable (fun z : (E × S) × (E × S) ↦ G (φ z.1, φ z.2)) :=
    hG_meas.comp ((hφ_meas.comp measurable_fst).prodMk (hφ_meas.comp measurable_snd))
  have hSplit1 : (∫⁻ p₁, ∫⁻ p₂, G (φ p₁, φ p₂) ∂ν ∂ν) =
      ∫⁻ a₁, ∫⁻ u₁, ∫⁻ a₂, ∫⁻ u₂, G (φ (a₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad ∂σ ∂μ_rad := by
    dsimp only [ν]
    rw [lintegral_prod _ hF_meas.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun a₁ ↦ lintegral_congr fun u₁ ↦ ?_
    exact lintegral_prod _ (hF_meas.comp
      (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hSplit1]
  have hM2 : ∀ a₁ u₁, Measurable (fun a₂ ↦ ∫⁻ u₂, G (φ (a₁, u₁), φ (a₂, u₂)) ∂σ) := fun a₁ u₁ ↦
    (hG_meas.comp (measurable_const.prodMk hφ_meas)).lintegral_prod_right'
  have hM3 : Measurable (fun a₁ ↦ ∫⁻ u₁, ∫⁻ a₂, ∫⁻ u₂, G (φ (a₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad ∂σ) :=
    by
    let H : (E × S) → ℝ≥0∞ := fun p₁ ↦ ∫⁻ p₂, G (φ p₁, φ p₂) ∂ν
    have hH_meas : Measurable H := hF_meas.lintegral_prod_right'
    have hH_eq : (fun a₁ ↦ ∫⁻ u₁, ∫⁻ a₂, ∫⁻ u₂, G (φ (a₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad ∂σ) =
        fun a₁ ↦ ∫⁻ u₁, H (a₁, u₁) ∂σ := by
      funext a₁; refine lintegral_congr fun u₁ ↦ ?_
      dsimp only [H, ν]
      exact (lintegral_prod _ (hF_meas.comp
        (measurable_const.prodMk measurable_id)).aemeasurable).symm
    rw [hH_eq]; exact hH_meas.lintegral_prod_right'
  rw [lintegral_uniformFinMeasure x_w hM3]
  have hPerW1 : ∀ w₁ : W,
      (∫⁻ u₁, ∫⁻ a₂, ∫⁻ u₂, G (φ (x_w w₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad ∂σ) ≤ B_rad * B_sph := by
    intro w₁
    have hPerU1 : ∀ u₁ : S,
        (∫⁻ a₂, ∫⁻ u₂, G (φ (x_w w₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad) ≤ B_rad * B_sph := fun u₁ ↦ by
      rw [lintegral_uniformFinMeasure x_w (hM2 (x_w w₁) u₁)]
      have hPerW2 : ∀ w₂ : W,
          (∫⁻ u₂, G (φ (x_w w₁, u₁), φ (x_w w₂, u₂)) ∂σ) ≤
            ENNReal.ofReal (Real.exp (radExp w₁ w₂)) * B_sph := fun w₂ ↦ by
        simp_rw [hDecomp w₁ w₂ u₁]
        have hMeasSph : Measurable (fun u₂ : S ↦ ENNReal.ofReal (Real.exp (sphExp u₁ u₂))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hSphExp_meas u₁))
        rw [lintegral_const_mul _ hMeasSph]
        exact mul_le_mul_of_nonneg_left (hSphInt u₁) zero_le
      calc
        (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w₂, ∫⁻ u₂, G (φ (x_w w₁, u₁), φ (x_w w₂, u₂)) ∂σ
          ≤ (Fintype.card W : ℝ≥0∞)⁻¹ *
              ∑ w₂, ENNReal.ofReal (Real.exp (radExp w₁ w₂)) * B_sph :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₂ _ ↦ hPerW2 w₂) zero_le
        _ = ((Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w₂, ENNReal.ofReal (Real.exp (radExp w₁ w₂))) * B_sph :=
            by rw [← Finset.sum_mul, mul_assoc]
        _ ≤ B_rad * B_sph := mul_le_mul_of_nonneg_right (hRadSum w₁) zero_le
    calc
      (∫⁻ u₁, ∫⁻ a₂, ∫⁻ u₂, G (φ (x_w w₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad ∂σ)
        ≤ ∫⁻ _ : S, (B_rad * B_sph) ∂σ := lintegral_mono hPerU1
      _ = B_rad * B_sph := by rw [lintegral_const, measure_univ, mul_one]
  have hCardNe0 : (Fintype.card W : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hCardTop : (Fintype.card W : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc
    (Fintype.card W : ℝ≥0∞)⁻¹ *
        ∑ w₁, ∫⁻ u₁, ∫⁻ a₂, ∫⁻ u₂, G (φ (x_w w₁, u₁), φ (a₂, u₂)) ∂σ ∂μ_rad ∂σ
      ≤ (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ _w₁, (B_rad * B_sph) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₁ _ ↦ hPerW1 w₁) zero_le
    _ = B_rad * B_sph := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hCardNe0 hCardTop, one_mul]

private lemma mixture_l2_chiSqDiv_le
    {d m n : ℕ} (hm : 0 < m) (hd : 0 < d) (hn : 0 < n)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} (hNz : IsNonzeroPredictions θHat)
    (hRank : 2 * Module.finrank ℝ (predSpan θHat) ≤ d)
    {εTilde : (Fin m → ℝ≥0) → ℝ} (hSame : HasIntrinsicSameSeparation θHat εTilde)
    (r : Fin m → ℝ≥0) {C η : ℝ} (hCpos : 0 < C) (hη_pos : 0 < η)
    (h5C2 : 5 * C ^ 2 = Real.log (1 + η))
    (hFeas : looseIntrinsicGamma θHat (εTilde r) r *
        Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ εTilde r)
    (hLtRate : (n : ℝ≥0∞) < ENNReal.ofReal C * looseIntrinsicCapRate θHat (εTilde r) r) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      (∀ᵐ θ ∂μ, gaussianSeqMeasure d n θ ∈ adaptiveAltMeasures n θHat εTilde) ∧
      chiSqDiv (μ.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≤ ENNReal.ofReal η := by
  obtain ⟨hOp1, hInt1⟩ := one_le_opNorm_and_predIntrinsicDim hm hNz
  set ε := εTilde r
  set U := predDirMatrix θHat
  set γ := ‖coordLowerVec θHat ε r‖
  have hU_pos : 0 < ‖U‖ := lt_of_lt_of_le zero_lt_one hOp1
  have hInt_pos : 0 < predIntrinsicDim θHat := lt_of_lt_of_le zero_lt_one hInt1
  have hGamma_nonneg : 0 ≤ looseIntrinsicGamma θHat ε r := by
    rw [looseIntrinsicGamma_def]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hε_nonneg : 0 ≤ ε :=
    le_trans (mul_nonneg hGamma_nonneg (Real.sqrt_nonneg _)) hFeas
  let D := Matrix.canonicalThinSVD U
  obtain ⟨hU_orth, hV_orth, _, hEval⟩ :=
    (Matrix.CompactSVD.isCompactSVD_iff D U).mp (Matrix.isOrderedThinSVD_canonicalThinSVD U).1
  obtain ⟨hSum2_tr, hTr_m, hSum4_tr, hTr_int⟩ := canonicalThinSVD_predDirMatrix_sums θHat
  have hS2 : ∑ l : Fin (min d m), D.s l ^ 2 = (m : ℝ) := hSum2_tr.trans (hTr_m hNz)
  set S4 := ∑ l : Fin (min d m), D.s l ^ 4
  have hS4_eq : S4 = predIntrinsicDim θHat * ‖U‖ ^ 4 := hSum4_tr.trans hTr_int
  have hS4_pos : 0 < S4 := by rw [hS4_eq]; positivity
  have hSqrtS4_pos : 0 < Real.sqrt S4 := Real.sqrt_pos.mpr hS4_pos
  have hFeasSq : (m : ℝ) * γ ^ 2 / S4 ≤ ε ^ 2 := by
    have hSq1 : looseIntrinsicGamma θHat ε r ^ 2 * ((m : ℝ) / predIntrinsicDim θHat) ≤ ε ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg hGamma_nonneg (Real.sqrt_nonneg _)) hFeas 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
    have hU2_le : ‖U‖ ^ 2 ≤ ‖U‖ ^ 4 := by nlinarith [sq_nonneg (‖U‖ ^ 2 - 1)]
    calc
      (m : ℝ) * γ ^ 2 / S4 = (γ ^ 2 / ‖U‖ ^ 4) * ((m : ℝ) / predIntrinsicDim θHat) := by
        rw [hS4_eq]; field_simp [hInt_pos.ne', hU_pos.ne']
      _ ≤ (γ ^ 2 / ‖U‖ ^ 2) * ((m : ℝ) / predIntrinsicDim θHat) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity) hU2_le) (by positivity)
      _ = looseIntrinsicGamma θHat ε r ^ 2 * ((m : ℝ) / predIntrinsicDim θHat) := by
        rw [looseIntrinsicGamma_def, div_pow]
      _ ≤ ε ^ 2 := hSq1
  set ρ := Real.sqrt (ε ^ 2 - (m : ℝ) * γ ^ 2 / S4)
  have hρ_sq : ρ ^ 2 = ε ^ 2 - (m : ℝ) * γ ^ 2 / S4 := Real.sq_sqrt (sub_nonneg.mpr hFeasSq)
  let y_w : (Fin (min d m) → Bool) → EuclideanSpace ℝ (Fin (min d m)) :=
    fun w ↦ WithLp.toLp 2 fun l ↦ D.s l ^ 2 * rademacherSign (w l) / Real.sqrt S4
  let v_w : (Fin (min d m) → Bool) → EuclideanSpace ℝ (Fin m) := fun w ↦ D.V.toEuclideanLin (y_w w)
  let c_w : (Fin (min d m) → Bool) → EuclideanSpace ℝ (Fin (min d m)) :=
    fun w ↦ WithLp.toLp 2 fun l ↦ γ * D.s l * rademacherSign (w l) / Real.sqrt S4
  let x_w : (Fin (min d m) → Bool) → EuclideanSpace ℝ (Fin d) := fun w ↦ D.U.toEuclideanLin (c_w w)
  have hNorm_v : ∀ w, ‖v_w w‖ = 1 := fun w ↦ by
    have hSq : ‖v_w w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_of_orthCols hV_orth,
        real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      have hTerm : ∀ l : Fin (min d m), ‖(y_w w).ofLp l‖ ^ 2 = D.s l ^ 4 / S4 := fun l ↦ by
        dsimp [y_w]; rw [sq_abs, div_pow, mul_pow, rademacherSign_sq,
          Real.sq_sqrt hS4_pos.le]; ring
      rw [Finset.sum_congr rfl fun l _ ↦ hTerm l, ← Finset.sum_div, div_self hS4_pos.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hSq)
  have hx_span : ∀ w, x_w w ∈ predSpan θHat := fun w ↦ by
    rw [← range_predDirMatrix_toEuclideanLin]
    let z_w : EuclideanSpace ℝ (Fin (min d m)) :=
      WithLp.toLp 2 fun l ↦ γ * rademacherSign (w l) / Real.sqrt S4
    refine ⟨D.V.toEuclideanLin z_w, ?_⟩
    have hDiag : (Matrix.diagonal D.s).toEuclideanLin z_w = c_w w := by
      ext l; simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, z_w, c_w]; ring
    change (predDirMatrix θHat).toEuclideanLin (D.V.toEuclideanLin z_w) = D.U.toEuclideanLin (c_w w)
    rw [show predDirMatrix θHat = U from rfl, hEval, Matrix.CompactSVD.eval_def]
    calc
      (D.U * Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (D.V.toEuclideanLin z_w)
        = ((Matrix.toLpLin 2 2 (D.U * Matrix.diagonal D.s * D.Vᵀ)).comp
            (Matrix.toLpLin 2 2 D.V)) z_w := rfl
      _ = (Matrix.toLpLin 2 2 ((D.U * Matrix.diagonal D.s * D.Vᵀ) * D.V)) z_w := by
          rw [← Matrix.toLpLin_mul_same]
      _ = (Matrix.toLpLin 2 2 (D.U * Matrix.diagonal D.s)) z_w := by
          rw [Matrix.mul_assoc (D.U * Matrix.diagonal D.s) D.Vᵀ D.V, hV_orth, Matrix.mul_one]
      _ = ((Matrix.toLpLin 2 2 D.U).comp (Matrix.toLpLin 2 2 (Matrix.diagonal D.s))) z_w := by
          rw [← Matrix.toLpLin_mul_same]
      _ = D.U.toEuclideanLin (c_w w) := by
          change D.U.toEuclideanLin ((Matrix.diagonal D.s).toEuclideanLin z_w) = _; rw [hDiag]
  have hUT_x : ∀ w, Uᵀ.toEuclideanLin (x_w w) = γ • v_w w := fun w ↦ by
    have hDiagC : (Matrix.diagonal D.s).toEuclideanLin (c_w w) = γ • y_w w := by
      ext l; simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, c_w, y_w]; ring
    have hUT_eval : Uᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
      rw [hEval, Matrix.CompactSVD.eval_def]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    dsimp only [x_w, v_w]
    rw [hUT_eval]
    calc
      (D.V * Matrix.diagonal D.s * D.Uᵀ).toEuclideanLin (D.U.toEuclideanLin (c_w w))
        = ((Matrix.toLpLin 2 2 (D.V * Matrix.diagonal D.s * D.Uᵀ)).comp
            (Matrix.toLpLin 2 2 D.U)) (c_w w) := rfl
      _ = (Matrix.toLpLin 2 2 ((D.V * Matrix.diagonal D.s * D.Uᵀ) * D.U)) (c_w w) := by
          rw [← Matrix.toLpLin_mul_same]
      _ = (Matrix.toLpLin 2 2 (D.V * Matrix.diagonal D.s)) (c_w w) := by
          rw [Matrix.mul_assoc (D.V * Matrix.diagonal D.s) D.Uᵀ D.U, hU_orth, Matrix.mul_one]
      _ = ((Matrix.toLpLin 2 2 D.V).comp (Matrix.toLpLin 2 2 (Matrix.diagonal D.s))) (c_w w) := by
          rw [← Matrix.toLpLin_mul_same]
      _ = γ • D.V.toEuclideanLin (y_w w) := by
          change D.V.toEuclideanLin ((Matrix.diagonal D.s).toEuclideanLin (c_w w)) = _
          rw [hDiagC, map_smul]
  have hx_norm_sq : ∀ w, ‖x_w w‖ ^ 2 = (m : ℝ) * γ ^ 2 / S4 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_of_orthCols hU_orth,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    have hTerm : ∀ l : Fin (min d m), ‖(c_w w).ofLp l‖ ^ 2 = γ ^ 2 * D.s l ^ 2 / S4 := fun l ↦ by
      dsimp [c_w]; rw [sq_abs, div_pow, mul_pow, mul_pow, rademacherSign_sq,
        Real.sq_sqrt hS4_pos.le]; ring
    rw [Finset.sum_congr rfl fun l _ ↦ hTerm l, ← Finset.sum_div, ← Finset.mul_sum, hS2, mul_comm]
  have hV_row_sq : ∀ i : Fin m, ∑ l : Fin (min d m), (D.V i l * D.s l) ^ 2 = 1 := fun i ↦ by
    have hDiag1 : (Uᵀ * U) i i = 1 := by
      rw [Matrix.mul_apply]
      have hEq : (∑ a : Fin d, Uᵀ i a * U a i) = ‖predDir θHat i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by
          change (predDirMatrix θHat)ᵀ i a * predDirMatrix θHat a i = _
          rw [Matrix.transpose_apply, predDirMatrix_apply, Real.norm_eq_abs, sq_abs, sq]
      rw [hEq, norm_predDir hNz i, one_pow]
    have hGram : Uᵀ * U = D.V * Matrix.diagonal (fun l ↦ D.s l ^ 2) * D.Vᵀ := by
      rw [hEval, Matrix.CompactSVD.eval_def]
      have hT : (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hT]
      calc
        (D.V * Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
          = (D.V * Matrix.diagonal D.s) * (D.Uᵀ * D.U) * (Matrix.diagonal D.s * D.Vᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal (fun l ↦ D.s l ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp [sq]
    rw [hGram, Matrix.mul_apply] at hDiag1
    rw [← hDiag1]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have hv_coord_le : ∀ w (i : Fin m), |(v_w w).ofLp i * γ| ≤ ε := fun w i ↦ by
    have hExpand : (v_w w).ofLp i =
        ∑ l : Fin (min d m),
          (D.V i l * D.s l) * (D.s l * rademacherSign (w l) / Real.sqrt S4) := by
      change (D.V *ᵥ (y_w w).ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, y_w]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun l : Fin (min d m) ↦ D.V i l * D.s l)
      (fun l : Fin (min d m) ↦ D.s l * rademacherSign (w l) / Real.sqrt S4)
    have hFac2 : (∑ l : Fin (min d m), (D.s l * rademacherSign (w l) / Real.sqrt S4) ^ 2) =
        (m : ℝ) / S4 := by
      have h1 : ∀ l : Fin (min d m),
          (D.s l * rademacherSign (w l) / Real.sqrt S4) ^ 2 = D.s l ^ 2 / S4 := fun l ↦ by
        rw [div_pow, mul_pow, rademacherSign_sq, mul_one, Real.sq_sqrt hS4_pos.le]
      rw [Finset.sum_congr rfl fun l _ ↦ h1 l, ← Finset.sum_div, hS2]
    rw [← hExpand, hV_row_sq i, one_mul, hFac2] at hCS
    have hMulSq : ((v_w w).ofLp i * γ) ^ 2 ≤ ε ^ 2 := by
      calc
        ((v_w w).ofLp i * γ) ^ 2 = (v_w w).ofLp i ^ 2 * γ ^ 2 := by ring
        _ ≤ ((m : ℝ) / S4) * γ ^ 2 := mul_le_mul_of_nonneg_right hCS (sq_nonneg γ)
        _ = (m : ℝ) * γ ^ 2 / S4 := by ring
        _ ≤ ε ^ 2 := hFeasSq
    exact (abs_le_of_sq_le_sq' hMulSq hε_nonneg).elim (fun h1 h2 ↦ abs_le.mpr ⟨h1, h2⟩)
  have hRadNonneg : ∀ w (i : Fin m),
      0 ≤ ε ^ 2 + predNorm θHat i ^ 2 - 2 * predNorm θHat i * ((v_w w).ofLp i * γ) := fun w i ↦ by
    have hle := (abs_le.mp (hv_coord_le w i)).2
    have hhi : 0 ≤ predNorm θHat i := by simp [predNorm_apply]
    nlinarith [sq_nonneg (ε - predNorm θHat i)]
  let rNew : (Fin (min d m) → Bool) → Fin m → ℝ≥0 := fun w i ↦
    ⟨Real.sqrt (ε ^ 2 + predNorm θHat i ^ 2 - 2 * predNorm θHat i * ((v_w w).ofLp i * γ)),
      Real.sqrt_nonneg _⟩
  have hCoordEq : ∀ w, coordLowerVec θHat ε (rNew w) = γ • v_w w := fun w ↦ by
    ext i
    have hi_pos : 0 < predNorm θHat i := by
      rw [predNorm_apply]; exact norm_pos_iff.mpr (isNonzeroPredictions_iff.mp hNz i)
    rw [coordLowerVec_apply, coordLowerBound_def]
    change (ε ^ 2 + predNorm θHat i ^ 2 - (rNew w i : ℝ) ^ 2) / (2 * predNorm θHat i) =
      γ * (v_w w).ofLp i
    have hSqR : (rNew w i : ℝ) ^ 2 =
        ε ^ 2 + predNorm θHat i ^ 2 - 2 * predNorm θHat i * ((v_w w).ofLp i * γ) := by
      change (Real.sqrt _) ^ 2 = _; exact Real.sq_sqrt (hRadNonneg w i)
    rw [hSqR]; field_simp [hi_pos.ne']; ring
  have hEpsNew : ∀ w, εTilde (rNew w) = ε := fun w ↦ by
    refine hasIntrinsicSameSeparation_iff.mp hSame r (rNew w) ε rfl ?_
    rw [looseIntrinsicGamma_def, looseIntrinsicGamma_def, hCoordEq w, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), hNorm_v w, mul_one]
  have hOrthRank_ge : d ≤ 2 * Module.finrank ℝ (predSpan θHat)ᗮ := by
    rw [finrank_predSpan_orth_eq]; omega
  have hOrthRank_pos : 0 < Module.finrank ℝ (predSpan θHat)ᗮ := by omega
  have : Nontrivial (predSpan θHat)ᗮ := Module.nontrivial_of_finrank_pos hOrthRank_pos
  have : Nonempty (Fin (min d m) → Bool) := ⟨fun _ ↦ true⟩
  let S_orth := Metric.sphere (0 : (predSpan θHat)ᗮ) 1
  let σ : Measure S_orth := TauCeti.Probability.uniformSphereMeasure (predSpan θHat)ᗮ
  let μ_rad : Measure (EuclideanSpace ℝ (Fin d)) := uniformFinMeasure x_w
  have : IsProbabilityMeasure μ_rad := isProbabilityMeasure_uniformFinMeasure x_w
  have : IsProbabilityMeasure σ := inferInstance
  let φ : EuclideanSpace ℝ (Fin d) × S_orth → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + ρ • ((p.2 : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_meas : Measurable φ := hφ_cont.measurable
  let ν := μ_rad.prod σ
  let μ := ν.map φ
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hPointInAlt : ∀ w (u : S_orth), φ (x_w w, u) ∈ altParamSet θHat ε (rNew w) := by
    intro w u
    set z : EuclideanSpace ℝ (Fin d) := ((u : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d))
    have hz_mem : z ∈ (predSpan θHat)ᗮ := (u : (predSpan θHat)ᗮ).2
    have hz_norm : ‖z‖ = 1 := by
      have hu1 : ‖(u : (predSpan θHat)ᗮ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      change ‖(u : (predSpan θHat)ᗮ)‖ = 1; exact hu1
    have hOrthXZ : ⟪x_w w, ρ • z⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm z (x_w w),
        (Submodule.mem_orthogonal' _ z).mp hz_mem (x_w w) (hx_span w), mul_zero]
    have hNormφ : ‖φ (x_w w, u)‖ = ε := by
      have hSq : ‖φ (x_w w, u)‖ ^ 2 = ε ^ 2 := by
        dsimp only [φ]
        rw [norm_add_sq_real, hOrthXZ, mul_zero, add_zero, hx_norm_sq w, norm_smul,
          Real.norm_eq_abs, hz_norm, mul_one, sq_abs, hρ_sq, add_sub_cancel]
      exact (sq_eq_sq₀ (norm_nonneg _) hε_nonneg).mp hSq
    refine mem_altParamSet_iff.mpr ⟨hNormφ.ge,
      (mem_predBall_iff_inner_ge_of_norm_eq hNz hNormφ).mpr fun i ↦ ?_⟩
    dsimp only [φ]
    rw [inner_add_left, inner_smul_left, inner_predDir_of_mem_orthogonal hz_mem i, mul_zero,
      add_zero, ← predDirMatrix_transpose_toEuclideanLin_apply, hUT_x w, ← hCoordEq w,
      coordLowerVec_apply]
  have hSupp : ∀ᵐ θ ∂μ, gaussianSeqMeasure d n θ ∈ adaptiveAltMeasures n θHat εTilde := by
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ w : Fin (min d m) → Bool, altParamSet θHat ε (rNew w)
    have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun w ↦ by
      rw [altParamSet_def, predBall_def]
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_iInter fun _ ↦ isClosed_closedBall)
    have hK_sub : K ⊆ adaptiveParamSet θHat εTilde := by
      rintro θ hθ; obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hθ
      exact mem_adaptiveParamSet_iff.mpr ⟨rNew w, by rwa [hEpsNew w]⟩
    have hPreSub : φ ⁻¹' Kᶜ ⊆ (Set.range x_w)ᶜ ×ˢ (Set.univ : Set S_orth) := by
      rintro ⟨a, u⟩ hau; refine ⟨fun ha ↦ hau ?_, trivial⟩
      rcases ha with ⟨w, rfl⟩; exact Set.mem_iUnion.mpr ⟨w, hPointInAlt w u⟩
    have hμK0 : μ Kᶜ = 0 := by
      dsimp only [μ]
      rw [Measure.map_apply hφ_meas hK_closed.measurableSet.compl]
      refine measure_mono_null hPreSub ?_
      dsimp only [ν]; rw [Measure.prod_prod, uniformFinMeasure_compl_range x_w, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hμK0] with θ hθ
    rw [compl_compl] at hθ; rw [adaptiveAltMeasures_def]; exact ⟨θ, hK_sub hθ, rfl⟩
  have hChiLe : chiSqDiv (μ.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≤
      ENNReal.ofReal η := by
    have hId := one_add_chiSqDiv_bind_gaussianSeqMeasure hn μ
    let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪q.1, q.2⟫))
    have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((n : ℝ) * ⟪q.1, q.2⟫)).measurable
    set kOrth : ℝ := (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ)
    have hkOrth_pos : 0 < kOrth := Nat.cast_pos.mpr hOrthRank_pos
    let sphExp : S_orth → S_orth → ℝ := fun u₁ u₂ ↦
      (n : ℝ) * ρ ^ 2 * ⟪(u₁ : (predSpan θHat)ᗮ), (u₂ : (predSpan θHat)ᗮ)⟫
    have hSphExp_meas : ∀ u₁ : S_orth, Measurable fun u₂ : S_orth ↦ sphExp u₁ u₂ :=
      fun u₁ ↦ (by fun_prop : Continuous fun u₂ : S_orth ↦ sphExp u₁ u₂).measurable
    have hSphereInt : ∀ u₁ : S_orth,
        (∫⁻ u₂ : S_orth, ENNReal.ofReal (Real.exp (sphExp u₁ u₂)) ∂σ) ≤
          ENNReal.ofReal (Real.exp (2 * (n : ℝ) ^ 2 * ρ ^ 4 / kOrth)) := fun u₁ ↦ by
      set vVec : (predSpan θHat)ᗮ :=
        ((n : ℝ) * ρ ^ 2 / Real.sqrt kOrth) • (u₁ : (predSpan θHat)ᗮ)
      have hInnerEq : ∀ u₂ : S_orth,
          sphExp u₁ u₂ = ⟪vVec, Real.sqrt kOrth • (u₂ : (predSpan θHat)ᗮ)⟫ := fun u₂ ↦ by
        dsimp only [sphExp, vVec]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hSqrtNe : Real.sqrt kOrth ≠ 0 := (Real.sqrt_pos.mpr hkOrth_pos).ne'
        field_simp [hSqrtNe]
      simp_rw [hInnerEq]
      have hInt := TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure
        (E := (predSpan θHat)ᗮ) (Real.sqrt kOrth • vVec)
      have hInt' : Integrable (fun u₂ : S_orth ↦
          Real.exp ⟪vVec, Real.sqrt kOrth • (u₂ : (predSpan θHat)ᗮ)⟫) σ := by
        refine hInt.congr (Filter.Eventually.of_forall fun u₂ ↦ ?_)
        dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [← ofReal_integral_eq_lintegral_ofReal hInt'
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((integral_exp_inner_uniformSphereMeasure_le
        (predSpan θHat)ᗮ vVec).trans (Real.exp_le_exp.mpr ?_))
      have hu₁_norm : ‖(u₁ : (predSpan θHat)ᗮ)‖ = 1 := mem_sphere_zero_iff_norm.mp u₁.2
      dsimp only [vVec]
      rw [norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one, sq_abs, div_pow,
        Real.sq_sqrt hkOrth_pos.le]
      ring_nf; rfl
    let tVec : Fin (min d m) → ℝ := fun l ↦ (n : ℝ) * γ ^ 2 * D.s l ^ 2 / S4
    have hSumTSq : (∑ l : Fin (min d m), tVec l ^ 2 / 2) = (n : ℝ) ^ 2 * γ ^ 4 / (2 * S4) := by
      have h1 : ∀ l : Fin (min d m),
          tVec l ^ 2 / 2 = ((n : ℝ) ^ 2 * γ ^ 4 / (2 * S4 ^ 2)) * D.s l ^ 4 := fun l ↦ by
        dsimp [tVec]; ring
      rw [Finset.sum_congr rfl fun l _ ↦ h1 l, ← Finset.mul_sum, show ∑ l, D.s l ^ 4 = S4 from rfl]
      field_simp [hS4_pos.ne']
    let radExp : (Fin (min d m) → Bool) → (Fin (min d m) → Bool) → ℝ := fun w₁ w₂ ↦
      ∑ l : Fin (min d m), tVec l * (rademacherSign (w₁ l) * rademacherSign (w₂ l))
    have hDecompInner : ∀ w₁ w₂ (u₁ u₂ : S_orth),
        G (φ (x_w w₁, u₁), φ (x_w w₂, u₂)) =
          ENNReal.ofReal (Real.exp (radExp w₁ w₂)) * ENNReal.ofReal (Real.exp (sphExp u₁ u₂)) := by
      intro w₁ w₂ u₁ u₂; dsimp only [G, φ, radExp, sphExp]
      have hOrth12 : ⟪x_w w₁, ρ • ((u₂ : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
        rw [inner_smul_right, real_inner_comm _ (x_w w₁),
          (Submodule.mem_orthogonal' _ _).mp (u₂ : (predSpan θHat)ᗮ).2 _ (hx_span w₁), mul_zero]
      have hOrth21 : ⟪ρ • ((u₁ : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d)), x_w w₂⟫ = 0 := by
        rw [inner_smul_left, RCLike.conj_to_real,
          (Submodule.mem_orthogonal' _ _).mp (u₁ : (predSpan θHat)ᗮ).2 _ (hx_span w₂), mul_zero]
      have hRadIn : (n : ℝ) * ⟪x_w w₁, x_w w₂⟫ =
          ∑ l : Fin (min d m), tVec l * (rademacherSign (w₁ l) * rademacherSign (w₂ l)) := by
        rw [inner_toEuclideanLin_of_orthCols hU_orth, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp [c_w, tVec]
        change (n : ℝ) * (γ * D.s l * rademacherSign (w₂ l) / Real.sqrt S4 *
          (starRingEnd ℝ) (γ * D.s l * rademacherSign (w₁ l) / Real.sqrt S4)) = _
        rw [starRingEnd_apply, star_trivial]
        field_simp [hSqrtS4_pos.ne']
        rw [Real.sq_sqrt hS4_pos.le]; ring
      have hSphIn : (n : ℝ) * ⟪ρ • ((u₁ : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d)),
            ρ • ((u₂ : (predSpan θHat)ᗮ) : EuclideanSpace ℝ (Fin d))⟫ =
          (n : ℝ) * ρ ^ 2 * ⟪(u₁ : (predSpan θHat)ᗮ), (u₂ : (predSpan θHat)ᗮ)⟫ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, Submodule.coe_inner]; ring
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, inner_add_left,
        inner_add_right, inner_add_right, hOrth12, hOrth21, add_zero, zero_add, mul_add, hRadIn,
        hSphIn]
    have hRadSum : ∀ w₁, (Fintype.card (Fin (min d m) → Bool) : ℝ≥0∞)⁻¹ *
          ∑ w₂, ENNReal.ofReal (Real.exp (radExp w₁ w₂)) ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2 * γ ^ 4 / (2 * S4))) := fun w₁ ↦ by
      have hR := rademacher_sum_exp_le tVec w₁
      rwa [hSumTSq] at hR
    have hProdLe : ∫⁻ q, G q ∂(μ.prod μ) ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2 * γ ^ 4 / (2 * S4) +
          2 * (n : ℝ) ^ 2 * ρ ^ 4 / kOrth)) := by
      refine (lintegral_prod_rademacher_sphere_le G hG_meas φ hφ_meas σ x_w radExp sphExp
        hSphExp_meas _ _ hDecompInner hSphereInt hRadSum).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [looseIntrinsicCapRate_def] at hLtRate
    have hLt1 := lt_of_lt_of_le hLtRate (mul_le_mul_of_nonneg_left inf_le_left zero_le)
    have hLt2 := lt_of_lt_of_le hLtRate (mul_le_mul_of_nonneg_left inf_le_right zero_le)
    have hBnd1 := ennreal_natCast_lt_mul_div_imp hCpos (Real.sqrt_pos.mpr hInt_pos)
      (sq_nonneg _) hLt1
    have hBnd2 := ennreal_natCast_lt_mul_div_imp hCpos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
      (sq_nonneg ε) hLt2
    have hTerm1Le : (n : ℝ) ^ 2 * γ ^ 4 / (2 * S4) ≤ C ^ 2 / 2 := by
      have hSq := pow_le_pow_left₀ (by positivity) hBnd1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hInt_pos.le, looseIntrinsicGamma_def, div_pow] at hSq
      have hSq' : (n : ℝ) ^ 2 * (γ ^ 4 / ‖U‖ ^ 4) ≤ C ^ 2 * predIntrinsicDim θHat := by
        calc (n : ℝ) ^ 2 * (γ ^ 4 / ‖U‖ ^ 4)
            = (n : ℝ) ^ 2 * (γ ^ 2 / ‖U‖ ^ 2) ^ 2 := by ring
          _ ≤ C ^ 2 * predIntrinsicDim θHat := hSq
      have hMulU := mul_le_mul_of_nonneg_right hSq' (by positivity : 0 ≤ ‖U‖ ^ 4)
      have hLhs : (n : ℝ) ^ 2 * (γ ^ 4 / ‖U‖ ^ 4) * ‖U‖ ^ 4 = (n : ℝ) ^ 2 * γ ^ 4 := by
        rw [mul_assoc, div_mul_cancel₀ _ (pow_pos hU_pos 4).ne']
      rw [hLhs, mul_assoc, ← hS4_eq] at hMulU
      rw [div_le_iff₀ (by positivity : 0 < 2 * S4)]
      linarith
    have hTerm2Le : 2 * (n : ℝ) ^ 2 * ρ ^ 4 / kOrth ≤ 4 * C ^ 2 := by
      have hSq := pow_le_pow_left₀ (by positivity) hBnd2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hSq
      have hSq' : (n : ℝ) ^ 2 * ε ^ 4 ≤ C ^ 2 * (d : ℝ) := by
        calc (n : ℝ) ^ 2 * ε ^ 4 = (n : ℝ) ^ 2 * (ε ^ 2) ^ 2 := by ring
          _ ≤ C ^ 2 * (d : ℝ) := hSq
      have hρ2_le : ρ ^ 2 ≤ ε ^ 2 := by
        rw [hρ_sq]
        exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg γ)) hS4_pos.le)
      have hρ4_le : ρ ^ 4 ≤ ε ^ 4 := by
        calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
          _ ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg ρ) hρ2_le 2
          _ = ε ^ 4 := by ring
      have hd_le_2k : (d : ℝ) ≤ 2 * kOrth := by
        change (d : ℝ) ≤ 2 * (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ)
        exact_mod_cast hOrthRank_ge
      have hStep1 : 2 * (n : ℝ) ^ 2 * ρ ^ 4 ≤ 2 * ((n : ℝ) ^ 2 * ε ^ 4) := by
        rw [mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ4_le (sq_nonneg _)) zero_le_two
      have hStep2 : 2 * (C ^ 2 * (d : ℝ)) ≤ 4 * C ^ 2 * kOrth := by
        calc 2 * (C ^ 2 * (d : ℝ)) ≤ 2 * (C ^ 2 * (2 * kOrth)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_le_2k (sq_nonneg C))
                zero_le_two
          _ = 4 * C ^ 2 * kOrth := by ring
      have hNumLe : 2 * (n : ℝ) ^ 2 * ρ ^ 4 ≤ 4 * C ^ 2 * kOrth :=
        hStep1.trans ((mul_le_mul_of_nonneg_left hSq' zero_le_two).trans hStep2)
      exact (div_le_iff₀ hkOrth_pos).mpr hNumLe
    have hExpLe : Real.exp ((n : ℝ) ^ 2 * γ ^ 4 / (2 * S4) +
        2 * (n : ℝ) ^ 2 * ρ ^ 4 / kOrth) ≤ 1 + η := by
      have hSumLe : (n : ℝ) ^ 2 * γ ^ 4 / (2 * S4) + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / kOrth ≤
          Real.log (1 + η) := by
        calc (n : ℝ) ^ 2 * γ ^ 4 / (2 * S4) + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / kOrth
            ≤ C ^ 2 / 2 + 4 * C ^ 2 := add_le_add hTerm1Le hTerm2Le
          _ ≤ 5 * C ^ 2 := by nlinarith [sq_nonneg C]
          _ = Real.log (1 + η) := h5C2
      rw [← Real.exp_log (by linarith : 0 < 1 + η)]
      exact Real.exp_le_exp.mpr hSumLe
    have hOneAddLe : 1 + chiSqDiv (μ.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≤
        1 + ENNReal.ofReal η := by
      rw [hId]
      exact hProdLe.trans ((ENNReal.ofReal_le_ofReal hExpLe).trans_eq
        (by rw [ENNReal.ofReal_add zero_le_one hη_pos.le, ENNReal.ofReal_one]))
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hOneAddLe
  exact ⟨μ, hμ_prob, hSupp, hChiLe⟩

/-- **Lemma E.1 (`\label{lemma:alt_point_lb_union_multiple_gaussian_seq_l2_testing}`,
`guess.tex:1373-1426`)**: pointwise adaptive minimax lower bound via a Rademacher-weighted singular
vector mixture on $\mathrm{span}(\hat{U})$ tensored with the uniform sphere distribution on
$\mathrm{span}(\hat{U})^\perp$. -/
theorem lemma_alt_point_lb_union_multiple_gaussian_seq_l2_testing
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < m → 0 < d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)}, IsNonzeroPredictions θHat →
        2 * Module.finrank ℝ (predSpan θHat) ≤ d →
      ∀ {εTilde : (Fin m → ℝ≥0) → ℝ}, HasIntrinsicSameSeparation θHat εTilde →
      ∀ (r : Fin m → ℝ≥0),
        looseIntrinsicGamma θHat (εTilde r) r *
            Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ εTilde r →
        (n : ℝ≥0∞) < ENNReal.ofReal C * looseIntrinsicCapRate θHat (εTilde r) r →
        β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) := by
  set η := fuzzyHypothesesConst α β
  have hη_pos : 0 < η := fuzzyHypothesesConst_pos hαβ
  have hLogPos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  set C := Real.sqrt (Real.log (1 + η) / 5)
  have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have h5C2 : 5 * C ^ 2 = Real.log (1 + η) := by
    dsimp [C]; rw [Real.sq_sqrt (by positivity)]; ring
  refine ⟨C, hCpos, fun {d m n} hm hd hn {θHat} hNz hRank {εTilde} hSame r hFeas hLtRate ↦ ?_⟩
  obtain ⟨μ, hμ_prob, hSupp, hChiLe⟩ := mixture_l2_chiSqDiv_le hm hd hn hNz hRank hSame r hCpos
    hη_pos h5C2 hFeas hLtRate
  exact minimaxTestingRisk_gt_of_chiSqDiv_bind_le
    (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP)
    (measurable_gaussianSeqMeasure d hn) (fun _ ↦ inferInstance) μ hSupp hα hαβ hChiLe

/-- **Repaired Lemma 7 (`\label{lemma:lb_union_multiple_gaussian_seq_l2_testing}`,
`guess.tex:758-760,1351-1369`)**: there exist positive constants $C, C' > 0$ depending only on
$\alpha$ and $\beta$ ($0 \le \alpha$, $\alpha + \beta < 1$) such that for $\mathrm{rank}\,\hat{U}
\le d / 2$ and any curve $\tilde{\epsilon}$ satisfying Property 2 (`HasIntrinsicSameSeparation`), if
at some $r \in \mathbb{R}_+^m$ the feasibility condition $\tilde{\gamma}(\tilde{\epsilon}(r), r)
\sqrt{m / \mathrm{Int}\,\Sigma^2} \le \tilde{\epsilon}(r)$ holds and either
`looseIntrinsicLowerSet n C' θHat r` is empty ($\tilde{\epsilon}_*(r) = +\infty$) or
$\tilde{\epsilon}(r) < C \cdot \tilde{\epsilon}_*(r)$, then $R_*(\mathcal{P}(\tilde{\epsilon})) >
\beta$ and no valid test is powerful. Conversely, any separation curve must satisfy both
nonemptiness of `looseIntrinsicLowerSet n C' θHat r` and
$C \cdot \tilde{\epsilon}_*(r) \le \tilde{\epsilon}(r)$ at every feasible $r$. -/
theorem lemma_lb_union_multiple_gaussian_seq_l2_testing
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {d m n : ℕ}, 0 < m → 0 < d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)}, IsNonzeroPredictions θHat →
        2 * Module.finrank ℝ (predSpan θHat) ≤ d →
      ∀ {εTilde : (Fin m → ℝ≥0) → ℝ}, HasIntrinsicSameSeparation θHat εTilde →
        (∀ r : Fin m → ℝ≥0,
          looseIntrinsicGamma θHat (εTilde r) r *
              Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ εTilde r →
          (¬ (looseIntrinsicLowerSet n C' θHat r).Nonempty ∨
            εTilde r < C * sInf (looseIntrinsicLowerSet n C' θHat r)) →
          β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) ∧
            ¬ IsSeparationCurve n α β θHat εTilde ∧
            ∀ ψ, ¬ IsPowerfulTest α β {nullSeqMeasure d n}
              (adaptiveAltMeasures n θHat εTilde) ψ) ∧
        (IsSeparationCurve n α β θHat εTilde →
          ∀ r : Fin m → ℝ≥0,
            looseIntrinsicGamma θHat (εTilde r) r *
                Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ εTilde r →
            (looseIntrinsicLowerSet n C' θHat r).Nonempty ∧
              C * sInf (looseIntrinsicLowerSet n C' θHat r) ≤ εTilde r) := by
  obtain ⟨C', hC'pos, hE1⟩ := lemma_alt_point_lb_union_multiple_gaussian_seq_l2_testing hα hαβ
  refine ⟨1, C', zero_lt_one, hC'pos, fun {d m n} hm hd hn {θHat} hNz hRank {εTilde} hSame ↦ ?_⟩
  have hMain : ∀ r : Fin m → ℝ≥0,
      looseIntrinsicGamma θHat (εTilde r) r *
          Real.sqrt ((m : ℝ) / predIntrinsicDim θHat) ≤ εTilde r →
      (¬ (looseIntrinsicLowerSet n C' θHat r).Nonempty ∨
        εTilde r < 1 * sInf (looseIntrinsicLowerSet n C' θHat r)) →
      β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) := by
    intro r hFeas hSub
    have hGam0 : 0 ≤ looseIntrinsicGamma θHat (εTilde r) r := by
      rw [looseIntrinsicGamma_def]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hε0 : 0 ≤ εTilde r := le_trans (mul_nonneg hGam0 (Real.sqrt_nonneg _)) hFeas
    have hRateLt : (n : ℝ≥0∞) < ENNReal.ofReal C' * looseIntrinsicCapRate θHat (εTilde r) r := by
      by_contra hGe; push Not at hGe
      have hMem : εTilde r ∈ looseIntrinsicLowerSet n C' θHat r :=
        mem_looseIntrinsicLowerSet_iff.mpr ⟨hε0, hGe, hFeas⟩
      rcases hSub with hEmpty | hLt
      · exact hEmpty ⟨εTilde r, hMem⟩
      · have hInfLe := csInf_le ⟨0, fun _ h ↦ (mem_looseIntrinsicLowerSet_iff.mp h).1⟩ hMem
        linarith
    exact hE1 hm hd hn hNz hRank hSame r hFeas hRateLt
  refine ⟨fun r hFeas hSub ↦ ?_, fun hSep r hFeas ↦ ?_⟩
  · have hGt := hMain r hFeas hSub
    exact ⟨hGt, fun hSep ↦ not_le_of_gt hGt (isSeparationCurve_iff.mp hSep),
      fun ψ hPow ↦ not_le_of_gt hGt (minimaxTestingRisk_le_of_isPowerfulTest
        (fun _ hP ↦ isProbabilityMeasure_of_mem_adaptiveAltMeasures hP) hPow)⟩
  · refine ⟨?_, ?_⟩
    · by_contra hNotNe
      exact not_le_of_gt (hMain r hFeas (Or.inl hNotNe)) (isSeparationCurve_iff.mp hSep)
    · by_contra hLt; push Not at hLt
      exact not_le_of_gt (hMain r hFeas (Or.inr hLt)) (isSeparationCurve_iff.mp hSep)

end Papers.arxiv_2608_10155
