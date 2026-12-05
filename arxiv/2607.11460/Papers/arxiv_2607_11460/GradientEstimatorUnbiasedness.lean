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
public import Papers.arxiv_2607_11460.SupportingLemmas
public import Papers.arxiv_2607_11460.GradientEstimatorProduct

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import all Papers.arxiv_2607_11460.Defs

/-!
# Monte Carlo Gradient Estimator: Quantitative Bias Bounds and Unbiasedness

Non-asymptotic finite-`S` `L²` and `L¹` concentration bounds for the local self-normalized
importance-sampling gradient estimators and asymptotic unbiasedness of `mcMiniBatchGradX` and
`mcMiniBatchGradLam` (Proposition 2, `wdro.tex:500-560`) from Villuendas, Besançon, and Malick
(`arXiv:2607.11460v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.mcAmbientCostL2Bound`, `mcAmbientCostL2Bound_def`,
  `localWeightedAvg_l2_of_bounds`, `localCost_l2_ambient`.
* `Papers.arxiv_2607_11460.integral_norm_mcLocalGradX_sub_le`,
  `norm_integral_mcLocalGradX_sub_le`, `integral_abs_mcLocalCostAvg_sub_le`,
  `abs_integral_mcLocalCostAvg_sub_le`.
* `Papers.arxiv_2607_11460.tendsto_integral_mcLocalGradX`,
  `tendsto_integral_mcLocalCostAvg`, `tendsto_integral_mcMiniBatchGradX`,
  `tendsto_integral_mcMiniBatchGradLam`.

## Source correspondence

* `wdro.tex:500-560` (`Proposition 2`): `tendsto_integral_mcLocalGradX`,
  `tendsto_integral_mcLocalCostAvg`, `tendsto_integral_mcMiniBatchGradX`,
  `tendsto_integral_mcMiniBatchGradLam`.

## Formalization notes

Compact-`Xi` Assumptions 1–3 alone do not yield differentiability of `F` at `∇F`
(`compact_assumptions_not_convex_not_differentiable_smoothedWDROObj` in
`AmbientCounterexamples.lean`); under `HasAmbientGaussianBounds`, non-asymptotic `O(S⁻¹)` `L²` and
`O(S⁻¹/²)` bias bounds replace the asymptotic Vitali argument and cover quadratic ambient costs.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Self-normalized weight concentration helpers -/

section ConcentrationHelpers

private lemma chebyshev_badWeight_prob_le {α : Type*} [MeasurableSpace α] {S : ℕ} (hS : 1 ≤ S)
    {P : Measure α} [IsProbabilityMeasure P] {w : α → ℝ} (hw_meas : Measurable w) {W : ℝ}
    (hw_bdd : ∀ y, |w y| ≤ W) {a : ℝ} (ha : 0 < a) (ha_eq : a = ∫ y, w y ∂P) :
    (Measure.pi (fun _ : Fin S ↦ P)).real
        {ζ : Fin S → α | (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) < a / 2} ≤
      (4 / ((S : ℝ) * a ^ 2)) * ∫ y, w y ^ 2 ∂P := by
  let P_S := Measure.pi (fun _ : Fin S ↦ P); let Z : α → ℝ := fun y ↦ w y - a
  have hw_mem : MemLp w 2 P := MemLp.of_bound hw_meas.aestronglyMeasurable W
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hw_bdd y)
  have hZ_mem : MemLp Z 2 P := hw_mem.sub (memLp_const a)
  have hZ_mean : ∫ y, Z y ∂P = 0 := by rw [integral_sub (hw_mem.integrable one_le_two)
    (integrable_const a), ← ha_eq, integral_const, probReal_univ, one_smul, sub_self]
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (fun ζ : Fin S → α ↦ ((S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) - a) ^ 2) =
      fun ζ ↦ (S : ℝ)⁻¹ ^ 2 * (∑ s : Fin S, Z (ζ s)) ^ 2 := funext fun ζ ↦ by
    rw [show (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) - a = (S : ℝ)⁻¹ * ∑ s : Fin S, Z (ζ s) by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp, mul_pow]
  have hbar_int : Integrable (fun ζ ↦ ((S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) - a) ^ 2) P_S :=
    hdiff ▸ ((memLp_finsetSum Finset.univ fun s _ ↦
      hZ_mem.comp_measurePreserving (measurePreserving_eval _ s)).integrable_sq.const_mul _)
  have hpi := integral_norm_sq_finset_sum_pi (fun _ : Fin S ↦ P) (fun _ ↦ Z) Finset.univ
    (fun _ _ ↦ hZ_mem) (fun _ _ ↦ hZ_mean)
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hpi
  have hbar_le : ∫ ζ : Fin S → α, ((S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) - a) ^ 2 ∂P_S ≤
      (S : ℝ)⁻¹ * ∫ y, w y ^ 2 ∂P := by
    rw [hdiff, integral_const_mul, hpi, show (S : ℝ)⁻¹ ^ 2 * ((S : ℝ) * ∫ y, Z y ^ 2 ∂P) =
      (S : ℝ)⁻¹ * ∫ y, Z y ^ 2 ∂P from by field_simp]
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero, Real.norm_eq_abs, sq_abs, ← ha_eq]
      using integral_norm_sq_sub_integral_le hw_mem 0) (inv_nonneg.mpr (Nat.cast_nonneg S))
  have hmarkov : (a ^ 2 / 4) * P_S.real {ζ | (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) < a / 2} ≤
      (S : ℝ)⁻¹ * ∫ y, w y ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun ζ hζ ↦ by
      have hlt := Set.mem_ofPred_eq.mp hζ
      change a ^ 2 / 4 ≤ ((S : ℝ)⁻¹ * ∑ s, w (ζ s) - a) ^ 2; nlinarith) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hbar_int
        (a ^ 2 / 4)).trans hbar_le)
  exact ((le_div_iff₀' (by positivity : 0 < a ^ 2 / 4)).mpr hmarkov).trans_eq (by ring)

private lemma hoeffding_badWeight_prob_le {α : Type*} [MeasurableSpace α] {S : ℕ} (hS : 1 ≤ S)
    {P : Measure α} [IsProbabilityMeasure P] {w : α → ℝ} (hw_meas : Measurable w) {W : ℝ}
    (hW : 0 < W) (hw_Icc : ∀ y, w y ∈ Set.Icc 0 W) {a : ℝ} (ha : 0 < a)
    (ha_eq : a = ∫ y, w y ∂P) :
    (Measure.pi (fun _ : Fin S ↦ P)).real
        {ζ : Fin S → α | (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) < a / 2} ≤
      Real.exp (- (S : ℝ) * a ^ 2 / (2 * W ^ 2)) := by
  let P_S := Measure.pi (fun _ : Fin S ↦ P); let cW : ℝ≥0 := ⟨(W / 2) ^ 2, sq_nonneg _⟩
  let X : Fin S → (Fin S → α) → ℝ := fun s ζ ↦ a - w (ζ s)
  have hc_eq : (‖a - (a - W)‖₊ / 2) ^ 2 = cW := by
    ext; change (‖a - (a - W)‖ / 2) ^ 2 = (W / 2) ^ 2
    rw [Real.norm_eq_abs, show a - (a - W) = W by ring, abs_of_pos hW]
  have hX_subG : ∀ s : Fin S, HasSubgaussianMGF (X s) cW P_S := fun s ↦ by
    have h0 : ∫ ζ, X s ζ ∂P_S = 0 := by dsimp [P_S, X]; rw [integral_eval_pi (fun _ ↦ P) s
      (g := fun y ↦ a - w y) (measurable_const.sub hw_meas).aestronglyMeasurable, integral_sub
      (integrable_const a) (Integrable.of_mem_Icc 0 W hw_meas.aemeasurable (ae_of_all _ hw_Icc)),
      integral_const, probReal_univ, one_smul, ← ha_eq, sub_self]
    exact hc_eq ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((measurable_const.sub
      hw_meas).comp (measurable_pi_apply s)).aemeasurable (ae_of_all _ fun ζ ↦ ⟨by linarith
      [(hw_Icc (ζ s)).2], by linarith [(hw_Icc (ζ s)).1]⟩) h0
  have hsub : {ζ : Fin S → α | (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) < a / 2} ⊆
      {ζ : Fin S → α | (S : ℝ) * (a / 2) ≤ ∑ s : Fin S, X s ζ} := fun ζ hζ ↦ by
    have hlt := (inv_mul_lt_iff₀ (Nat.cast_pos.mpr hS)).mp (Set.mem_ofPred_eq.mp hζ)
    simp only [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; linarith
  refine (measureReal_mono hsub).trans ((HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (iIndepFun_pi (μ := fun _ : Fin S ↦ P) fun _ ↦ (measurable_const.sub hw_meas).aemeasurable)
    (s := Finset.univ) (fun s _ ↦ hX_subG s) (by positivity)).trans_eq ?_)
  congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, show (cW : ℝ) = (W / 2) ^ 2 from rfl]
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hW.ne']

private lemma selfNorm_sub_eq {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℕ}
    (hS : 1 ≤ S) (w : α → ℝ) (hw_pos : ∀ y, 0 < w y) (φ : α → F) (μ : F) (ζ : Fin S → α) :
    (∑ s : Fin S, w (ζ s))⁻¹ • ∑ s : Fin S, w (ζ s) • φ (ζ s) - μ =
      ((S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s))⁻¹ •
        ((S : ℝ)⁻¹ • ∑ s : Fin S, w (ζ s) • (φ (ζ s) - μ)) := by
  have hsum : 0 < ∑ s : Fin S, w (ζ s) :=
    Finset.sum_pos (fun s _ ↦ hw_pos (ζ s)) ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smul_smul, show ((S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s))⁻¹ * (S : ℝ)⁻¹ = (∑ s : Fin S, w (ζ s))⁻¹
    from by field_simp [hsum.ne']]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hsum.ne', one_smul]

private lemma selfNorm_goodEvent_sq_le {α F : Type*} [MeasurableSpace α] {S : ℕ} (hS : 1 ≤ S)
    {P : Measure α} [IsProbabilityMeasure P] {w : α → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ y, 0 < w y) {W : ℝ} (hw_le : ∀ y, w y ≤ W) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {φ : α → F} (hφ_mem : MemLp φ 2 P)
    (hY_sq_int : Integrable (fun ζ : Fin S → α ↦ ‖(∑ s : Fin S, w (ζ s))⁻¹ •
      ∑ s : Fin S, w (ζ s) • φ (ζ s) - (∫ y, w y ∂P)⁻¹ • ∫ y, w y • φ y ∂P‖ ^ 2)
      (Measure.pi fun _ : Fin S ↦ P)) :
    let a := ∫ y, w y ∂P; let μ_φ := a⁻¹ • ∫ y, w y • φ y ∂P
    let Y_S : (Fin S → α) → F := fun ζ ↦ (∑ s : Fin S, w (ζ s))⁻¹ • ∑ s : Fin S, w (ζ s) • φ (ζ s)
    let G : Set (Fin S → α) := {ζ | a / 2 ≤ (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s)}
    0 < a ∧ MeasurableSet G ∧ Integrable (fun y ↦ w y • φ y) P ∧
      MemLp (fun y ↦ w y • (φ y - μ_φ)) 2 P ∧
      ∫ ζ in G, ‖Y_S ζ - μ_φ‖ ^ 2 ∂Measure.pi (fun _ : Fin S ↦ P) ≤
        (4 / ((S : ℝ) * a ^ 2)) * ∫ y, ‖w y • (φ y - μ_φ)‖ ^ 2 ∂P := by
  intro a μ_φ Y_S G; let P_S := Measure.pi (fun _ : Fin S ↦ P)
  obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P Set.univ ≠ 0)
  have hW : 0 < W := (hw_pos y₀).trans_le (hw_le y₀)
  have hw_int : Integrable w P := (MemLp.of_bound hw_meas.aestronglyMeasurable W (ae_of_all _
    fun y ↦ by rw [Real.norm_of_nonneg (hw_pos y).le]; exact hw_le y)).integrable one_le_two
  have ha_pos : 0 < a := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (hw_pos y).le) hw_int]
    simp [show Function.support w = Set.univ from by ext y; simp [(hw_pos y).ne']]
  have hwφ_int : Integrable (fun y ↦ w y • φ y) P := ((hφ_mem.integrable one_le_two).norm
    |>.const_mul W).mono' (hw_meas.aestronglyMeasurable.smul hφ_mem.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw_pos y).le]; exact mul_le_mul_of_nonneg_right
        (hw_le y) (norm_nonneg _))
  have hG_meas : MeasurableSet G := measurableSet_le measurable_const (Measurable.const_mul
    (Finset.measurable_sum Finset.univ fun s _ ↦ hw_meas.comp (measurable_pi_apply s)) _)
  let Z : α → F := fun y ↦ w y • (φ y - μ_φ)
  have hZ_mem : MemLp Z 2 P := ((hφ_mem.sub (memLp_const μ_φ)).const_smul W).mono
    (hw_meas.aestronglyMeasurable.smul (hφ_mem.aestronglyMeasurable.sub
      aestronglyMeasurable_const)) (ae_of_all _ fun y ↦ by
      dsimp [Z]; rw [norm_smul, norm_smul, Real.norm_of_nonneg hW.le, Real.norm_of_nonneg
        (hw_pos y).le]; exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _))
  have hZ_mean : ∫ y, Z y ∂P = 0 := by
    rw [show Z = fun y ↦ w y • φ y - w y • μ_φ from funext fun _ ↦ smul_sub _ _ _,
      integral_sub hwφ_int (hw_int.smul_const μ_φ), integral_smul_const]
    dsimp [μ_φ]; rw [← show a = ∫ y, w y ∂P from rfl, smul_smul, mul_inv_cancel₀ ha_pos.ne',
      one_smul, sub_self]
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsumZ_sq : ∫ ζ : Fin S → α, ‖(S : ℝ)⁻¹ • ∑ s : Fin S, Z (ζ s)‖ ^ 2 ∂P_S =
      (S : ℝ)⁻¹ * ∫ y, ‖Z y‖ ^ 2 ∂P := by
    rw [show (fun ζ : Fin S → α ↦ ‖(S : ℝ)⁻¹ • ∑ s : Fin S, Z (ζ s)‖ ^ 2) = fun ζ ↦
        (S : ℝ)⁻¹ ^ 2 * ‖∑ s : Fin S, Z (ζ s)‖ ^ 2 from funext fun ζ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)), mul_pow],
      integral_const_mul, integral_norm_sq_finset_sum_pi (fun _ : Fin S ↦ P) (fun _ ↦ Z)
        Finset.univ (fun _ _ ↦ hZ_mem) (fun _ _ ↦ hZ_mean),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hsumZ_int : Integrable (fun ζ : Fin S → α ↦ ‖(S : ℝ)⁻¹ • ∑ s : Fin S, Z (ζ s)‖ ^ 2) P_S :=
    ((memLp_finsetSum Finset.univ fun s _ ↦ hZ_mem.comp_measurePreserving
      (measurePreserving_eval _ s)).const_smul (S : ℝ)⁻¹).norm.integrable_sq
  refine ⟨ha_pos, hG_meas, hwφ_int, hZ_mem, (setIntegral_mono_on hY_sq_int.integrableOn
    (hsumZ_int.const_mul (4 / a ^ 2)).integrableOn hG_meas fun ζ hζ ↦ ?_).trans
      ((setIntegral_le_integral (hsumZ_int.const_mul _) (ae_of_all _ fun _ ↦ mul_nonneg
        (by positivity) (sq_nonneg _))).trans_eq (by rw [integral_const_mul, hsumZ_sq]; ring))⟩
  have hbar_pos : 0 < (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) := lt_of_lt_of_le (half_pos ha_pos) hζ
  rw [selfNorm_sub_eq hS w hw_pos φ μ_φ ζ, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hbar_pos
    (by positivity : 0 < 2 / a)).mpr (by rwa [inv_div])) 2).trans_eq (by ring)) (sq_nonneg _)

private lemma localSelfNorm_l2_le_of_bounded {α F : Type*} [MeasurableSpace α] {S : ℕ}
    (hS : 1 ≤ S) {P : Measure α} [IsProbabilityMeasure P] {w : α → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ y, 0 < w y) {W : ℝ} (hw_le : ∀ y, w y ≤ W) {φ : α → F} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hφ_meas : AEStronglyMeasurable φ P) {B : ℝ}
    (hφ_le : ∀ y, ‖φ y‖ ≤ B) :
    let a := ∫ y, w y ∂P; let μ_φ := a⁻¹ • ∫ y, w y • φ y ∂P
    let Y_S : (Fin S → α) → F := fun ζ ↦ (∑ s : Fin S, w (ζ s))⁻¹ • ∑ s : Fin S, w (ζ s) • φ (ζ s)
    0 < a ∧ ‖μ_φ‖ ≤ B ∧ (∀ ζ, ‖Y_S ζ‖ ≤ B) ∧ ‖∫ ζ, Y_S ζ ∂Measure.pi (fun _ : Fin S ↦ P)‖ ≤ B ∧
      AEStronglyMeasurable Y_S (Measure.pi (fun _ : Fin S ↦ P)) ∧
      ∫ ζ, ‖Y_S ζ - μ_φ‖ ^ 2 ∂Measure.pi (fun _ : Fin S ↦ P) ≤
        (32 * B ^ 2 / (S : ℝ)) * ((∫ y, w y ^ 2 ∂P) / a ^ 2) := by
  intro a μ_φ Y_S; let P_S := Measure.pi (fun _ : Fin S ↦ P)
  have hw_abs : ∀ y, |w y| ≤ W := fun y ↦ by rw [abs_of_pos (hw_pos y)]; exact hw_le y
  have hw_mem : MemLp w 2 P := MemLp.of_bound hw_meas.aestronglyMeasurable W
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hw_abs y)
  have hY_le : ∀ ζ, ‖Y_S ζ‖ ≤ B := fun ζ ↦ by
    have hsum : 0 < ∑ s : Fin S, w (ζ s) :=
      Finset.sum_pos (fun s _ ↦ hw_pos (ζ s)) ⟨⟨0, hS⟩, Finset.mem_univ _⟩
    dsimp [Y_S]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsum.le)]
    have hns : ‖∑ s : Fin S, w (ζ s) • φ (ζ s)‖ ≤ ∑ s : Fin S, w (ζ s) * B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw_pos _).le]
        exact mul_le_mul_of_nonneg_left (hφ_le _) (hw_pos _).le)
    exact (mul_le_mul_of_nonneg_left hns (inv_nonneg.mpr hsum.le)).trans_eq
      (by rw [← Finset.sum_mul]; field_simp [hsum.ne'])
  have hY_meas : AEStronglyMeasurable Y_S P_S := (Finset.measurable_sum Finset.univ fun s _ ↦
    hw_meas.comp (measurable_pi_apply s)).inv.aestronglyMeasurable.smul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦ (hw_meas.comp
        (measurable_pi_apply s)).aestronglyMeasurable.smul (hφ_meas.comp_quasiMeasurePreserving
        (measurePreserving_eval _ s).quasiMeasurePreserving))
  have hY_int_le : ‖∫ ζ, Y_S ζ ∂P_S‖ ≤ B := (norm_integral_le_integral_norm _).trans (by
    simpa [integral_const, probReal_univ] using integral_mono
      (Integrable.of_bound hY_meas B (ae_of_all _ hY_le)).norm (integrable_const B) hY_le)
  have hY_sq_int : Integrable (fun ζ ↦ ‖Y_S ζ - μ_φ‖ ^ 2) P_S :=
    ((MemLp.of_bound hY_meas B (ae_of_all _ hY_le)).sub (memLp_const μ_φ)).norm.integrable_sq
  obtain ⟨ha_pos, hG_meas, hwφ_int, hZ_mem, hG_raw⟩ := selfNorm_goodEvent_sq_le hS hw_meas hw_pos
    hw_le (MemLp.of_bound hφ_meas B (ae_of_all _ hφ_le)) hY_sq_int
  have hμ_le : ‖μ_φ‖ ≤ B := by
    have hnm : ‖∫ y, w y • φ y ∂P‖ ≤ a * B := (norm_integral_le_integral_norm _).trans
      ((integral_mono hwφ_int.norm ((hw_mem.integrable one_le_two).mul_const B) fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw_pos y).le]
        exact mul_le_mul_of_nonneg_left (hφ_le y) (hw_pos y).le).trans_eq (integral_mul_const _ _))
    dsimp [μ_φ, a] at hnm ⊢; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
    exact (mul_le_mul_of_nonneg_left hnm (inv_nonneg.mpr ha_pos.le)).trans_eq
      (by field_simp [ha_pos.ne'])
  have hZ_int_sq : ∫ y, ‖w y • (φ y - μ_φ)‖ ^ 2 ∂P ≤ 4 * B ^ 2 * ∫ y, w y ^ 2 ∂P := by
    rw [← integral_const_mul]; refine integral_mono hZ_mem.norm.integrable_sq
      (hw_mem.integrable_sq.const_mul _) fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hw_pos y).le, mul_pow, mul_comm (4 * B ^ 2)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hφ_le y) hμ_le)) 2).trans_eq (by ring)) (sq_nonneg _)
  let G := {ζ : Fin S → α | a / 2 ≤ (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s)}
  have hG_le : ∫ ζ in G, ‖Y_S ζ - μ_φ‖ ^ 2 ∂P_S ≤
      (16 * B ^ 2 / (S : ℝ)) * ((∫ y, w y ^ 2 ∂P) / a ^ 2) :=
    hG_raw.trans ((mul_le_mul_of_nonneg_left hZ_int_sq (by positivity)).trans_eq (by ring))
  have hGc_le : ∫ ζ in Gᶜ, ‖Y_S ζ - μ_φ‖ ^ 2 ∂P_S ≤
      (16 * B ^ 2 / (S : ℝ)) * ((∫ y, w y ^ 2 ∂P) / a ^ 2) := by
    have hGc_eq : Gᶜ = {ζ : Fin S → α | (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) < a / 2} := by
      ext ζ; simp [G]
    have hmono := setIntegral_mono_on hY_sq_int.integrableOn (integrableOn_const (by simp))
      hG_meas.compl fun ζ _ ↦ (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hY_le ζ) hμ_le)) 2).trans_eq (by ring : (B + B) ^ 2 = 4 * B ^ 2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left (hGc_eq ▸ chebyshev_badWeight_prob_le hS hw_meas
      hw_abs ha_pos rfl) (by positivity)).trans_eq (by ring))
  refine ⟨ha_pos, hμ_le, hY_le, hY_int_le, hY_meas, ?_⟩
  rw [← integral_add_compl hG_meas hY_sq_int]; exact (add_le_add hG_le hGc_le).trans_eq (by ring)

private lemma sq_convex_sum_le {S : ℕ} (α u : Fin S → ℝ) (hα0 : ∀ s, 0 ≤ α s)
    (hα1 : ∑ s, α s = 1) : (∑ s, α s * u s) ^ 2 ≤ ∑ s, α s * u s ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s ↦ Real.sqrt (α s)) (fun s ↦ Real.sqrt (α s) * u s)
  rw [show (∑ s : Fin S, Real.sqrt (α s) * (Real.sqrt (α s) * u s)) = ∑ s, α s * u s from
      Finset.sum_congr rfl fun s _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hα0 s)],
    show (∑ s : Fin S, Real.sqrt (α s) ^ 2) = 1 from by simp_rw [Real.sq_sqrt (hα0 _), hα1],
    one_mul, show (∑ s : Fin S, (Real.sqrt (α s) * u s) ^ 2) = ∑ s, α s * u s ^ 2 from
      Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hα0 s)]] at hcs; exact hcs

private lemma memLp_sq_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g 4 μ) : MemLp (fun x ↦ g x ^ 2) 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
    ((continuous_pow 2).comp_aestronglyMeasurable hg.aestronglyMeasurable)]
  have h4 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := μ) (f := g) (by norm_num)
    (by simp) hg.aestronglyMeasurable).mp hg.eLpNorm_lt_top
  simp only [ENNReal.toReal_ofNat] at h4 ⊢
  rwa [show (fun x ↦ ‖g x ^ 2‖ₑ ^ (2 : ℝ)) = fun x ↦ ‖g x‖ₑ ^ (4 : ℝ) from funext fun x ↦ by
    simp only [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat]; rw [← ENNReal.ofReal_pow
      (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _), abs_pow, ← pow_mul]]

private lemma exp_neg_le_six_div_cube {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 6 / y ^ 3 := by
  have hsum := Real.sum_le_exp_of_nonneg hy.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, show Nat.factorial 3 = 6 by decide] at hsum
  rw [Real.exp_neg, show 6 / y ^ 3 = (y ^ 3 / 6)⁻¹ by ring]
  exact inv_anti₀ (by positivity) (by linarith [sq_nonneg y])

private lemma localSelfNorm_sq_le_of_nonneg_fourth {α : Type*} [MeasurableSpace α] {S : ℕ}
    (hS : 1 ≤ S) {P : Measure α} [IsProbabilityMeasure P] {w : α → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ y, 0 < w y) {W : ℝ} (hw_le : ∀ y, w y ≤ W) {φ : α → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ y, 0 ≤ φ y) (hφ4 : MemLp φ 4 P) :
    let a := ∫ y, w y ∂P; let μ_φ := a⁻¹ * ∫ y, w y * φ y ∂P
    let Y_S : (Fin S → α) → ℝ := fun ζ ↦ (∑ s : Fin S, w (ζ s))⁻¹ * ∑ s : Fin S, w (ζ s) * φ (ζ s)
    0 < a ∧ 0 ≤ μ_φ ∧ μ_φ ≤ (W / a) * ∫ y, φ y ∂P ∧ MemLp Y_S 2 (Measure.pi fun _ : Fin S ↦ P) ∧
      ∫ ζ, (Y_S ζ - μ_φ) ^ 2 ∂Measure.pi (fun _ : Fin S ↦ P) ≤
        (8 * (W / a) ^ 2 * (∫ y, φ y ^ 2 ∂P + μ_φ ^ 2) +
          20 * (W / a) ^ 3 * Real.sqrt (∫ y, φ y ^ 4 ∂P + μ_φ ^ 4)) / (S : ℝ) := by
  intro a μ_φ Y_S; let P_S := Measure.pi (fun _ : Fin S ↦ P)
  obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P Set.univ ≠ 0)
  have hW : 0 < W := (hw_pos y₀).trans_le (hw_le y₀)
  have hφ2 : MemLp φ 2 P := hφ4.mono_exponent (by norm_num)
  have hpow4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun _ ↦ by ring
  have hφ4_int : Integrable (fun y ↦ φ y ^ 4) P := by
    simpa only [hpow4] using (memLp_sq_two_of_memLp_four hφ4).integrable_sq
  have hY_nn : ∀ ζ, 0 ≤ Y_S ζ := fun ζ ↦ mul_nonneg (inv_nonneg.mpr <|
    Finset.sum_nonneg fun _ _ ↦ (hw_pos _).le) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hw_pos _).le (hφ_nonneg _))
  have hY_pow4_le : ∀ ζ, Y_S ζ ^ 4 ≤ ∑ s : Fin S, φ (ζ s) ^ 4 := fun ζ ↦ by
    let den := ∑ s : Fin S, w (ζ s); let αs : Fin S → ℝ := fun s ↦ den⁻¹ * w (ζ s)
    have hden : 0 < den := Finset.sum_pos (fun s _ ↦ hw_pos _) ⟨⟨0, hS⟩, Finset.mem_univ _⟩
    have hα0 : ∀ s, 0 ≤ αs s := fun s ↦ mul_nonneg (inv_nonneg.mpr hden.le) (hw_pos _).le
    have hα1 : ∑ s, αs s = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hden.ne'
    have hY_eq : Y_S ζ = ∑ s, αs s * φ (ζ s) := by
      dsimp [Y_S, αs, den]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    exact ((hpow4 (Y_S ζ)).symm.trans_le ((pow_le_pow_left₀ (sq_nonneg _) (hY_eq ▸
      sq_convex_sum_le αs _ hα0 hα1) 2).trans (sq_convex_sum_le αs _ hα0 hα1))).trans
      (Finset.sum_le_sum fun s _ ↦ by
        rw [hpow4 (φ (ζ s))]; exact mul_le_of_le_one_left (pow_nonneg (hφ_nonneg _) 4)
          (hα1 ▸ Finset.single_le_sum (fun t _ ↦ hα0 t) (Finset.mem_univ s)))
  have hY_meas : Measurable Y_S := (Finset.measurable_sum Finset.univ fun s _ ↦ hw_meas.comp
    (measurable_pi_apply s)).inv.mul (Finset.measurable_sum Finset.univ fun s _ ↦
      (hw_meas.comp (measurable_pi_apply s)).mul (hφ_meas.comp (measurable_pi_apply s)))
  have hY_mem4 : MemLp Y_S 4 P_S := (memLp_finsetSum Finset.univ fun s _ ↦
    hφ4.comp_measurePreserving (measurePreserving_eval _ s)).mono' hY_meas.aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ by
        rw [Real.norm_of_nonneg (hY_nn ζ)]
        have hden : 0 < ∑ s : Fin S, w (ζ s) :=
          Finset.sum_pos (fun s _ ↦ hw_pos _) ⟨⟨0, hS⟩, Finset.mem_univ _⟩
        dsimp [Y_S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [← mul_assoc]; exact mul_le_of_le_one_left (hφ_nonneg _) ((inv_mul_le_one₀ hden).mpr
          (Finset.single_le_sum (fun _ _ ↦ (hw_pos _).le) (Finset.mem_univ s))))
  have hYm4 : MemLp (fun ζ ↦ Y_S ζ - μ_φ) 4 P_S := hY_mem4.sub (memLp_const μ_φ)
  have hYm_sq_mem2 := memLp_sq_two_of_memLp_four hYm4
  have hYm_sq_int := (hYm4.mono_exponent (by norm_num)).integrable_sq
  obtain ⟨ha_pos, hG_meas, hwφ_int, hz_mem, hG_raw⟩ := by
    simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul] using selfNorm_goodEvent_sq_le hS hw_meas
      hw_pos hw_le hφ2 (by simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul] using hYm_sq_int)
  have hμ0 : 0 ≤ μ_φ := mul_nonneg (inv_nonneg.mpr ha_pos.le)
    (integral_nonneg fun y ↦ mul_nonneg (hw_pos y).le (hφ_nonneg y))
  have hμ_le : μ_φ ≤ (W / a) * ∫ y, φ y ∂P := by
    have hle := integral_mono hwφ_int ((hφ2.integrable one_le_two).const_mul W)
      fun y ↦ mul_le_mul_of_nonneg_right (hw_le y) (hφ_nonneg y)
    rw [integral_const_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha_pos.le)).trans_eq (by ring)
  let G := {ζ : Fin S → α | a / 2 ≤ (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s)}
  have hG_le : ∫ ζ in G, (Y_S ζ - μ_φ) ^ 2 ∂P_S ≤
      (8 * (W / a) ^ 2 * (∫ y, φ y ^ 2 ∂P + μ_φ ^ 2)) / (S : ℝ) := by
    have hmono := integral_mono (by simpa only [Real.norm_eq_abs, sq_abs] using
        hz_mem.norm.integrable_sq) ((hφ2.integrable_sq.add (integrable_const (μ_φ ^ 2))).const_mul
        (2 * W ^ 2)) fun y ↦ by
      simp only [Pi.add_apply, mul_pow]
      have hsq : (φ y - μ_φ) ^ 2 ≤ 2 * (φ y ^ 2 + μ_φ ^ 2) := by nlinarith [sq_nonneg (φ y + μ_φ)]
      exact (mul_le_mul (pow_le_pow_left₀ (hw_pos y).le (hw_le y) 2) hsq (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring)
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add hφ2.integrable_sq (integrable_const _), integral_const,
      probReal_univ, one_smul] at hmono
    exact hG_raw.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring))
  let C4 := ∫ y, φ y ^ 4 ∂P + μ_φ ^ 4
  have hGc_le : ∫ ζ in Gᶜ, (Y_S ζ - μ_φ) ^ 2 ∂P_S ≤
      (20 * (W / a) ^ 3 * Real.sqrt C4) / (S : ℝ) := by
    let ind : (Fin S → α) → ℝ := Gᶜ.indicator (fun _ ↦ 1)
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P_S) (p := 2) (q := 2)
      ⟨by norm_num, by positivity, by positivity⟩ (ae_of_all _ fun ζ ↦ Set.indicator_nonneg
        (fun _ _ ↦ zero_le_one) ζ) (ae_of_all _ fun _ ↦ sq_nonneg _) ((memLp_const
        (1 : ℝ)).indicator hG_meas.compl.nullMeasurableSet) (by simpa only [ENNReal.ofReal_ofNat]
        using hYm_sq_mem2)
    rw [show (fun ζ ↦ ind ζ * (Y_S ζ - μ_φ) ^ 2) = Gᶜ.indicator (fun ζ ↦ (Y_S ζ - μ_φ) ^ 2) from
        funext fun ζ ↦ by by_cases hζ : ζ ∈ Gᶜ <;> simp [ind, hζ],
      show (fun ζ ↦ ind ζ ^ (2 : ℝ)) = ind from funext fun ζ ↦ by rw [Real.rpow_two]; by_cases
        hζ : ζ ∈ Gᶜ <;> simp [ind, hζ], integral_indicator hG_meas.compl, integral_indicator
      hG_meas.compl, setIntegral_const, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow] at hcs
    have hsub4 : ∀ ζ, (Y_S ζ - μ_φ) ^ 4 ≤ Y_S ζ ^ 4 + μ_φ ^ 4 := fun ζ ↦ by
      rcases le_total (Y_S ζ) μ_φ with h | h
      · rw [show (Y_S ζ - μ_φ) ^ 4 = (μ_φ - Y_S ζ) ^ 4 by ring]
        exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ (hY_nn ζ)) 4).trans
          (le_add_of_nonneg_left (pow_nonneg (hY_nn ζ) 4))
      · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hμ0) 4).trans
          (le_add_of_nonneg_right (pow_nonneg hμ0 4))
    have hI2 : ∫ ζ, ((Y_S ζ - μ_φ) ^ 2) ^ (2 : ℝ) ∂P_S ≤ (S : ℝ) * C4 := by
      rw [show (fun ζ ↦ ((Y_S ζ - μ_φ) ^ 2) ^ (2 : ℝ)) = fun ζ ↦ (Y_S ζ - μ_φ) ^ 4 from
        funext fun ζ ↦ by rw [Real.rpow_two]; ring]
      have hint_s : ∀ s : Fin S, Integrable (fun ζ : Fin S → α ↦ φ (ζ s) ^ 4) P_S := fun s ↦
        ((measurePreserving_eval (fun _ : Fin S ↦ P) s).integrable_comp
          hφ4_int.aestronglyMeasurable).mpr hφ4_int
      have hmono := integral_mono (by simpa only [hpow4] using hYm_sq_mem2.integrable_sq)
        ((integrable_finsetSum Finset.univ fun s _ ↦ hint_s s).add
          (integrable_const (μ_φ ^ 4))) fun ζ ↦ (hsub4 ζ).trans (add_le_add (hY_pow4_le ζ) le_rfl)
      simp only [Pi.add_apply] at hmono
      rw [integral_add (integrable_finsetSum Finset.univ fun s _ ↦ hint_s s)
        (integrable_const _), integral_finsetSum Finset.univ fun s _ ↦ hint_s s, integral_const,
        probReal_univ, one_smul] at hmono
      dsimp only [P_S] at hmono
      simp_rw [integral_eval_pi (fun _ : Fin S ↦ P) _ hφ4_int.aestronglyMeasurable,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmono
      exact hmono.trans (by nlinarith [pow_nonneg hμ0 4, (by exact_mod_cast hS : (1 : ℝ) ≤ S)])
    have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprob : P_S.real Gᶜ ≤ (48 * (W / a) ^ 6) / (S : ℝ) ^ 3 := by
      have hexp := exp_neg_le_six_div_cube (y := (S : ℝ) * a ^ 2 / (2 * W ^ 2)) (by positivity)
      rw [show -((S : ℝ) * a ^ 2 / (2 * W ^ 2)) = -(S : ℝ) * a ^ 2 / (2 * W ^ 2) by ring] at hexp
      refine (((show Gᶜ = {ζ : Fin S → α | (S : ℝ)⁻¹ * ∑ s : Fin S, w (ζ s) < a / 2} from by
          ext ζ; simp [G]) ▸ hoeffding_badWeight_prob_le hS hw_meas hW (fun y ↦ ⟨(hw_pos y).le,
            hw_le y⟩) ha_pos rfl).trans hexp).trans_eq (by
              field_simp [hS0, hW.ne', ha_pos.ne']; ring)
    have hC4 : 0 ≤ C4 := add_nonneg (integral_nonneg fun y ↦ pow_nonneg (hφ_nonneg y) 4)
      (pow_nonneg hμ0 4)
    refine hcs.trans ((Real.sqrt_mul measureReal_nonneg _).symm.le.trans (Real.sqrt_le_iff.mpr
      ⟨by positivity, ((mul_le_mul hprob hI2 (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (sq_nonneg _) _) (by positivity)).trans_eq (by field_simp)).trans ((show 48 * (W / a) ^ 6 *
          C4 / (S : ℝ) ^ 2 ≤ 400 * (W / a) ^ 6 * C4 / (S : ℝ) ^ 2 by gcongr; norm_num).trans_eq
          (by simp only [div_pow, mul_pow, Real.sq_sqrt hC4]; ring))⟩))
  refine ⟨ha_pos, hμ0, hμ_le, hY_mem4.mono_exponent (by norm_num), ?_⟩
  rw [← integral_add_compl hG_meas hYm_sq_int]; exact (add_le_add hG_le hGc_le).trans_eq (by ring)

end ConcentrationHelpers

/-! ### 2. Ambient weight bounds and Proposition 2 (asymptotic unbiasedness) -/

section PropositionTwo

private lemma weight_bounds {d : ℕ} {E : Type*} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {M μ Lc : ℝ} (hμ : 0 ≤ μ)
    (hLc : 0 ≤ Lc) {x : E} (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    {ξ : EuclideanSpace ℝ (Fin d)} (hc_meas : Measurable (fun ζ ↦ c ξ ζ))
    (hc_low : ∀ ζ, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ) (hc_upp : ∀ ζ, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (σ : ℝ) :
    let P := gaussianCenterMeasure ξ σ; let w := fun ζ ↦ mcWeight f c ε x lam ξ ζ
    let a := ∫ ζ, w ζ ∂P
    Measurable w ∧ (∀ ζ, 0 < w ζ) ∧ (∀ ζ, w ζ ≤ Real.exp (M / ε)) ∧
      Real.exp (-M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) ≤ a ∧ 0 < a ∧
      (∫ ζ, w ζ ^ 2 ∂P ≤ Real.exp (2 * M / ε) * (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2)) ∧
      ((∫ ζ, w ζ ^ 2 ∂P) / a ^ 2 ≤ Real.exp (4 * M / ε) *
        (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d) := by
  intro P w a
  have hw_meas : Measurable w := by
    simp_rw [w, mcWeight_apply]; exact ((hf_meas.sub (hc_meas.const_mul lam)).div_const ε).exp
  have hw_pos : ∀ ζ, 0 < w ζ := fun ζ ↦ mcWeight_pos f c ε x lam ξ ζ
  have hw_le : ∀ ζ, w ζ ≤ Real.exp (M / ε) := fun ζ ↦ by
    dsimp [w]; rw [mcWeight_apply]
    exact Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right ((sub_le_self _ (mul_nonneg hlam
      ((mul_nonneg hμ (sq_nonneg _)).trans (hc_low ζ)))).trans ((le_abs_self _).trans (hf_bdd ζ)))
      hε.le
  have hw_int : Integrable w P := Integrable.of_bound hw_meas.aestronglyMeasurable
    (Real.exp (M / ε)) (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (hw_pos ζ).le]; exact hw_le ζ)
  have ha_low : Real.exp (-M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) ≤ a := by
    have hm := integral_mono ((integrable_exp_neg_mul_norm_sq_gaussianCenterMeasure ξ σ
      (a := lam * Lc / ε) (by positivity)).const_mul (Real.exp (-M / ε))) hw_int fun ζ ↦ by
        dsimp [w]; rw [mcWeight_apply, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hcup := (mul_le_mul_of_nonneg_left (hc_upp ζ) hlam).trans_eq (by ring :
          lam * (Lc * ‖ξ - ζ‖ ^ 2) = lam * Lc * ‖ξ - ζ‖ ^ 2)
        exact (div_le_div_of_nonneg_right (sub_le_sub (neg_le_of_abs_le (hf_bdd ζ)) hcup)
          hε.le).trans_eq' (by ring)
    rwa [integral_const_mul, integral_exp_neg_mul_norm_sq_gaussianCenterMeasure ξ σ
      (by positivity), show 2 * (lam * Lc / ε) * σ ^ 2 = 2 * lam * Lc * σ ^ 2 / ε by ring] at hm
  have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos (by positivity) _)) ha_low
  have hw2_int : Integrable (fun ζ ↦ w ζ ^ 2) P := Integrable.of_bound
    (hw_meas.pow_const 2).aestronglyMeasurable (Real.exp (M / ε) ^ 2) (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hw_pos ζ).le (hw_le ζ) 2)
  have hw2_upp : ∫ ζ, w ζ ^ 2 ∂P ≤
      Real.exp (2 * M / ε) * (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) := by
    have hm := integral_mono hw2_int ((integrable_exp_neg_mul_norm_sq_gaussianCenterMeasure ξ σ
      (a := 2 * lam * μ / ε) (by positivity)).const_mul (Real.exp (2 * M / ε))) fun ζ ↦ by
        dsimp [w]; rw [mcWeight_apply, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hclow := (by ring : lam * μ * ‖ξ - ζ‖ ^ 2 = lam * (μ * ‖ξ - ζ‖ ^ 2)).trans_le
          (mul_le_mul_of_nonneg_left (hc_low ζ) hlam)
        simpa only [Nat.cast_ofNat] using (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (sub_le_sub ((le_abs_self _).trans (hf_bdd ζ)) hclow) hε.le) zero_le_two).trans_eq
            (by ring)
    rwa [integral_const_mul, integral_exp_neg_mul_norm_sq_gaussianCenterMeasure ξ σ
      (by positivity), show 2 * (2 * lam * μ / ε) * σ ^ 2 = 4 * lam * μ * σ ^ 2 / ε by ring] at hm
  let u := 2 * lam * Lc * σ ^ 2 / ε; have h1u : 0 < 1 + u := by positivity
  have ha_inv_sq : a⁻¹ ^ 2 ≤ Real.exp (2 * M / ε) * (1 + u) ^ d := by
    have ha_inv := (inv_anti₀ (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1u _))
      ha_low).trans_eq <| by rw [mul_inv, ← Real.exp_neg, show -(-M / ε) = M / ε by ring,
        show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg h1u.le, inv_inv]
    refine (pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (1 + u) d,
      ← Real.rpow_natCast ((1 + u) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul h1u.le]
    congr 1 <;> [ring_nf; (congr 1; ring)]
  refine ⟨hw_meas, hw_pos, hw_le, ha_low, ha_pos, hw2_upp, ?_⟩
  have hmul := mul_le_mul hw2_upp ha_inv_sq (sq_nonneg _) (by positivity)
  rw [inv_pow, ← div_eq_mul_inv] at hmul; refine hmul.trans_eq ?_; dsimp [u]
  rw [mul_assoc, mul_left_comm ((1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2)), ← mul_assoc,
    ← Real.exp_add, show 2 * M / ε + 2 * M / ε = 4 * M / ε by ring, ← mul_assoc]

private lemma integral_tiltedSamplingMeasure_eq {d : ℕ} {E F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ε σ : ℝ) (x : E) (lam : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → F) :
    ∫ ζ, φ ζ ∂tiltedSamplingMeasure f c ε σ x lam ξ =
      (∫ ζ, mcWeight f c ε x lam ξ ζ ∂gaussianCenterMeasure ξ σ)⁻¹ •
        ∫ ζ, mcWeight f c ε x lam ξ ζ • φ ζ ∂gaussianCenterMeasure ξ σ := by
  rw [tiltedSamplingMeasure_def, MeasureTheory.integral_tilted, show (fun ζ ↦
      (Real.exp (wdroLogTilt f c ε x lam ξ ζ) / ∫ ζ', Real.exp (wdroLogTilt f c ε x lam ξ ζ')
        ∂gaussianCenterMeasure ξ σ) • φ ζ) = fun ζ ↦ (∫ ζ', mcWeight f c ε x lam ξ ζ'
      ∂gaussianCenterMeasure ξ σ)⁻¹ • (mcWeight f c ε x lam ξ ζ • φ ζ) from funext fun ζ ↦ by
      simp_rw [mcWeight_apply, wdroLogTilt_apply, div_eq_inv_mul, mul_smul], integral_smul]

/-- Ambient `L²` bias-variance constant for `mcLocalCostAvg` under `HasAmbientGaussianBounds`. -/
def mcAmbientCostL2Bound (M Lc σ ε lam : ℝ) (d : ℕ) : ℝ :=
  let R := Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2)
  let m1 := Lc * σ ^ 2 * d; let m2 := Lc ^ 2 * (σ ^ 4 * d * (d + 2))
  let m4 := Lc ^ 4 * (σ ^ 8 * d * (d + 2) * (d + 4) * (d + 6))
  8 * R ^ 2 * (m2 + (R * m1) ^ 2) + 20 * R ^ 3 * Real.sqrt (m4 + (R * m1) ^ 4)

/-- Definitional unfolding of `mcAmbientCostL2Bound`. -/
theorem mcAmbientCostL2Bound_def (M Lc σ ε lam : ℝ) (d : ℕ) :
    mcAmbientCostL2Bound M Lc σ ε lam d =
      let R := Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2)
      let m1 := Lc * σ ^ 2 * d; let m2 := Lc ^ 2 * (σ ^ 4 * d * (d + 2))
      let m4 := Lc ^ 4 * (σ ^ 8 * d * (d + 2) * (d + 4) * (d + 6))
      8 * R ^ 2 * (m2 + (R * m1) ^ 2) + 20 * R ^ 3 * Real.sqrt (m4 + (R * m1) ^ 4) := by rfl

/-- Boundedness and non-asymptotic `L²` error bound for any bounded local self-normalized
importance-weighted average under quadratic cost bounds. -/
theorem localWeightedAvg_l2_of_bounds {d S : ℕ} {E F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {M B μ Lc : ℝ} (hμ : 0 ≤ μ)
    (hLc : 0 ≤ Lc) {x : E} (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    {ξ : EuclideanSpace ℝ (Fin d)} (hc_meas : Measurable (fun ζ ↦ c ξ ζ))
    (hc_low : ∀ ζ, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ) (hc_upp : ∀ ζ, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2) (σ : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → F}
    (hφ_meas : AEStronglyMeasurable φ (gaussianCenterMeasure ξ σ))
    (hφ_bdd : ∀ ζ, ‖φ ζ‖ ≤ B) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hS : 1 ≤ S) :
    let P_S := mcLocalSampleMeasure S ξ σ
    let μ_φ := ∫ ζ', φ ζ' ∂tiltedSamplingMeasure f c ε σ x lam ξ
    let Y_S : (Fin S → EuclideanSpace ℝ (Fin d)) → F := fun ζ ↦ (∑ s : Fin S, mcWeight f c ε x lam
      ξ (ζ s))⁻¹ • ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) • φ (ζ s)
    (∀ ζ, ‖Y_S ζ‖ ≤ B) ∧ ‖∫ ζ, Y_S ζ ∂P_S‖ ≤ B ∧ MemLp Y_S 2 P_S ∧
      ∫ ζ, ‖Y_S ζ - μ_φ‖ ^ 2 ∂P_S ≤ (32 * B ^ 2 / (S : ℝ)) * Real.exp (4 * M / ε) *
        (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d := by
  intro P_S μ_φ Y_S
  obtain ⟨hw_meas, hw_pos, hw_le, _, _, _, hratio⟩ :=
    weight_bounds f c hμ hLc hf_meas hf_bdd hc_meas hc_low hc_upp hε hlam σ
  obtain ⟨_, _, hY_le, hY_int_le, hY_meas, hL2⟩ :=
    localSelfNorm_l2_le_of_bounded hS hw_meas hw_pos hw_le hφ_meas hφ_bdd
  dsimp [P_S, μ_φ]; simp_rw [mcLocalSampleMeasure_def]
  refine ⟨hY_le, hY_int_le, MemLp.of_bound hY_meas B (ae_of_all _ hY_le), ?_⟩
  rw [integral_tiltedSamplingMeasure_eq]
  exact hL2.trans ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring))

private lemma localGradX_l2_ambient {d S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) {x : E} (hx : x ∈ convexHull ℝ X)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (hS : 1 ≤ S) :
    (∀ ζ : Fin S → EuclideanSpace ℝ (Fin d), ‖mcLocalGradX f c ε x lam ξ ζ‖ ≤ C) ∧
      ‖∫ ζ, mcLocalGradX f c ε x lam ξ ζ ∂mcLocalSampleMeasure S ξ σ‖ ≤ C ∧
      MemLp (mcLocalGradX f c ε x lam ξ) 2 (mcLocalSampleMeasure S ξ σ) ∧
      ∫ ζ, ‖mcLocalGradX f c ε x lam ξ ζ -
          ∫ ζ', gradient (fun y ↦ f y ζ') x ∂tiltedSamplingMeasure f c ε σ x lam ξ‖ ^ 2
          ∂mcLocalSampleMeasure S ξ σ ≤ (32 * C ^ 2 / (S : ℝ)) * Real.exp (4 * M / ε) *
        (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d := by
  obtain ⟨U, _, _, hxU, _, _, hf_meas, hg_cont, _, _, _, hf_bdd, hg_bdd, _, hc_meas, hμ, hLc,
    hc_low, hc_upp⟩ := hamb
  rw [show mcLocalGradX f c ε x lam ξ = fun ζ : Fin S → EuclideanSpace ℝ (Fin d) ↦ (∑ s : Fin S,
    mcWeight f c ε x lam ξ (ζ s))⁻¹ • ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) • gradient
      (fun y ↦ f y (ζ s)) x from funext (mcLocalGradX_def f c ε x lam ξ)]
  exact localWeightedAvg_l2_of_bounds f c hμ.le hLc.le (hf_meas x) (hf_bdd x (hxU hx))
    (hc_meas ξ) (hc_low ξ) (hc_upp ξ) σ (hg_cont x).aestronglyMeasurable
    (hg_bdd x (hxU hx)) hε hlam hS

/-- Non-asymptotic `L²` bound and mean bound for `mcLocalCostAvg` under
`HasAmbientGaussianBounds`. -/
theorem localCost_l2_ambient {d S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) {x : E} (hx : x ∈ convexHull ℝ X)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (hS : 1 ≤ S) :
    let μ_c := ∫ ζ', c ξ ζ' ∂tiltedSamplingMeasure f c ε σ x lam ξ
    0 ≤ μ_c ∧ μ_c ≤ Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2) *
        (Lc * σ ^ 2 * d) ∧ MemLp (mcLocalCostAvg f c ε x lam ξ) 2 (mcLocalSampleMeasure S ξ σ) ∧
      ∫ ζ, (mcLocalCostAvg f c ε x lam ξ ζ - μ_c) ^ 2 ∂mcLocalSampleMeasure S ξ σ ≤
        mcAmbientCostL2Bound M Lc σ ε lam d / (S : ℝ) := by
  intro μ_c; obtain ⟨U, _, _, hxU, _, _, hf_meas, _, _, _, _, hf_bdd, _, _, hc_meas, hμ, hLc,
    hc_low, hc_upp⟩ := hamb
  obtain ⟨hw_meas, hw_pos, hw_le, ha_low, ha_pos, _, _⟩ := weight_bounds f c hμ.le hLc.le
    (hf_meas x) (hf_bdd x (hxU hx)) (hc_meas ξ) (hc_low ξ) (hc_upp ξ) hε hlam σ
  let P := gaussianCenterMeasure ξ σ
  have hc_nn : ∀ ζ, 0 ≤ c ξ ζ := fun ζ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hc_low ξ ζ)
  have hc4 : MemLp (c ξ) 4 P := ((memLp_sq_norm_sub_gaussianCenterMeasure_four ξ σ).const_mul
    Lc).mono (hc_meas ξ).aestronglyMeasurable (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (hc_nn ζ), Real.norm_of_nonneg (mul_nonneg hLc.le (sq_nonneg _))]
      exact hc_upp ξ ζ)
  obtain ⟨_, hμ0, hμ_le, hY_mem2, hL2⟩ :=
    localSelfNorm_sq_le_of_nonneg_fourth hS hw_meas hw_pos hw_le (hc_meas ξ) hc_nn hc4
  have hμ_eq : μ_c = (∫ ζ, mcWeight f c ε x lam ξ ζ ∂P)⁻¹ *
      ∫ ζ, mcWeight f c ε x lam ξ ζ * c ξ ζ ∂P := by
    simpa only [smul_eq_mul] using integral_tiltedSamplingMeasure_eq f c ε σ x lam ξ (c ξ)
  let R := Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2)
  have hWa : Real.exp (M / ε) / (∫ ζ, mcWeight f c ε x lam ξ ζ ∂P) ≤ R := by
    have h1u : 0 < 1 + 2 * lam * Lc * σ ^ 2 / ε := by positivity
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos h1u _)) ha_low).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, show -(-M / ε) = M / ε by ring,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg h1u.le, inv_inv, ← mul_assoc,
      ← Real.exp_add, show M / ε + M / ε = 2 * M / ε by ring]
  have hm1 : ∫ ζ, c ξ ζ ∂P ≤ Lc * σ ^ 2 * d := (integral_mono (hc4.integrable (by norm_num))
    ((integrable_sq_norm_sub_gaussianCenterMeasure ξ σ).const_mul Lc) (hc_upp ξ)).trans_eq
    (by rw [integral_const_mul, integral_sq_norm_sub_gaussianCenterMeasure]; ring)
  have hm2 : ∫ ζ, c ξ ζ ^ 2 ∂P ≤ Lc ^ 2 * (σ ^ 4 * d * (d + 2)) :=
    (integral_mono ((hc4.mono_exponent (by norm_num)).integrable_sq)
      ((integrable_pow_four_norm_sub_gaussianCenterMeasure ξ σ).const_mul (Lc ^ 2)) fun ζ ↦ by
        rw [show Lc ^ 2 * ‖ξ - ζ‖ ^ 4 = (Lc * ‖ξ - ζ‖ ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (hc_nn ζ) (hc_upp ξ ζ) 2).trans_eq
      (by rw [integral_const_mul, integral_pow_four_norm_sub_gaussianCenterMeasure])
  have hm4 : ∫ ζ, c ξ ζ ^ 4 ∂P ≤ Lc ^ 4 * (σ ^ 8 * d * (d + 2) * (d + 4) * (d + 6)) :=
    (integral_mono (by simpa only [show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from fun r ↦ by ring] using
        (memLp_sq_two_of_memLp_four hc4).integrable_sq)
      ((integrable_pow_eight_norm_sub_gaussianCenterMeasure ξ σ).const_mul (Lc ^ 4)) fun ζ ↦ by
        rw [show Lc ^ 4 * ‖ξ - ζ‖ ^ 8 = (Lc * ‖ξ - ζ‖ ^ 2) ^ 4 by ring]
        exact pow_le_pow_left₀ (hc_nn ζ) (hc_upp ξ ζ) 4).trans_eq
      (by rw [integral_const_mul, integral_pow_eight_norm_sub_gaussianCenterMeasure])
  have hμ_upp : μ_c ≤ R * (Lc * σ ^ 2 * d) :=
    hμ_eq ▸ hμ_le.trans (mul_le_mul hWa hm1 (integral_nonneg hc_nn) (by positivity))
  rw [hμ_eq, mcLocalSampleMeasure_def]
  have hmc_eq : mcLocalCostAvg f c ε x lam ξ = fun ζ : Fin S → EuclideanSpace ℝ (Fin d) ↦
      (∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s))⁻¹ *
        ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) * c ξ (ζ s) :=
    funext (mcLocalCostAvg_def f c ε x lam ξ)
  simp_rw [hmc_eq]
  refine ⟨hμ0, hμ_eq ▸ hμ_upp, hY_mem2,
    hL2.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg S))⟩
  have hWa_nn : 0 ≤ Real.exp (M / ε) / ∫ ζ, mcWeight f c ε x lam ξ ζ ∂P :=
    div_nonneg (Real.exp_pos _).le ha_pos.le
  rw [mcAmbientCostL2Bound_def]; exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWa_nn hWa 2) (by norm_num))
      (add_le_add hm2 (pow_le_pow_left₀ hμ0 (hμ_eq ▸ hμ_upp) 2)) (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWa_nn hWa 3) (by norm_num))
      (Real.sqrt_le_sqrt (add_le_add hm4 (pow_le_pow_left₀ hμ0 (hμ_eq ▸ hμ_upp) 4)))
      (Real.sqrt_nonneg _) (by positivity))

private lemma norm_integral_sub_le_of_l1 {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y : Ω → F} (hY : Integrable Y P) (μ : F) : ‖(∫ ω, Y ω ∂P) - μ‖ ≤ ∫ ω, ‖Y ω - μ‖ ∂P := by
  conv_lhs => rhs; rw [← show ∫ _, μ ∂P = μ by rw [integral_const, probReal_univ, one_smul]]
  rw [← integral_sub hY (integrable_const μ)]; exact norm_integral_le_integral_norm _

/-- Quantitative `L¹` error bound for the local self-normalized `x`-gradient estimator. -/
theorem integral_norm_mcLocalGradX_sub_le {d S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (hS : 1 ≤ S) {x : E}
    (hx : x ∈ convexHull ℝ X) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ ζ, ‖mcLocalGradX f c ε x lam ξ ζ -
        ∫ ζ', gradient (fun y ↦ f y ζ') x ∂tiltedSamplingMeasure f c ε σ x lam ξ‖
        ∂mcLocalSampleMeasure S ξ σ ≤
      Real.sqrt ((32 * C ^ 2 / (S : ℝ)) * Real.exp (4 * M / ε) *
        (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d) :=
  let h := localGradX_l2_ambient hamb hx hε hlam ξ σ hS
  (integral_norm_le_sqrt_integral_norm_sq (h.2.2.1.sub (memLp_const _))).trans
    (Real.sqrt_le_sqrt h.2.2.2)

/-- Quantitative finite-`S` bias bound for the local self-normalized `x`-gradient estimator. -/
theorem norm_integral_mcLocalGradX_sub_le {d S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (hS : 1 ≤ S) {x : E}
    (hx : x ∈ convexHull ℝ X) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ‖(∫ ζ, mcLocalGradX f c ε x lam ξ ζ ∂mcLocalSampleMeasure S ξ σ) -
        ∫ ζ', gradient (fun y ↦ f y ζ') x ∂tiltedSamplingMeasure f c ε σ x lam ξ‖ ≤
      Real.sqrt ((32 * C ^ 2 / (S : ℝ)) * Real.exp (4 * M / ε) *
        (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d) :=
  (norm_integral_sub_le_of_l1
    ((localGradX_l2_ambient hamb hx hε hlam ξ σ hS).2.2.1.integrable one_le_two) _).trans
    (integral_norm_mcLocalGradX_sub_le hamb hS hx hε hlam ξ σ)

/-- Quantitative `L¹` error bound for the local self-normalized cost average `mcLocalCostAvg`. -/
theorem integral_abs_mcLocalCostAvg_sub_le {d S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (hS : 1 ≤ S) {x : E}
    (hx : x ∈ convexHull ℝ X) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ ζ, |mcLocalCostAvg f c ε x lam ξ ζ -
        ∫ ζ', c ξ ζ' ∂tiltedSamplingMeasure f c ε σ x lam ξ| ∂mcLocalSampleMeasure S ξ σ ≤
      Real.sqrt (mcAmbientCostL2Bound M Lc σ ε lam d / (S : ℝ)) := by
  obtain ⟨_, _, hY_mem2, hL2⟩ := localCost_l2_ambient hamb hx hε hlam ξ σ hS
  have hcs := integral_norm_le_sqrt_integral_norm_sq
    (hY_mem2.sub (memLp_const (∫ ζ', c ξ ζ' ∂tiltedSamplingMeasure f c ε σ x lam ξ)))
  simp only [Real.norm_eq_abs, sq_abs] at hcs; exact hcs.trans (Real.sqrt_le_sqrt hL2)

/-- Quantitative finite-`S` bias bound for the local self-normalized cost average. -/
theorem abs_integral_mcLocalCostAvg_sub_le {d S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (hS : 1 ≤ S) {x : E}
    (hx : x ∈ convexHull ℝ X) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    |(∫ ζ, mcLocalCostAvg f c ε x lam ξ ζ ∂mcLocalSampleMeasure S ξ σ) -
        ∫ ζ', c ξ ζ' ∂tiltedSamplingMeasure f c ε σ x lam ξ| ≤
      Real.sqrt (mcAmbientCostL2Bound M Lc σ ε lam d / (S : ℝ)) := by
  simpa only [Real.norm_eq_abs] using (norm_integral_sub_le_of_l1
    ((localCost_l2_ambient hamb hx hε hlam ξ σ hS).2.2.1.integrable one_le_two)
    _).trans (by simpa only [Real.norm_eq_abs] using
      integral_abs_mcLocalCostAvg_sub_le hamb hS hx hε hlam ξ σ)

/-- Asymptotic unbiasedness of the local self-normalized `x`-gradient estimator as `S → ∞`. -/
theorem tendsto_integral_mcLocalGradX {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) {x : E} (hx : x ∈ convexHull ℝ X)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Filter.Tendsto (fun S ↦ ∫ ζ, mcLocalGradX f c ε x lam ξ ζ ∂mcLocalSampleMeasure S ξ σ)
      Filter.atTop
      (nhds (∫ ζ', gradient (fun y ↦ f y ζ') x ∂tiltedSamplingMeasure f c ε σ x lam ξ)) := by
  let K := 32 * C ^ 2 * Real.exp (4 * M / ε) * (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) *
    (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [Real.sqrt_zero] using
      ((tendsto_const_nhds (x := K)).div_atTop tendsto_natCast_atTop_atTop).sqrt)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  refine (norm_integral_mcLocalGradX_sub_le hamb hS hx hε hlam ξ σ).trans_eq ?_; congr 1; ring

/-- Asymptotic unbiasedness of the local self-normalized cost average as `S → ∞`. -/
theorem tendsto_integral_mcLocalCostAvg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) {x : E} (hx : x ∈ convexHull ℝ X)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Filter.Tendsto (fun S ↦ ∫ ζ, mcLocalCostAvg f c ε x lam ξ ζ ∂mcLocalSampleMeasure S ξ σ)
      Filter.atTop (nhds (∫ ζ', c ξ ζ' ∂tiltedSamplingMeasure f c ε σ x lam ξ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [Real.sqrt_zero] using ((tendsto_const_nhds
      (x := mcAmbientCostL2Bound M Lc σ ε lam d)).div_atTop tendsto_natCast_atTop_atTop).sqrt)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  simpa only [Real.norm_eq_abs] using abs_integral_mcLocalCostAvg_sub_le hamb hS hx hε hlam ξ σ

/-- **Proposition 2 (`wdro.tex:500-560`, `x`-component)**: asymptotic unbiasedness of
`mcMiniBatchGradX`. -/
theorem tendsto_integral_mcMiniBatchGradX {d N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ : ℝ) (hε : 0 < ε) {x : E}
    (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    Filter.Tendsto
      (fun S ↦ ∫ ω, mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 ∂mcBatchMeasure b S ξHat σ)
      Filter.atTop (nhds (smoothedWDROGradX f c ξHat ε σ x lam)) := by
  refine (show Filter.Tendsto (fun S ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, ∫ ζk, mcLocalGradX f c ε x lam
      (ξHat k) ζk ∂mcLocalSampleMeasure S (ξHat k) σ) Filter.atTop (nhds (smoothedWDROGradX f c
        ξHat ε σ x lam)) from by
    rw [smoothedWDROGradX_def]; exact (tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_mcLocalGradX hamb hx hε hlam (ξHat k) σ).const_smul _).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  exact (integral_mcMiniBatchGradX_eq hb hbN f c ξHat ε σ x lam fun k ↦
    (localGradX_l2_ambient hamb hx hε hlam (ξHat k) σ hS).2.2.1.integrable one_le_two).symm

/-- **Proposition 2 (`wdro.tex:500-560`, `λ`-component)**: asymptotic unbiasedness of
`mcMiniBatchGradLam`. -/
theorem tendsto_integral_mcMiniBatchGradLam {d N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ ϱ : ℝ) (hε : 0 < ε) {x : E}
    (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    Filter.Tendsto
      (fun S ↦ ∫ ω, mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 ∂mcBatchMeasure b S ξHat σ)
      Filter.atTop (nhds (smoothedWDROGradLam f c ξHat ε σ ϱ x lam)) := by
  refine (show Filter.Tendsto (fun S ↦ ϱ - (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ζk, mcLocalCostAvg f c ε x
      lam (ξHat k) ζk ∂mcLocalSampleMeasure S (ξHat k) σ) Filter.atTop
        (nhds (smoothedWDROGradLam f c ξHat ε σ ϱ x lam)) from by
    rw [smoothedWDROGradLam_def]
    exact tendsto_const_nhds.sub ((tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_mcLocalCostAvg hamb hx hε hlam (ξHat k) σ).const_mul _)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  exact (integral_mcMiniBatchGradLam_eq hb hbN f c ξHat ε σ ϱ x lam fun k ↦
    (localCost_l2_ambient hamb hx hε hlam (ξHat k) σ hS).2.2.1.integrable one_le_two).symm

end PropositionTwo

end Papers.arxiv_2607_11460

end
