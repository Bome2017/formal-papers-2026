module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31363.MpaGlobalOptimality
public import Papers.arxiv_2609_31363.ParticleAscent

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# MPA vs. PA Separation Examples and Ascent-First MPA Analysis

Formalization of Remark `rem:mpa_vs_pa` (Appendix C.2) of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, `ParticleAscent`,
`MpaAnalyticSets`, `MpaTermination`, and `MpaGlobalOptimality` under standard Lean axioms.

## Main declarations and source correspondence

- Equivalence between self-initialized `ascentIter` and `discretePA (gradient f_loss)`:
  `ascentIter_eq_discretePA_gradient`.
- Bidirectional MPA vs. PA separation examples:
  `mpa_beats_pa_example`, `pa_beats_mpa_example`.
- Ascent-first MPA variant: `ascentFirstMpaIter`,
  `ascentFirstMpaOutput`, `ascentFirstMpaOutput_eq_iter_of_pos`,
  `perSampleObj_discretePA_le_ascentFirstMpaOutput`,
  `empiricalBatchError_ascentFirstMpaOutput_le_discretePA`,
  `ascentFirstMpaOutput_suboptimal_forall_batch`.

## Formalization Notes

None for `\label{rem:mpa_vs_pa}`. See `README.md#formalization-notes` for
`\label{rem:covering_mass}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Gradient NNReal

namespace Papers.arxiv_2609_31363

private lemma one_add_sq_pos_sep (u : ℝ) : 0 < 1 + u ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)

private lemma lipschitzWith_const_mul' {c : ℝ} {K M : ℝ≥0} {f : ℝ → ℝ}
    (hc : 0 ≤ c) (hM : (M : ℝ) = c * K) (hf : LipschitzWith K f) :
    LipschitzWith M (fun x ↦ c * f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc, hM, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y) hc

private lemma lipschitzWith_add_fn' {K₁ K₂ K : ℝ≥0} {f g : ℝ → ℝ}
    (hK : (K : ℝ) = K₁ + K₂) (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) :
    LipschitzWith K (fun x ↦ f x + g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc dist (f x + g x) (f y + g y)
    _ ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
    _ ≤ (K₁ : ℝ) * dist x y + K₂ * dist x y :=
        add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)
    _ = (K : ℝ) * dist x y := by rw [hK]; ring

private lemma lipschitzWith_sub_const' (a : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x - a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]

private lemma lipschitzWith_add_const' (a : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x + a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]

/-- Equivalence between `ascentIter` initialized at `zhat` and `discretePA (gradient f_loss)`. -/
theorem ascentIter_eq_discretePA_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f_loss : E → ℝ}
    (hf_diff : Differentiable ℝ f_loss) (lam η : ℝ) (t : ℕ) (zhat : E) :
    ascentIter f_loss lam η zhat t zhat = discretePA (gradient f_loss) lam η t zhat := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ascentIter_succ, ih, discretePA_succ, ascentStep_def,
      gradient_perSampleObj lam zhat (hf_diff _)]

/-- Remark (`\label{rem:mpa_vs_pa}`, Part 1): explicit 1D `B = 2` instance where `mpaOutput`
achieves strictly smaller empirical batch error and strictly smaller adversarial error than
`discretePA`. -/
theorem mpa_beats_pa_example :
    let f_loss : ℝ → ℝ := fun x ↦ 10 * paVsMpaPsi (x - 10)
    let lam : ℝ := 1 / 20
    let η : ℝ := 1 / 100
    let zhat : Fin 2 → ℝ := ![0, 10]
    let z_pa : Fin 2 → ℝ := fun i ↦ discretePA (gradient f_loss) lam η 1 (zhat i)
    let z_mpa : Fin 2 → ℝ := mpaOutput f_loss lam η zhat 1 1
    LipschitzWith 10 f_loss ∧ IsGradientLipschitz f_loss 60 ∧ AnalyticOnNhd ℝ f_loss Set.univ ∧
      0 < lam ∧ 0 < η ∧ η < 2 / ((60 : ℝ) + 2 * lam) ∧
      empiricalBatchError f_loss lam zhat z_mpa < empiricalBatchError f_loss lam zhat z_pa ∧
      adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure ℝ) lam
          (batchExtension zhat z_mpa) <
        adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure ℝ)
          lam (batchExtension zhat z_pa) := by
  intro f_loss lam η zhat z_pa z_mpa
  have hf_an : AnalyticOnNhd ℝ f_loss Set.univ :=
    analyticOnNhd_const.mul (paVsMpaPsi_analytic.fun_comp
      (analyticOnNhd_id.fun_sub analyticOnNhd_const) (mapsTo_univ _ _))
  have hf_lip : LipschitzWith 10 f_loss :=
    lipschitzWith_const_mul' (c := 10) (M := 10) (by norm_num) (by norm_num)
      (paVsMpaPsi_lipschitz.comp (lipschitzWith_sub_const' 10))
  have hdrv : ∀ x : ℝ, HasDerivAt f_loss (10 * (-2 * (x - 10) / (1 + (x - 10) ^ 2) ^ 2)) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - 10) 1 x := (hasDerivAt_id x).sub_const 10
      have h2 : HasDerivAt (fun y : ℝ ↦ paVsMpaPsi (y - 10))
          (-2 * (x - 10) / (1 + (x - 10) ^ 2) ^ 2) x := by
        simpa [Function.comp_def] using
          (((hasDerivAt_paVsMpaPsi (x - 10)).comp x h1).congr_deriv (by ring))
      exact (h2.const_mul 10).congr_deriv (by ring)
  have hgrad_eq : gradient f_loss = fun x : ℝ ↦ 10 * deriv paVsMpaPsi (x - 10) := by
    ext x
    rw [gradient_eq_deriv', (hdrv x).deriv, (hasDerivAt_paVsMpaPsi (x - 10)).deriv]
  have hf_smooth : IsGradientLipschitz f_loss 60 := by
    rw [isGradientLipschitz_iff, hgrad_eq]
    exact lipschitzWith_const_mul' (c := 10) (M := 60) (by norm_num) (by norm_num)
      (deriv_paVsMpaPsi_lipschitz.comp (lipschitzWith_sub_const' 10))
  have hf_diff : Differentiable ℝ f_loss := fun x ↦ (hdrv x).differentiableAt
  have hlam : 0 < lam := by norm_num [lam]
  have hη_pos : 0 < η := by norm_num [η]
  have hη_lt : η < 2 / ((60 : ℝ) + 2 * lam) := by norm_num [η, lam]
  have hpa_val : z_pa 0 = 200 / (100 * 101 ^ 2) := by
    dsimp [z_pa]
    rw [sub_self, mul_zero, sub_zero, gradient_eq_deriv',
      (hdrv (zhat 0)).deriv]
    norm_num [zhat, η]
  have hpa_obj0 : perSampleObj f_loss lam (zhat 0) (z_pa 0) < 1 := by
    rw [perSampleObj_def, hpa_val]
    have hz0 : zhat 0 = 0 := rfl
    rw [hz0]
    dsimp [f_loss, lam]
    norm_num
  have hpa_1 : z_pa 1 = 10 := by
    dsimp [z_pa]
    rw [sub_self, mul_zero, sub_zero, gradient_eq_deriv',
      (hdrv (zhat 1)).deriv]
    norm_num [zhat, η]
  have hmpa_0 : 5 ≤ perSampleObj f_loss lam (zhat 0) (z_mpa 0) := by
    have h := perSampleObj_le_mpaOutput_any hf_smooth hf_diff hlam.le hη_pos hη_lt.le zhat 1 1 0 1
    change perSampleObj f_loss lam (zhat 0) (zhat 1) ≤
      perSampleObj f_loss lam (zhat 0) (z_mpa 0) at h
    have hval : perSampleObj f_loss lam (zhat 0) (zhat 1) = 5 := by
      norm_num [perSampleObj_def, f_loss, paVsMpaPsi_apply, lam, zhat]
    linarith
  have hmpa_1 : 10 ≤ perSampleObj f_loss lam (zhat 1) (z_mpa 1) := by
    have h := perSampleObj_le_mpaOutput_any hf_smooth hf_diff hlam.le hη_pos hη_lt.le zhat 1 1 1 1
    change perSampleObj f_loss lam (zhat 1) (zhat 1) ≤
      perSampleObj f_loss lam (zhat 1) (z_mpa 1) at h
    have hval : perSampleObj f_loss lam (zhat 1) (zhat 1) = 10 := by
      norm_num [perSampleObj_def, f_loss, paVsMpaPsi_apply, lam, zhat]
    linarith
  have hpa_obj1 : perSampleObj f_loss lam (zhat 1) (z_pa 1) = 10 := by
    rw [hpa_1]
    norm_num [perSampleObj_def, f_loss, paVsMpaPsi_apply, lam, zhat]
  have herr_lt : empiricalBatchError f_loss lam zhat z_mpa <
      empiricalBatchError f_loss lam zhat z_pa := by
    rw [empiricalBatchError_def, empiricalBatchError_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [← perSampleObj_eq_droDualObjective (f_loss := f_loss)]
    linarith
  have hzhat_inj : Function.Injective zhat := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [zhat] at hij
    · norm_num [zhat] at hij
    · rfl
  refine ⟨hf_lip, hf_smooth, hf_an, hlam, hη_pos, hη_lt, herr_lt, ?_⟩
  rw [adversarialError_batchExtension_eq hf_lip hlam (Or.inl hzhat_inj),
    adversarialError_batchExtension_eq hf_lip hlam (Or.inl hzhat_inj)]
  exact herr_lt

/-- Remark (`\label{rem:mpa_vs_pa}`, Part 2): explicit 1D `B = 2` instance where `discretePA`
achieves strictly smaller empirical batch error and strictly smaller adversarial error than
`mpaOutput`. -/
theorem pa_beats_mpa_example :
    let f_loss : ℝ → ℝ := fun x ↦ 100 * paVsMpaPsi (x + 2) + 52 * paVsMpaPsi (x - 10)
    let lam : ℝ := 1 / 1000
    let η : ℝ := 1 / 500
    let zhat : Fin 2 → ℝ := ![-1, 10]
    let z_pa : Fin 2 → ℝ := fun i ↦ discretePA (gradient f_loss) lam η 1 (zhat i)
    let z_mpa : Fin 2 → ℝ := mpaOutput f_loss lam η zhat 1 1
    LipschitzWith 152 f_loss ∧ IsGradientLipschitz f_loss 912 ∧ AnalyticOnNhd ℝ f_loss Set.univ ∧
      0 < lam ∧ 0 < η ∧ η < 2 / ((912 : ℝ) + 2 * lam) ∧
      empiricalBatchError f_loss lam zhat z_pa < empiricalBatchError f_loss lam zhat z_mpa ∧
      adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure ℝ) lam
          (batchExtension zhat z_pa) <
        adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype zhat : Measure ℝ)
          lam (batchExtension zhat z_mpa) := by
  intro f_loss lam η zhat z_pa z_mpa
  have hf_an : AnalyticOnNhd ℝ f_loss Set.univ :=
    (analyticOnNhd_const.mul (paVsMpaPsi_analytic.fun_comp
      (analyticOnNhd_id.fun_add analyticOnNhd_const) (mapsTo_univ _ _))).fun_add
      (analyticOnNhd_const.mul (paVsMpaPsi_analytic.fun_comp
        (analyticOnNhd_id.fun_sub analyticOnNhd_const) (mapsTo_univ _ _)))
  have hf_lip : LipschitzWith 152 f_loss := by
    have h1 := lipschitzWith_const_mul' (c := 100) (M := 100) (by norm_num) (by norm_num)
      (paVsMpaPsi_lipschitz.comp (lipschitzWith_add_const' 2))
    have h2 := lipschitzWith_const_mul' (c := 52) (M := 52) (by norm_num) (by norm_num)
      (paVsMpaPsi_lipschitz.comp (lipschitzWith_sub_const' 10))
    exact lipschitzWith_add_fn' (by norm_num) h1 h2
  have hdrv : ∀ x : ℝ, HasDerivAt f_loss
      (100 * (-2 * (x + 2) / (1 + (x + 2) ^ 2) ^ 2) +
        52 * (-2 * (x - 10) / (1 + (x - 10) ^ 2) ^ 2)) x := fun x ↦ by
    have h1a : HasDerivAt (fun y : ℝ ↦ y + 2) 1 x := (hasDerivAt_id x).add_const 2
    have h1b : HasDerivAt (fun y : ℝ ↦ paVsMpaPsi (y + 2))
        (-2 * (x + 2) / (1 + (x + 2) ^ 2) ^ 2) x := by
      simpa [Function.comp_def] using
        (((hasDerivAt_paVsMpaPsi (x + 2)).comp x h1a).congr_deriv (by ring))
    have h2a : HasDerivAt (fun y : ℝ ↦ y - 10) 1 x := (hasDerivAt_id x).sub_const 10
    have h2b : HasDerivAt (fun y : ℝ ↦ paVsMpaPsi (y - 10))
        (-2 * (x - 10) / (1 + (x - 10) ^ 2) ^ 2) x := by
      simpa [Function.comp_def] using
        (((hasDerivAt_paVsMpaPsi (x - 10)).comp x h2a).congr_deriv (by ring))
    exact ((h1b.const_mul 100).add (h2b.const_mul 52)).congr_deriv (by ring)
  have hgrad_eq : gradient f_loss =
      fun x : ℝ ↦ 100 * deriv paVsMpaPsi (x + 2) + 52 * deriv paVsMpaPsi (x - 10) := by
    ext x
    rw [gradient_eq_deriv', (hdrv x).deriv, (hasDerivAt_paVsMpaPsi (x + 2)).deriv,
      (hasDerivAt_paVsMpaPsi (x - 10)).deriv]
  have hf_smooth : IsGradientLipschitz f_loss 912 := by
    rw [isGradientLipschitz_iff, hgrad_eq]
    have h1 := lipschitzWith_const_mul' (c := 100) (M := 600) (by norm_num) (by norm_num)
      (deriv_paVsMpaPsi_lipschitz.comp (lipschitzWith_add_const' 2))
    have h2 := lipschitzWith_const_mul' (c := 52) (M := 312) (by norm_num) (by norm_num)
      (deriv_paVsMpaPsi_lipschitz.comp (lipschitzWith_sub_const' 10))
    exact lipschitzWith_add_fn' (by norm_num) h1 h2
  have hlam : 0 < lam := by norm_num [lam]
  have hη_pos : 0 < η := by norm_num [η]
  have hη_lt : η < 2 / ((912 : ℝ) + 2 * lam) := by norm_num [η, lam]
  have hpa0_le : z_pa 0 ≤ -109 / 100 := by
    dsimp [z_pa]
    rw [sub_self, mul_zero, sub_zero, gradient_eq_deriv',
      (hdrv (zhat 0)).deriv]
    norm_num [zhat, η]
  have hpa0_ge : -12 / 10 ≤ z_pa 0 := by
    dsimp [z_pa]
    rw [sub_self, mul_zero, sub_zero, gradient_eq_deriv',
      (hdrv (zhat 0)).deriv]
    norm_num [zhat, η]
  have hpa_obj0 : 54 < perSampleObj f_loss lam (zhat 0) (z_pa 0) := by
    rw [perSampleObj_def, show zhat 0 = -1 from rfl]
    have hpsi1 : 545 / 10 < 100 * paVsMpaPsi (z_pa 0 + 2) := by
      rw [paVsMpaPsi_apply]
      have hsq : (z_pa 0 + 2) ^ 2 ≤ (91 / 100) ^ 2 := by nlinarith
      have hden : 1 + (z_pa 0 + 2) ^ 2 ≤ 1 + (91 / 100) ^ 2 := by linarith
      have hpos := one_add_sq_pos_sep (z_pa 0 + 2)
      rw [← div_eq_mul_inv, lt_div_iff₀ hpos]
      nlinarith
    have hpsi2 : 0 ≤ 52 * paVsMpaPsi (z_pa 0 - 10) :=
      mul_nonneg (by norm_num) (inv_nonneg.2 (one_add_sq_pos_sep _).le)
    have hpen : lam * ‖z_pa 0 - (-1)‖ ^ 2 ≤ 1 / 10 := by
      rw [Real.norm_eq_abs, sq_abs]
      have hsq : (z_pa 0 - (-1)) ^ 2 ≤ 1 := by nlinarith
      dsimp [lam]; nlinarith
    simp only [paVsMpaPsi_apply] at hpsi1 hpsi2
    rw [Real.norm_eq_abs] at hpen
    dsimp [f_loss]
    linarith
  have hpa1_eq : z_pa 1 = 10 + η * (100 * (-2 * 12 / (1 + 12 ^ 2) ^ 2)) := by
    dsimp [z_pa]
    rw [sub_self, mul_zero, sub_zero, gradient_eq_deriv',
      (hdrv (zhat 1)).deriv]
    norm_num [zhat]
  have hpa_obj1 : 52 < perSampleObj f_loss lam (zhat 1) (z_pa 1) := by
    rw [perSampleObj_def, hpa1_eq, show zhat 1 = 10 from rfl]
    norm_num [f_loss, paVsMpaPsi_apply, lam, η]
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hr0 : reassignmentOp f_loss lam zhat zhat = ![10, 10] := by
    have h01 : perSampleObj f_loss lam (zhat 0) (zhat 0) <
        perSampleObj f_loss lam (zhat 0) (zhat 1) := by
      norm_num [perSampleObj_def, f_loss, paVsMpaPsi_apply, lam, zhat]
    have hr0_val : reassignmentOp f_loss lam zhat zhat 0 = 10 := by
      have hge := perSampleObj_le_reassignmentOp_any f_loss lam zhat zhat 0 1
      rw [reassignmentOp_apply] at hge ⊢
      rcases hfin (reassignmentIndex f_loss lam zhat zhat 0) with h | h
      · rw [h] at hge; linarith
      · rw [h]; rfl
    have hr1_val : reassignmentOp f_loss lam zhat zhat 1 = 10 := by
      rw [reassignmentOp_apply, reassignmentIndex_eq_self]
      · rfl
      · intro j; fin_cases j
        · norm_num [perSampleObj_def, f_loss, paVsMpaPsi_apply, lam, zhat]
        · exact le_rfl
    ext i
    fin_cases i
    · exact hr0_val
    · exact hr1_val
  let z1 : Fin 2 → ℝ := jointAscentIter f_loss lam η zhat 1 (reassignmentOp f_loss lam zhat zhat)
  have hz1_0 : z1 0 ∈ Set.Icc (99 / 10 : ℝ) 10 := by
    dsimp [z1]
    rw [hr0]
    change ascentStep f_loss lam η (zhat 0) 10 ∈ Set.Icc (99 / 10 : ℝ) 10
    rw [ascentStep_def, gradient_perSampleObj lam (zhat 0) (hdrv 10).differentiableAt,
      gradient_eq_deriv', (hdrv 10).deriv]
    norm_num [Set.mem_Icc, zhat, lam, η]
  have hz1_1 : z1 1 ∈ Set.Icc (99 / 10 : ℝ) 10 := by
    dsimp [z1]
    rw [hr0]
    change ascentStep f_loss lam η (zhat 1) 10 ∈ Set.Icc (99 / 10 : ℝ) 10
    rw [ascentStep_def, gradient_perSampleObj lam (zhat 1) (hdrv 10).differentiableAt,
      gradient_eq_deriv', (hdrv 10).deriv]
    norm_num [Set.mem_Icc, zhat, lam, η]
  have hmpa_ub : ∀ z : ℝ, z ∈ Set.Icc (99 / 10 : ℝ) 10 →
      ∀ i : Fin 2, perSampleObj f_loss lam (zhat i) z ≤ 53 := by
    intro z hz i
    rw [perSampleObj_def]
    have hpsi1 : 100 * paVsMpaPsi (z + 2) ≤ 1 := by
      rw [paVsMpaPsi_apply]
      rw [← div_eq_mul_inv, div_le_one (one_add_sq_pos_sep _)]
      nlinarith [hz.1, hz.2]
    have hpsi2 : 52 * paVsMpaPsi (z - 10) ≤ 52 := by
      rw [paVsMpaPsi_apply]
      rw [← div_eq_mul_inv, div_le_iff₀ (one_add_sq_pos_sep _)]
      nlinarith [sq_nonneg (z - 10)]
    have hpen : 0 ≤ lam * ‖z - zhat i‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    calc f_loss z - lam * ‖z - zhat i‖ ^ 2
        ≤ f_loss z := sub_le_self _ hpen
      _ = 100 * paVsMpaPsi (z + 2) + 52 * paVsMpaPsi (z - 10) := rfl
      _ ≤ 1 + 52 := add_le_add hpsi1 hpsi2
      _ = 53 := by norm_num
  have hmpa_eq : z_mpa = reassignmentOp f_loss lam zhat z1 := rfl
  have hmpa_obj0 : perSampleObj f_loss lam (zhat 0) (z_mpa 0) ≤ 53 := by
    rw [hmpa_eq, reassignmentOp_apply]
    rcases hfin (reassignmentIndex f_loss lam zhat z1 0) with h | h <;> rw [h]
    · exact hmpa_ub _ hz1_0 0
    · exact hmpa_ub _ hz1_1 0
  have hmpa_obj1 : perSampleObj f_loss lam (zhat 1) (z_mpa 1) ≤ 53 := by
    rw [hmpa_eq, reassignmentOp_apply]
    rcases hfin (reassignmentIndex f_loss lam zhat z1 1) with h | h <;> rw [h]
    · exact hmpa_ub _ hz1_0 1
    · exact hmpa_ub _ hz1_1 1
  have herr_lt : empiricalBatchError f_loss lam zhat z_pa <
      empiricalBatchError f_loss lam zhat z_mpa := by
    rw [empiricalBatchError_def, empiricalBatchError_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [← perSampleObj_eq_droDualObjective (f_loss := f_loss)]
    linarith
  have hzhat_inj : Function.Injective zhat := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [zhat] at hij
    · norm_num [zhat] at hij
    · rfl
  refine ⟨hf_lip, hf_smooth, hf_an, hlam, hη_pos, hη_lt, herr_lt, ?_⟩
  rw [adversarialError_batchExtension_eq hf_lip hlam (Or.inl hzhat_inj),
    adversarialError_batchExtension_eq hf_lip hlam (Or.inl hzhat_inj)]
  exact herr_lt

/-- Ascent-first MPA round iterates:
`Z^(0) = zhat`, `Z^(r+1) = R(A^K(Z^(r)))`. -/
def ascentFirstMpaIter {B : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (K : ℕ) :
    ℕ → Fin B → E
  | 0 => zhat
  | r + 1 =>
    reassignmentOp f_loss lam zhat
      (jointAscentIter f_loss lam η zhat K (ascentFirstMpaIter f_loss lam η zhat K r))

/-- Final output `R(Z^(R))` of `R`-round ascent-first MPA (`= Z^(R)` for `R ≥ 1`). -/
def ascentFirstMpaOutput {B : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (K R : ℕ) : Fin B → E :=
  reassignmentOp f_loss lam zhat (ascentFirstMpaIter f_loss lam η zhat K R)

/-- For `R ≥ 1`, `ascentFirstMpaOutput` equals the `R`-th iterate `ascentFirstMpaIter`. -/
theorem ascentFirstMpaOutput_eq_iter_of_pos {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f_loss : E → ℝ) (lam η : ℝ)
    (zhat : Fin B → E) (K : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ascentFirstMpaOutput f_loss lam η zhat K R = ascentFirstMpaIter f_loss lam η zhat K R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hR
  exact reassignmentOp_idempotent f_loss lam zhat _

/-- Ascent-first MPA dominates `discretePA` coordinatewise for all `1 ≤ R`. -/
theorem perSampleObj_discretePA_le_ascentFirstMpaOutput {B : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f_loss : E → ℝ}
    {L_zz : ℝ≥0} (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) (K : ℕ) {R : ℕ}
    (hR : 1 ≤ R) (i : Fin B) :
    perSampleObj f_loss lam (zhat i) (discretePA (gradient f_loss) lam η K (zhat i)) ≤
      perSampleObj f_loss lam (zhat i) (ascentFirstMpaOutput f_loss lam η zhat K R i) := by
  rw [ascentFirstMpaOutput_eq_iter_of_pos f_loss lam η zhat K hR]
  induction R, hR using Nat.le_induction with
  | base =>
    change perSampleObj f_loss lam (zhat i) (discretePA (gradient f_loss) lam η K (zhat i)) ≤
      perSampleObj f_loss lam (zhat i)
        (reassignmentOp f_loss lam zhat (jointAscentIter f_loss lam η zhat K zhat) i)
    rw [← ascentIter_eq_discretePA_gradient hf_diff lam η K (zhat i)]
    exact perSampleObj_le_reassignmentOp f_loss lam zhat
      (jointAscentIter f_loss lam η zhat K zhat) i
  | succ r hr ih =>
    have h1 := perSampleObj_le_jointAscentIter hf_smooth hf_diff hlam hη_pos hη_le K zhat
      (ascentFirstMpaIter f_loss lam η zhat K r) i
    have h2 := perSampleObj_le_reassignmentOp f_loss lam zhat
      (jointAscentIter f_loss lam η zhat K (ascentFirstMpaIter f_loss lam η zhat K r)) i
    exact ih.trans (h1.trans h2)

/-- Ascent-first MPA always achieves empirical batch error at most that of `discretePA`
for every `1 ≤ R`. -/
theorem empiricalBatchError_ascentFirstMpaOutput_le_discretePA {B : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f_loss : E → ℝ}
    {L_zz : ℝ≥0} (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 ≤ lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (zhat : Fin B → E) (K : ℕ) {R : ℕ}
    (hR : 1 ≤ R) :
    empiricalBatchError f_loss lam zhat (ascentFirstMpaOutput f_loss lam η zhat K R) ≤
      empiricalBatchError f_loss lam zhat
        (fun i ↦ discretePA (gradient f_loss) lam η K (zhat i)) := by
  rw [empiricalBatchError_def, empiricalBatchError_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg B))
  have h := perSampleObj_discretePA_le_ascentFirstMpaOutput hf_smooth hf_diff hlam hη_pos hη_le
    zhat K hR i
  rw [perSampleObj_eq_droDualObjective, perSampleObj_eq_droDualObjective] at h
  linarith

/-- Remark (`\label{rem:mpa_vs_pa}`, Part 3): for `f_loss x = x`, `lam = 1`, `η = 1 / 4`,
`K = 1`, `R = 1`, `ascentFirstMpaOutput` incurs empirical batch error at least `1 / (16 * B) > 0`
for every nonempty batch `zhat : Fin B → ℝ`. -/
theorem ascentFirstMpaOutput_suboptimal_forall_batch :
    let f_loss : ℝ → ℝ := id
    LipschitzWith 1 f_loss ∧ IsGradientLipschitz f_loss 0 ∧ AnalyticOnNhd ℝ f_loss Set.univ ∧
      ∀ (B : ℕ) [NeZero B] (zhat : Fin B → ℝ),
        1 / (16 * (B : ℝ)) ≤
          empiricalBatchError f_loss 1 zhat (ascentFirstMpaOutput f_loss 1 (1 / 4) zhat 1 1) := by
  intro f_loss
  have hf_lip : LipschitzWith 1 f_loss := LipschitzWith.id
  have hgrad : ∀ x : ℝ, gradient f_loss x = 1 := fun x ↦ by
    dsimp [f_loss]
    rw [gradient_eq_deriv', (hasDerivAt_id x).deriv]
  have hf_smooth : IsGradientLipschitz f_loss 0 := by
    rw [isGradientLipschitz_iff]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [hgrad]
  have hf_an : AnalyticOnNhd ℝ f_loss Set.univ := analyticOnNhd_id
  refine ⟨hf_lip, hf_smooth, hf_an, fun B _ zhat ↦ ?_⟩
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  have hdiff : Differentiable ℝ f_loss := differentiable_id
  let z1 : Fin B → ℝ := jointAscentIter f_loss 1 (1 / 4) zhat 1 zhat
  have hz1_eq : ∀ j : Fin B, z1 j = zhat j + 1 / 4 := fun j ↦ by
    dsimp [z1]
    change ascentStep f_loss 1 (1 / 4) (zhat j) (zhat j) = zhat j + 1 / 4
    rw [ascentStep_def, gradient_perSampleObj 1 (zhat j) (hdiff _), hgrad, sub_self, smul_zero,
      sub_zero, smul_eq_mul]
    ring
  have hsup_eq : ∀ i : Fin B,
      (⨆ w : ℝ, droDualObjective f_loss 1 (zhat i) w) = zhat i + 1 / 4 := fun i ↦ by
    refine le_antisymm (ciSup_le fun w ↦ ?_) (le_ciSup_of_le
      ⟨_, Set.forall_mem_range.2 (droDualObjective_le_quadratic_bound hf_lip one_pos (zhat i))⟩
      (zhat i + 1 / 2) ?_)
    · rw [droDualObjective_def, Real.norm_eq_abs, sq_abs]
      dsimp [f_loss]; nlinarith [sq_nonneg (w - zhat i - 1 / 2)]
    · rw [droDualObjective_def, Real.norm_eq_abs, sq_abs]
      dsimp [f_loss]; linarith
  have hG_nonneg : ∀ i : Fin B,
      0 ≤ (⨆ w : ℝ, droDualObjective f_loss 1 (zhat i) w) -
        droDualObjective f_loss 1 (zhat i) (ascentFirstMpaOutput f_loss 1 (1 / 4) zhat 1 1 i) :=
    fun i ↦ sub_nonneg.2 (le_ciSup
      ⟨_, Set.forall_mem_range.2 (droDualObjective_le_quadratic_bound hf_lip one_pos (zhat i))⟩ _)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ zhat Finset.univ_nonempty
  have hgap_i₀ : 1 / 16 ≤
      (⨆ w : ℝ, droDualObjective f_loss 1 (zhat i₀) w) -
        droDualObjective f_loss 1 (zhat i₀)
          (ascentFirstMpaOutput f_loss 1 (1 / 4) zhat 1 1 i₀) := by
    rw [ascentFirstMpaOutput_eq_iter_of_pos f_loss 1 (1 / 4) zhat 1 le_rfl]
    change 1 / 16 ≤ (⨆ w : ℝ, droDualObjective f_loss 1 (zhat i₀) w) -
      droDualObjective f_loss 1 (zhat i₀) (reassignmentOp f_loss 1 zhat z1 i₀)
    rw [hsup_eq i₀, reassignmentOp_apply]
    set j₀ := reassignmentIndex f_loss 1 zhat z1 i₀
    have hj₀_le : zhat j₀ ≤ zhat i₀ := hi₀ j₀ (Finset.mem_univ j₀)
    rw [hz1_eq j₀, droDualObjective_def, Real.norm_eq_abs, sq_abs]
    dsimp [f_loss]
    nlinarith [sq_nonneg (zhat j₀ - zhat i₀ - 1 / 4)]
  have hsum_ge : 1 / 16 ≤ ∑ i : Fin B,
      ((⨆ w : ℝ, droDualObjective f_loss 1 (zhat i) w) -
        droDualObjective f_loss 1 (zhat i)
          (ascentFirstMpaOutput f_loss 1 (1 / 4) zhat 1 1 i)) :=
    hgap_i₀.trans (Finset.single_le_sum (fun i _ ↦ hG_nonneg i) (Finset.mem_univ i₀))
  rw [empiricalBatchError_def]
  calc 1 / (16 * (B : ℝ)) = (B : ℝ)⁻¹ * (1 / 16) := by ring
    _ ≤ (B : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hB_pos.le)

end Papers.arxiv_2609_31363

end
