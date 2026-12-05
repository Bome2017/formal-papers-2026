module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.StageAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Final Correction Certificate, Upper Bound, and Restarted Regularization Baselines

Formalization of the final correction certificate, the main oracle complexity upper bound
(Theorem 1, Appendices B.4 and B.5), and the full-operator and restarted-regularization baselines
(Appendix D) of `arXiv:2610.05038`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_05038.srOutputY`, `Papers.arxiv_2610_05038.srOutputG`,
  `Papers.arxiv_2610_05038.srOutputG_mem`
- `Papers.arxiv_2610_05038.sr_final_residual_le`,
  `Papers.arxiv_2610_05038.sr_final_residual_lt`,
  `Papers.arxiv_2610_05038.sr_expected_norm_residual_le`,
  `Papers.arxiv_2610_05038.sr_observable_fbResidual_le`
- `Papers.arxiv_2610_05038.srCompCost`, `Papers.arxiv_2610_05038.srResCost`,
  `Papers.arxiv_2610_05038.sr_expected_compCost_le`,
  `Papers.arxiv_2610_05038.sr_resCost_le`,
  `Papers.arxiv_2610_05038.theorem_upper_bound`
- `Papers.arxiv_2610_05038.full_operator_upper_bound`
- `Papers.arxiv_2610_05038.RRHist`, `Papers.arxiv_2610_05038.RRSample`,
  `Papers.arxiv_2610_05038.rrHistMeasure`, `Papers.arxiv_2610_05038.rrMeasure`,
  `Papers.arxiv_2610_05038.rrRun`, `Papers.arxiv_2610_05038.rrOutputY`,
  `Papers.arxiv_2610_05038.rrOutputG`, `Papers.arxiv_2610_05038.rrCompCost`,
  `Papers.arxiv_2610_05038.rrResCost`,
  `Papers.arxiv_2610_05038.restarted_regularization_upper_bound`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

@[expose] public section

/-! ### Restarted regularization baseline sample space -/

/-- Stage sample history through the first `s` stages of the restarted regularization baseline. -/
def RRHist (n : ℕ) (L R eps : ℝ) : ℕ → Type
  | 0 => PUnit
  | s + 1 => RRHist n L R eps s × FinStep (VRStepSample n) (vrSteps n L (stageLam R eps s))

noncomputable instance instFintypeRRHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, Fintype (RRHist n L R eps s)
  | 0 => inferInstanceAs (Fintype PUnit)
  | s + 1 =>
    let _ := instFintypeRRHist n L R eps s
    inferInstanceAs (Fintype (_ × _))

instance instFiniteRRHist (n : ℕ) (L R eps : ℝ) : ∀ s : ℕ, Finite (RRHist n L R eps s)
  | 0 => inferInstanceAs (Finite PUnit)
  | s + 1 =>
    have := instFiniteRRHist n L R eps s
    inferInstanceAs (Finite (_ × _))

noncomputable instance instMeasurableSpaceRRHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, MeasurableSpace (RRHist n L R eps s)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | s + 1 =>
    let _ := instMeasurableSpaceRRHist n L R eps s
    inferInstanceAs (MeasurableSpace (_ × _))

instance instMeasurableSingletonClassRRHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, MeasurableSingletonClass (RRHist n L R eps s)
  | 0 => inferInstanceAs (MeasurableSingletonClass PUnit)
  | s + 1 =>
    have := instMeasurableSingletonClassRRHist n L R eps s
    inferInstanceAs (MeasurableSingletonClass (_ × _))

instance instDiscreteMeasurableSpaceRRHist (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, DiscreteMeasurableSpace (RRHist n L R eps s)
  | _ => ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

/-- Full sample space for all `S + 1` stages of the restarted regularization baseline. -/
abbrev RRSample (n : ℕ) (L R eps : ℝ) : Type := RRHist n L R eps (totalStages L R eps + 1)

end

public section

/-! ### Elementary analytic and RMS helpers -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul; linarith
  have hlog := Real.log_le_log hexp_pos h2
  rwa [Real.log_exp] at hlog

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

private theorem sum_inv_two_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
  have hle : ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j = 2 - 2 * (2 : ℝ)⁻¹ ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hnn : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ m := by positivity
  linarith

private theorem sum_inv_four_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (4 : ℝ)⁻¹ ^ j ≤ 4 / 3 := by
  have hle : ∑ j ∈ Finset.range m, (4 : ℝ)⁻¹ ^ j = (4 / 3 : ℝ) * (1 - (4 : ℝ)⁻¹ ^ m) := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hnn : 0 ≤ (4 : ℝ)⁻¹ ^ m := by positivity
  nlinarith

private theorem stageLam_mul_inv_four_pow_le {R eps : ℝ} (hR : 0 < R) (heps : 0 < eps) (S : ℕ) :
    stageLam R eps S * (R * (4 : ℝ)⁻¹ ^ S) ≤ muParam R eps * R := by
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  have hpow : (2 : ℝ) ^ S * (4 : ℝ)⁻¹ ^ S = (2 : ℝ)⁻¹ ^ S := by
    rw [← mul_pow]; congr 1; norm_num
  have hpow_le : (2 : ℝ)⁻¹ ^ S ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [stageLam_def]
  calc muParam R eps * (2 : ℝ) ^ S * (R * (4 : ℝ)⁻¹ ^ S)
      = (muParam R eps * R) * ((2 : ℝ) ^ S * (4 : ℝ)⁻¹ ^ S) := by ring
    _ = (muParam R eps * R) * (2 : ℝ)⁻¹ ^ S := by rw [hpow]
    _ ≤ (muParam R eps * R) * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = muParam R eps * R := mul_one _

private theorem stageLam_eq_sum (R eps : ℝ) :
    ∀ t : ℕ, stageLam R eps t = muParam R eps + ∑ j : Fin t, stageLam R eps j.1
  | 0 => by simp
  | t + 1 => by
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← stageLam_eq_sum R eps t, stageLam_succ, two_mul]

private theorem rmsNorm_norm_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) :
    rmsNorm μ (fun ω ↦ ‖X ω‖) = rmsNorm μ X := by
  simp [rmsNorm_def]

private theorem rmsNorm_le_linear_comb₃ {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {Z X Y W : Ω → E} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpt : ∀ ω, ‖Z ω‖ ≤ a * ‖X ω‖ + b * ‖Y ω‖ + c * ‖W ω‖) :
    rmsNorm μ Z ≤ a * rmsNorm μ X + b * rmsNorm μ Y + c * rmsNorm μ W := by
  have hmono : rmsNorm μ Z ≤ rmsNorm μ (fun ω ↦ a * ‖X ω‖ + b * ‖Y ω‖ + c * ‖W ω‖) := by
    refine rmsNorm_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    have hnn : 0 ≤ a * ‖X ω‖ + b * ‖Y ω‖ + c * ‖W ω‖ := by
      have := norm_nonneg (X ω); have := norm_nonneg (Y ω); have := norm_nonneg (W ω)
      positivity
    rw [Real.norm_of_nonneg hnn]; exact hpt ω
  have h1 := rmsNorm_add_le_of_finite μ (fun ω ↦ a * ‖X ω‖ + b * ‖Y ω‖) (fun ω ↦ c * ‖W ω‖)
  have h2 := rmsNorm_add_le_of_finite μ (fun ω ↦ a * ‖X ω‖) (fun ω ↦ b * ‖Y ω‖)
  have ha_eq : rmsNorm μ (fun ω ↦ a * ‖X ω‖) = a * rmsNorm μ X := by
    simpa [smul_eq_mul, abs_of_nonneg ha, rmsNorm_norm_eq] using
      rmsNorm_smul μ a (fun ω ↦ ‖X ω‖)
  have hb_eq : rmsNorm μ (fun ω ↦ b * ‖Y ω‖) = b * rmsNorm μ Y := by
    simpa [smul_eq_mul, abs_of_nonneg hb, rmsNorm_norm_eq] using
      rmsNorm_smul μ b (fun ω ↦ ‖Y ω‖)
  have hc_eq : rmsNorm μ (fun ω ↦ c * ‖W ω‖) = c * rmsNorm μ W := by
    simpa [smul_eq_mul, abs_of_nonneg hc, rmsNorm_norm_eq] using
      rmsNorm_smul μ c (fun ω ↦ ‖W ω‖)
  linarith

/-! ### Generic final correction certificate lemmas -/

private theorem finalCorrection_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H} (hG : IsMaximalMonotone G)
    {L lam : ℝ} (hL : 0 < L) (hlam : 0 ≤ lam) (x b : H) :
    let y := resolvent (regOp G lam b) L⁻¹ (x - L⁻¹ • F x)
    L • (x - y) - F x - lam • y + b ∈ G y := by
  dsimp only
  set y := resolvent (regOp G lam b) L⁻¹ (x - L⁻¹ • F x)
  have hB : IsMaximalMonotone (regOp G lam b) := isMaximalMonotone_regOp hG hlam b
  have hmem := hB.sub_resolvent_mem (inv_pos.2 hL) (x - L⁻¹ • F x)
  rw [inv_inv, mem_regOp_iff] at hmem
  rcases hmem with ⟨g, hg, hgeq⟩
  have hlhs : L • (x - L⁻¹ • F x - y) = L • (x - y) - F x := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    abel
  rw [hlhs] at hgeq
  have hge : g = L • (x - y) - F x - lam • y + b := by
    have hdiff : g - (L • (x - y) - F x - lam • y + b) =
        (g + (lam • y - b)) - (L • (x - y) - F x) := by abel
    exact sub_eq_zero.1 (hdiff.trans (sub_eq_zero.2 hgeq))
  rwa [← hge]

private theorem finalCorrection_norm_le {n d : ℕ} {L R lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin d)}
    (h : MainAssumption L R F G u₀) (hL_le : L ≤ lam)
    (x b e y g : EuclideanSpace ℝ (Fin d))
    (hy : y = resolvent (regOp G lam b) L⁻¹ (x - L⁻¹ • meanOp F x))
    (hg : g = L • (x - y) - meanOp F x - lam • y + b) :
    ‖meanOp F y + g‖ ≤
      6 * lam * ‖x - shiftedZero (meanOp F) G lam b e‖ + (3 / 2 : ℝ) * ‖e‖ + ‖lam • x - b‖ := by
  set z := shiftedZero (meanOp F) G lam b e
  have hL_pos : 0 < L := h.hL
  have hlam : 0 < lam := lt_of_lt_of_le hL_pos hL_le
  have hpos : 0 < L + lam := by linarith
  have hF_cont : Continuous (meanOp F) := continuous_meanOp h.hn hL_pos.le h.hF_msl
  have hB_max : IsMaximalMonotone (regOp G lam b) := isMaximalMonotone_regOp h.hG_max hlam.le b
  have hB_str : IsSetStronglyMonotone lam (regOp G lam b) :=
    isSetStronglyMonotone_regOp h.hG_max.isSetMonotone lam b
  have hz_eq : z = resolvent (regOp G lam b) L⁻¹ (z - L⁻¹ • (meanOp F z + e)) :=
    shiftedZero_eq_resolvent_regOp h.hF_mono hF_cont h.hG_max hlam (inv_pos.2 hL_pos) b e
  have hyz_step : ‖y - z‖ ≤
      (1 + L⁻¹ * lam)⁻¹ * ‖(x - L⁻¹ • meanOp F x) - (z - L⁻¹ • (meanOp F z + e))‖ := by
    have hres := norm_resolvent_sub_le_of_stronglyMonotone hB_max hB_str hlam.le (inv_pos.2 hL_pos)
      (x - L⁻¹ • meanOp F x) (z - L⁻¹ • (meanOp F z + e))
    rwa [← hy, ← hz_eq] at hres
  have harg_le : ‖(x - L⁻¹ • meanOp F x) - (z - L⁻¹ • (meanOp F z + e))‖ ≤
      2 * ‖x - z‖ + L⁻¹ * ‖e‖ := by
    have hrew : (x - L⁻¹ • meanOp F x) - (z - L⁻¹ • (meanOp F z + e)) =
        (x - z) + (-(L⁻¹ • (meanOp F x - meanOp F z)) + L⁻¹ • e) := by
      rw [smul_add, smul_sub]; abel
    rw [hrew]
    have h1 := norm_add_le (x - z) (-(L⁻¹ • (meanOp F x - meanOp F z)) + L⁻¹ • e)
    have h2 := norm_add_le (-(L⁻¹ • (meanOp F x - meanOp F z))) (L⁻¹ • e)
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le)] at h2
    have hlip := norm_meanOp_sub_le h.hn hL_pos.le h.hF_msl x z
    have hmul : L⁻¹ * ‖meanOp F x - meanOp F z‖ ≤ ‖x - z‖ := by
      have hm := mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 hL_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at hm
    linarith
  have hfactor : (1 + L⁻¹ * lam)⁻¹ = L / (L + lam) := by field_simp [hL_pos.ne', hpos.ne']
  have hyz_le : ‖y - z‖ ≤ ‖x - z‖ + (L + lam)⁻¹ * ‖e‖ := by
    have hmul := mul_le_mul_of_nonneg_left harg_le (by positivity : (0 : ℝ) ≤ L / (L + lam))
    rw [hfactor] at hyz_step
    have hsimp : L / (L + lam) * (2 * ‖x - z‖ + L⁻¹ * ‖e‖) =
        (2 * L / (L + lam)) * ‖x - z‖ + (L + lam)⁻¹ * ‖e‖ := by
      field_simp [hL_pos.ne', hpos.ne']
    have hcoeff : 2 * L / (L + lam) ≤ 1 := by rw [div_le_one hpos]; linarith
    have hterm : (2 * L / (L + lam)) * ‖x - z‖ ≤ 1 * ‖x - z‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    linarith
  have hxy_le : ‖x - y‖ ≤ 2 * ‖x - z‖ + (L + lam)⁻¹ * ‖e‖ := by
    have hrew : x - y = (x - z) - (y - z) := by abel
    rw [hrew]; linarith [norm_sub_le (x - z) (y - z)]
  have hres_le : ‖meanOp F y + g‖ ≤ (2 * L + lam) * ‖x - y‖ + ‖lam • x - b‖ := by
    have hres_eq : meanOp F y + g =
        (meanOp F y - meanOp F x) + (L + lam) • (x - y) - (lam • x - b) := by
      rw [hg, add_smul, smul_sub, smul_sub]; abel
    rw [hres_eq]
    have h1 := norm_sub_le ((meanOp F y - meanOp F x) + (L + lam) • (x - y)) (lam • x - b)
    have h2 := norm_add_le (meanOp F y - meanOp F x) ((L + lam) • (x - y))
    have hlip : ‖meanOp F y - meanOp F x‖ ≤ L * ‖x - y‖ := by
      simpa [norm_sub_rev] using norm_meanOp_sub_le h.hn hL_pos.le h.hF_msl y x
    rw [norm_smul, Real.norm_of_nonneg hpos.le] at h2
    linarith
  have hmul_xy := mul_le_mul_of_nonneg_left hxy_le (by linarith : (0 : ℝ) ≤ 2 * L + lam)
  have hcoef1 : (2 * L + lam) * 2 ≤ 6 * lam := by linarith
  have hcoef2 : (2 * L + lam) * (L + lam)⁻¹ ≤ 3 / 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]; linarith
  have ht1 : (2 * L + lam) * (2 * ‖x - z‖) ≤ 6 * lam * ‖x - z‖ := by
    calc (2 * L + lam) * (2 * ‖x - z‖) = ((2 * L + lam) * 2) * ‖x - z‖ := by ring
      _ ≤ (6 * lam) * ‖x - z‖ := mul_le_mul_of_nonneg_right hcoef1 (norm_nonneg _)
  have ht2 : (2 * L + lam) * ((L + lam)⁻¹ * ‖e‖) ≤ (3 / 2 : ℝ) * ‖e‖ := by
    calc (2 * L + lam) * ((L + lam)⁻¹ * ‖e‖) = ((2 * L + lam) * (L + lam)⁻¹) * ‖e‖ := by ring
      _ ≤ (3 / 2 : ℝ) * ‖e‖ := mul_le_mul_of_nonneg_right hcoef2 (norm_nonneg _)
  linarith

private theorem finalCorrection_rmsNorm_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n d : ℕ} {L R lam : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin d)}
    (h : MainAssumption L R F G u₀) (hL_le : L ≤ lam)
    (x b e y g : Ω → EuclideanSpace ℝ (Fin d))
    (hy : ∀ ω, y ω = resolvent (regOp G lam (b ω)) L⁻¹ (x ω - L⁻¹ • meanOp F (x ω)))
    (hg : ∀ ω, g ω = L • (x ω - y ω) - meanOp F (x ω) - lam • y ω + b ω) :
    rmsNorm μ (fun ω ↦ meanOp F (y ω) + g ω) ≤
      6 * lam * rmsNorm μ (fun ω ↦ x ω - shiftedZero (meanOp F) G lam (b ω) (e ω)) +
        (3 / 2 : ℝ) * rmsNorm μ e + rmsNorm μ (fun ω ↦ lam • x ω - b ω) := by
  have hlam : 0 < lam := lt_of_lt_of_le h.hL hL_le
  have hbd := rmsNorm_le_linear_comb₃ μ (a := 6 * lam) (b := (3 / 2 : ℝ)) (c := 1)
    (by positivity) (by norm_num) (by norm_num)
    (fun ω ↦ by
      simpa [one_mul] using
        finalCorrection_norm_le h hL_le (x ω) (b ω) (e ω) (y ω) (g ω) (hy ω) (hg ω))
  simpa [one_mul] using hbd

/-! ### Final correction certificate for Algorithm 1 -/

section FinalCorrection

variable {n d : ℕ}
variable (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
variable (L R eps : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))

/-- Final corrected output point `y` of Algorithm 1. -/
noncomputable def srOutputY (ω : SRSample n L R eps) : EuclideanSpace ℝ (Fin d) :=
  let S := totalStages L R eps
  let lam := stageLam R eps S
  let x := srX F G L R eps u₀ (S + 1) ω
  let b := srB F G L R eps u₀ S ω.1
  resolvent (regOp G lam b) L⁻¹ (x - L⁻¹ • meanOp F x)

theorem srOutputY_def (ω : SRSample n L R eps) :
    srOutputY F G L R eps u₀ ω =
      resolvent (regOp G (stageLam R eps (totalStages L R eps))
          (srB F G L R eps u₀ (totalStages L R eps) ω.1)) L⁻¹
        (srX F G L R eps u₀ (totalStages L R eps + 1) ω -
          L⁻¹ • meanOp F (srX F G L R eps u₀ (totalStages L R eps + 1) ω)) := by
  unfold srOutputY; rfl

/-- Certified selection `g ∈ G(y)` returned by the final correction of Algorithm 1. -/
noncomputable def srOutputG (ω : SRSample n L R eps) : EuclideanSpace ℝ (Fin d) :=
  let S := totalStages L R eps
  let lam := stageLam R eps S
  let x := srX F G L R eps u₀ (S + 1) ω
  let b := srB F G L R eps u₀ S ω.1
  let y := srOutputY F G L R eps u₀ ω
  L • (x - y) - meanOp F x - lam • y + b

theorem srOutputG_def (ω : SRSample n L R eps) :
    srOutputG F G L R eps u₀ ω =
      L • (srX F G L R eps u₀ (totalStages L R eps + 1) ω - srOutputY F G L R eps u₀ ω) -
        meanOp F (srX F G L R eps u₀ (totalStages L R eps + 1) ω) -
        stageLam R eps (totalStages L R eps) • srOutputY F G L R eps u₀ ω +
        srB F G L R eps u₀ (totalStages L R eps) ω.1 := by
  unfold srOutputG; rfl

end FinalCorrection

section FinalGuarantees

variable {n d : ℕ} {L R eps : ℝ}
variable {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
variable {u₀ : EuclideanSpace ℝ (Fin d)}

/-- The final correction selection `g` belongs to `G(y)` for every sample path. -/
theorem srOutputG_mem (h : MainAssumption L R F G u₀) (heps : 0 < eps) (ω : SRSample n L R eps) :
    srOutputG F G L R eps u₀ ω ∈ G (srOutputY F G L R eps u₀ ω) := by
  rw [srOutputG_def, srOutputY_def]
  exact finalCorrection_mem h.hG_max h.hL (stageLam_pos h.hR heps (totalStages L R eps)).le _ _

/-- The final inclusion residual of Algorithm 1 satisfies `‖F(y) + g‖_{L^2} ≤ (29 / 32) ε`. -/
theorem sr_final_residual_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    rmsNorm (srMeasure n L R eps)
        (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) + srOutputG F G L R eps u₀ ω) ≤
      (29 / 32 : ℝ) * eps := by
  set S := totalStages L R eps
  set lam := stageLam R eps S
  have := isProbabilityMeasure_srMeasure h.hn L R eps
  have hL_le : L ≤ lam := le_stageLam_totalStages h.hL h.hR heps
  have hK_le : switchStage n L R eps ≤ S := switchStage_le_totalStages h.hn h.hL h.hR heps
  have hlam_pos : 0 < lam := stageLam_pos h.hR heps S
  have hmu_pos : 0 < muParam R eps := muParam_pos h.hR heps
  have hbase := finalCorrection_rmsNorm_le (srMeasure n L R eps) h hL_le
    (fun ω ↦ srX F G L R eps u₀ (S + 1) ω) (fun ω ↦ srB F G L R eps u₀ S ω.1)
    (fun ω ↦ srErr F G L R eps u₀ S ω.1)
    (srOutputY F G L R eps u₀) (srOutputG F G L R eps u₀)
    (srOutputY_def F G L R eps u₀) (srOutputG_def F G L R eps u₀)
  have hinv := sr_stage_invariants h heps (le_refl S)
  have hδ_le : rmsNorm (srMeasure n L R eps)
      (fun ω ↦ srX F G L R eps u₀ (S + 1) ω -
        shiftedZero (meanOp F) G lam (srB F G L R eps u₀ S ω.1)
          (srErr F G L R eps u₀ S ω.1)) ≤
      (R * (4 : ℝ)⁻¹ ^ S) / 8 := by
    have hz : (fun ω : SRSample n L R eps ↦
        srX F G L R eps u₀ (S + 1) ω -
          shiftedZero (meanOp F) G lam (srB F G L R eps u₀ S ω.1)
            (srErr F G L R eps u₀ S ω.1)) =
        fun ω ↦ srX F G L R eps u₀ (S + 1) ω - srRoot F G L R eps u₀ S ω.1 :=
      funext fun ω ↦ by rw [srRoot_apply]
    rw [hz, srMeasure_def]
    linarith [hinv.1, hinv.2.2 hK_le]
  have hlamδ : lam * rmsNorm (srMeasure n L R eps)
      (fun ω ↦ srX F G L R eps u₀ (S + 1) ω -
        shiftedZero (meanOp F) G lam (srB F G L R eps u₀ S ω.1)
          (srErr F G L R eps u₀ S ω.1)) ≤
      (1 / 8 : ℝ) * muParam R eps * R := by
    have hmul := mul_le_mul_of_nonneg_left hδ_le hlam_pos.le
    have hpow := stageLam_mul_inv_four_pow_le h.hR heps S
    linarith
  have herr : rmsNorm (srMeasure n L R eps) (fun ω ↦ srErr F G L R eps u₀ S ω.1) ≤
      muParam R eps * R / 4 := by
    have hproj : rmsNorm (srMeasure n L R eps) (fun ω ↦ srErr F G L R eps u₀ S ω.1) =
        rmsNorm (stageHistMeasure n L R eps S) (srErr F G L R eps u₀ S) := by
      have h1 : (fun ω : SRSample n L R eps ↦ srErr F G L R eps u₀ S ω.1) =
          fun ω ↦ srErr F G L R eps u₀ S (stageProj (Nat.le_succ S) ω) :=
        funext fun ω ↦ by simp
      rw [h1, srMeasure_def]
      exact rmsNorm_stageProj h.hn (Nat.le_succ S) (srErr F G L R eps u₀ S)
    rw [hproj]
    exact sr_final_err_le h heps
  have hreg : rmsNorm (srMeasure n L R eps)
      (fun ω ↦ lam • srX F G L R eps u₀ (S + 1) ω - srB F G L R eps u₀ S ω.1) ≤
      (5 / 2 : ℝ) * muParam R eps * R :=
    sr_accumulated_regularizer_le h heps
  have hmuR : muParam R eps * R = eps / 4 := by rw [muParam_def]; field_simp [h.hR.ne']
  have hcomb : rmsNorm (srMeasure n L R eps)
      (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) + srOutputG F G L R eps u₀ ω) ≤
      (29 / 8 : ℝ) * (muParam R eps * R) := by linarith
  rw [hmuR] at hcomb
  linarith

/-- Strict inclusion residual bound `‖F(y) + g‖_{L^2} < ε`. -/
theorem sr_final_residual_lt (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    rmsNorm (srMeasure n L R eps)
        (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) + srOutputG F G L R eps u₀ ω) < eps := by
  linarith [sr_final_residual_le h heps]

/-- Expected norm inclusion residual bound `E‖F(y) + g‖ ≤ (29 / 32) ε`. -/
theorem sr_expected_norm_residual_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    ∫ ω, ‖meanOp F (srOutputY F G L R eps u₀ ω) + srOutputG F G L R eps u₀ ω‖
        ∂srMeasure n L R eps ≤
      (29 / 32 : ℝ) * eps := by
  have := isProbabilityMeasure_srMeasure h.hn L R eps
  exact (integral_norm_le_rmsNorm Integrable.of_finite Integrable.of_finite).trans
    (sr_final_residual_le h heps)

/-- Observable forward--backward residual bound `‖P_η(y)‖_{L^2} ≤ (29 / 32) ε` for every `η > 0`.
-/
theorem sr_observable_fbResidual_le {η : ℝ} (h : MainAssumption L R F G u₀)
    (heps : 0 < eps) (hη : 0 < η) :
    rmsNorm (srMeasure n L R eps)
        (fun ω ↦ fbResidual (meanOp F) G η (srOutputY F G L R eps u₀ ω)) ≤
      (29 / 32 : ℝ) * eps := by
  have := isProbabilityMeasure_srMeasure h.hn L R eps
  have hmono : rmsNorm (srMeasure n L R eps)
        (fun ω ↦ fbResidual (meanOp F) G η (srOutputY F G L R eps u₀ ω)) ≤
      rmsNorm (srMeasure n L R eps)
        (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) + srOutputG F G L R eps u₀ ω) :=
    rmsNorm_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      norm_fbResidual_le h.hG_max hη (srOutputG_mem h heps ω)
  exact hmono.trans (sr_final_residual_le h heps)

end FinalGuarantees

/-! ### Oracle complexity of Algorithm 1 and Theorem 1 -/

/-- Total component oracle cost of Algorithm 1 including the `2 n` calls in the final correction.
-/
noncomputable def srCompCost (n : ℕ) (L R eps : ℝ) (ω : SRSample n L R eps) : ℝ :=
  srTotalStageCompCost n L R eps ω + 2 * (n : ℝ)

theorem srCompCost_def (n : ℕ) (L R eps : ℝ) (ω : SRSample n L R eps) :
    srCompCost n L R eps ω = srTotalStageCompCost n L R eps ω + 2 * (n : ℝ) := by
  unfold srCompCost; rfl

/-- Total resolvent oracle cost of Algorithm 1 including the single resolvent in the final
correction. -/
noncomputable def srResCost (n : ℕ) (L R eps : ℝ) : ℝ :=
  srTotalStageResCost n L R eps + 1

theorem srResCost_def (n : ℕ) (L R eps : ℝ) :
    srResCost n L R eps = srTotalStageResCost n L R eps + 1 := by
  unfold srResCost; rfl

private theorem switchStage_mul_n_le {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    (switchStage n L R eps : ℝ) * (n : ℝ) ≤
      (n : ℝ) + 2 * (Real.sqrt (n : ℝ) * L / muParam R eps) := by
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  set t := L / (muParam R eps * Real.sqrt (n : ℝ))
  have ht : 0 < t := by positivity
  by_cases ht1 : t ≤ 1
  · have hlog : Real.logb 2 t ≤ 0 := by
      rw [Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht.le ht1)
        (Real.log_nonneg (by norm_num))
    have hK0 : switchStage n L R eps = 0 := by
      rw [switchStage_def]; exact Nat.ceil_eq_zero.2 hlog
    rw [hK0]; simp only [Nat.cast_zero, zero_mul]; positivity
  · push Not at ht1
    have hlog_pos : 0 ≤ Real.logb 2 t := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg ht1.le) (Real.log_nonneg (by norm_num))
    have hK_lt : (switchStage n L R eps : ℝ) < Real.logb 2 t + 1 := by
      rw [switchStage_def]; exact Nat.ceil_lt_add_one hlog_pos
    have hlog_le : Real.logb 2 t ≤ 2 * t := by
      rw [Real.logb]
      have h1 : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht]
      have h2 : Real.log t / Real.log 2 ≤ t / (1 / 2 : ℝ) := by
        calc Real.log t / Real.log 2
            ≤ t / Real.log 2 := div_le_div_of_nonneg_right h1 (Real.log_nonneg (by norm_num))
          _ ≤ t / (1 / 2 : ℝ) := div_le_div_of_nonneg_left ht.le (by norm_num) half_le_log_two
      linarith
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (switchStage n L R eps : ℝ) ≤ 1 + 2 * t)
      hn_pos.le
    have htn : t * (n : ℝ) = Real.sqrt (n : ℝ) * L / muParam R eps := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc t * (n : ℝ) = L / (muParam R eps * Real.sqrt (n : ℝ)) *
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
        _ = Real.sqrt (n : ℝ) * L / muParam R eps := by field_simp [hmu.ne', hsn.ne']
    calc (switchStage n L R eps : ℝ) * (n : ℝ)
        ≤ (1 + 2 * t) * (n : ℝ) := hmul
      _ = (n : ℝ) + 2 * (t * (n : ℝ)) := by ring
      _ = (n : ℝ) + 2 * (Real.sqrt (n : ℝ) * L / muParam R eps) := by rw [htn]

private theorem early_phase_sum_le {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    ∑ s ∈ Finset.range (switchStage n L R eps),
        ((n : ℝ) + Real.sqrt (n : ℝ) * L / stageLam R eps s) ≤
      (n : ℝ) + 16 * (Real.sqrt (n : ℝ) * L * R / eps) := by
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : ∑ s ∈ Finset.range (switchStage n L R eps),
        Real.sqrt (n : ℝ) * L / stageLam R eps s =
      (Real.sqrt (n : ℝ) * L / muParam R eps) *
        ∑ s ∈ Finset.range (switchStage n L R eps), (2 : ℝ)⁻¹ ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [stageLam_def, inv_pow]; field_simp [hmu.ne']
  rw [hgeom]
  have hKn := switchStage_mul_n_le hn hL hR heps
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le (switchStage n L R eps))
    (by positivity : 0 ≤ Real.sqrt (n : ℝ) * L / muParam R eps)
  have hmu_eq : Real.sqrt (n : ℝ) * L / muParam R eps = 4 * (Real.sqrt (n : ℝ) * L * R / eps) := by
    rw [muParam_def]; field_simp [hR.ne', heps.ne']
  rw [hmu_eq] at hKn h2 ⊢
  linarith

private theorem later_stage_count_le {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    totalStages L R eps + 1 - switchStage n L R eps ≤ n := by
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hsplit : Real.logb 2 (L / muParam R eps) =
      Real.logb 2 (L / (muParam R eps * Real.sqrt (n : ℝ))) + Real.logb 2 (Real.sqrt (n : ℝ)) := by
    have hmul : L / (muParam R eps * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
        L / muParam R eps := by field_simp [hmu.ne', hsn.ne']
    rw [← hmul, Real.logb_mul (by positivity) hsn.ne']
  have hK_ge : Real.logb 2 (L / (muParam R eps * Real.sqrt (n : ℝ))) ≤
      (switchStage n L R eps : ℝ) := by rw [switchStage_def]; exact Nat.le_ceil _
  have hlogsn_le : Real.logb 2 (Real.sqrt (n : ℝ)) ≤ (n : ℝ) - 1 := by
    rw [Real.logb, Real.log_sqrt hn_pos.le]
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have h1 : Real.log (n : ℝ) / 2 / Real.log 2 ≤ Real.log (n : ℝ) / 2 / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) half_le_log_two
    have h2 : Real.log (n : ℝ) / 2 / (1 / 2 : ℝ) = Real.log (n : ℝ) := by ring
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hS_le : totalStages L R eps ≤ switchStage n L R eps + n - 1 := by
    rw [totalStages_def, Nat.ceil_le]
    have hcast : ((switchStage n L R eps + n - 1 : ℕ) : ℝ) =
        (switchStage n L R eps : ℝ) + (n : ℝ) - 1 := by
      have : 1 ≤ switchStage n L R eps + n := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    rw [hcast, hsplit]; linarith
  have hK_le := switchStage_le_totalStages hn hL hR heps
  omega

private theorem later_ratio_sum_le {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    ∑ r ∈ Finset.range (totalStages L R eps + 1 - switchStage n L R eps),
        L ^ 2 / (stageLam R eps (switchStage n L R eps + r)) ^ 2 ≤
      (4 / 3 : ℝ) * (n : ℝ) := by
  set K := switchStage n L R eps
  set S := totalStages L R eps
  have hlamK : 0 < stageLam R eps K := stageLam_pos hR heps K
  have hlamK_ge : L / Real.sqrt (n : ℝ) ≤ stageLam R eps K :=
    le_stageLam_switchStage hn hL hR heps
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hratioK : L ^ 2 / (stageLam R eps K) ^ 2 ≤ (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hlamK_ge 2
    rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    rw [div_le_iff₀ (pow_pos hlamK 2)]; linarith
  have hsum_eq : ∑ r ∈ Finset.range (S + 1 - K), L ^ 2 / (stageLam R eps (K + r)) ^ 2 =
      (L ^ 2 / (stageLam R eps K) ^ 2) * ∑ r ∈ Finset.range (S + 1 - K), (4 : ℝ)⁻¹ ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlam_add : stageLam R eps (K + r) = stageLam R eps K * (2 : ℝ) ^ r := by
      rw [stageLam_def, stageLam_def, pow_add]; ring
    rw [hlam_add, mul_pow, inv_pow]
    have h4 : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]; field_simp [hlamK.ne']
  rw [hsum_eq]
  have hnn : 0 ≤ L ^ 2 / (stageLam R eps K) ^ 2 := by positivity
  calc (L ^ 2 / (stageLam R eps K) ^ 2) * ∑ r ∈ Finset.range (S + 1 - K), (4 : ℝ)⁻¹ ^ r
      ≤ (L ^ 2 / (stageLam R eps K) ^ 2) * (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_inv_four_pow_le _) hnn
    _ ≤ (n : ℝ) * (4 / 3 : ℝ) := mul_le_mul_of_nonneg_right hratioK (by norm_num)
    _ = (4 / 3 : ℝ) * (n : ℝ) := by ring

private theorem centeredSteps_linear_le {L lam : ℝ} (hlam : 0 < lam) :
    (centeredSteps L lam : ℝ) ≤ 1793 + 1792 * (L ^ 2 / lam ^ 2) := by
  have h1 := centeredSteps_le (L := L) hlam
  have hlog : Real.log 128 ≤ 7 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith [log_two_le_one]
  have hprod : 256 * Real.log 128 * (1 + L ^ 2 / lam ^ 2) ≤ 1792 * (1 + L ^ 2 / lam ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem trackBatchSize_linear_le {L lam : ℝ} (hlam : 0 < lam) :
    (trackBatchSize L lam : ℝ) ≤ 1 + 81 * (L ^ 2 / lam ^ 2) := by
  rw [trackBatchSize_def]
  have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 81 * L ^ 2 / lam ^ 2)
  have heq : 81 * L ^ 2 / lam ^ 2 = 81 * (L ^ 2 / lam ^ 2) := by ring
  linarith

/-- Explicit expected component oracle complexity bound for Algorithm 1. -/
theorem sr_expected_compCost_le {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    ∫ ω, srCompCost n L R eps ω ∂srMeasure n L R eps ≤
      16000 * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) := by
  have := isProbabilityMeasure_srMeasure hn L R eps
  set S := totalStages L R eps
  set K := switchStage n L R eps
  have hK_le : K ≤ S := switchStage_le_totalStages hn hL hR heps
  have hadd : ∫ ω, srCompCost n L R eps ω ∂srMeasure n L R eps =
      (∑ s ∈ Finset.range (S + 1),
        ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s) + 2 * (n : ℝ) := by
    simp_rw [srCompCost_def]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_srTotalStageCompCost hn L R eps]
  rw [hadd, show S + 1 = K + (S + 1 - K) by omega, Finset.sum_range_add]
  have hearly : ∑ s ∈ Finset.range K,
      ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s ≤
      1000 * ((n : ℝ) + 16 * (Real.sqrt (n : ℝ) * L * R / eps)) := by
    have hsum1 : ∑ s ∈ Finset.range K,
        ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s ≤
        ∑ s ∈ Finset.range K, 1000 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / stageLam R eps s) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hslt : s < switchStage n L R eps := Finset.mem_range.1 hs
      have hcost_eq : ∀ samp : StageSample n L R eps s,
          srStageCompCost n L R eps s samp = vrCompCost n L (stageLam R eps s) samp.1 :=
        fun samp ↦ by rw [srStageCompCost_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hslt).elim
      simp_rw [hcost_eq]
      rw [integral_stageMeasure_fst hn (fun ω ↦ vrCompCost n L (stageLam R eps s) ω)]
      exact vrContract_expected_compCost_le hn hL (stageLam_pos hR heps s)
    rw [← Finset.mul_sum] at hsum1; linarith [early_phase_sum_le hn hL hR heps]
  have hlater : ∑ r ∈ Finset.range (S + 1 - K),
      ∫ samp, srStageCompCost n L R eps (K + r) samp ∂stageMeasure n L R eps (K + r) ≤
      8589 * (n : ℝ) := by
    have hsum1 : ∑ r ∈ Finset.range (S + 1 - K),
        ∫ samp, srStageCompCost n L R eps (K + r) samp ∂stageMeasure n L R eps (K + r) ≤
        ∑ r ∈ Finset.range (S + 1 - K),
          ((if r = 0 then (n : ℝ) else 0) + 3588 +
            3746 * (L ^ 2 / (stageLam R eps (K + r)) ^ 2)) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have := isProbabilityMeasure_stageMeasure hn L R eps (K + r)
      have hnotlt : ¬ K + r < switchStage n L R eps := by omega
      have hlam_pos : 0 < stageLam R eps (K + r) := stageLam_pos hR heps (K + r)
      have hconst : ∀ samp : StageSample n L R eps (K + r),
          srStageCompCost n L R eps (K + r) samp =
            (if r = 0 then (n : ℝ) else 0) +
              (centeredCompCost L (stageLam R eps (K + r)) : ℝ) +
              (if K + r < totalStages L R eps then
                2 * (trackBatchSize L (stageLam R eps (K + r)) : ℝ) else 0) := fun samp ↦ by
        rw [srStageCompCost_def, ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim]
        have heq : (K + r = switchStage n L R eps) ↔ (r = 0) := by omega
        simp [heq]
      simp_rw [hconst]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, centeredCompCost_def]
      push_cast
      have htb_le : (if K + r < totalStages L R eps then
            2 * (trackBatchSize L (stageLam R eps (K + r)) : ℝ) else 0) ≤
          2 * (trackBatchSize L (stageLam R eps (K + r)) : ℝ) := by
        split_ifs
        · exact le_rfl
        · positivity
      linarith [centeredSteps_linear_le (L := L) hlam_pos,
        trackBatchSize_linear_le (L := L) hlam_pos]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum1
    have hinit : ∑ r ∈ Finset.range (S + 1 - K), (if r = 0 then (n : ℝ) else 0) = (n : ℝ) := by
      have h0 : 0 ∈ Finset.range (S + 1 - K) := Finset.mem_range.2 (by omega)
      simp [h0]
    have hcnt : ((S + 1 - K : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast later_stage_count_le hn hL hR heps
    rw [hinit] at hsum1; linarith [later_ratio_sum_le hn hL hR heps]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hterm_nn : 0 ≤ Real.sqrt (n : ℝ) * L * R / eps := by positivity
  linarith

/-- Explicit resolvent oracle complexity bound for Algorithm 1. -/
theorem sr_resCost_le {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    srResCost n L R eps ≤ 8000 * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) := by
  set S := totalStages L R eps
  set K := switchStage n L R eps
  have hK_le : K ≤ S := switchStage_le_totalStages hn hL hR heps
  rw [srResCost_def, srTotalStageResCost_def, show S + 1 = K + (S + 1 - K) by omega,
    Finset.sum_range_add]
  have hearly : ∑ s ∈ Finset.range K, srStageResCost n L R eps s ≤
      500 * ((n : ℝ) + 16 * (Real.sqrt (n : ℝ) * L * R / eps)) := by
    have hsum1 : ∑ s ∈ Finset.range K, srStageResCost n L R eps s ≤
        ∑ s ∈ Finset.range K, 500 * ((n : ℝ) + Real.sqrt (n : ℝ) * L / stageLam R eps s) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hslt : s < switchStage n L R eps := Finset.mem_range.1 hs
      rw [srStageResCost_def, ite_eq_left_iff.mpr fun h ↦ (h hslt).elim]
      exact vrContract_resCost_le hn hL (stageLam_pos hR heps s)
    rw [← Finset.mul_sum] at hsum1; linarith [early_phase_sum_le hn hL hR heps]
  have hlater : ∑ r ∈ Finset.range (S + 1 - K), srStageResCost n L R eps (K + r) ≤
      4183 * (n : ℝ) := by
    have hsum1 : ∑ r ∈ Finset.range (S + 1 - K), srStageResCost n L R eps (K + r) ≤
        ∑ r ∈ Finset.range (S + 1 - K),
          (1793 + 1792 * (L ^ 2 / (stageLam R eps (K + r)) ^ 2)) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hnotlt : ¬ K + r < switchStage n L R eps := by omega
      rw [srStageResCost_def, ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim, centeredResCost_def]
      exact centeredSteps_linear_le (stageLam_pos hR heps (K + r))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum1
    have hcnt : ((S + 1 - K : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast later_stage_count_le hn hL hR heps
    linarith [later_ratio_sum_le hn hL hR heps]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm_nn : 0 ≤ Real.sqrt (n : ℝ) * L * R / eps := by positivity
  linarith

/-- Main upper bound: under standing assumptions and `ε > 0`, Algorithm 1 returns `(y, g)` with
`g ∈ G(y)`, `‖F(y) + g‖_{L^2} ≤ (29 / 32) ε < ε`, and expected component and resolvent oracle
costs bounded by `C (n + √n L R / ε)` for a universal constant `C > 0`. -/
theorem theorem_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ} {L R eps : ℝ}
        {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
        {u₀ : EuclideanSpace ℝ (Fin d)},
        MainAssumption L R F G u₀ → 0 < eps →
          (∀ ω, srOutputG F G L R eps u₀ ω ∈ G (srOutputY F G L R eps u₀ ω)) ∧
          rmsNorm (srMeasure n L R eps)
            (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) +
              srOutputG F G L R eps u₀ ω) ≤ (29 / 32 : ℝ) * eps ∧
          rmsNorm (srMeasure n L R eps)
            (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) +
              srOutputG F G L R eps u₀ ω) < eps ∧
          ∫ ω, srCompCost n L R eps ω ∂srMeasure n L R eps ≤
            C * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) ∧
          srResCost n L R eps ≤
            C * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) := by
  refine ⟨16000, by norm_num, ?_⟩
  intro n d L R eps F G u₀ h heps
  have hcomp := sr_expected_compCost_le h.hn h.hL h.hR heps
  have hres := sr_resCost_le h.hn h.hL h.hR heps
  have hnn : 0 ≤ (n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps := by
    have := h.hL; have := h.hR; positivity
  exact ⟨srOutputG_mem h heps, sr_final_residual_le h heps, sr_final_residual_lt h heps,
    hcomp, by linarith⟩

/-! ### Full-operator upper bound -/

private theorem meanOp_singleton {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    meanOp (fun _ : Fin 1 ↦ meanOp F) = meanOp F := by
  funext x; simp [meanOp_apply]

private theorem mainAssumption_singleton {n d : ℕ} {L R : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin d)}
    (h : MainAssumption L R F G u₀) :
    MainAssumption L R (fun _ : Fin 1 ↦ meanOp F) G u₀ where
  hn := Nat.one_pos
  hL := h.hL
  hR := h.hR
  hF_mono := by rw [meanOp_singleton]; exact h.hF_mono
  hG_max := h.hG_max
  hF_msl := by
    rw [isMeanSquareLipschitz_iff]
    intro x y
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_meanOp_sub_le h.hn h.hL.le h.hF_msl x y) 2
    simpa [mul_pow] using hsq
  hexists_zero := by rw [meanOp_singleton]; exact h.hexists_zero

/-- Full-operator upper bound obtained by applying Algorithm 1 with a single component `meanOp F`
and charging `n` component calls per full evaluation. -/
theorem full_operator_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ} {L R eps : ℝ}
        {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
        {u₀ : EuclideanSpace ℝ (Fin d)},
        MainAssumption L R F G u₀ → 0 < eps →
          let F1 : Fin 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
            fun _ ↦ meanOp F
          (∀ ω, srOutputG F1 G L R eps u₀ ω ∈ G (srOutputY F1 G L R eps u₀ ω)) ∧
          rmsNorm (srMeasure 1 L R eps)
            (fun ω ↦ meanOp F (srOutputY F1 G L R eps u₀ ω) +
              srOutputG F1 G L R eps u₀ ω) ≤ (29 / 32 : ℝ) * eps ∧
          rmsNorm (srMeasure 1 L R eps)
            (fun ω ↦ meanOp F (srOutputY F1 G L R eps u₀ ω) +
              srOutputG F1 G L R eps u₀ ω) < eps ∧
          (n : ℝ) * ∫ ω, srCompCost 1 L R eps ω ∂srMeasure 1 L R eps ≤
            C * ((n : ℝ) + (n : ℝ) * L * R / eps) ∧
          srResCost 1 L R eps ≤ C * (1 + L * R / eps) := by
  rcases theorem_upper_bound with ⟨C, hC, hthm⟩
  refine ⟨C, hC, ?_⟩
  intro n d L R eps F G u₀ h heps
  dsimp only
  rcases hthm (mainAssumption_singleton h) heps with ⟨hmem, hle, hlt, hcomp, hres⟩
  rw [meanOp_singleton] at hle hlt
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hcomp hres
  have hcomp_n : (n : ℝ) * ∫ ω, srCompCost 1 L R eps ω ∂srMeasure 1 L R eps ≤
      C * ((n : ℝ) + (n : ℝ) * L * R / eps) := by
    have hmul := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg n)
    have hrhs : (n : ℝ) * (C * (1 + L * R / eps)) = C * ((n : ℝ) + (n : ℝ) * L * R / eps) := by
      ring
    linarith
  exact ⟨hmem, hle, hlt, hcomp_n, hres⟩

/-! ### Restarted regularization baseline -/

private theorem isProbabilityMeasure_prod_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (μ.prod ν) :=
  ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]⟩

/-- Recursive product probability measure on `RRHist n L R eps s`. -/
noncomputable def rrHistMeasure (n : ℕ) (L R eps : ℝ) : ∀ s : ℕ, Measure (RRHist n L R eps s)
  | 0 => Measure.dirac PUnit.unit
  | s + 1 => (rrHistMeasure n L R eps s).prod (vrMeasure n L (stageLam R eps s))

theorem isProbabilityMeasure_rrHistMeasure (n : ℕ) (L R eps : ℝ) :
    ∀ s : ℕ, IsProbabilityMeasure (rrHistMeasure n L R eps s)
  | 0 => ⟨by change (Measure.dirac PUnit.unit) Set.univ = 1; simp⟩
  | s + 1 => by
    have := isProbabilityMeasure_rrHistMeasure n L R eps s
    have := isProbabilityMeasure_vrMeasure n L (stageLam R eps s)
    exact isProbabilityMeasure_prod_of

/-- Full probability measure on `RRSample n L R eps`. -/
noncomputable def rrMeasure (n : ℕ) (L R eps : ℝ) : Measure (RRSample n L R eps) :=
  rrHistMeasure n L R eps (totalStages L R eps + 1)

theorem rrMeasure_def (n : ℕ) (L R eps : ℝ) :
    rrMeasure n L R eps = rrHistMeasure n L R eps (totalStages L R eps + 1) := by
  unfold rrMeasure; rfl

theorem isProbabilityMeasure_rrMeasure (n : ℕ) (L R eps : ℝ) :
    IsProbabilityMeasure (rrMeasure n L R eps) := by
  rw [rrMeasure_def]; exact isProbabilityMeasure_rrHistMeasure n L R eps _

section RRProj

variable {n : ℕ} {L R eps : ℝ}

private theorem integral_rrHistMeasure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : RRHist n L R eps 0 → E) :
    ∫ ω, f ω ∂rrHistMeasure n L R eps 0 = f PUnit.unit := by
  change ∫ ω : PUnit, f ω ∂Measure.dirac PUnit.unit = f PUnit.unit
  have hf : f = fun _ : PUnit ↦ f PUnit.unit := funext fun ⟨⟩ ↦ rfl
  rw [hf, integral_const]; simp

private theorem integral_rrHistMeasure_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (f : RRHist n L R eps (s + 1) → E) :
    ∫ ω, f ω ∂rrHistMeasure n L R eps (s + 1) =
      ∫ ω', (∫ samp, f (ω', samp) ∂vrMeasure n L (stageLam R eps s))
        ∂rrHistMeasure n L R eps s := by
  have := isProbabilityMeasure_rrHistMeasure n L R eps s
  have := isProbabilityMeasure_vrMeasure n L (stageLam R eps s)
  change ∫ ω : RRHist n L R eps s ×
        FinStep (VRStepSample n) (vrSteps n L (stageLam R eps s)), f ω
      ∂((rrHistMeasure n L R eps s).prod (vrMeasure n L (stageLam R eps s))) = _
  exact integral_prod f Integrable.of_finite

private def rrProj : ∀ {s t : ℕ}, s ≤ t → RRHist n L R eps t → RRHist n L R eps s
  | _, 0, h, ω => (Nat.eq_zero_of_le_zero h) ▸ ω
  | s, t + 1, h, ω =>
    if heq : s = t + 1 then heq ▸ ω
    else rrProj (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) ω.1

private theorem rrProj_refl {s : ℕ} (h : s ≤ s) (ω : RRHist n L R eps s) : rrProj h ω = ω := by
  cases s with | zero => rfl | succ t => simp [rrProj]

private theorem rrProj_succ {s t : ℕ} (h : s ≤ t) (ω : RRHist n L R eps (t + 1)) :
    rrProj (Nat.le_succ_of_le h) ω = rrProj h ω.1 := by
  have hne : s ≠ t + 1 := by omega
  simp [rrProj, hne]

private theorem rrProj_le_succ {s : ℕ} (ω : RRHist n L R eps (s + 1)) :
    rrProj (Nat.le_succ s) ω = ω.1 := by rw [rrProj_succ (le_refl s), rrProj_refl]

private theorem rrProj_trans :
    ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t) (ω : RRHist n L R eps t),
      rrProj h1 (rrProj h2 ω) = rrProj (h1.trans h2) ω
  | r, s, 0, h1, h2, ω => by
    have hs : s = 0 := Nat.eq_zero_of_le_zero h2
    have hr : r = 0 := Nat.eq_zero_of_le_zero (h1.trans h2)
    subst hs; subst hr; exact rrProj_refl _ _
  | r, s, t + 1, h1, h2, ω => by
    by_cases hst : s = t + 1
    · subst hst; rw [rrProj_refl]
    · have hs_le : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hst)
      rw [rrProj_succ hs_le, rrProj_succ (h1.trans hs_le)]; exact rrProj_trans h1 hs_le ω.1

private theorem integral_rrProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : ∀ {s t : ℕ} (h : s ≤ t) (f : RRHist n L R eps s → E),
      ∫ ω, f (rrProj h ω) ∂rrHistMeasure n L R eps t = ∫ ω, f ω ∂rrHistMeasure n L R eps s
  | s, 0, h, f => by
    have hs : s = 0 := Nat.eq_zero_of_le_zero h
    subst hs; simp_rw [rrProj_refl]
  | s, t + 1, h, f => by
    by_cases hst : s = t + 1
    · subst hst; simp_rw [rrProj_refl]
    · have hs_le : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hst)
      have := isProbabilityMeasure_vrMeasure n L (stageLam R eps t)
      simp_rw [rrProj_succ hs_le]; rw [integral_rrHistMeasure_succ t]
      simp_rw [integral_const, probReal_univ, one_smul]; exact integral_rrProj hs_le f

private theorem rmsNorm_rrProj {E : Type*} [NormedAddCommGroup E] {s t : ℕ} (h : s ≤ t)
    (X : RRHist n L R eps s → E) :
    rmsNorm (rrHistMeasure n L R eps t) (fun ω ↦ X (rrProj h ω)) =
      rmsNorm (rrHistMeasure n L R eps s) X := by
  rw [rmsNorm_def, rmsNorm_def, integral_rrProj h (fun ω ↦ ‖X ω‖ ^ 2)]

end RRProj

section RRDefs

variable {n d : ℕ}
variable (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
variable (L R eps : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))

/-- Stage recursion of the restarted regularization baseline calling `vrContract` at every stage.
-/
noncomputable def rrRun :
    ∀ s : ℕ, RRHist n L R eps s → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (u₀, muParam R eps • u₀)
  | s + 1, (ω, samp) =>
    let st := rrRun s ω
    let lam := stageLam R eps s
    let xNext := vrContract F G L lam st.2 st.1 samp
    let bNext := if s < totalStages L R eps then st.2 + lam • xNext else st.2
    (xNext, bNext)

private noncomputable def rrX (s : ℕ) (ω : RRHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  (rrRun F G L R eps u₀ s ω).1

private noncomputable def rrB (s : ℕ) (ω : RRHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  (rrRun F G L R eps u₀ s ω).2

private noncomputable def rrRoot (s : ℕ) (ω : RRHist n L R eps s) : EuclideanSpace ℝ (Fin d) :=
  shiftedZero (meanOp F) G (stageLam R eps s) (rrB F G L R eps u₀ s ω) 0

/-- Final corrected output point `y` of the restarted regularization baseline. -/
noncomputable def rrOutputY (ω : RRSample n L R eps) : EuclideanSpace ℝ (Fin d) :=
  let S := totalStages L R eps
  let lam := stageLam R eps S
  let x := rrX F G L R eps u₀ (S + 1) ω
  let b := rrB F G L R eps u₀ S ω.1
  resolvent (regOp G lam b) L⁻¹ (x - L⁻¹ • meanOp F x)

theorem rrOutputY_def (ω : RRSample n L R eps) :
    rrOutputY F G L R eps u₀ ω =
      resolvent (regOp G (stageLam R eps (totalStages L R eps))
          (rrRun F G L R eps u₀ (totalStages L R eps) ω.1).2) L⁻¹
        ((rrRun F G L R eps u₀ (totalStages L R eps + 1) ω).1 -
          L⁻¹ • meanOp F (rrRun F G L R eps u₀ (totalStages L R eps + 1) ω).1) := by
  unfold rrOutputY rrX rrB; rfl

/-- Certified selection `g ∈ G(y)` of the restarted regularization baseline. -/
noncomputable def rrOutputG (ω : RRSample n L R eps) : EuclideanSpace ℝ (Fin d) :=
  let S := totalStages L R eps
  let lam := stageLam R eps S
  let x := rrX F G L R eps u₀ (S + 1) ω
  let b := rrB F G L R eps u₀ S ω.1
  let y := rrOutputY F G L R eps u₀ ω
  L • (x - y) - meanOp F x - lam • y + b

theorem rrOutputG_def (ω : RRSample n L R eps) :
    rrOutputG F G L R eps u₀ ω =
      L • ((rrRun F G L R eps u₀ (totalStages L R eps + 1) ω).1 - rrOutputY F G L R eps u₀ ω) -
        meanOp F (rrRun F G L R eps u₀ (totalStages L R eps + 1) ω).1 -
        stageLam R eps (totalStages L R eps) • rrOutputY F G L R eps u₀ ω +
        (rrRun F G L R eps u₀ (totalStages L R eps) ω.1).2 := by
  unfold rrOutputG rrX rrB; rfl

end RRDefs

private noncomputable def rrCompCostRun (n : ℕ) (L R eps : ℝ) :
    ∀ t : ℕ, RRHist n L R eps t → ℝ
  | 0, _ => 0
  | t + 1, (ω, samp) => rrCompCostRun n L R eps t ω + vrCompCost n L (stageLam R eps t) samp

/-- Total component oracle cost of the restarted regularization baseline including final
correction. -/
noncomputable def rrCompCost (n : ℕ) (L R eps : ℝ) (ω : RRSample n L R eps) : ℝ :=
  rrCompCostRun n L R eps (totalStages L R eps + 1) ω + 2 * (n : ℝ)

/-- Total resolvent oracle cost of the restarted regularization baseline including final
correction. -/
noncomputable def rrResCost (n : ℕ) (L R eps : ℝ) : ℝ :=
  (∑ s ∈ Finset.range (totalStages L R eps + 1), vrResCost n L (stageLam R eps s)) + 1

private theorem integral_rrCompCostRun (n : ℕ) (L R eps : ℝ) :
    ∀ t : ℕ,
      ∫ ω, rrCompCostRun n L R eps t ω ∂rrHistMeasure n L R eps t =
        ∑ s ∈ Finset.range t,
          ∫ samp, vrCompCost n L (stageLam R eps s) samp ∂vrMeasure n L (stageLam R eps s)
  | 0 => by rw [integral_rrHistMeasure_zero]; simp [rrCompCostRun]
  | t + 1 => by
    have := isProbabilityMeasure_rrHistMeasure n L R eps t
    have := isProbabilityMeasure_vrMeasure n L (stageLam R eps t)
    rw [integral_rrHistMeasure_succ t]
    have hinner : ∀ ω : RRHist n L R eps t,
        ∫ samp, rrCompCostRun n L R eps (t + 1) (ω, samp) ∂vrMeasure n L (stageLam R eps t) =
          rrCompCostRun n L R eps t ω +
            ∫ samp, vrCompCost n L (stageLam R eps t) samp ∂vrMeasure n L (stageLam R eps t) := by
      intro ω
      change ∫ samp, (rrCompCostRun n L R eps t ω + vrCompCost n L (stageLam R eps t) samp)
          ∂vrMeasure n L (stageLam R eps t) = _
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    simp_rw [hinner]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_rrCompCostRun n L R eps t, Finset.sum_range_succ]

section RRAnalysis

variable {n d : ℕ} {L R eps : ℝ}
variable {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
variable {u₀ : EuclideanSpace ℝ (Fin d)}

private theorem rr_delta_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) (s : ℕ) :
    rmsNorm (rrHistMeasure n L R eps (s + 1))
        (fun ω ↦ rrX F G L R eps u₀ (s + 1) ω - rrRoot F G L R eps u₀ s ω.1) ≤
      rmsNorm (rrHistMeasure n L R eps s)
        (fun ω ↦ rrX F G L R eps u₀ s ω - rrRoot F G L R eps u₀ s ω) / 4 := by
  have hlam : 0 < stageLam R eps s := stageLam_pos h.hR heps s
  have := isProbabilityMeasure_rrHistMeasure n L R eps s
  apply rmsNorm_le_of_integral_sq_le (div_nonneg (rmsNorm_nonneg _ _) (by norm_num))
  rw [integral_rrHistMeasure_succ s]
  have hinner : ∀ ω' : RRHist n L R eps s,
      ∫ samp, ‖rrX F G L R eps u₀ (s + 1) (ω', samp) - rrRoot F G L R eps u₀ s ω'‖ ^ 2
          ∂vrMeasure n L (stageLam R eps s) ≤
        (1 / 16 : ℝ) * ‖rrX F G L R eps u₀ s ω' - rrRoot F G L R eps u₀ s ω'‖ ^ 2 := fun ω' ↦
    vrContract_contraction h.hn h.hL hlam h.hF_mono h.hG_max h.hF_msl
      (rrB F G L R eps u₀ s ω') (rrX F G L R eps u₀ s ω')
  have hmono := integral_mono (μ := rrHistMeasure n L R eps s)
    Integrable.of_finite Integrable.of_finite hinner
  rw [integral_const_mul, ← rmsNorm_sq] at hmono
  linarith

private theorem rrB_succ_of_lt {s : ℕ} (hs : s < totalStages L R eps)
    (ω : RRHist n L R eps (s + 1)) :
    rrB F G L R eps u₀ (s + 1) ω =
      rrB F G L R eps u₀ s ω.1 + stageLam R eps s • rrX F G L R eps u₀ (s + 1) ω := by
  rcases ω with ⟨ω', samp⟩
  change (if s < totalStages L R eps then
      rrB F G L R eps u₀ s ω' + stageLam R eps s • rrX F G L R eps u₀ (s + 1) (ω', samp)
    else rrB F G L R eps u₀ s ω') = _
  simp [hs]

private theorem rr_D_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    ∀ {s : ℕ}, s ≤ totalStages L R eps →
      rmsNorm (rrHistMeasure n L R eps s)
          (fun ω ↦ rrX F G L R eps u₀ s ω - rrRoot F G L R eps u₀ s ω) ≤ R * (4 : ℝ)⁻¹ ^ s
  | 0, _ => by
    have hmu : 0 < muParam R eps := muParam_pos h.hR heps
    rcases h.hexists_zero with ⟨uStar, huStar_mem, huStar_dist⟩
    let ω₀ : RRHist n L R eps 0 := PUnit.unit
    have hpt : ‖rrX F G L R eps u₀ 0 ω₀ - rrRoot F G L R eps u₀ 0 ω₀‖ ≤ R := by
      have hz0 : rrRoot F G L R eps u₀ 0 ω₀ =
          resolvent (opAdd (ofFun (meanOp F)) G) (muParam R eps)⁻¹ u₀ := by
        change shiftedZero (meanOp F) G (stageLam R eps 0) (muParam R eps • u₀) 0 = _
        rw [stageLam_zero, shiftedZero_init_eq (meanOp F) G hmu.ne' u₀]
      change ‖u₀ - rrRoot F G L R eps u₀ 0 ω₀‖ ≤ R
      rw [hz0]
      exact (norm_sub_resolvent_le_of_mem_zeroSet (isMaximalMonotone_opAdd_meanOp h)
        (inv_pos.2 hmu) huStar_mem u₀).trans huStar_dist
    simp only [pow_zero, mul_one]
    apply rmsNorm_le_of_integral_sq_le h.hR.le
    rw [integral_rrHistMeasure_zero]; exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  | s + 1, hs => by
    have hs_lt : s < totalStages L R eps := Nat.lt_of_succ_le hs
    have ih := rr_D_le h heps hs_lt.le
    have hlam : 0 < stageLam R eps s := stageLam_pos h.hR heps s
    have hF_cont : Continuous (meanOp F) := continuous_meanOp h.hn h.hL.le h.hF_msl
    have := isProbabilityMeasure_rrHistMeasure n L R eps (s + 1)
    have hpt : ∀ ω : RRHist n L R eps (s + 1),
        ‖rrX F G L R eps u₀ (s + 1) ω - rrRoot F G L R eps u₀ (s + 1) ω‖ ≤
          ‖rrX F G L R eps u₀ (s + 1) ω - rrRoot F G L R eps u₀ s ω.1‖ := fun ω ↦ by
      have hH_max := isMaximalMonotone_shiftedOp h.hF_mono hF_cont h.hG_max hlam.le
        (rrB F G L R eps u₀ s ω.1) 0
      have hz_mem : rrRoot F G L R eps u₀ s ω.1 ∈
          zeroSet (shiftedOp (meanOp F) G (stageLam R eps s) (rrB F G L R eps u₀ s ω.1) 0) :=
        shiftedZero_mem_zeroSet h.hF_mono hF_cont h.hG_max hlam _ _
      have hz_next : rrRoot F G L R eps u₀ (s + 1) ω =
          resolvent (shiftedOp (meanOp F) G (stageLam R eps s) (rrB F G L R eps u₀ s ω.1) 0)
            (stageLam R eps s)⁻¹ (rrX F G L R eps u₀ (s + 1) ω) := by
        change shiftedZero (meanOp F) G (stageLam R eps (s + 1))
            (rrB F G L R eps u₀ (s + 1) ω) 0 = _
        rw [stageLam_succ, rrB_succ_of_lt hs_lt ω]
        exact shiftedZero_doubling h.hF_mono hF_cont h.hG_max hlam _ _ _
      rw [hz_next]
      exact norm_sub_resolvent_le_of_mem_zeroSet hH_max (inv_pos.2 hlam) hz_mem _
    have hstep := (rmsNorm_mono (μ := rrHistMeasure n L R eps (s + 1))
      Integrable.of_finite Integrable.of_finite hpt).trans (rr_delta_le h heps s)
    have hpow : R * (4 : ℝ)⁻¹ ^ (s + 1) = R * (4 : ℝ)⁻¹ ^ s / 4 := by rw [pow_succ]; ring
    linarith

private theorem rr_step_diff_le (h : MainAssumption L R F G u₀) (heps : 0 < eps)
    {s : ℕ} (hs : s ≤ totalStages L R eps) :
    rmsNorm (rrHistMeasure n L R eps (s + 1))
        (fun ω ↦ rrX F G L R eps u₀ (s + 1) ω - rrX F G L R eps u₀ s ω.1) ≤
      (5 / 4 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by
  have := isProbabilityMeasure_rrHistMeasure n L R eps (s + 1)
  have hrew : (fun ω : RRHist n L R eps (s + 1) ↦
      rrX F G L R eps u₀ (s + 1) ω - rrX F G L R eps u₀ s ω.1) =
      fun ω ↦ (rrX F G L R eps u₀ (s + 1) ω - rrRoot F G L R eps u₀ s ω.1) -
        (rrX F G L R eps u₀ s ω.1 - rrRoot F G L R eps u₀ s ω.1) := funext fun ω ↦ by abel
  rw [hrew]
  have htri := rmsNorm_sub_le_of_finite (rrHistMeasure n L R eps (s + 1))
    (fun ω ↦ rrX F G L R eps u₀ (s + 1) ω - rrRoot F G L R eps u₀ s ω.1)
    (fun ω ↦ rrX F G L R eps u₀ s ω.1 - rrRoot F G L R eps u₀ s ω.1)
  have hproj : rmsNorm (rrHistMeasure n L R eps (s + 1))
      (fun ω ↦ rrX F G L R eps u₀ s ω.1 - rrRoot F G L R eps u₀ s ω.1) =
      rmsNorm (rrHistMeasure n L R eps s)
        (fun ω ↦ rrX F G L R eps u₀ s ω - rrRoot F G L R eps u₀ s ω) := by
    have h1 : (fun ω : RRHist n L R eps (s + 1) ↦
        rrX F G L R eps u₀ s ω.1 - rrRoot F G L R eps u₀ s ω.1) =
        fun ω ↦ rrX F G L R eps u₀ s (rrProj (Nat.le_succ s) ω) -
          rrRoot F G L R eps u₀ s (rrProj (Nat.le_succ s) ω) :=
      funext fun ω ↦ by rw [rrProj_le_succ]
    rw [h1]
    exact rmsNorm_rrProj (Nat.le_succ s)
      (fun ω ↦ rrX F G L R eps u₀ s ω - rrRoot F G L R eps u₀ s ω)
  linarith [rr_delta_le h heps s, rr_D_le h heps hs]

private theorem rr_tail_displacement_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    ∀ {s : ℕ} (hs : s ≤ totalStages L R eps + 1),
      rmsNorm (rrMeasure n L R eps)
          (fun ω ↦ rrX F G L R eps u₀ (totalStages L R eps + 1) ω -
            rrX F G L R eps u₀ s (rrProj hs ω)) ≤ (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by
  set S := totalStages L R eps
  suffices haux : ∀ k : ℕ, ∀ {s : ℕ} (hs : s ≤ S + 1), S + 1 - s = k →
      rmsNorm (rrMeasure n L R eps)
          (fun ω ↦ rrX F G L R eps u₀ (S + 1) ω - rrX F G L R eps u₀ s (rrProj hs ω)) ≤
        (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ s from fun {s} hs ↦ haux (S + 1 - s) hs rfl
  intro k
  induction k with
  | zero =>
    intro s hs hk; have hseq : s = S + 1 := by omega
    subst hseq
    have hzero : (fun ω : RRSample n L R eps ↦
        rrX F G L R eps u₀ (S + 1) ω - rrX F G L R eps u₀ (S + 1) (rrProj hs ω)) =
        fun _ ↦ 0 := funext fun ω ↦ by rw [rrProj_refl, sub_self]
    rw [hzero, rmsNorm_zero]; have := h.hR; positivity
  | succ k ih =>
    intro s hs hk
    have hs_le : s ≤ S := by omega
    have hs1 : s + 1 ≤ S + 1 := Nat.succ_le_succ hs_le
    have := isProbabilityMeasure_rrMeasure n L R eps
    have hsplit : (fun ω : RRSample n L R eps ↦
        rrX F G L R eps u₀ (S + 1) ω - rrX F G L R eps u₀ s (rrProj hs ω)) =
        fun ω ↦ (rrX F G L R eps u₀ (S + 1) ω - rrX F G L R eps u₀ (s + 1) (rrProj hs1 ω)) +
          (rrX F G L R eps u₀ (s + 1) (rrProj hs1 ω) -
            rrX F G L R eps u₀ s (rrProj hs1 ω).1) := funext fun ω ↦ by
      have hproj_eq : (rrProj hs1 ω).1 = rrProj hs ω := by
        rw [← rrProj_le_succ (rrProj hs1 ω), rrProj_trans]
      rw [hproj_eq]; abel
    rw [hsplit]
    have htri := rmsNorm_add_le_of_finite (rrMeasure n L R eps)
      (fun ω ↦ rrX F G L R eps u₀ (S + 1) ω - rrX F G L R eps u₀ (s + 1) (rrProj hs1 ω))
      (fun ω ↦ rrX F G L R eps u₀ (s + 1) (rrProj hs1 ω) -
        rrX F G L R eps u₀ s (rrProj hs1 ω).1)
    have h2 : rmsNorm (rrMeasure n L R eps)
        (fun ω ↦ rrX F G L R eps u₀ (s + 1) (rrProj hs1 ω) -
          rrX F G L R eps u₀ s (rrProj hs1 ω).1) ≤ (5 / 4 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by
      rw [rrMeasure_def, rmsNorm_rrProj hs1
        (fun η ↦ rrX F G L R eps u₀ (s + 1) η - rrX F G L R eps u₀ s η.1)]
      exact rr_step_diff_le h heps hs_le
    have hsum : (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ (s + 1) + (5 / 4 : ℝ) * R * (4 : ℝ)⁻¹ ^ s =
        (5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ s := by rw [pow_succ]; ring
    linarith [ih hs1 (by omega)]

private theorem rrB_eq_sum :
    ∀ {t : ℕ}, t ≤ totalStages L R eps → ∀ ω : RRHist n L R eps t,
      rrB F G L R eps u₀ t ω =
        muParam R eps • u₀ +
          ∑ j : Fin t, stageLam R eps j.1 • rrX F G L R eps u₀ (j.1 + 1) (rrProj j.2 ω)
  | 0, _, ω => by change muParam R eps • u₀ = _; simp
  | t + 1, ht, ω => by
    have ht_lt : t < totalStages L R eps := Nat.lt_of_succ_le ht
    rw [rrB_succ_of_lt ht_lt ω, rrB_eq_sum ht_lt.le ω.1, Fin.sum_univ_castSucc, add_assoc]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change stageLam R eps j.1 • rrX F G L R eps u₀ (j.1 + 1) (rrProj j.2 ω.1) =
        stageLam R eps j.1 • rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω)
      rw [rrProj_succ j.2 ω]
    · simp only [Fin.val_last]; rw [rrProj_refl]

private theorem rr_accumulated_regularizer_le (h : MainAssumption L R F G u₀) (heps : 0 < eps) :
    let S := totalStages L R eps
    rmsNorm (rrMeasure n L R eps)
        (fun ω ↦ stageLam R eps S • rrX F G L R eps u₀ (S + 1) ω -
          rrB F G L R eps u₀ S ω.1) ≤ (5 / 2 : ℝ) * muParam R eps * R := by
  dsimp only
  set S := totalStages L R eps
  have hmu : 0 < muParam R eps := muParam_pos h.hR heps
  have := isProbabilityMeasure_rrMeasure n L R eps
  have hid : (fun ω : RRSample n L R eps ↦
      stageLam R eps S • rrX F G L R eps u₀ (S + 1) ω - rrB F G L R eps u₀ S ω.1) =
      fun ω ↦ muParam R eps • (rrX F G L R eps u₀ (S + 1) ω - u₀) +
        ∑ j : Fin S, stageLam R eps j.1 •
          (rrX F G L R eps u₀ (S + 1) ω -
            rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω)) := by
    funext ω
    have hlamS : stageLam R eps S • rrX F G L R eps u₀ (S + 1) ω =
        (muParam R eps + ∑ j : Fin S, stageLam R eps j.1) • rrX F G L R eps u₀ (S + 1) ω :=
      congrArg (· • rrX F G L R eps u₀ (S + 1) ω) (stageLam_eq_sum R eps S)
    rw [hlamS, add_smul, Finset.sum_smul,
      rrB_eq_sum (F := F) (G := G) (L := L) (u₀ := u₀) (le_refl S) ω.1]
    have hsum_eq :
        ∑ j : Fin S, stageLam R eps j.1 • rrX F G L R eps u₀ (j.1 + 1) (rrProj j.2 ω.1) =
        ∑ j : Fin S, stageLam R eps j.1 •
          rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [rrProj_succ j.2 ω]
    rw [hsum_eq]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [hid]
  have htri := rmsNorm_add_le_of_finite (rrMeasure n L R eps)
    (fun ω ↦ muParam R eps • (rrX F G L R eps u₀ (S + 1) ω - u₀))
    (fun ω ↦ ∑ j : Fin S, stageLam R eps j.1 •
      (rrX F G L R eps u₀ (S + 1) ω -
        rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω)))
  have hterm0 : rmsNorm (rrMeasure n L R eps)
      (fun ω ↦ muParam R eps • (rrX F G L R eps u₀ (S + 1) ω - u₀)) ≤
      (5 / 3 : ℝ) * muParam R eps * R := by
    rw [rmsNorm_smul, abs_of_pos hmu]
    have h0 := rr_tail_displacement_le h heps (Nat.zero_le (S + 1))
    have heq0 : (fun ω : RRSample n L R eps ↦ rrX F G L R eps u₀ (S + 1) ω - u₀) =
        fun ω ↦ rrX F G L R eps u₀ (S + 1) ω -
          rrX F G L R eps u₀ 0 (rrProj (Nat.zero_le (S + 1)) ω) := funext fun _ ↦ rfl
    rw [heq0]; simp only [pow_zero, mul_one] at h0
    linarith [mul_le_mul_of_nonneg_left h0 hmu.le]
  have hsum_le : rmsNorm (rrMeasure n L R eps)
      (fun ω ↦ ∑ j : Fin S, stageLam R eps j.1 •
        (rrX F G L R eps u₀ (S + 1) ω -
          rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω))) ≤
      (5 / 6 : ℝ) * muParam R eps * R := by
    have hms := rmsNorm_sum_le_of_finite (rrMeasure n L R eps) (Finset.univ : Finset (Fin S))
      (fun j ω ↦ stageLam R eps j.1 •
        (rrX F G L R eps u₀ (S + 1) ω -
          rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω)))
    have hpt : ∀ j : Fin S,
        rmsNorm (rrMeasure n L R eps)
            (fun ω ↦ stageLam R eps j.1 •
              (rrX F G L R eps u₀ (S + 1) ω -
                rrX F G L R eps u₀ (j.1 + 1) (rrProj (Nat.le_succ_of_le j.2) ω))) ≤
          ((5 / 12 : ℝ) * muParam R eps * R) * (2 : ℝ)⁻¹ ^ j.1 := by
      intro j
      have hlam_j : 0 < stageLam R eps j.1 := stageLam_pos h.hR heps j.1
      rw [rmsNorm_smul, abs_of_pos hlam_j]
      have hmul := mul_le_mul_of_nonneg_left
        (rr_tail_displacement_le h heps (s := j.1 + 1) (Nat.le_succ_of_le j.2)) hlam_j.le
      have hsimp : stageLam R eps j.1 * ((5 / 3 : ℝ) * R * (4 : ℝ)⁻¹ ^ (j.1 + 1)) =
          ((5 / 12 : ℝ) * muParam R eps * R) * (2 : ℝ)⁻¹ ^ j.1 := by
        rw [stageLam_def, pow_succ]
        have hpow : (2 : ℝ) ^ j.1 * (4 : ℝ)⁻¹ ^ j.1 = (2 : ℝ)⁻¹ ^ j.1 := by
          rw [← mul_pow]; congr 1; norm_num
        calc muParam R eps * (2 : ℝ) ^ j.1 * ((5 / 3 : ℝ) * R * ((4 : ℝ)⁻¹ ^ j.1 * (4 : ℝ)⁻¹))
            = ((5 / 12 : ℝ) * muParam R eps * R) * ((2 : ℝ) ^ j.1 * (4 : ℝ)⁻¹ ^ j.1) := by ring
          _ = ((5 / 12 : ℝ) * muParam R eps * R) * (2 : ℝ)⁻¹ ^ j.1 := by rw [hpow]
      linarith
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) fun j _ ↦ hpt j
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ)⁻¹ ^ j) S] at hsum1
    have hsum2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le S)
      (by have := h.hR; positivity : 0 ≤ (5 / 12 : ℝ) * muParam R eps * R)
    linarith
  linarith

end RRAnalysis

private theorem totalStages_succ_le_log {L R eps : ℝ}
    (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    ((totalStages L R eps + 1 : ℕ) : ℝ) ≤ 10 * Real.log (2 + L * R / eps) := by
  have hα : 0 < L * R / eps := by positivity
  have hlog2_le : Real.log 2 ≤ Real.log (2 + L * R / eps) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log (2 + L * R / eps) := half_le_log_two.trans hlog2_le
  have hLmu : L / muParam R eps = 4 * (L * R / eps) := by
    rw [muParam_def]; field_simp [hR.ne', heps.ne']
  by_cases h4α : 4 * (L * R / eps) ≤ 1
  · have hlog : Real.logb 2 (L / muParam R eps) ≤ 0 := by
      rw [hLmu, Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) h4α)
        (Real.log_nonneg (by norm_num))
    have hS0 : totalStages L R eps = 0 := by rw [totalStages_def]; exact Nat.ceil_eq_zero.2 hlog
    rw [hS0]; norm_num; linarith
  · push Not at h4α
    have hlog_nn : 0 ≤ Real.logb 2 (L / muParam R eps) := by
      rw [hLmu, Real.logb]
      exact div_nonneg (Real.log_nonneg h4α.le) (Real.log_nonneg (by norm_num))
    have hS_lt : (totalStages L R eps : ℝ) < Real.logb 2 (L / muParam R eps) + 1 := by
      rw [totalStages_def]; exact Nat.ceil_lt_add_one hlog_nn
    have hlog4α_le : Real.log (4 * (L * R / eps)) ≤ 3 * Real.log (2 + L * R / eps) := by
      have h1 : Real.log (4 * (L * R / eps)) ≤ Real.log (4 * (2 + L * R / eps)) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (4 * (2 + L * R / eps)) = Real.log 4 + Real.log (2 + L * R / eps) :=
        Real.log_mul (by norm_num) (by positivity)
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hlogb_le : Real.logb 2 (L / muParam R eps) ≤ 6 * Real.log (2 + L * R / eps) := by
      rw [hLmu, Real.logb]
      calc Real.log (4 * (L * R / eps)) / Real.log 2
          ≤ (3 * Real.log (2 + L * R / eps)) / Real.log 2 :=
            div_le_div_of_nonneg_right hlog4α_le (Real.log_nonneg (by norm_num))
        _ ≤ (3 * Real.log (2 + L * R / eps)) / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) half_le_log_two
        _ = 6 * Real.log (2 + L * R / eps) := by ring
    push_cast; linarith

private theorem n_mul_log_split {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    (n : ℝ) * Real.log (2 + α) ≤
      (n : ℝ) * Real.log (2 + (n : ℝ)) + Real.sqrt (n : ℝ) * α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
  by_cases hle : α ≤ (n : ℝ)
  · have hlog : Real.log (2 + α) ≤ Real.log (2 + (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * α := by positivity
    linarith
  · push Not at hle
    have hprod : 2 + α ≤ (2 + (n : ℝ)) * (α / (n : ℝ)) := by
      have h1 : (2 + (n : ℝ)) * (α / (n : ℝ)) = 2 * (α / (n : ℝ)) + α := by
        field_simp [hn_pos.ne']
      have h2 : 1 ≤ α / (n : ℝ) := (one_le_div hn_pos).2 hle.le
      linarith
    have hlog : Real.log (2 + α) ≤ Real.log (2 + (n : ℝ)) + Real.log (α / (n : ℝ)) := by
      calc Real.log (2 + α)
          ≤ Real.log ((2 + (n : ℝ)) * (α / (n : ℝ))) :=
            Real.log_le_log (by positivity) hprod
        _ = Real.log (2 + (n : ℝ)) + Real.log (α / (n : ℝ)) :=
            Real.log_mul (by positivity) (by positivity)
    have hlog_div : Real.log (α / (n : ℝ)) ≤ α / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < α / (n : ℝ))]
    have hlog2 : Real.log (2 + α) ≤ Real.log (2 + (n : ℝ)) + α / (n : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog2 hn_pos.le
    have hcancel : (n : ℝ) * (Real.log (2 + (n : ℝ)) + α / (n : ℝ)) =
        (n : ℝ) * Real.log (2 + (n : ℝ)) + α := by field_simp [hn_pos.ne']
    have hα_le : α ≤ Real.sqrt (n : ℝ) * α := by nlinarith
    linarith

/-- Restarted regularization baseline upper bound: running `vrContract` at every stage achieves
tolerance `ε` with expected component and resolvent oracle costs
`O(n log(2 + L R / ε) + √n L R / ε) ⊆ O(n log(2 + n) + √n L R / ε)`. -/
theorem restarted_regularization_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ} {L R eps : ℝ}
        {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
        {u₀ : EuclideanSpace ℝ (Fin d)},
        MainAssumption L R F G u₀ → 0 < eps →
          (∀ ω, rrOutputG F G L R eps u₀ ω ∈ G (rrOutputY F G L R eps u₀ ω)) ∧
          rmsNorm (rrMeasure n L R eps)
            (fun ω ↦ meanOp F (rrOutputY F G L R eps u₀ ω) +
              rrOutputG F G L R eps u₀ ω) ≤ eps ∧
          ∫ ω, rrCompCost n L R eps ω ∂rrMeasure n L R eps ≤
            C * ((n : ℝ) * Real.log (2 + L * R / eps) +
              Real.sqrt (n : ℝ) * L * R / eps) ∧
          ∫ ω, rrCompCost n L R eps ω ∂rrMeasure n L R eps ≤
            C * ((n : ℝ) * Real.log (2 + (n : ℝ)) +
              Real.sqrt (n : ℝ) * L * R / eps) ∧
          rrResCost n L R eps ≤
            C * ((n : ℝ) * Real.log (2 + (n : ℝ)) +
              Real.sqrt (n : ℝ) * L * R / eps) := by
  refine ⟨25000, by norm_num, ?_⟩
  intro n d L R eps F G u₀ h heps
  set S := totalStages L R eps
  set lam := stageLam R eps S
  have := isProbabilityMeasure_rrMeasure n L R eps
  have hL_le : L ≤ lam := le_stageLam_totalStages h.hL h.hR heps
  have hlam_pos : 0 < lam := stageLam_pos h.hR heps S
  have hmu_pos : 0 < muParam R eps := muParam_pos h.hR heps
  have hmem : ∀ ω, rrOutputG F G L R eps u₀ ω ∈ G (rrOutputY F G L R eps u₀ ω) := fun ω ↦ by
    rw [rrOutputG_def, rrOutputY_def]
    exact finalCorrection_mem h.hG_max h.hL hlam_pos.le _ _
  have hres_le : rmsNorm (rrMeasure n L R eps)
      (fun ω ↦ meanOp F (rrOutputY F G L R eps u₀ ω) + rrOutputG F G L R eps u₀ ω) ≤ eps := by
    have hbase := finalCorrection_rmsNorm_le (rrMeasure n L R eps) h hL_le
      (fun ω ↦ rrX F G L R eps u₀ (S + 1) ω) (fun ω ↦ rrB F G L R eps u₀ S ω.1)
      (fun _ ↦ 0) (rrOutputY F G L R eps u₀) (rrOutputG F G L R eps u₀)
      (fun ω ↦ rrOutputY_def F G L R eps u₀ ω) (fun ω ↦ rrOutputG_def F G L R eps u₀ ω)
    rw [rmsNorm_zero, mul_zero, add_zero] at hbase
    have hδ_le : rmsNorm (rrMeasure n L R eps)
        (fun ω ↦ rrX F G L R eps u₀ (S + 1) ω -
          shiftedZero (meanOp F) G lam (rrB F G L R eps u₀ S ω.1) 0) ≤
        (R * (4 : ℝ)⁻¹ ^ S) / 4 := by
      have hz : (fun ω : RRSample n L R eps ↦
          rrX F G L R eps u₀ (S + 1) ω -
            shiftedZero (meanOp F) G lam (rrB F G L R eps u₀ S ω.1) 0) =
          fun ω ↦ rrX F G L R eps u₀ (S + 1) ω - rrRoot F G L R eps u₀ S ω.1 := rfl
      rw [hz, rrMeasure_def]
      linarith [rr_delta_le h heps S, rr_D_le h heps (le_refl S)]
    have hlamδ : lam * rmsNorm (rrMeasure n L R eps)
        (fun ω ↦ rrX F G L R eps u₀ (S + 1) ω -
          shiftedZero (meanOp F) G lam (rrB F G L R eps u₀ S ω.1) 0) ≤
        (1 / 4 : ℝ) * muParam R eps * R := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le hlam_pos.le
      have hpow := stageLam_mul_inv_four_pow_le h.hR heps S
      linarith
    have hreg : rmsNorm (rrMeasure n L R eps)
        (fun ω ↦ lam • rrX F G L R eps u₀ (S + 1) ω - rrB F G L R eps u₀ S ω.1) ≤
        (5 / 2 : ℝ) * muParam R eps * R := rr_accumulated_regularizer_le h heps
    have hmuR : muParam R eps * R = eps / 4 := by rw [muParam_def]; field_simp [h.hR.ne']
    have hcomb : rmsNorm (rrMeasure n L R eps)
        (fun ω ↦ meanOp F (rrOutputY F G L R eps u₀ ω) + rrOutputG F G L R eps u₀ ω) ≤
        4 * (muParam R eps * R) := by linarith
    rw [hmuR] at hcomb; linarith
  have hsum_base : ∑ s ∈ Finset.range (S + 1),
      ((n : ℝ) + Real.sqrt (n : ℝ) * L / stageLam R eps s) ≤
      10 * (n : ℝ) * Real.log (2 + L * R / eps) + 8 * (Real.sqrt (n : ℝ) * L * R / eps) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgeom : ∑ s ∈ Finset.range (S + 1), Real.sqrt (n : ℝ) * L / stageLam R eps s =
        (Real.sqrt (n : ℝ) * L / muParam R eps) * ∑ s ∈ Finset.range (S + 1), (2 : ℝ)⁻¹ ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [stageLam_def, inv_pow]; field_simp [hmu_pos.ne']
    have hmu_eq : Real.sqrt (n : ℝ) * L / muParam R eps =
        4 * (Real.sqrt (n : ℝ) * L * R / eps) := by
      rw [muParam_def]; field_simp [h.hR.ne', heps.ne']
    rw [hgeom, hmu_eq]
    have hS_mul := mul_le_mul_of_nonneg_right
      (totalStages_succ_le_log h.hL h.hR heps : ((S + 1 : ℕ) : ℝ) ≤ _) (Nat.cast_nonneg n)
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le (S + 1))
      (by have := h.hL; have := h.hR; positivity : 0 ≤ 4 * (Real.sqrt (n : ℝ) * L * R / eps))
    linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 + L * R / eps) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by
      linarith [div_pos (mul_pos h.hL h.hR) heps]))
  have hterm_nn : 0 ≤ Real.sqrt (n : ℝ) * L * R / eps := by
    have := h.hL; have := h.hR; positivity
  have hcomp_log : ∫ ω, rrCompCost n L R eps ω ∂rrMeasure n L R eps ≤
      10004 * ((n : ℝ) * Real.log (2 + L * R / eps) + Real.sqrt (n : ℝ) * L * R / eps) := by
    have hadd : ∫ ω, rrCompCost n L R eps ω ∂rrMeasure n L R eps =
        (∑ s ∈ Finset.range (S + 1),
          ∫ samp, vrCompCost n L (stageLam R eps s) samp ∂vrMeasure n L (stageLam R eps s)) +
          2 * (n : ℝ) := by
      change ∫ ω, (rrCompCostRun n L R eps (S + 1) ω + 2 * (n : ℝ)) ∂rrMeasure n L R eps = _
      rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, rrMeasure_def, integral_rrCompCostRun n L R eps (S + 1)]
    rw [hadd]
    have hsum1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range (S + 1)) ↦
      vrContract_expected_compCost_le h.hn h.hL (stageLam_pos h.hR heps s)
    rw [← Finset.mul_sum] at hsum1
    have h2n : 2 * (n : ℝ) ≤ 4 * ((n : ℝ) * Real.log (2 + L * R / eps)) := by
      have := mul_le_mul_of_nonneg_left hlog_ge_half (Nat.cast_nonneg n); linarith
    linarith
  have hsplit := n_mul_log_split h.hn (by have := h.hL; have := h.hR; positivity : 0 < L * R / eps)
  rw [show Real.sqrt (n : ℝ) * (L * R / eps) = Real.sqrt (n : ℝ) * L * R / eps by ring] at hsplit
  have hlogn_nn : 0 ≤ (n : ℝ) * Real.log (2 + (n : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hlog_nn : 0 ≤ (n : ℝ) * Real.log (2 + L * R / eps) :=
    mul_nonneg (Nat.cast_nonneg n) (by linarith)
  have hres_cost : rrResCost n L R eps ≤
      25000 * ((n : ℝ) * Real.log (2 + (n : ℝ)) + Real.sqrt (n : ℝ) * L * R / eps) := by
    change (∑ s ∈ Finset.range (S + 1), vrResCost n L (stageLam R eps s)) + 1 ≤ _
    have hsum1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range (S + 1)) ↦
      vrContract_resCost_le h.hn h.hL (stageLam_pos h.hR heps s)
    rw [← Finset.mul_sum] at hsum1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hn
    have h1_le : (1 : ℝ) ≤ 2 * ((n : ℝ) * Real.log (2 + L * R / eps)) := by nlinarith
    linarith
  exact ⟨hmem, hres_le, by linarith, by linarith, hres_cost⟩

end

end Papers.arxiv_2610_05038
