module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.ClosePairEstimators
public import Papers.arxiv_2609_08783.ClosePairGeometry
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ErrorMoments
public import Papers.arxiv_2609_08783.HolderClasses
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.TiltedDePoissonization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Direct Close-Pair Availability, Clipped Average Lower Bound, and Risk Upper Bound

Formalizes the middle ingredients of Appendix B.2 (`prop:raw-close-pair`,
`lem:clipped-average-variance-lower`, `eq:direct-pair-availability`, and the upper bound in
`eq:direct-pair-generic-sharp-rate`) of Dobriban, Mukherjee, Robins, and Wang
(`arXiv:2609.08783v1`):

* `Papers.«arxiv-2609.08783».clipped_average_variance_lower`: clipped i.i.d. bounded average
  retains a `c / m` variance-order lower bound (`lem:clipped-average-variance-lower`).
* `Papers.«arxiv-2609.08783».directPair_availability_bound`: exponential availability bound for
  `directClosePairs` via tilted de-Poissonization (`eq:direct-pair-availability`).
* `Papers.«arxiv-2609.08783».abs_sub_le_sqrt_mul_of_memHolderBall_unitCube`: uniform Lipschitz
  bound on `unitCube d` for functions in `HolderBall s L U` with `s > 1`.
* `Papers.«arxiv-2609.08783».directPair_risk_upper`: uniform MSE upper bound for
  `directPairClippedEst` (`prop:raw-close-pair`, upper bound in
  `eq:direct-pair-generic-sharp-rate`).

## Source correspondence

* `m.tex`, Appendix B.2 (`lem:clipped-average-variance-lower`, `prop:raw-close-pair` upper bound,
  lines 2682--2762).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Clipped i.i.d. average variance lower bound (`lem:clipped-average-variance-lower`) -/

/-- Clipping a bounded i.i.d. sample average to `[vMin, vMax]` when `E[W₁] ∈ (vMin, vMax)` and
`Var(W₁) > 0` preserves a `c / m` variance-order MSE lower bound
(`lem:clipped-average-variance-lower`, `m.tex:2682--2719`). -/
theorem clipped_average_variance_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B vMin vMax : ℝ} (hB_supp : ∀ᵐ w ∂μ, w ∈ Set.Icc (-B) B)
    (hv_mem : ∫ w, w ∂μ ∈ Set.Ioo vMin vMax) (hvar : 0 < Var[id; μ]) :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ∫ w : Fin m → ℝ,
        (clipInterval vMin vMax ((m : ℝ)⁻¹ * ∑ r : Fin m, w r) - ∫ u, u ∂μ) ^ 2
          ∂(Measure.pi fun _ : Fin m => μ) ≥ c / (m : ℝ) := by
  let v : ℝ := ∫ w, w ∂μ
  let σW2 : ℝ := Var[id; μ]
  let Δ : ℝ := min (v - vMin) (vMax - v)
  have hΔ_pos : 0 < Δ := lt_min (sub_pos.mpr hv_mem.1) (sub_pos.mpr hv_mem.2)
  obtain ⟨w₀, hw₀⟩ := hB_supp.exists
  have hB_nn : 0 ≤ B := by linarith [hw₀.1, hw₀.2]
  have hB_pos : 0 < B := by
    by_contra hle
    have hB0 : B = 0 := le_antisymm (not_lt.mp hle) hB_nn
    have hae0 : (id : ℝ → ℝ) =ᵐ[μ] fun _ => 0 := hB_supp.mono fun w hw => by
      simp only [hB0, neg_zero, Set.mem_Icc] at hw; exact le_antisymm hw.2 hw.1
    rw [variance_congr hae0, variance_eq_integral aemeasurable_const] at hvar
    simp at hvar
  have hv_bd : |v| ≤ B := by
    have h_int : Integrable (fun w : ℝ => w) μ :=
      Integrable.of_mem_Icc (-B) B aemeasurable_id hB_supp
    have h1 := abs_integral_le_integral_abs (f := fun w : ℝ => w) (μ := μ)
    have h2 : ∫ w, |w| ∂μ ≤ ∫ _ : ℝ, B ∂μ :=
      integral_mono_ae h_int.abs (integrable_const B)
        (hB_supp.mono fun w hw => abs_le.mpr ⟨hw.1, hw.2⟩)
    rw [integral_const, probReal_univ, one_smul] at h2
    exact h1.trans h2
  let K_sg : ℝ≥0 := (‖B - (-B)‖₊ / 2) ^ 2
  have hK_eq : (K_sg : ℝ) = B ^ 2 := by
    simp only [K_sg, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]; ring
  have hK_pos : 0 < (K_sg : ℝ) := by rw [hK_eq]; positivity
  let α : ℝ := Δ ^ 2 / (2 * (K_sg : ℝ))
  have hα_pos : 0 < α := by positivity
  let M₀ : ℕ := max 1 (Nat.ceil (64 * B ^ 2 / (α ^ 2 * σW2)))
  refine ⟨σW2 / 2, half_pos hvar, M₀, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ceil : 64 * B ^ 2 / (α ^ 2 * σW2) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  let P_m : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => μ
  have : IsProbabilityMeasure P_m := by dsimp [P_m]; infer_instance
  let Wbar : (Fin m → ℝ) → ℝ := fun w => (m : ℝ)⁻¹ * ∑ r : Fin m, w r
  let good : Set (Fin m → ℝ) := {w | |Wbar w - v| ≤ Δ}
  have hWbar_meas : Measurable Wbar := measurable_const.mul
    (Finset.measurable_sum Finset.univ fun r _ => measurable_pi_apply r)
  have hgood_meas : MeasurableSet good :=
    measurableSet_le (continuous_abs.measurable.comp (hWbar_meas.sub measurable_const))
      measurable_const
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_id B
      (hB_supp.mono fun w hw => by simpa [Real.norm_eq_abs] using abs_le.mpr hw)
  have hcoord_supp : ∀ r : Fin m, ∀ᵐ w ∂P_m, w r ∈ Set.Icc (-B) B := fun r =>
    (measurePreserving_eval (fun _ : Fin m => μ) r).quasiMeasurePreserving.ae hB_supp
  have hWbar_supp : ∀ᵐ w ∂P_m, Wbar w ∈ Set.Icc (-B) B := by
    filter_upwards [ae_all_iff.mpr hcoord_supp] with w hw
    have hsum_abs : |∑ r : Fin m, w r| ≤ (m : ℝ) * B := by
      calc |∑ r : Fin m, w r| ≤ ∑ r : Fin m, |w r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin m, B := Finset.sum_le_sum fun r _ => abs_le.mpr (hw r)
        _ = (m : ℝ) * B := by simp
    have hW_abs : |Wbar w| ≤ B := by
      dsimp [Wbar]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      calc (m : ℝ)⁻¹ * |∑ r : Fin m, w r| ≤ (m : ℝ)⁻¹ * ((m : ℝ) * B) := by gcongr
        _ = B := inv_mul_cancel_left₀ hm_pos.ne' B
    exact abs_le.mp hW_abs
  have hWbar_mem : MemLp Wbar 2 P_m := MemLp.of_bound hWbar_meas.aestronglyMeasurable B
    (hWbar_supp.mono fun w hw => by simpa [Real.norm_eq_abs] using abs_le.mpr hw)
  have hcoord_mem : ∀ r : Fin m, MemLp (fun w : Fin m → ℝ => w r) 2 P_m := fun r =>
    hid_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) r)
  have hWbar_int : P_m[Wbar] = v := by
    dsimp [Wbar]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ =>
      (hcoord_mem r).integrable one_le_two]
    have hsum_v : ∑ r : Fin m, P_m[fun w : Fin m → ℝ => w r] = (m : ℝ) * v := by
      have hterm : ∀ r : Fin m, P_m[fun w : Fin m → ℝ => w r] = v := fun r => by
        change ∫ w : Fin m → ℝ, (id : ℝ → ℝ) (w r) ∂Measure.pi (fun _ : Fin m => μ) = v
        rw [← integral_map (measurable_pi_apply r).aemeasurable
            (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable,
          (measurePreserving_eval (fun _ : Fin m => μ) r).map_eq]
        rfl
      simp [hterm]
    rw [hsum_v, inv_mul_cancel_left₀ hm_pos.ne']
  have hWbar_var : Var[Wbar; P_m] = σW2 / (m : ℝ) := by
    have hsum_eq : Wbar = fun w => (m : ℝ)⁻¹ * ∑ r : Fin m, (id : ℝ → ℝ) (w r) := by
      ext w; simp [Wbar]
    have hsum_fn : (fun w : Fin m → ℝ => ∑ r : Fin m, (id : ℝ → ℝ) (w r)) =
        ∑ r : Fin m, fun w => (id : ℝ → ℝ) (w r) := by
      ext w; simp
    rw [hsum_eq, variance_const_mul]
    dsimp only [P_m]
    rw [hsum_fn, variance_sum_pi (fun _ : Fin m => hid_mem), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
    rfl
  have hfull_sq : ∫ w, (Wbar w - v) ^ 2 ∂P_m = σW2 / (m : ℝ) := by
    rw [← hWbar_int, ← variance_eq_integral hWbar_mem.aemeasurable, hWbar_var]
  have hclip_meas :
      Measurable (fun w : Fin m → ℝ => (clipInterval vMin vMax (Wbar w) - v) ^ 2) :=
    (((continuous_clipInterval vMin vMax).measurable.comp hWbar_meas).sub_const v).pow_const 2
  have hclip_int : Integrable (fun w : Fin m → ℝ =>
      (clipInterval vMin vMax (Wbar w) - v) ^ 2) P_m := by
    refine (integrable_const ((vMax - vMin) ^ 2)).mono' hclip_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hm_c := clipInterval_mem_Icc (hv_mem.1.le.trans hv_mem.2.le) (Wbar w)
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hm_c.1, hv_mem.2], by linarith [hm_c.2, hv_mem.1]⟩) 2
  have hgood_lb : ∫ w in good, (Wbar w - v) ^ 2 ∂P_m ≤
      ∫ w, (clipInterval vMin vMax (Wbar w) - v) ^ 2 ∂P_m := by
    have hind_le : ∀ w, good.indicator (fun w => (Wbar w - v) ^ 2) w ≤
        (clipInterval vMin vMax (Wbar w) - v) ^ 2 := fun w => by
      by_cases hw : w ∈ good
      · rw [Set.indicator_of_mem hw]
        have hmem : Wbar w ∈ Set.Icc vMin vMax := by
          have hab := abs_le.mp (show |Wbar w - v| ≤ Δ from hw)
          exact ⟨by linarith [hab.1, min_le_left (v - vMin) (vMax - v)],
            by linarith [hab.2, min_le_right (v - vMin) (vMax - v)]⟩
        rw [clipInterval_eq_self hmem]
      · rw [Set.indicator_of_notMem hw]; exact sq_nonneg _
    rw [← integral_indicator hgood_meas]
    exact integral_mono ((hWbar_mem.sub (memLp_const v)).integrable_sq.indicator hgood_meas)
      hclip_int hind_le
  have htail_prob : P_m.real goodᶜ ≤ 2 * Real.exp (-(α * (m : ℝ))) := by
    have hind_pos : iIndepFun (fun (r : Fin m) (w : Fin m → ℝ) => w r - v) P_m :=
      (iIndepFun_pi fun _ => aemeasurable_id).comp (fun _ u => u - v)
        (fun _ => measurable_sub_const _)
    have hind_neg : iIndepFun (fun (r : Fin m) (w : Fin m → ℝ) => v - w r) P_m :=
      (iIndepFun_pi fun _ => aemeasurable_id).comp (fun _ u => v - u)
        (fun _ => measurable_const.sub measurable_id)
    have hsg_pos : ∀ r : Fin m, HasSubgaussianMGF (fun w : Fin m → ℝ => w r - v) K_sg P_m :=
      fun r => by
        have hv_r : P_m[fun w : Fin m → ℝ => w r] = v := by
          change ∫ w : Fin m → ℝ, (id : ℝ → ℝ) (w r) ∂Measure.pi (fun _ : Fin m => μ) = v
          rw [← integral_map (measurable_pi_apply r).aemeasurable
              (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable,
            (measurePreserving_eval (fun _ : Fin m => μ) r).map_eq]
          rfl
        have h := hasSubgaussianMGF_of_mem_Icc (measurable_pi_apply r).aemeasurable
          (hcoord_supp r)
        simpa only [hv_r] using h
    have hsg_neg : ∀ r : Fin m, HasSubgaussianMGF (fun w : Fin m → ℝ => v - w r) K_sg P_m :=
      fun r => by
        have hv_r : P_m[fun w : Fin m → ℝ => -w r] = -v := by
          have heq : (fun w : Fin m → ℝ => -w r) = fun w => -(w r) := rfl
          rw [heq, integral_neg]
          change -(∫ w : Fin m → ℝ, (id : ℝ → ℝ) (w r) ∂Measure.pi (fun _ : Fin m => μ)) = -v
          rw [← integral_map (measurable_pi_apply r).aemeasurable
              (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable,
            (measurePreserving_eval (fun _ : Fin m => μ) r).map_eq]
          rfl
        have hsupp_neg : ∀ᵐ w ∂P_m, -w r ∈ Set.Icc (-B) B :=
          (hcoord_supp r).mono fun w hw => ⟨by linarith [hw.2], by linarith [hw.1]⟩
        have h := hasSubgaussianMGF_of_mem_Icc (measurable_pi_apply r).neg.aemeasurable hsupp_neg
        exact (show (fun w : Fin m → ℝ => v - w r) =
            fun w => -w r - P_m[fun w => -w r] by funext w; rw [hv_r]; ring) ▸ h
    have h_up := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_pos (s := Finset.univ)
      (fun r _ => hsg_pos r) (mul_pos hm_pos hΔ_pos).le
    have h_dn := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg (s := Finset.univ)
      (fun r _ => hsg_neg r) (mul_pos hm_pos hΔ_pos).le
    have hsum_id : ∀ (w : Fin m → ℝ), ∑ r : Fin m, (w r - v) = (m : ℝ) * (Wbar w - v) :=
      fun w => by
        dsimp [Wbar]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
    have hsum_neg : ∀ (w : Fin m → ℝ), ∑ r : Fin m, (v - w r) = (m : ℝ) * (v - Wbar w) :=
      fun w => by
        dsimp [Wbar]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
    have hsub_compl : goodᶜ ⊆ {w | (m : ℝ) * Δ ≤ ∑ r : Fin m, (w r - v)} ∪
        {w | (m : ℝ) * Δ ≤ ∑ r : Fin m, (v - w r)} := fun w hw => by
      change ¬ |Wbar w - v| ≤ Δ at hw
      rw [not_le, lt_abs, neg_sub] at hw
      rcases hw with h | h
      · left; change (m : ℝ) * Δ ≤ ∑ r : Fin m, (w r - v)
        rw [hsum_id]; exact mul_le_mul_of_nonneg_left h.le hm_pos.le
      · right; change (m : ℝ) * Δ ≤ ∑ r : Fin m, (v - w r)
        rw [hsum_neg]; exact mul_le_mul_of_nonneg_left h.le hm_pos.le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast] at h_up h_dn
    have hsum_k : -((m : ℝ) * Δ) ^ 2 / (2 * ((m : ℝ) * (K_sg : ℝ))) = -(α * (m : ℝ)) := by
      dsimp [α]; field_simp [hm_pos.ne', hK_pos.ne']
    rw [hsum_k] at h_up h_dn
    calc P_m.real goodᶜ
        ≤ P_m.real ({w | (m : ℝ) * Δ ≤ ∑ r : Fin m, (w r - v)} ∪
            {w | (m : ℝ) * Δ ≤ ∑ r : Fin m, (v - w r)}) := measureReal_mono hsub_compl
      _ ≤ P_m.real {w | (m : ℝ) * Δ ≤ ∑ r : Fin m, (w r - v)} +
            P_m.real {w | (m : ℝ) * Δ ≤ ∑ r : Fin m, (v - w r)} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(α * (m : ℝ))) := by linarith
  have hbad_le : ∫ w in goodᶜ, (Wbar w - v) ^ 2 ∂P_m ≤ σW2 / (2 * (m : ℝ)) := by
    have hbd : ∀ᵐ w ∂(P_m.restrict goodᶜ), (Wbar w - v) ^ 2 ≤ 4 * B ^ 2 := by
      refine ae_restrict_of_ae (hWbar_supp.mono fun w hw => ?_)
      have hab : |Wbar w - v| ≤ 2 * B := (abs_sub _ _).trans (by linarith [abs_le.mpr hw, hv_bd])
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq (by ring)
    have hexp_inv : Real.exp (-(α * (m : ℝ))) ≤ 4 / (α ^ 2 * (m : ℝ) ^ 2) := by
      have h1 : α * (m : ℝ) / 2 ≤ Real.exp (α * (m : ℝ) / 2) := by
        linarith [Real.add_one_le_exp (α * (m : ℝ) / 2)]
      have h2 : (α * (m : ℝ) / 2) ^ 2 ≤ Real.exp (α * (m : ℝ)) := by
        calc (α * (m : ℝ) / 2) ^ 2 ≤ (Real.exp (α * (m : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp (α * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Real.exp_neg]
      calc (Real.exp (α * (m : ℝ)))⁻¹ ≤ ((α * (m : ℝ) / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) h2
        _ = 4 / (α ^ 2 * (m : ℝ) ^ 2) := by field_simp [hα_pos.ne', hm_pos.ne']; ring
    have hint_bad : Integrable (fun w => (Wbar w - v) ^ 2) (P_m.restrict goodᶜ) :=
      ((hWbar_mem.sub (memLp_const v)).integrable_sq).integrableOn
    calc ∫ w in goodᶜ, (Wbar w - v) ^ 2 ∂P_m
        ≤ ∫ _ in goodᶜ, (4 * B ^ 2) ∂P_m :=
          integral_mono_ae hint_bad (integrable_const _) hbd
      _ = 4 * B ^ 2 * P_m.real goodᶜ := by
          rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
            ← measureReal_def, mul_comm]
      _ ≤ 4 * B ^ 2 * (2 * Real.exp (-(α * (m : ℝ)))) := by gcongr
      _ ≤ 4 * B ^ 2 * (2 * (4 / (α ^ 2 * (m : ℝ) ^ 2))) := by gcongr
      _ = (32 * B ^ 2 / (α ^ 2 * (m : ℝ))) / (m : ℝ) := by
          field_simp [hα_pos.ne', hm_pos.ne']; ring
      _ ≤ (σW2 / 2) / (m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hm_pos.le
          rw [div_le_iff₀ (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left hm_ceil (by positivity : 0 ≤ α ^ 2 * σW2)
          rw [mul_div_cancel₀ _ (by positivity)] at h1
          linarith
      _ = σW2 / (2 * (m : ℝ)) := by ring
  have hsplit : ∫ w in good, (Wbar w - v) ^ 2 ∂P_m + ∫ w in goodᶜ, (Wbar w - v) ^ 2 ∂P_m =
      ∫ w, (Wbar w - v) ^ 2 ∂P_m :=
    integral_add_compl hgood_meas ((hWbar_mem.sub (memLp_const v)).integrable_sq)
  linarith [hgood_lb, hbad_le, hsplit, hfull_sq,
    show σW2 / 2 / (m : ℝ) = σW2 / (m : ℝ) - σW2 / (2 * (m : ℝ)) by ring]

/-! ### 2. Exponential availability bound (`eq:direct-pair-availability`) -/

private noncomputable def dpGridCount (δ : ℝ) : ℕ := ⌊2 / δ⌋₊

private lemma dpGridCount_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 ≤ dpGridCount δ ∧ 1 / δ ≤ (dpGridCount δ : ℝ) ∧ (dpGridCount δ : ℝ) ≤ 2 / δ := by
  have h2 : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have h1 : 1 / δ ≤ 2 / δ - 1 := by
    have : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
    linarith [show 2 / δ = 1 / δ + 1 / δ by ring]
  exact ⟨Nat.le_floor (by exact_mod_cast h2), h1.trans (Nat.sub_one_lt_floor _).le,
    Nat.floor_le (by positivity)⟩

private def dpSubBox (d : ℕ) (δ : ℝ) (α : Fin d → Fin (dpGridCount δ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin d, (α j : ℝ) * (δ / 2) ≤ u j ∧ u j < ((α j : ℝ) + 1) * (δ / 2)}

private lemma measurableSet_dpSubBox (d : ℕ) (δ : ℝ) (α : Fin d → Fin (dpGridCount δ)) :
    MeasurableSet (dpSubBox d δ α) := by
  rw [show dpSubBox d δ α = ⋂ j : Fin d,
      ({u : EuclideanSpace ℝ (Fin d) | (α j : ℝ) * (δ / 2) ≤ u j} ∩
        {u : EuclideanSpace ℝ (Fin d) | u j < ((α j : ℝ) + 1) * (δ / 2)}) by
    ext u; simp [dpSubBox]]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
        measurable_const)

private lemma dpSubBox_subset_unitCube {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (α : Fin d → Fin (dpGridCount δ)) : dpSubBox d δ α ⊆ unitCube d := by
  intro u hu
  rw [mem_unitCube_iff]
  intro j
  have huj := hu j
  have hle : ((α j : ℝ) + 1) ≤ (dpGridCount δ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (α j).isLt
  have htop : (dpGridCount δ : ℝ) * (δ / 2) ≤ 1 := by
    calc (dpGridCount δ : ℝ) * (δ / 2) ≤ (2 / δ) * (δ / 2) :=
          mul_le_mul_of_nonneg_right (dpGridCount_bounds hδ0 hδ1).2.2 (by positivity)
      _ = 1 := by field_simp [hδ0.ne']
  exact ⟨(mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans huj.1,
    huj.2.le.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans htop)⟩

private lemma pairwise_disjoint_dpSubBox (d : ℕ) {δ : ℝ} (_hδ0 : 0 < δ) :
    Pairwise (Function.onFun Disjoint (dpSubBox d δ)) := by
  intro α₁ α₂ hne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro u h1 h2
  apply hne; ext j
  have hj1 := h1 j; have hj2 := h2 j
  by_contra hne_j
  rcases lt_or_gt_of_ne hne_j with hlt | hlt
  · have hle : ((α₁ j : ℕ) : ℝ) + 1 ≤ (α₂ j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ δ / 2)]
  · have hle : ((α₂ j : ℕ) : ℝ) + 1 ≤ (α₁ j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ δ / 2)]

private lemma volume_dpSubBox (d : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (α : Fin d → Fin (dpGridCount δ)) :
    volume (dpSubBox d δ α) = ENNReal.ofReal ((δ / 2) ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun j : Fin d =>
      Set.Ico ((α j : ℝ) * (δ / 2)) (((α j : ℝ) + 1) * (δ / 2))) = dpSubBox d δ α := by
    ext u; simp [dpSubBox]
  rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico,
    show ∀ j : Fin d, ((α j : ℝ) + 1) * (δ / 2) - (α j : ℝ) * (δ / 2) = δ / 2 from
      fun _ => by ring,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ δ / 2)]

private lemma linfNorm_sub_le_of_mem_dpSubBox {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {α : Fin d → Fin (dpGridCount δ)} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ dpSubBox d δ α) (hv : v ∈ dpSubBox d δ α) :
    linfNorm (u - v) ≤ δ := by
  rw [linfNorm_le_iff hδ0.le]
  intro j
  have huj := hu j; have hvj := hv j
  rw [PiLp.sub_apply, abs_le]
  constructor <;> linarith [huj.1, huj.2, hvj.1, hvj.2]

private noncomputable def dpPoissonInd {d r : ℕ} (hd : 0 < d) (Q : CellIndex d r) (δ : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) : Bool := by
  classical
  exact decide (∃ α : Fin d → Fin (dpGridCount δ),
    ξ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} = 2 ∧
    ξ (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}) = 0)

private lemma dpPoissonInd_eq_true_iff {d r : ℕ} (hd : 0 < d) (Q : CellIndex d r) (δ : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    dpPoissonInd hd Q δ ξ = true ↔
      ∃ α : Fin d → Fin (dpGridCount δ),
        ξ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} = 2 ∧
        ξ (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}) = 0 := by
  classical simp [dpPoissonInd]

private lemma dpPoissonInd_measurable {d r : ℕ} (hd : 0 < d) (Q : CellIndex d r) (δ : ℝ) :
    Measurable (dpPoissonInd hd Q δ) := by
  refine measurable_to_countable' fun b => ?_
  have htrue : MeasurableSet ((dpPoissonInd hd Q δ) ⁻¹' {true}) := by
    have hpre : (dpPoissonInd hd Q δ) ⁻¹' {true} = ⋃ α : Fin d → Fin (dpGridCount δ),
        {ξ : Measure (EuclideanSpace ℝ (Fin d)) |
          ξ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} = 2 ∧
          ξ (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}) = 0} := by
      ext ξ; simp [dpPoissonInd_eq_true_iff]
    rw [hpre]
    refine MeasurableSet.iUnion fun α => ?_
    have hS : MeasurableSet {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} :=
      (measurableSet_cellSet hd r Q).inter ((measurableSet_dpSubBox d δ α).preimage
        (measurable_normCoord Q))
    exact ((Measure.measurable_coe hS) (measurableSet_singleton 2)).inter
      ((Measure.measurable_coe ((measurableSet_cellSet hd r Q).diff hS))
        (measurableSet_singleton 0))
  cases b
  · rw [show (dpPoissonInd hd Q δ) ⁻¹' {false} = ((dpPoissonInd hd Q δ) ⁻¹' {true})ᶜ from by
      ext ξ; simp]
    exact htrue.compl
  · exact htrue

private lemma dpPoissonInd_restrict {d r : ℕ} (hd : 0 < d) (Q : CellIndex d r) (δ : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    dpPoissonInd hd Q δ ξ = dpPoissonInd hd Q δ (ξ.restrict (cellSet hd r Q)) := by
  classical
  have heq : ∀ α, (ξ.restrict (cellSet hd r Q))
      {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} =
      ξ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} := fun α => by
    rw [Measure.restrict_apply' (measurableSet_cellSet hd r Q)]
    congr 1; exact Set.inter_eq_left.mpr (by intro _ hx; exact hx.1)
  have heq' : ∀ α, (ξ.restrict (cellSet hd r Q))
      (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}) =
      ξ (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}) := fun α => by
    rw [Measure.restrict_apply' (measurableSet_cellSet hd r Q)]
    congr 1; exact Set.inter_eq_left.mpr Set.sdiff_subset
  simp only [dpPoissonInd, heq, heq']

private lemma dpPoissonInd_count_ne {d r : ℕ} (hd : 0 < d) (Q : CellIndex d r) (δ : ℝ)
    {ξ : Measure (EuclideanSpace ℝ (Fin d))} (hI : dpPoissonInd hd Q δ ξ = true) :
    ξ (cellSet hd r Q) ≠ 0 ∧ ξ (cellSet hd r Q) ≠ 1 := by
  obtain ⟨α, h2, h0⟩ := (dpPoissonInd_eq_true_iff hd Q δ ξ).mp hI
  have hS : MeasurableSet {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} :=
    (measurableSet_cellSet hd r Q).inter ((measurableSet_dpSubBox d δ α).preimage
      (measurable_normCoord Q))
  have hun : {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α} ∪
      (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}) =
      cellSet hd r Q := Set.union_sdiff_cancel (fun _ hx => hx.1)
  have hcell : ξ (cellSet hd r Q) = 2 := by
    rw [← hun, measure_union disjoint_sdiff_self_right ((measurableSet_cellSet hd r Q).diff hS),
      h2, h0, add_zero]
  rw [hcell]; exact ⟨by norm_num, by norm_num⟩

private lemma sum_dirac_apply_eq_card_cp {X : Type*} [MeasurableSpace X] {n : ℕ}
    (X_samp : Fin n → X) {E : Set X} [DecidablePred fun i => X_samp i ∈ E] (hE : MeasurableSet E) :
    (∑ i : Fin n, Measure.dirac (X_samp i)) E =
      ((Finset.univ.filter fun i : Fin n => X_samp i ∈ E).card : ℝ≥0∞) := by
  have hsum : ∀ s : Finset (Fin n),
      (∑ i ∈ s, Measure.dirac (X_samp i)) E = ∑ i ∈ s, Measure.dirac (X_samp i) E := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ hE]; by_cases hi : X_samp i ∈ E <;> simp [hi]

private lemma dpPoissonInd_le_directClosePairs {d r n : ℕ} (hd : 0 < d) (Q : CellIndex d r)
    {δ : ℝ} (hδ0 : 0 < δ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hI : dpPoissonInd hd Q δ (∑ i : Fin n, Measure.dirac (X i)) = true) :
    ∃ i j : Fin n, (Q, i, j) ∈ directClosePairs hd r X δ := by
  classical
  obtain ⟨α, h2, h0⟩ := (dpPoissonInd_eq_true_iff hd Q δ _).mp hI
  let S_α := {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox d δ α}
  have hS : MeasurableSet S_α := (measurableSet_cellSet hd r Q).inter
    ((measurableSet_dpSubBox d δ α).preimage (measurable_normCoord Q))
  have hun : S_α ∪ (cellSet hd r Q \ S_α) = cellSet hd r Q :=
    Set.union_sdiff_cancel (fun _ hx => hx.1)
  have hcell : (∑ i : Fin n, Measure.dirac (X i)) (cellSet hd r Q) = 2 := by
    rw [← hun, measure_union disjoint_sdiff_self_right ((measurableSet_cellSet hd r Q).diff hS),
      h2, h0, add_zero]
  rw [sum_dirac_apply_eq_card_cp X (measurableSet_cellSet hd r Q)] at hcell
  have hfilt : (Finset.univ.filter fun i : Fin n => X i ∈ cellSet hd r Q) =
      cellIndices hd r Q X := by ext i; simp [mem_cellIndices_iff]
  rw [hfilt] at hcell
  have hocc : cellOccupancy hd r Q X = 2 := by rw [cellOccupancy_def]; exact_mod_cast hcell
  have hcard0 : (Finset.univ.filter fun i : Fin n => X i ∈ cellSet hd r Q \ S_α).card = 0 := by
    rw [sum_dirac_apply_eq_card_cp X ((measurableSet_cellSet hd r Q).diff hS)] at h0
    exact_mod_cast h0
  have hrem : ∀ i : Fin n, X i ∉ cellSet hd r Q \ S_α := fun i hi => by
    have hpos : 0 < (Finset.univ.filter fun j : Fin n => X j ∈ cellSet hd r Q \ S_α).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    omega
  let i₀ : Fin n := (cellOrderIso hd r Q X ⟨0, by omega⟩).1
  let i₁ : Fin n := (cellOrderIso hd r Q X ⟨1, by omega⟩).1
  have hi₀ : i₀ ∈ cellIndices hd r Q X := (cellOrderIso hd r Q X ⟨0, by omega⟩).2
  have hi₁ : i₁ ∈ cellIndices hd r Q X := (cellOrderIso hd r Q X ⟨1, by omega⟩).2
  have hX₀ : normCoord Q (X i₀) ∈ dpSubBox d δ α := by
    by_contra hnot
    exact hrem i₀ ⟨(mem_cellIndices_iff hd r Q X i₀).mp hi₀, fun h => hnot h.2⟩
  have hX₁ : normCoord Q (X i₁) ∈ dpSubBox d δ α := by
    by_contra hnot
    exact hrem i₁ ⟨(mem_cellIndices_iff hd r Q X i₁).mp hi₁, fun h => hnot h.2⟩
  exact ⟨i₀, i₁, (mem_directClosePairs_iff hd r X δ (Q, i₀, i₁)).mpr
    ⟨hi₀, hi₁, 0, by simp [i₀], by simp [i₁], linfNorm_sub_le_of_mem_dpSubBox hδ0 hX₀ hX₁⟩⟩

/-- Exponential availability bound for `directClosePairs` via tilted de-Poissonization
(`eq:direct-pair-availability`, `m.tex:2722--2733`). -/
theorem directPair_availability_bound {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) :
    ∃ c₀ > 0, ∃ C > 0, ∃ c₁ > 0, ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → ∀ θ : RegressionParam c.d, InTheta c θ →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          (designPiMeasure θ.p n).real
            {X | ((directClosePairs hd (dyadicScaleExp lam0 n) X δ).card : ℝ) <
              c₀ * n * δ ^ c.d} ≤
            C * Real.exp (-(c₁ * n * δ ^ c.d)) := by
  let c_single : ℝ := Real.exp (-(4 * lam0 * c.pMax)) *
    ((lam0 / 2 * c.pMin * (1 / 2 : ℝ) ^ c.d) ^ 2 / 2)
  have hc_single_pos : 0 < c_single := by
    have : 0 < lam0 / 2 * c.pMin := mul_pos (half_pos hlam) c.zero_lt_pMin
    positivity
  let c₀ : ℝ := ((1 - Real.exp (-1)) / 2) * (1 / (2 * lam0)) * c_single
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc₀_pos : 0 < c₀ := by positivity
  let C : ℝ := depoissonizationConst
    (Real.exp (-(2 * lam0 * c.pMax)))
    ((lam0 / 2 * c.pMin) * Real.exp (-(2 * lam0 * c.pMax)))
    (2 * lam0)
  have hC_pos : 0 < C := depoissonizationConst_pos (Real.exp_pos _)
    (mul_pos (mul_pos (half_pos hlam) c.zero_lt_pMin) (Real.exp_pos _))
    (mul_pos zero_lt_two hlam)
  let N₀ : ℕ := max 1 (Nat.ceil lam0)
  refine ⟨c₀, hc₀_pos, C, hC_pos, c₀, hc₀_pos, N₀, fun n hn θ hθ δ hδ0 hδ1 => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hlam_n : lam0 ≤ (n : ℝ) :=
    (Nat.le_ceil lam0).trans (by exact_mod_cast le_trans (le_max_right 1 _) hn)
  let r := dyadicScaleExp lam0 n
  let P_X := designMeasure θ.p
  have : IsProbabilityMeasure P_X := isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by rw [designPiMeasure_def]; infer_instance
  let P_po := TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw (n : ℝ≥0) P_X
  obtain ⟨hJ_low, hJ_upp⟩ := cellCount_asymp hlam hlam_n
  have hJ_pos : (0 : ℝ) < (cellCount lam0 n : ℝ) := Nat.cast_pos.mpr (cellCount_pos lam0 n)
  have hn_low : lam0 / 2 ≤ (n : ℝ) / (2 ^ r : ℝ) := by
    rw [show (2 ^ r : ℝ) = (cellCount lam0 n : ℝ) by rw [cellCount_def]; push_cast; rfl,
      le_div_iff₀ hJ_pos]
    have h1 := mul_le_mul_of_nonneg_left hJ_upp (by positivity : (0 : ℝ) ≤ lam0 / 2)
    linarith [show lam0 / 2 * (2 * (n : ℝ) / lam0) = (n : ℝ) by field_simp [hlam.ne']]
  have hn_upp : (n : ℝ) / (2 ^ r : ℝ) ≤ 2 * lam0 := by
    rw [show (2 ^ r : ℝ) = (cellCount lam0 n : ℝ) by rw [cellCount_def]; push_cast; rfl,
      div_le_iff₀ hJ_pos]
    have h1 := mul_le_mul_of_nonneg_left hJ_low (by positivity : (0 : ℝ) ≤ 2 * lam0)
    linarith [show 2 * lam0 * ((n : ℝ) / (2 * lam0)) = (n : ℝ) by field_simp [hlam.ne']]
  have hQ_hi : ∀ Q : CellIndex c.d r, (n : ℝ) * P_X.real (cellSet hd r Q) ≤ 2 * lam0 * c.pMax :=
    fun Q => by
      have hQb := (designMeasure_real_cellSet_bounds hθ hd r Q).2
      calc (n : ℝ) * P_X.real (cellSet hd r Q) ≤ (n : ℝ) * (c.pMax / (2 ^ r : ℝ)) :=
            mul_le_mul_of_nonneg_left hQb (Nat.cast_nonneg n)
        _ = ((n : ℝ) / (2 ^ r : ℝ)) * c.pMax := by ring
        _ ≤ (2 * lam0) * c.pMax :=
            mul_le_mul_of_nonneg_right hn_upp (lt_trans c.zero_lt_pMin c.pMin_lt_pMax).le
  have hpo_lb : ∀ Q : CellIndex c.d r,
      c_single * δ ^ c.d ≤ P_po.real {ξ | dpPoissonInd hd Q δ ξ = true} := fun Q => by
    let ev := fun α : Fin c.d → Fin (dpGridCount δ) =>
      {ξ : Measure (EuclideanSpace ℝ (Fin c.d)) |
        ξ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α} = 2 ∧
        ξ (cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α}) = 0}
    have hS_meas : ∀ α, MeasurableSet {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α} :=
      fun α => (measurableSet_cellSet hd r Q).inter
        ((measurableSet_dpSubBox c.d δ α).preimage (measurable_normCoord Q))
    have hev_meas : ∀ α, MeasurableSet (ev α) := fun α =>
      ((Measure.measurable_coe (hS_meas α)) (measurableSet_singleton 2)).inter
        ((Measure.measurable_coe ((measurableSet_cellSet hd r Q).diff (hS_meas α)))
          (measurableSet_singleton 0))
    have hev_disj : Pairwise (Function.onFun Disjoint ev) := by
      intro α₁ α₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      have hsub : {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α₁} ⊆
          cellSet hd r Q \ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α₂} := by
        intro x ⟨hxC, hx1⟩
        refine ⟨hxC, fun ⟨_, hx2⟩ => Set.disjoint_left.mp
          (pairwise_disjoint_dpSubBox c.d hδ0 hne) hx1 hx2⟩
      have hle0 : ξ {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α₁} ≤ 0 :=
        (measure_mono hsub).trans_eq h2.2
      have : (2 : ℝ≥0∞) ≤ 0 := h1.1 ▸ hle0
      exact absurd this (by norm_num)
    have hev_prob : ∀ α, c_single * δ ^ (2 * c.d) ≤ P_po.real (ev α) := fun α => by
      let S_α := {x ∈ cellSet hd r Q | normCoord Q x ∈ dpSubBox c.d δ α}
      let R_α := cellSet hd r Q \ S_α
      let parts : Bool → Set (EuclideanSpace ℝ (Fin c.d)) := fun b => if b then S_α else R_α
      have hparts_meas : ∀ b : Bool, MeasurableSet (parts b) := fun b => by
        cases b
        · exact (measurableSet_cellSet hd r Q).diff (hS_meas α)
        · exact hS_meas α
      have hparts_disj : Pairwise (Function.onFun Disjoint parts) := fun b₁ b₂ hne => by
        rw [Function.onFun]
        cases b₁ <;> cases b₂ <;> simp only [parts] at *
        · exact absurd rfl hne
        · exact disjoint_sdiff_self_left
        · exact disjoint_sdiff_self_right
        · exact absurd rfl hne
      have hind : (fun ξ : Measure (EuclideanSpace ℝ (Fin c.d)) => ξ S_α) ⟂ᵢ[P_po]
          (fun ξ => ξ R_α) :=
        (hPRM.iIndepFun_eval hparts_meas hparts_disj).indepFun (by decide : true ≠ false)
      have hev_eq : ev α = (fun ξ => ξ S_α) ⁻¹' {2} ∩ (fun ξ => ξ R_α) ⁻¹' {0} := rfl
      have hrate_eq : ∀ E : Set (EuclideanSpace ℝ (Fin c.d)),
          (((n : ℝ≥0) * (P_X E).toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * P_X.real E := fun E => by
        rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
      have hpS : P_po.real {ξ | ξ S_α = 2} = Real.exp (-((n : ℝ) * P_X.real S_α)) *
          ((n : ℝ) * P_X.real S_α) ^ 2 / 2 := by
        have := finitePoissonLaw_real_eval_eq (n : ℝ≥0) P_X (hS_meas α) 2
        simp only [Nat.cast_ofNat] at this
        rw [this, ProbabilityTheory.poissonMeasure_real_singleton, hrate_eq S_α,
          show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
      have hpR : P_po.real {ξ | ξ R_α = 0} = Real.exp (-((n : ℝ) * P_X.real R_α)) := by
        have := finitePoissonLaw_real_eval_eq (n : ℝ≥0) P_X
          ((measurableSet_cellSet hd r Q).diff (hS_meas α)) 0
        simp only [Nat.cast_zero] at this
        rw [this, ProbabilityTheory.poissonMeasure_real_singleton, hrate_eq R_α]
        simp
      have hS_lo : lam0 / 2 * c.pMin * (δ / 2) ^ c.d ≤ (n : ℝ) * P_X.real S_α := by
        have hb := designMeasure_cellSet_bounds hθ hd r Q (measurableSet_dpSubBox c.d δ α)
          (dpSubBox_subset_unitCube hδ0 hδ1 α)
        have hfin : P_X S_α ≠ ⊤ := ne_top_of_le_ne_top (by
          rw [volume_dpSubBox c.d hδ0 α]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top) hb.2
        have hlo : (c.pMin / (2 ^ r : ℝ)) * (δ / 2) ^ c.d ≤ P_X.real S_α := by
          rw [measureReal_def]
          have h1 := ENNReal.toReal_mono hfin hb.1
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg c.zero_lt_pMin.le
            (by positivity)), volume_dpSubBox c.d hδ0 α,
            ENNReal.toReal_ofReal (by positivity)] at h1
        calc lam0 / 2 * c.pMin * (δ / 2) ^ c.d
            ≤ ((n : ℝ) / (2 ^ r : ℝ)) * c.pMin * (δ / 2) ^ c.d := by
              gcongr; exact c.zero_lt_pMin.le
          _ = (n : ℝ) * ((c.pMin / (2 ^ r : ℝ)) * (δ / 2) ^ c.d) := by ring
          _ ≤ (n : ℝ) * P_X.real S_α := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg n)
      have hS_hi : (n : ℝ) * P_X.real S_α ≤ 2 * lam0 * c.pMax :=
        (mul_le_mul_of_nonneg_left (measureReal_mono (show S_α ⊆ cellSet hd r Q from
          fun _ hx => hx.1)) (Nat.cast_nonneg n)).trans (hQ_hi Q)
      have hR_hi : (n : ℝ) * P_X.real R_α ≤ 2 * lam0 * c.pMax :=
        (mul_le_mul_of_nonneg_left (measureReal_mono Set.sdiff_subset)
          (Nat.cast_nonneg n)).trans (hQ_hi Q)
      have hprod : P_po.real (ev α) = P_po.real {ξ | ξ S_α = 2} * P_po.real {ξ | ξ R_α = 0} := by
        rw [hev_eq, measureReal_def, indepFun_iff_measure_inter_preimage_eq_mul.mp hind _ _
          (measurableSet_singleton 2) (measurableSet_singleton 0), ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def]
        rfl
      rw [hprod, hpS, hpR]
      have hpow_d : ((lam0 / 2 * c.pMin) * (δ / 2) ^ c.d) ^ 2 / 2 =
          ((lam0 / 2 * c.pMin * (1 / 2 : ℝ) ^ c.d) ^ 2 / 2) * δ ^ (2 * c.d) := by
        rw [show δ / 2 = (1 / 2 : ℝ) * δ by ring, mul_pow, mul_pow, ← pow_mul, mul_comm c.d 2]
        ring
      have hsq_le : ((lam0 / 2 * c.pMin) * (δ / 2) ^ c.d) ^ 2 / 2 ≤
          ((n : ℝ) * P_X.real S_α) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by
          have := c.zero_lt_pMin; positivity) (by linarith) 2) zero_le_two
      calc c_single * δ ^ (2 * c.d)
          = (Real.exp (-(2 * lam0 * c.pMax)) *
              (((lam0 / 2 * c.pMin) * (δ / 2) ^ c.d) ^ 2 / 2)) *
              Real.exp (-(2 * lam0 * c.pMax)) := by
            dsimp [c_single]
            rw [mul_assoc, ← hpow_d, show -(4 * lam0 * c.pMax) =
              -(2 * lam0 * c.pMax) + -(2 * lam0 * c.pMax) by ring, Real.exp_add]
            ring
        _ ≤ (Real.exp (-((n : ℝ) * P_X.real S_α)) * ((n : ℝ) * P_X.real S_α) ^ 2 / 2) *
              Real.exp (-((n : ℝ) * P_X.real R_α)) := by
            have hexp1 : Real.exp (-(2 * lam0 * c.pMax)) ≤ Real.exp (-((n : ℝ) * P_X.real S_α)) :=
              Real.exp_le_exp.mpr (neg_le_neg hS_hi)
            have hexp2 : Real.exp (-(2 * lam0 * c.pMax)) ≤ Real.exp (-((n : ℝ) * P_X.real R_α)) :=
              Real.exp_le_exp.mpr (neg_le_neg hR_hi)
            rw [mul_div_assoc]
            exact mul_le_mul (mul_le_mul hexp1 hsq_le (div_nonneg (sq_nonneg _) zero_le_two)
              (Real.exp_pos _).le) hexp2 (Real.exp_pos _).le (by positivity)
    have hset_eq : {ξ : Measure (EuclideanSpace ℝ (Fin c.d)) | dpPoissonInd hd Q δ ξ = true} =
        ⋃ α : Fin c.d → Fin (dpGridCount δ), ev α := by
      ext ξ; simp [dpPoissonInd_eq_true_iff, ev]
    rw [hset_eq, measureReal_iUnion_fintype hev_disj hev_meas]
    have hcard_ge : (1 : ℝ) / δ ^ c.d ≤
        (Fintype.card (Fin c.d → Fin (dpGridCount δ)) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by simpa [one_div] using
        (dpGridCount_bounds hδ0 hδ1).2.1) c.d
    calc c_single * δ ^ c.d = ((1 : ℝ) / δ ^ c.d) * (c_single * δ ^ (2 * c.d)) := by
          rw [two_mul, pow_add]; field_simp [(pow_pos hδ0 c.d).ne']
      _ ≤ (Fintype.card (Fin c.d → Fin (dpGridCount δ)) : ℝ) * (c_single * δ ^ (2 * c.d)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _α : Fin c.d → Fin (dpGridCount δ), c_single * δ ^ (2 * c.d) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ α, P_po.real (ev α) := Finset.sum_le_sum fun α _ => hev_prob α
  let s : ℝ := c₀ * (n : ℝ) * δ ^ c.d
  let p_lo : ℝ := c_single * δ ^ c.d
  have hs_le : s ≤ ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo := by
    calc s = ((1 - Real.exp (-1)) / 2) * ((n : ℝ) / (2 * lam0)) * p_lo := by
          dsimp [s, p_lo, c₀]; ring
      _ ≤ ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo := by gcongr
  have hdepo := designPiMeasure_cellSet_tilted_depoissonization hd hθ hlam hlam_n hn1
    (fun Q => dpPoissonInd_measurable hd Q δ)
    (fun Q ξ => dpPoissonInd_restrict hd Q δ ξ)
    (fun Q ξ hI => dpPoissonInd_count_ne hd Q δ hI)
    hpo_lb hs_le
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
      ((directClosePairs hd r X δ).card : ℝ) < c₀ * n * δ ^ c.d} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
        ((Finset.univ.filter fun Q : CellIndex c.d r =>
          dpPoissonInd hd Q δ (∑ j : Fin n, Measure.dirac (X j)) =
          true).card : ℝ) < s} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    let Q_filt := Finset.univ.filter fun Q : CellIndex c.d r =>
      dpPoissonInd hd Q δ (∑ j : Fin n, Measure.dirac (X j)) = true
    have hcard_le : Q_filt.card ≤ (directClosePairs hd r X δ).card := by
      let fQ : CellIndex c.d r → CellIndex c.d r × Fin n × Fin n := fun Q =>
        if hQ : dpPoissonInd hd Q δ (∑ j : Fin n, Measure.dirac (X j)) = true then
          let p := Classical.choose (dpPoissonInd_le_directClosePairs hd Q hδ0 X hQ)
          (Q, p, Classical.choose (Classical.choose_spec
            (dpPoissonInd_le_directClosePairs hd Q hδ0 X hQ)))
        else (Q, ⟨0, hn1⟩, ⟨0, hn1⟩)
      refine Finset.card_le_card_of_injOn fQ (fun Q hQ => ?_) (fun Q₁ h₁ Q₂ h₂ heq => ?_)
      · have hQ' := (Finset.mem_filter.mp hQ).2
        simp only [fQ, hQ', ↓reduceDIte]
        exact Classical.choose_spec (Classical.choose_spec
          (dpPoissonInd_le_directClosePairs hd Q hδ0 X hQ'))
      · have hQ₁' := (Finset.mem_filter.mp h₁).2
        have hQ₂' := (Finset.mem_filter.mp h₂).2
        have h1 : (fQ Q₁).1 = Q₁ := by dsimp [fQ]; split_ifs; rfl
        have h2 : (fQ Q₂).1 = Q₂ := by dsimp [fQ]; split_ifs; rfl
        rw [← h1, ← h2, heq]
    have hcard_real : (Q_filt.card : ℝ) ≤ ((directClosePairs hd r X δ).card : ℝ) := by
      exact_mod_cast hcard_le
    exact hcard_real.trans_lt hX
  have hexp_le : Real.exp (-((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo) ≤
      Real.exp (-(c₀ * n * δ ^ c.d)) := by
    refine Real.exp_le_exp.mpr ?_
    have hs' : c₀ * (n : ℝ) * δ ^ c.d ≤
        ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo := hs_le
    linarith
  have hexp_eq : -((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo =
      (-((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo) := rfl
  refine (measureReal_mono hsub).trans (hdepo.trans ?_)
  exact mul_le_mul_of_nonneg_left hexp_le hC_pos.le

/-! ### 3. Lipschitz bound on `[0, 1]^d` and uniform risk upper bound (`m.tex:2735--2762`) -/

/-- Any function in `HolderBall s L U` with `s > 1` is Lipschitz on `unitCube d` with constant
`√d * L`. -/
theorem abs_sub_le_sqrt_mul_of_memHolderBall_unitCube {d : ℕ} {s L : ℝ} (hs : 1 < s) (hL : 0 ≤ L)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : unitCube d ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ HolderBall s L U)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |g x - g y| ≤ (Real.sqrt d * L) * ‖x - y‖ := by
  have hgB : MemHolderBall s L U g := mem_holderBall_iff.mp hg
  have hell : 1 ≤ ellSmooth s := one_le_ellSmooth hs
  have hdiff : ∀ z ∈ unitCube d, DifferentiableAt ℝ g z := fun z hz =>
    (hgB.contDiffOn.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt (by
      exact_mod_cast Nat.ne_of_gt hell)
  have hcoord_fderiv : ∀ z ∈ unitCube d, ∀ j : Fin d,
      |fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))| ≤ L := fun z hz j => by
    let ν : Fin d → ℕ := Pi.single j 1
    have hsum_ν : ∑ i : Fin d, ν i = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [ν]
      · intro i _ hi; simp [ν, hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hν_mem : ν ∈ multiIndexFinsetLe d (ellSmooth s) :=
      mem_multiIndexFinsetLe_iff.mpr (hsum_ν.symm ▸ hell)
    have h_ord : ∀ k : Fin (∑ i : Fin d, ν i), (finSigmaFinEquiv.symm k).1 = j := fun k => by
      have hlt := (finSigmaFinEquiv.symm k).2.isLt
      by_contra hne
      simp [ν, hne] at hlt
    have hbt : basisTuple ν = fun _ => EuclideanSpace.single j (1 : ℝ) := by
      ext k i
      simp [basisTuple_def, h_ord k]
    have hpart_eq : partialDeriv ν g z = fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ)) := by
      rw [partialDeriv_def, hbt]
      have hcast : ∀ (m : ℕ) (hm : m = 1) (v : EuclideanSpace ℝ (Fin d)),
          iteratedFDeriv ℝ m g z (fun _ => v) = fderiv ℝ g z v := fun m hm v => by
        subst hm; exact iteratedFDeriv_one_apply _
      exact hcast _ hsum_ν _
    rw [← hpart_eq]
    exact abs_partialDeriv_le_of_memHolderBall hg hν_mem (hKU hz)
  have hbound : ∀ z ∈ unitCube d, ‖fderiv ℝ g z‖ ≤ Real.sqrt d * L := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_decomp : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    have hmap_eq : fderiv ℝ g z v =
        ∑ j : Fin d, v j * fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ)) := by
      conv_lhs => rw [hv_decomp]
      simp [map_sum, map_smul, smul_eq_mul]
    have hsum_abs : ∑ j : Fin d, |v j| ≤ Real.sqrt d * ‖v‖ := by
      have hsq : (∑ j : Fin d, |v j|) ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
        have hcs : ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 =
            2 * ((d : ℝ) * (∑ j : Fin d, |v j| ^ 2) - (∑ j : Fin d, |v j|) ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          have hcross : ∑ i : Fin d, 2 * |v i| * ∑ j : Fin d, |v j| =
              2 * (∑ j : Fin d, |v j|) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          rw [hcross]
          ring
        have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnorm_sq : ∑ j : Fin d, |v j| ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
        rw [hnorm_sq] at hcs
        linarith
      calc ∑ j : Fin d, |v j| = Real.sqrt ((∑ j : Fin d, |v j|) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
        _ ≤ Real.sqrt ((d : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt d * ‖v‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc ‖fderiv ℝ g z v‖
        = |∑ j : Fin d,
            v j * fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))| := by
          rw [hmap_eq, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, |v j * fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |v j| * L := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hcoord_fderiv z hz j) (abs_nonneg _)
      _ = (∑ j : Fin d, |v j|) * L := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt d * ‖v‖) * L := mul_le_mul_of_nonneg_right hsum_abs hL
      _ = (Real.sqrt d * L) * ‖v‖ := by ring
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    (convex_unitCube d).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx

/-- Uniform MSE upper bound for `directPairClippedEst` (`prop:raw-close-pair`, upper bound in
`eq:direct-pair-generic-sharp-rate`, `m.tex:2735--2762`). -/
theorem directPair_risk_upper (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ C_upp > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ θ : RegressionParam c.d, InTheta c θ →
        ∫ ω : SampleSpace c.d n,
          (directPairClippedEst c hd (dyadicScaleExp lam0 n) δ
            (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
            ∂(jointSampleLaw θ n) ≤
          C_upp * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) := by
  obtain ⟨c₀, hc₀, C_av, hC_av, c₁, hc₁, N₀, havail⟩ :=
    directPair_availability_bound (c := c) hd hlam
  let K_f : ℝ := 2 * (c.d : ℝ) * c.L
  let C_var : ℝ := 4 * c.vMax * K_f ^ 2 + 4 * c.M4
  let C_good : ℝ := max (K_f ^ 4 / 4) (C_var / c₀)
  let C_upp : ℝ := C_good + (c.vMax - c.vMin) ^ 2 * (C_av / c₁)
  have hvMax_pos : 0 < c.vMax := lt_of_lt_of_le c.zero_lt_vMin c.vMin_le_vMax
  have hM4_pos : 0 < c.M4 := c.zero_lt_M4
  have hC_var_pos : 0 < C_var := by dsimp [C_var]; positivity
  have hC_upp_pos : 0 < C_upp := by
    have : 0 < C_good := lt_of_lt_of_le (div_pos hC_var_pos hc₀) (le_max_right _ _)
    have : 0 ≤ (c.vMax - c.vMin) ^ 2 * (C_av / c₁) := by positivity
    linarith
  refine ⟨C_upp, hC_upp_pos, max 1 N₀, fun n hn_max δ hδ0 hδ1 θ hθ => ?_⟩
  have hn : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn_max
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn_max
  let r := dyadicScaleExp lam0 n
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by
    rw [designPiMeasure_def]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  have : IsProbabilityMeasure (jointSampleLaw θ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
  have hθ' := (InTheta_def c θ).mp hθ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hμ_pos : 0 < (n : ℝ) * δ ^ c.d := mul_pos hn_pos (pow_pos hδ0 c.d)
  have hH_nn : 0 ≤ cellScale c.d lam0 n := by rw [cellScale_eq_two_pow]; positivity
  have hH_le1 : cellScale c.d lam0 n ≤ 1 := by
    rw [cellScale_eq_two_pow]
    have h2r_ge1 : (1 : ℝ) ≤ (2 ^ r : ℝ) := by exact_mod_cast Nat.one_le_pow r 2 zero_lt_two
    exact Real.rpow_le_one_of_one_le_of_nonpos h2r_ge1
      (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg one_pos.le (Nat.cast_nonneg _)))
  let F : SampleSpace c.d n → ℝ := fun ω =>
    directPairClippedEst c hd r δ (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)
  have hF_int : Integrable (fun ω => (F ω - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) :=
    integrable_directPairClippedEst_sq_sub c hd r δ hθ
  rw [integral_jointSampleLaw_eq θ hF_int]
  let G_good : Set (Fin n → EuclideanSpace ℝ (Fin c.d)) :=
    {x | c₀ * (n : ℝ) * δ ^ c.d ≤ ((directClosePairs hd r x δ).card : ℝ)}
  have hG_meas : MeasurableSet G_good := measurableSet_le measurable_const
    (measurable_from_top.comp (measurable_directClosePairs_card hd r n δ))
  let A_ok : Set (Fin n → EuclideanSpace ℝ (Fin c.d)) :=
    {x | (∀ i : Fin n, x i ∈ unitCube c.d) ∧
      ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)}
  have hA_ae : ∀ᵐ x ∂(designPiMeasure θ.p n), x ∈ A_ok :=
    ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n
  let condRisk : (Fin n → EuclideanSpace ℝ (Fin c.d)) → ℝ := fun x =>
    condExpGivenX θ (fun ω => (F ω - θ.sigmaSq) ^ 2) x
  have hcondRisk_int : Integrable condRisk (designPiMeasure θ.p n) := by
    have hce_eq : condRisk = fun x =>
        ∫ ε, (F (x, ε) - θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) :=
      funext fun x => condExpGivenX_def θ (fun ω => (F ω - θ.sigmaSq) ^ 2) x
    have hF_int' : Integrable (fun ω => (F ω - θ.sigmaSq) ^ 2)
        ((designPiMeasure θ.p n) ⊗ₘ (errorPiKernel θ.Q n)) := by
      rwa [← jointSampleLaw_def]
    rw [hce_eq]; exact hF_int'.integral_compProd
  have hcond_le_max : ∀ x, condRisk x ≤ (c.vMax - c.vMin) ^ 2 := fun x => by
    have : IsProbabilityMeasure (errorPiKernel θ.Q n x) :=
      (isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n).isProbabilityMeasure x
    dsimp [condRisk, F]
    rw [condExpGivenX_def]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const ((c.vMax - c.vMin) ^ 2)) (Filter.Eventually.of_forall fun ε => ?_)).trans_eq
      (by rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul])
    have hmem := clipInterval_mem_Icc c.vMin_le_vMax
      (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i))
    dsimp only
    rw [directPairClippedEst_def, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hmem.1, hθ'.2.2.2.1], by linarith [hmem.2, hθ'.2.2.1]⟩) 2
  have hf_pair_lip : ∀ x : Fin n → EuclideanSpace ℝ (Fin c.d),
      (∀ i : Fin n, x i ∈ unitCube c.d) →
      ∀ e ∈ directClosePairs hd r x δ,
        |θ.f (x e.2.1) - θ.f (x e.2.2)| ≤ K_f * cellScale c.d lam0 n * δ := by
    intro x hx e he
    obtain ⟨hi, hj, _, _, _, hclose⟩ := (mem_directClosePairs_iff hd r x δ e).mp he
    have hci := (mem_cellIndices_iff hd r e.1 x e.2.1).mp hi
    have hcj := (mem_cellIndices_iff hd r e.1 x e.2.2).mp hj
    have hdiff_j : ∀ j : Fin c.d,
        |x e.2.1 j - x e.2.2 j| ≤ 2 * cellScale c.d lam0 n * δ := fun j => by
      have hcoord_eq : x e.2.1 j - x e.2.2 j =
          cellSide c.d r j * (normCoord e.1 (x e.2.1) j - normCoord e.1 (x e.2.2) j) := by
        rw [normCoord_apply, normCoord_apply]
        have hs : cellSide c.d r j ≠ 0 := (cellSide_pos c.d r j).ne'
        field_simp [hs]; ring
      have hside : cellSide c.d r j ≤ 2 * cellScale c.d lam0 n := by
        rw [cellScale_eq_two_pow]; exact (cellSide_aspect_bounds hd r j).2
      have hlinf : |normCoord e.1 (x e.2.1) j - normCoord e.1 (x e.2.2) j| ≤ δ :=
        ((linfNorm_le_iff hδ0.le).mp hclose) j
      rw [hcoord_eq, abs_mul, abs_of_pos (cellSide_pos c.d r j)]
      calc cellSide c.d r j * |normCoord e.1 (x e.2.1) j - normCoord e.1 (x e.2.2) j|
          ≤ (2 * cellScale c.d lam0 n) * δ :=
            mul_le_mul hside hlinf (abs_nonneg _) (by positivity)
        _ = 2 * cellScale c.d lam0 n * δ := by ring
    have hnorm_le : ‖x e.2.1 - x e.2.2‖ ≤ Real.sqrt c.d * (2 * cellScale c.d lam0 n * δ) := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin c.d, ‖(x e.2.1 - x e.2.2) j‖ ^ 2 ≤
          (c.d : ℝ) * (2 * cellScale c.d lam0 n * δ) ^ 2 := by
        calc ∑ j : Fin c.d, ‖(x e.2.1 - x e.2.2) j‖ ^ 2
            ≤ ∑ _j : Fin c.d, (2 * cellScale c.d lam0 n * δ) ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_j j) 2
          _ = (c.d : ℝ) * (2 * cellScale c.d lam0 n * δ) ^ 2 := by simp
      calc Real.sqrt (∑ j : Fin c.d, ‖(x e.2.1 - x e.2.2) j‖ ^ 2)
          ≤ Real.sqrt ((c.d : ℝ) * (2 * cellScale c.d lam0 n * δ) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt c.d * (2 * cellScale c.d lam0 n * δ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    rcases hθ'.2.1 with ⟨fExt, hfExt, hfeq⟩
    have hflip := abs_sub_le_sqrt_mul_of_memHolderBall_unitCube c.one_lt_βb c.zero_lt_L.le
      c.isOpen_U c.unitCube_subset_U hfExt (hx e.2.1) (hx e.2.2)
    rw [← hfeq _ (hx e.2.1), ← hfeq _ (hx e.2.2)] at hflip
    calc |θ.f (x e.2.1) - θ.f (x e.2.2)|
        ≤ (Real.sqrt c.d * c.L) * ‖x e.2.1 - x e.2.2‖ := hflip
      _ ≤ (Real.sqrt c.d * c.L) * (Real.sqrt c.d * (2 * cellScale c.d lam0 n * δ)) :=
          mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg (Real.sqrt_nonneg _) c.zero_lt_L.le)
      _ = 2 * (Real.sqrt c.d * Real.sqrt c.d) * c.L * cellScale c.d lam0 n * δ := by ring
      _ = K_f * cellScale c.d lam0 n * δ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hcond_good : ∀ x, x ∈ G_good → x ∈ A_ok →
      condRisk x ≤ C_good * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) := by
    intro x hx_good ⟨hx_cube, herr⟩
    change c₀ * (n : ℝ) * δ ^ c.d ≤ ((directClosePairs hd r x δ).card : ℝ) at hx_good
    have hM_ge : c₀ * ((n : ℝ) * δ ^ c.d) ≤ ((directClosePairs hd r x δ).card : ℝ) := by
      linarith
    have hM_pos_r : (0 : ℝ) < ((directClosePairs hd r x δ).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₀ hμ_pos) hM_ge
    have hM_pos : 0 < (directClosePairs hd r x δ).card := by exact_mod_cast hM_pos_r
    have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
      θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
    have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
    let A := directPairMatrix hd r x δ
    let fVec : Fin n → ℝ := fun i => θ.f (x i)
    have hA_symm : A.IsSymm := directPairMatrix_isSymm hd r x δ
    have hA_tr : A.trace = 1 := directPairMatrix_trace hd r x δ hM_pos
    have hA_tr2 : (A * A).trace = ((directClosePairs hd r x δ).card : ℝ)⁻¹ :=
      directPairMatrix_mul_self_trace hd r x δ hM_pos
    have hunclip_lp : MemLp (fun ε : Fin n → ℝ =>
        directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)) 2 (errorPiKernel θ.Q n x) :=
      directPair_unclipped_memLp_fiber c hd r δ θ x herr
    have hclip_le : condRisk x ≤
        ∫ ε : Fin n → ℝ,
          (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2
          ∂(Measure.pi fun i => θ.Q (x i)) := by
      have hclip_eq : ∀ ε : Fin n → ℝ,
          directPairClippedEst c hd r δ (x, fun i => θ.f (x i) + ε i) =
            clipInterval c.vMin c.vMax
              (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)) := fun ε => by
        rw [directPairClippedEst_def]
      dsimp [condRisk, F]
      rw [condExpGivenX_def, errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
      simp_rw [hclip_eq]
      have hclip_int : Integrable (fun ε : Fin n → ℝ =>
          (clipInterval c.vMin c.vMax
            (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)) - θ.sigmaSq) ^ 2)
          (Measure.pi fun i => θ.Q (x i)) := by
        have hm_c : Measurable (fun ε : Fin n → ℝ =>
            (clipInterval c.vMin c.vMax
              (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i)) - θ.sigmaSq) ^ 2) :=
          (((continuous_clipInterval c.vMin c.vMax).measurable.comp
            ((measurable_directPairUnclippedEst c hd r n δ).comp
              (measurable_const.prodMk (measurable_pi_iff.mpr fun i =>
                measurable_const.add (measurable_pi_apply i))))).sub_const θ.sigmaSq).pow_const 2
        refine (integrable_const ((c.vMax - c.vMin) ^ 2)).mono' hm_c.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ε => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact clip_sub_sq_le_diam (clipInterval_mem_Icc c.vMin_le_vMax _) ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩
      have hunclip_int : Integrable (fun ε : Fin n → ℝ =>
          (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2)
          (Measure.pi fun i => θ.Q (x i)) := by
        rw [errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x] at hunclip_lp
        exact (hunclip_lp.sub (memLp_const θ.sigmaSq)).integrable_sq
      refine integral_mono hclip_int hunclip_int fun ε => ?_
      exact clipInterval_sub_sq_le ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩ _
    have hquad_eq :
        ∫ ε : Fin n → ℝ,
          (directPairUnclippedEst c hd r δ (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2
          ∂(Measure.pi fun i => θ.Q (x i)) =
        ∫ ε : Fin n → ℝ,
          ((∑ i, ∑ j, A i j * (fVec i + ε i) * (fVec j + ε j)) - θ.sigmaSq) ^ 2
          ∂(Measure.pi fun i => θ.Q (x i)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
      dsimp only [A, fVec]
      rw [directPairUnclippedEst_eq_quadForm c hd r δ x (fun i => θ.f (x i) + ε i) hM_pos]
    have hsig4 : θ.sigmaSq ^ 2 ≤ c.M4 :=
      (pow_le_pow_left₀ (c.zero_lt_vMin.le.trans hθ'.2.2.1) hθ'.2.2.2.1 2).trans c.vMax_sq_lt_M4.le
    have hmse := integral_pi_affine_quadForm_mse_le (μ := fun i => θ.Q (x i))
      (fun i => (herr' i).1) (fun i => (herr' i).2.1)
      (fun i => (herr' i).2.2.1) (fun i => (herr i).integral_sq_sub_sq_le (this i))
      c.zero_lt_M4.le hsig4 hA_symm hA_tr fVec
    have hpair_sq : ∀ e ∈ directClosePairs hd r x δ,
        (fVec e.2.1 - fVec e.2.2) ^ 2 / 2 ≤ K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 / 2 :=
      fun e he => by
        have h1 := hf_pair_lip x hx_cube e he
        rw [← sq_abs (fVec e.2.1 - fVec e.2.2)]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 : (K_f * cellScale c.d lam0 n * δ) ^ 2 =
            K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 := by ring
        linarith
    have hsum_pair : ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
        ∑ e ∈ directClosePairs hd r x δ, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2 ≤
        K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 / 2 := by
      calc ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
            ∑ e ∈ directClosePairs hd r x δ, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2
          ≤ ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
              ∑ _e ∈ directClosePairs hd r x δ,
                (K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_sq) (by positivity)
        _ = K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hM_pos_r.ne', one_mul]
    have hbias_eq : ∑ i, ∑ j, A i j * fVec i * fVec j =
        ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
          ∑ e ∈ directClosePairs hd r x δ, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2 := by
      have h0 := directPairUnclippedEst_eq_quadForm c hd r δ x fVec hM_pos
      rw [directPairUnclippedEst_def] at h0; simp only [hM_pos, ↓reduceIte] at h0
      exact h0.symm
    have hbias_sq : (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 ≤
        (K_f ^ 4 / 4) * (cellScale c.d lam0 n) ^ 4 * δ ^ 4 := by
      have h0 : 0 ≤ ∑ i, ∑ j, A i j * fVec i * fVec j := by
        rw [hbias_eq]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
          zero_le_two)
      calc (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2
          ≤ (K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 / 2) ^ 2 :=
            pow_le_pow_left₀ h0 (hbias_eq ▸ hsum_pair) 2
        _ = (K_f ^ 4 / 4) * (cellScale c.d lam0 n) ^ 4 * δ ^ 4 := by ring
    have hmulVec_le : ∑ i, (∑ j, A i j * fVec j) ^ 2 ≤
        ((directClosePairs hd r x δ).card : ℝ)⁻¹ * (K_f ^ 2 / 2) := by
      rw [directPairMatrix_mulVec_sq hd r x δ fVec, sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((directClosePairs hd r x δ).card : ℝ)⁻¹ *
            ∑ e ∈ directClosePairs hd r x δ, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2
          ≤ K_f ^ 2 * (cellScale c.d lam0 n) ^ 2 * δ ^ 2 / 2 := hsum_pair
        _ ≤ K_f ^ 2 * 1 ^ 2 * 1 ^ 2 / 2 := by gcongr
        _ = K_f ^ 2 / 2 := by ring
    have hlin_le : 8 * θ.sigmaSq * ∑ i, (∑ j, A i j * fVec j) ^ 2 ≤
        4 * c.vMax * K_f ^ 2 * ((directClosePairs hd r x δ).card : ℝ)⁻¹ := by
      have h1 : 8 * θ.sigmaSq ≤ 8 * c.vMax := mul_le_mul_of_nonneg_left hθ'.2.2.2.1 (by norm_num)
      have h2 := mul_le_mul h1 hmulVec_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by linarith [c.zero_lt_vMin, c.vMin_le_vMax])
      linarith
    have hMinv_le : ((directClosePairs hd r x δ).card : ℝ)⁻¹ ≤ c₀⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ := by
      calc ((directClosePairs hd r x δ).card : ℝ)⁻¹
          ≤ (c₀ * ((n : ℝ) * δ ^ c.d))⁻¹ := inv_anti₀ (mul_pos hc₀ hμ_pos) hM_ge
        _ = c₀⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ := mul_inv _ _
    have hvar_part : C_var * ((directClosePairs hd r x δ).card : ℝ)⁻¹ ≤
        (C_var / c₀) * ((n : ℝ) * δ ^ c.d)⁻¹ := by
      calc C_var * ((directClosePairs hd r x δ).card : ℝ)⁻¹
          ≤ C_var * (c₀⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹) :=
            mul_le_mul_of_nonneg_left hMinv_le hC_var_pos.le
        _ = (C_var / c₀) * ((n : ℝ) * δ ^ c.d)⁻¹ := by ring
    calc condRisk x
        ≤ (∑ i, ∑ j, A i j * fVec i * fVec j) ^ 2 +
            8 * θ.sigmaSq * ∑ i, (∑ j, A i j * fVec j) ^ 2 + 4 * c.M4 * (A * A).trace :=
          hclip_le.trans (hquad_eq ▸ hmse)
      _ ≤ (K_f ^ 4 / 4) * (cellScale c.d lam0 n) ^ 4 * δ ^ 4 +
            C_var * ((directClosePairs hd r x δ).card : ℝ)⁻¹ := by
          rw [hA_tr2]; dsimp [C_var]; linarith [hbias_sq, hlin_le]
      _ ≤ (K_f ^ 4 / 4) * (cellScale c.d lam0 n) ^ 4 * δ ^ 4 +
            (C_var / c₀) * ((n : ℝ) * δ ^ c.d)⁻¹ := add_le_add le_rfl hvar_part
      _ ≤ C_good * ((cellScale c.d lam0 n) ^ 4 * δ ^ 4) +
            C_good * ((n : ℝ) * δ ^ c.d)⁻¹ := by
          have h1 : (K_f ^ 4 / 4) * ((cellScale c.d lam0 n) ^ 4 * δ ^ 4) ≤
              C_good * ((cellScale c.d lam0 n) ^ 4 * δ ^ 4) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have h2 : (C_var / c₀) * ((n : ℝ) * δ ^ c.d)⁻¹ ≤ C_good * ((n : ℝ) * δ ^ c.d)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          linarith
      _ = C_good * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) := by ring
  let B_good : ℝ := C_good * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4)
  have hB_nn : 0 ≤ B_good := by
    have : 0 < C_good := lt_of_lt_of_le (div_pos (by positivity) hc₀) (le_max_right _ _)
    positivity
  have hint_good : ∫ x in G_good, condRisk x ∂(designPiMeasure θ.p n) ≤ B_good := by
    have hae_g : ∀ᵐ x ∂((designPiMeasure θ.p n).restrict G_good), condRisk x ≤ B_good := by
      have hg_ae := ae_restrict_mem (μ := designPiMeasure θ.p n) hG_meas
      filter_upwards [ae_restrict_of_ae hA_ae, hg_ae] with x hxA hxG
      exact hcond_good x hxG hxA
    have hprob_le : (designPiMeasure θ.p n).real G_good ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one])
    calc ∫ x in G_good, condRisk x ∂(designPiMeasure θ.p n)
        ≤ ∫ _ in G_good, B_good ∂(designPiMeasure θ.p n) :=
          integral_mono_ae hcondRisk_int.integrableOn (integrable_const _) hae_g
      _ = B_good * (designPiMeasure θ.p n).real G_good := by
          rw [integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
            smul_eq_mul, mul_comm]
      _ ≤ B_good * 1 := mul_le_mul_of_nonneg_left hprob_le hB_nn
      _ = B_good := mul_one B_good
  have hint_bad : ∫ x in G_goodᶜ, condRisk x ∂(designPiMeasure θ.p n) ≤
      (c.vMax - c.vMin) ^ 2 * (C_av / c₁) * ((n : ℝ) * δ ^ c.d)⁻¹ := by
    have hGc_eq : G_goodᶜ =
        {x | ((directClosePairs hd r x δ).card : ℝ) < c₀ * n * δ ^ c.d} := by
      ext x; simp [G_good]
    have hexp_inv : Real.exp (-(c₁ * n * δ ^ c.d)) ≤ c₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ := by
      have hu : 0 < c₁ * (n : ℝ) * δ ^ c.d := by positivity
      calc Real.exp (-(c₁ * n * δ ^ c.d)) ≤ (c₁ * n * δ ^ c.d)⁻¹ := exp_neg_le_inv hu
        _ = c₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ := by rw [mul_assoc, mul_inv]
    have hbad_prob : (designPiMeasure θ.p n).real G_goodᶜ ≤
        (C_av / c₁) * ((n : ℝ) * δ ^ c.d)⁻¹ := by
      rw [hGc_eq]
      calc (designPiMeasure θ.p n).real
            {x | ((directClosePairs hd r x δ).card : ℝ) < c₀ * n * δ ^ c.d}
          ≤ C_av * Real.exp (-(c₁ * n * δ ^ c.d)) := havail n hn θ hθ δ hδ0 hδ1
        _ ≤ C_av * (c₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹) := mul_le_mul_of_nonneg_left hexp_inv hC_av.le
        _ = (C_av / c₁) * ((n : ℝ) * δ ^ c.d)⁻¹ := by ring
    calc ∫ x in G_goodᶜ, condRisk x ∂(designPiMeasure θ.p n)
        ≤ ∫ _ in G_goodᶜ, ((c.vMax - c.vMin) ^ 2) ∂(designPiMeasure θ.p n) :=
          integral_mono_ae hcondRisk_int.integrableOn (integrable_const _)
            (Filter.Eventually.of_forall hcond_le_max)
      _ = (c.vMax - c.vMin) ^ 2 * (designPiMeasure θ.p n).real G_goodᶜ := by
          rw [integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
            smul_eq_mul, mul_comm]
      _ ≤ (c.vMax - c.vMin) ^ 2 * ((C_av / c₁) * ((n : ℝ) * δ ^ c.d)⁻¹) :=
          mul_le_mul_of_nonneg_left hbad_prob (sq_nonneg _)
      _ = (c.vMax - c.vMin) ^ 2 * (C_av / c₁) * ((n : ℝ) * δ ^ c.d)⁻¹ := by ring
  have hsplit : ∫ x, condRisk x ∂(designPiMeasure θ.p n) =
      ∫ x in G_good, condRisk x ∂(designPiMeasure θ.p n) +
        ∫ x in G_goodᶜ, condRisk x ∂(designPiMeasure θ.p n) :=
    (integral_add_compl hG_meas hcondRisk_int).symm
  rw [hsplit]
  have hterm_bad : (c.vMax - c.vMin) ^ 2 * (C_av / c₁) * ((n : ℝ) * δ ^ c.d)⁻¹ ≤
      (c.vMax - c.vMin) ^ 2 * (C_av / c₁) *
        (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  linarith [hint_good, hint_bad, hterm_bad,
    show C_upp * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) =
      B_good + (c.vMax - c.vMin) ^ 2 * (C_av / c₁) *
        (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) by
      dsimp [C_upp, B_good]; ring]

end Papers.arxiv_2609_08783
