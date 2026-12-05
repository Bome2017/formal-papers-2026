module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.MainProofHelpers

/-!
# Unified Convergence-Rate Assembly (`expected_l2Error_le_of_cover`)

This module combines the 5-term `L²` risk decomposition (`integral_l2Error_eq_sum_riskTerms`),
Steps 1–2 Armijo path bounds (`step2_evalNet_mem_maskedBoundedNetClass`), Step 4 truncation bounds
(`integral_riskTerm1_le`, `integral_riskTerm3_le`), Step 5 bad-sample tail bounds
(`integral_riskTerm5_le`), Step 6 covering-number concentration bounds, Step 7 optimization
bounds (`step7_riskTerm4_le`), and finite-prefix absorption into a single unified convergence-rate
theorem `expected_l2Error_le_of_cover` used by both `th3` and `th4`.
-/

public section

namespace Papers.arxiv_2608_25743

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section UnifiedConvergenceRate

private lemma integral_snd_comp_eq_of_map_prod_eq {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β}
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (hmap : μ₁.map (fun ω ↦ (X₁ ω, Y₁ ω)) = μ₂.map (fun ω ↦ (X₂ ω, Y₂ ω)))
    {f : β → ℝ} (hf : Measurable f) :
    ∫ ω, f (Y₁ ω) ∂μ₁ = ∫ ω, f (Y₂ ω) ∂μ₂ := by
  have hm : Measurable (fun q : α × β ↦ f q.2) := hf.comp measurable_snd
  rw [← integral_map (hX₁.prodMk hY₁).aemeasurable hm.aestronglyMeasurable, hmap,
    integral_map (hX₂.prodMk hY₂).aemeasurable hm.aestronglyMeasurable]

private lemma integral_sq_le_div_of_exp_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 M_exp : ℝ} (hc2 : 0 < c2) (hY0 : Measurable Y0)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ)
    (hexp_le : ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ ≤ M_exp) :
    ∫ ω, Y0 ω ^ 2 ∂μ ≤ M_exp / c2 := by
  have hsq_int : Integrable (fun ω ↦ Y0 ω ^ 2) μ := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hpt : ∀ ω, Y0 ω ^ 2 ≤ Real.exp (c2 * Y0 ω ^ 2) / c2 := fun ω ↦ by
    have h1 : c2 * Y0 ω ^ 2 ≤ Real.exp (c2 * Y0 ω ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c2 * Y0 ω ^ 2))
    rw [le_div_iff₀ hc2, mul_comm]
    exact h1
  calc ∫ ω, Y0 ω ^ 2 ∂μ
      ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) / c2 ∂μ := integral_mono hsq_int (hexp.div_const c2) hpt
    _ = (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) / c2 := integral_div c2 _
    _ ≤ M_exp / c2 := div_le_div_of_nonneg_right hexp_le hc2.le

private lemma expected_l2Error_term4_step {Ω_n : Type*} [MeasurableSpace Ω_n]
    {μ_n : Measure Ω_n} {d dEff L r r_n_val n logPow W_exp : ℕ}
    (hL : 1 ≤ L) (hlogPow : 3 ≤ logPow)
    {p C c2 α c1 B c4 c_fail c_err c_w M_m M_exp M_Y2 : ℝ}
    (hp : 0 < p) (hc2 : 0 < c2) (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2) (hB : 1 ≤ B)
    (hM_exp_nn : 0 ≤ M_exp) (hM_Y2_nn : 0 ≤ M_Y2)
    (hn3 : 3 ≤ n) (hc1_log : 2 / c1 ≤ Real.log (n : ℝ))
    (hcw_le_n : c_w ≤ (n : ℝ))
    (hCLcw_le_n :
      Real.sqrt (step7GradLipConst d L r (max α 1)) * (B + 2) ^ (2 * L) * 2 * c_w ≤ (n : ℝ))
    (hrn_lo : (n : ℝ) ^ (2 * W_exp + 2) ≤ (r_n_val : ℝ))
    {X0_n : Ω_n → EuclideanSpace ℝ (Fin d)} {Y0_n : Ω_n → ℝ}
    {X_n : Fin n → Ω_n → EuclideanSpace ℝ (Fin d)} {Y_n : Fin n → Ω_n → ℝ}
    {w0_n : Ω_n → WeightVec d L r_n_val} {mask_n : Ω_n → PruneMask L r_n_val}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg_n : IsRegressionSetting μ_n p C c2 α
      (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))))
      B r X0_n Y0_n X_n Y_n w0_n mask_n m)
    (hexp_le : ∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n ≤ M_exp)
    (hY2_le : ∫ ω, Y0_n ω ^ 2 ∂μ_n ≤ M_Y2)
    (hm_bd : ∀ x ∈ closedCube d (max α 1), |m x| ≤ M_m)
    (happrox_n : ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
      (w0' : Ω' → WeightVec d L r_n_val) (mask' : Ω' → PruneMask L r_n_val),
      IsUniformWeightInit μ'
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ)))) B w0' →
      IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
      ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n_val → ℝ), MeasurableSet goodEvent ∧
        μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
        Measurable wStar ∧
        (∀ ω, ∑ k : Fin r_n_val, (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ)) ∧
        (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n_val,
          wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
            c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))))
    {mn : Ω_n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun q : Ω_n × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ c1 * Real.log (n : ℝ))
    (hstep7 : ∀ (outW : Ω_n → Fin r_n_val → ℝ) (ω : Ω_n),
      IsActiveBoundedBy (mask_n ω) r → IsZeroOutputInit (w0_n ω) →
      (∀ l i k, |w0_n ω (.hiddenW l i k)| ≤ B) →
      (∀ i : Fin n, X_n i ω ∈ closedCube d (max α 1)) →
      ∑ k : Fin r_n_val, (outW ω k) ^ 2 ≤ 1 →
      (∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n_val,
        outW ω k * evalLayerNet (pruneProj (mask_n ω) (w0_n ω)) (L - 1) k x - m x| ≤
          c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) →
      Real.sqrt (step7GradLipConst d L r (max α 1)) * Real.sqrt (r_n_val : ℝ) *
        (B + 2) ^ (2 * L) * 2 * (∑ k : Fin r_n_val, (outW ω k) ^ 2) ≤ c1 * Real.log (n : ℝ) →
      riskTerm4 Y_n X_n m (c1 * Real.log (n : ℝ)) mn ω ≤
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((evalNet (withOutputWeights (pruneProj (mask_n ω) (w0_n ω)) (outW ω)) (X_n i ω) -
            Y_n i ω) ^ 2 - (m (X_n i ω) - Y_n i ω) ^ 2)) +
          2 * (5 * (c1 * Real.log (n : ℝ)) *
            (Real.sqrt (step7GradLipConst d L r (max α 1)) * Real.sqrt (r_n_val : ℝ) *
              (B + 2) ^ (2 * L) * 2) + 1 / 2) *
            ∑ k : Fin r_n_val, (outW ω k) ^ 2 +
          (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y_n i ω ^ 2) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X_n i ω) - Y_n i ω) ^ 2) *
            (goodSampleEvent Y_n (c1 * Real.log (n : ℝ)))ᶜ.indicator (fun _ ↦ 1) ω) :
    let a := max α 1
    let C_Lip := Real.sqrt (step7GradLipConst d L r a) * (B + 2) ^ (2 * L) * 2
    let C_T4_fail := 8 * c1 ^ 2 * (2 * Real.exp ((c_fail + 1 + 1) ^ 2))
    let C_T4 := 2 * c_err ^ 2 + 10 * c1 * C_Lip * c_w + c_w + 2 * M_Y2 +
      (4 * M_m ^ 2 + 16 / c2) * M_exp + C_T4_fail
    ∫ ω, riskTerm4 Y_n X_n m (c1 * Real.log (n : ℝ)) mn ω ∂μ_n ≤
      C_T4 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
  intro a C_Lip C_T4_fail C_T4
  have ha1 : 1 ≤ a := le_max_right α 1
  have hn2 : 2 ≤ n := by omega
  have hn1_nat : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1_nat
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le' hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog1]
  let β : ℝ := c1 * Real.log (n : ℝ)
  have hβ2 : 2 ≤ β := by
    calc (2 : ℝ) = c1 * (2 / c1) := (mul_div_cancel₀ 2 hc1_pos.ne').symm
      _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hc1_log hc1_pos.le
  have hβ1 : 1 ≤ β := by linarith only [hβ2]
  have hβ_nn : 0 ≤ β := by linarith only [hβ1]
  rcases id hreg_n with ⟨hprob_n, hX0_n, hY0_n, hX_n, hY_n, _, hmap_n, hcube_n, hexp_n, hm_smooth,
    hm_cond_n, hw0_n, hmask_n, hind_wm_n, hind_wsamp_n⟩
  have hm_meas : Measurable m := hm_smooth.measurable
  have hY0_sq_n : Integrable (fun ω ↦ Y0_n ω ^ 2) μ_n :=
    integrable_sq_of_exp_sq hY0_n hc2 hexp_n
  have hm_bd_alpha : ∀ x ∈ closedCube d α, |m x| ≤ M_m := fun x hx ↦
    hm_bd x fun i ↦ ⟨(neg_le_neg (le_max_left α 1)).trans (hx i).1,
      (hx i).2.trans (le_max_left α 1)⟩
  have hn_inv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    rw [← Real.rpow_neg_one (n : ℝ)]
    have hlt1 : -(1 : ℝ) ≤ -(2 * p) / (2 * p + (dEff : ℝ)) := by
      have hpos : 0 < 2 * p + (dEff : ℝ) := by positivity
      have hnum : -(2 * p + (dEff : ℝ)) ≤ -(2 * p) := by
        linarith only [(Nat.cast_nonneg dEff : (0 : ℝ) ≤ (dEff : ℝ))]
      rw [le_div_iff₀ hpos, neg_one_mul]
      exact hnum
    exact Real.rpow_le_rpow_of_exponent_le hn1 hlt1
  have hlog_pow_le : ∀ k : ℕ, k ≤ logPow → (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ logPow :=
    fun k hk ↦ pow_le_pow_right₀ hlog1 hk
  have hrn_W : (n : ℝ) ^ W_exp ≤ (r_n_val : ℝ) :=
    (pow_le_pow_right₀ hn1 (by omega : W_exp ≤ 2 * W_exp + 2)).trans hrn_lo
  have hrn1 : 1 ≤ r_n_val := by
    have h1_le : (1 : ℝ) ≤ (r_n_val : ℝ) := (one_le_pow₀ hn1).trans hrn_W
    exact_mod_cast h1_le
  let Φ : Ω_n → WeightVec d L r_n_val × PruneMask L r_n_val := fun ω ↦ (w0_n ω, mask_n ω)
  have hΦ : Measurable Φ := hw0_n.1.prodMk hmask_n.1
  let μ_wm := μ_n.map Φ
  have hprob_wm : IsProbabilityMeasure μ_wm :=
    isProbabilityMeasure_map_of_aemeasurable hΦ.aemeasurable
  obtain ⟨hw0_wm, hmask_wm, hind_wm'⟩ := isUniformWeightInit_map_prod hw0_n hmask_n hind_wm_n
  obtain ⟨goodEvent₀, wStar₀, hgood0_meas, hfail0, hwStar0_meas, hw_norm0, herr0⟩ :=
    happrox_n μ_wm Prod.fst Prod.snd hw0_wm hmask_wm hind_wm'
  let goodEvent : Set Ω_n := Φ ⁻¹' goodEvent₀
  have hgood_meas : MeasurableSet goodEvent := hgood0_meas.preimage hΦ
  let outW : Ω_n → Fin r_n_val → ℝ := wStar₀ ∘ Φ
  have hrn_pos : (0 : ℝ) < r_n_val := Nat.cast_pos.mpr hrn1
  have hc_w_nn : 0 ≤ c_w := by
    have ⟨ω₀⟩ : Nonempty Ω_n := by
      by_contra hne
      have hempty : (Set.univ : Set Ω_n) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hne ⟨x⟩
      have huniv := hprob_n.measure_univ
      rw [hempty, measure_empty] at huniv
      exact zero_ne_one huniv
    have h1 : 0 ≤ c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ) :=
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (hw_norm0 (Φ ω₀))
    have h2 : 0 ≤ c_w * (n : ℝ) ^ W_exp := by
      simpa only [zero_mul] using (le_div_iff₀ hrn_pos).mp h1
    exact nonneg_of_mul_nonneg_left h2 (pow_pos hn_pos W_exp)
  have hw_sum_le : ∀ z : WeightVec d L r_n_val × PruneMask L r_n_val,
      ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2 ≤ c_w / (n : ℝ) := fun z ↦ by
    have h1 := hw_norm0 z
    have hrn_ge_w1 : (n : ℝ) ^ (W_exp + 1) ≤ (r_n_val : ℝ) :=
      (pow_le_pow_right₀ hn1 (by omega : W_exp + 1 ≤ 2 * W_exp + 2)).trans hrn_lo
    calc ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2
        ≤ c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ) := h1
      _ ≤ c_w * (n : ℝ) ^ W_exp / (n : ℝ) ^ (W_exp + 1) := by gcongr
      _ = c_w / (n : ℝ) := by
          rw [pow_succ]
          have hnw_ne : (n : ℝ) ^ W_exp ≠ 0 := pow_ne_zero _ hn_pos.ne'
          field_simp [hn_pos.ne', hnw_ne]
  have hsqrt_sum_le : ∀ z : WeightVec d L r_n_val × PruneMask L r_n_val,
      Real.sqrt (r_n_val : ℝ) * ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2 ≤ c_w / (n : ℝ) := fun z ↦ by
    have hsqrt_rn_ge : (n : ℝ) ^ (W_exp + 1) ≤ Real.sqrt (r_n_val : ℝ) := by
      have hsq : ((n : ℝ) ^ (W_exp + 1)) ^ 2 ≤ (r_n_val : ℝ) := by
        calc ((n : ℝ) ^ (W_exp + 1)) ^ 2
            = (n : ℝ) ^ (2 * W_exp + 2) := by rw [← pow_mul]; congr 1; omega
          _ ≤ (r_n_val : ℝ) := hrn_lo
      exact Real.le_sqrt_of_sq_le hsq
    calc Real.sqrt (r_n_val : ℝ) * ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2
        ≤ Real.sqrt (r_n_val : ℝ) * (c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ)) :=
          mul_le_mul_of_nonneg_left (hw_norm0 z) (Real.sqrt_nonneg _)
      _ = c_w * (n : ℝ) ^ W_exp / Real.sqrt (r_n_val : ℝ) := by
          have hsq : Real.sqrt (r_n_val : ℝ) * Real.sqrt (r_n_val : ℝ) = (r_n_val : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hs_ne : Real.sqrt (r_n_val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hrn_pos).ne'
          calc Real.sqrt (r_n_val : ℝ) * (c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ))
              = Real.sqrt (r_n_val : ℝ) * (c_w * (n : ℝ) ^ W_exp /
                  (Real.sqrt (r_n_val : ℝ) * Real.sqrt (r_n_val : ℝ))) := by rw [hsq]
            _ = c_w * (n : ℝ) ^ W_exp / Real.sqrt (r_n_val : ℝ) := by field_simp [hs_ne]
      _ ≤ c_w * (n : ℝ) ^ W_exp / (n : ℝ) ^ (W_exp + 1) := by gcongr
      _ = c_w / (n : ℝ) := by
          rw [pow_succ]
          have hnw_ne : (n : ℝ) ^ W_exp ≠ 0 := pow_ne_zero _ hn_pos.ne'
          field_simp [hn_pos.ne', hnw_ne]
  have hM_g : ∀ z : WeightVec d L r_n_val × PruneMask L r_n_val,
      ∀ x : EuclideanSpace ℝ (Fin d),
        |evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x| ≤
          Real.sqrt (r_n_val : ℝ) := fun z x ↦ by
    have h1 := abs_evalNet_le (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x
    have h2 : ∑ k : Fin r_n_val,
        |(withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) (.outputW k)| =
        ∑ k : Fin r_n_val, |wStar₀ z k| :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    have h3 : ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2 ≤ 1 :=
      (hw_sum_le z).trans ((div_le_one hn_pos).mpr hcw_le_n)
    have h4 : ∑ k : Fin r_n_val, |wStar₀ z k| ≤ Real.sqrt (r_n_val : ℝ) := by
      have hdiff : (0 : ℝ) ≤ ∑ j : Fin r_n_val, ∑ k : Fin r_n_val,
          (|wStar₀ z j| - |wStar₀ z k|) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hexp : (∑ j : Fin r_n_val, ∑ k : Fin r_n_val,
          (|wStar₀ z j| - |wStar₀ z k|) ^ 2) =
          2 * ((r_n_val : ℝ) * ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2 -
            (∑ k : Fin r_n_val, |wStar₀ z k|) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          sq_abs, sq]
        rw [← Finset.mul_sum]
        ring
      have hsq : (∑ k : Fin r_n_val, |wStar₀ z k|) ^ 2 ≤
          (r_n_val : ℝ) * ∑ k : Fin r_n_val, (wStar₀ z k) ^ 2 := by
        linarith only [hdiff, hexp]
      exact Real.le_sqrt_of_sq_le (hsq.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h3))
    exact h1.trans (h2 ▸ h4)
  have herr_L2 : ∀ z ∈ goodEvent₀,
      ∫ x, (evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x - m x) ^ 2
        ∂(μ_n.map X0_n) ≤ (c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) ^ 2 := by
    intro z hz
    have hae : ∀ᵐ x ∂(μ_n.map X0_n),
        (evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x - m x) ^ 2 ≤
          (c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) ^ 2 := by
      have hae0 := ae_mem_closedCube_of_map_eq_one hcube_n
      have hpre : {x | ¬ (x ∈ closedCube d a)} ⊆ {x | ¬ (x ∈ closedCube d α)} :=
        Set.compl_subset_compl.mpr fun x hx j ↦
          ⟨(neg_le_neg (le_max_left α 1)).trans (hx j).1,
            (hx j).2.trans (le_max_left α 1)⟩
      have hae_a : ∀ᵐ x ∂(μ_n.map X0_n), x ∈ closedCube d a :=
        ae_iff.mpr (measure_mono_null hpre (ae_iff.mp hae0))
      filter_upwards [hae_a] with x hx
      have hpt := herr0 z hz x hx
      have heq : evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x =
          ∑ k : Fin r_n_val, wStar₀ z k * evalLayerNet (pruneProj z.2 z.1) (L - 1) k x :=
        evalNet_withOutputWeights hL (pruneProj z.2 z.1) (wStar₀ z) x
      rw [heq, ← sq_abs (_ - m x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
    have hint_lhs : Integrable (fun x ↦
        (evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x - m x) ^ 2)
        (μ_n.map X0_n) := by
      have hg_cont : Continuous (evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z))) :=
        (contDiff_evalNet_x _).continuous
      have hm_sq_n : Integrable (fun x ↦ m x ^ 2) (μ_n.map X0_n) :=
        integrable_sq_of_condExp hX0_n hY0_n hY0_sq_n hm_meas hm_cond_n
      refine ((integrable_const (2 * Real.sqrt (r_n_val : ℝ) ^ 2)).add
        (hm_sq_n.const_mul 2)).mono'
        ((hg_cont.measurable.sub hm_meas).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x ^ 2 ≤
          Real.sqrt (r_n_val : ℝ) ^ 2 := by
        rw [← sq_abs (evalNet _ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_g z x) 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (evalNet (withOutputWeights (pruneProj z.2 z.1) (wStar₀ z)) x + m x)]
    have hconst_int : ∫ _ : EuclideanSpace ℝ (Fin d),
        (c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) ^ 2 ∂(μ_n.map X0_n) =
        (c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) ^ 2 := by
      rw [integral_const, smul_eq_mul, Measure.real_def,
        Measure.map_apply hX0_n MeasurableSet.univ, Set.preimage_univ, hprob_n.measure_univ,
        ENNReal.toReal_one, one_mul]
    exact (integral_mono_ae hint_lhs (integrable_const _) hae).trans_eq hconst_int
  obtain ⟨hpart1_int, hpart1_le⟩ := step7_goodEvent_excess_le hX0_n hY0_n hY0_sq_n hX_n hY_n
    hmap_n hm_meas hm_cond_n hw0_n.1 hmask_n.1 hind_wsamp_n hgood0_meas hwStar0_meas
    hM_g herr_L2
  obtain ⟨hpart4_int, hpart4_le⟩ := step7_badSample_tail_le hreg_n hc2 hn2 hβ_nn hm_bd_alpha
  have hX_ae : ∀ᵐ ω ∂μ_n, ∀ i : Fin n, X_n i ω ∈ closedCube d a := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hmap_x : μ_n.map (X_n i) = μ_n.map X0_n := by
      have h1 : X_n i = Prod.fst ∘ fun ω ↦ (X_n i ω, Y_n i ω) := rfl
      have h0 : X0_n = Prod.fst ∘ fun ω ↦ (X0_n ω, Y0_n ω) := rfl
      rw [h1, h0, ← Measure.map_map measurable_fst ((hX_n i).prodMk (hY_n i)),
        ← Measure.map_map measurable_fst (hX0_n.prodMk hY0_n), hmap_n i]
    have hae0 := ae_mem_closedCube_of_map_eq_one hcube_n
    have hpre_i : {ω | ¬ (X_n i ω ∈ closedCube d a)} = X_n i ⁻¹' (closedCube d a)ᶜ := rfl
    have hsub_compl : (closedCube d a)ᶜ ⊆ (closedCube d α)ᶜ :=
      Set.compl_subset_compl.mpr fun x hx j ↦
        ⟨(neg_le_neg (le_max_left α 1)).trans (hx j).1,
          (hx j).2.trans (le_max_left α 1)⟩
    rw [hpre_i, ← Measure.map_apply (hX_n i) (measurableSet_closedCube d a).compl, hmap_x]
    exact measure_mono_null hsub_compl (ae_iff.mp hae0)
  let C_n : ℝ := Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n_val : ℝ) *
    (B + 2) ^ (2 * L) * 2
  let part1 : Ω_n → ℝ := fun ω ↦ 2 * goodEvent.indicator (fun ω' ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((evalNet (withOutputWeights (pruneProj (mask_n ω') (w0_n ω')) (outW ω')) (X_n i ω') -
        Y_n i ω') ^ 2 - (m (X_n i ω') - Y_n i ω') ^ 2)) ω
  let part2 : Ω_n → ℝ := fun ω ↦ goodEvent.indicator (fun ω' ↦
    2 * (5 * β * C_n + 1 / 2) * ∑ k : Fin r_n_val, (outW ω' k) ^ 2) ω
  let part3 : Ω_n → ℝ := fun ω ↦ (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y_n i ω ^ 2)
  let part4 : Ω_n → ℝ := fun ω ↦ 2 * (((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X_n i ω) - Y_n i ω) ^ 2) *
    (goodSampleEvent Y_n β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)
  let part5 : Ω_n → ℝ := fun ω ↦ goodEventᶜ.indicator (fun _ ↦ 8 * β ^ 2) ω
  have hp1_int : Integrable part1 μ_n := by
    have heq : part1 = fun ω ↦ (2 * (n : ℝ)⁻¹) * ∑ i : Fin n,
        goodEvent.indicator (fun ω' ↦
          (evalNet (withOutputWeights (pruneProj (mask_n ω') (w0_n ω')) (outW ω'))
            (X_n i ω') - Y_n i ω') ^ 2 - (m (X_n i ω') - Y_n i ω') ^ 2) ω := by
      ext ω; by_cases hω : ω ∈ goodEvent <;> simp [part1, hω, mul_assoc]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hpart1_int i).const_mul _
  have hp2_int : Integrable part2 μ_n := by
    have hm_p2 : Measurable part2 := by
      have hm_in : Measurable (fun ω' ↦
          2 * (5 * β * C_n + 1 / 2) * ∑ k : Fin r_n_val, (outW ω' k) ^ 2) :=
        (Finset.measurable_sum Finset.univ fun k _ ↦
          ((measurable_pi_apply k).comp (hwStar0_meas.comp hΦ)).pow_const 2).const_mul _
      exact hm_in.indicator hgood_meas
    refine (integrable_const (2 * (5 * β * C_n + 1 / 2) * (c_w / (n : ℝ)))).mono'
      hm_p2.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ part2 ω := indicator_nonneg (fun _ _ ↦ by positivity) _
    rw [Real.norm_of_nonneg hnn]
    by_cases hω : ω ∈ goodEvent
    · simp only [part2, hω, indicator_of_mem]
      exact mul_le_mul_of_nonneg_left (hw_sum_le (Φ ω)) (by positivity)
    · simp only [part2, hω, not_false_eq_true, indicator_of_notMem]
      positivity
  have hYi_sq_n : ∀ i : Fin n, Integrable (fun ω ↦ Y_n i ω ^ 2) μ_n := fun i ↦
    integrable_sq_of_map_prod_eq hX0_n hY0_n (hX_n i) (hY_n i) (hmap_n i) hY0_sq_n
  have hp3_int : Integrable part3 μ_n :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hYi_sq_n i).const_mul _).const_mul _
  have hp4_int : Integrable part4 μ_n := hpart4_int.const_mul 2
  have hp5_int : Integrable part5 μ_n :=
    (integrable_const (8 * β ^ 2)).indicator hgood_meas.compl
  have hae_dom : ∀ᵐ ω ∂μ_n,
      riskTerm4 Y_n X_n m β mn ω ≤
        part1 ω + part2 ω + part3 ω + part4 ω + part5 ω := by
    filter_upwards [hw0_n.2.1, hmask_n.2.1, hX_ae] with ω hw0_supp hmask_ex hX_cube
    have hp3_nn : 0 ≤ part3 ω := by dsimp only [part3]; positivity
    have hp4_nn : 0 ≤ part4 ω := by
      dsimp only [part4]
      exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    by_cases hω : ω ∈ goodEvent
    · have hω0 : Φ ω ∈ goodEvent₀ := hω
      have hout_sq : ∑ k : Fin r_n_val, (outW ω k) ^ 2 ≤ 1 :=
        (hw_sum_le (Φ ω)).trans ((div_le_one hn_pos).mpr hcw_le_n)
      have hCn_bd : Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n_val : ℝ) *
          (B + 2) ^ (2 * L) * 2 * (∑ k : Fin r_n_val, (outW ω k) ^ 2) ≤ β := by
        have h1 : Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n_val : ℝ) *
            (B + 2) ^ (2 * L) * 2 * (∑ k : Fin r_n_val, (outW ω k) ^ 2) =
            C_Lip * (Real.sqrt (r_n_val : ℝ) * ∑ k : Fin r_n_val, (outW ω k) ^ 2) := by
          dsimp only [C_Lip]; ring
        rw [h1]
        have hC_Lip_nn : 0 ≤ C_Lip := by dsimp only [C_Lip]; positivity
        have h2 : C_Lip * (Real.sqrt (r_n_val : ℝ) * ∑ k : Fin r_n_val, (outW ω k) ^ 2) ≤
            C_Lip * c_w / (n : ℝ) :=
          (mul_le_mul_of_nonneg_left (hsqrt_sum_le (Φ ω)) hC_Lip_nn).trans_eq (by ring)
        exact (h2.trans ((div_le_one hn_pos).mpr hCLcw_le_n)).trans hβ1
      have hstep7_ω := hstep7 outW ω hmask_ex.isActiveBoundedBy hw0_supp.1
        (fun l i k ↦ abs_le.mpr (hw0_supp.2.2.2.1 l i k)) hX_cube hout_sq
        (fun x hx ↦ herr0 (Φ ω) hω0 x hx) hCn_bd
      have hp5_nn : 0 ≤ part5 ω := by simp [part5, hω]
      have heq12 : part1 ω + part2 ω + part3 ω + part4 ω =
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ((evalNet (withOutputWeights (pruneProj (mask_n ω) (w0_n ω)) (outW ω))
              (X_n i ω) - Y_n i ω) ^ 2 - (m (X_n i ω) - Y_n i ω) ^ 2)) +
            2 * (5 * β * C_n + 1 / 2) * (∑ k : Fin r_n_val, (outW ω k) ^ 2) +
            (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y_n i ω ^ 2) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X_n i ω) - Y_n i ω) ^ 2) *
              (goodSampleEvent Y_n β)ᶜ.indicator (fun _ ↦ 1) ω := by
        simp only [part1, part2, part3, part4, hω, indicator_of_mem]
        ring
      linarith only [hstep7_ω, heq12, hp3_nn, hp4_nn, hp5_nn]
    · have hnot_c : ω ∈ goodEventᶜ := hω
      have hp1_zero : part1 ω = 0 := by simp [part1, hω]
      have hp2_zero : part2 ω = 0 := by simp [part2, hω]
      have hp5_val : part5 ω = 8 * β ^ 2 := by simp [part5, hnot_c]
      have h8 := riskTerm4_le_eight_mul_sq Y_n X_n m hβ1 mn hmn_bd ω
      linarith only [h8, hp1_zero, hp2_zero, hp5_val, hp3_nn, hp4_nn]
  have hint_rt4 := (integrable_riskTerms hreg_n hc2 hβ_nn hmn_meas hmn_bd).2.2.2.2.1
  have hmono := integral_mono_ae hint_rt4
    ((((hp1_int.add hp2_int).add hp3_int).add hp4_int).add hp5_int) hae_dom
  dsimp only [Pi.add_apply] at hmono
  have hint1234 : Integrable (fun x ↦ part1 x + part2 x + part3 x + part4 x) μ_n :=
    ((hp1_int.add hp2_int).add hp3_int).add hp4_int
  have hint123 : Integrable (fun x ↦ part1 x + part2 x + part3 x) μ_n :=
    (hp1_int.add hp2_int).add hp3_int
  have hint12 : Integrable (fun x ↦ part1 x + part2 x) μ_n := hp1_int.add hp2_int
  rw [integral_add hint1234 hp5_int, integral_add hint123 hp4_int,
    integral_add hint12 hp3_int, integral_add hp1_int hp2_int] at hmono
  have hb1 : ∫ ω, part1 ω ∂μ_n ≤
      2 * c_err ^ 2 * (Real.log (n : ℝ)) ^ logPow *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have h1 : ∫ ω, part1 ω ∂μ_n ≤
        2 * (c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) ^ 2 := by
      dsimp only [part1]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hpart1_le zero_le_two
    have hrpow_sq : ((n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) ^ 2 =
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rw [mul_pow, hrpow_sq] at h1
    calc ∫ ω, part1 ω ∂μ_n
        ≤ 2 * (c_err ^ 2 * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ)))) := h1
      _ = 2 * c_err ^ 2 * 1 * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by ring
      _ ≤ 2 * c_err ^ 2 * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
          gcongr; exact one_le_pow₀ hlog1
  have hb2 : ∫ ω, part2 ω ∂μ_n ≤
      (10 * c1 * C_Lip * c_w + c_w) * (Real.log (n : ℝ)) ^ logPow *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have hpt2 : ∀ ω, part2 ω ≤ (10 * c1 * C_Lip * c_w + c_w) * Real.log (n : ℝ) * (n : ℝ)⁻¹ :=
      fun ω ↦ by
      by_cases hω : ω ∈ goodEvent
      · simp only [part2, hω, indicator_of_mem]
        have hCn_eq : C_n = C_Lip * Real.sqrt (r_n_val : ℝ) := by dsimp only [C_n, C_Lip]; ring
        rw [hCn_eq]
        calc 2 * (5 * β * (C_Lip * Real.sqrt (r_n_val : ℝ)) + 1 / 2) *
              ∑ k : Fin r_n_val, (outW ω k) ^ 2
            = 10 * β * C_Lip * (Real.sqrt (r_n_val : ℝ) * ∑ k : Fin r_n_val, (outW ω k) ^ 2) +
                ∑ k : Fin r_n_val, (outW ω k) ^ 2 := by ring
          _ ≤ 10 * β * C_Lip * (c_w / (n : ℝ)) + c_w / (n : ℝ) := by
              gcongr
              · exact hsqrt_sum_le (Φ ω)
              · exact hw_sum_le (Φ ω)
          _ = 10 * c1 * C_Lip * c_w * Real.log (n : ℝ) * (n : ℝ)⁻¹ +
                c_w * 1 * (n : ℝ)⁻¹ := by dsimp only [β]; ring
          _ ≤ 10 * c1 * C_Lip * c_w * Real.log (n : ℝ) * (n : ℝ)⁻¹ +
                c_w * Real.log (n : ℝ) * (n : ℝ)⁻¹ := by gcongr
          _ = (10 * c1 * C_Lip * c_w + c_w) * Real.log (n : ℝ) * (n : ℝ)⁻¹ := by ring
      · simp only [part2, hω, not_false_eq_true, indicator_of_notMem]
        positivity
    have hconst2 : ∫ _ : Ω_n, (10 * c1 * C_Lip * c_w + c_w) * Real.log (n : ℝ) * (n : ℝ)⁻¹
        ∂μ_n = (10 * c1 * C_Lip * c_w + c_w) * Real.log (n : ℝ) * (n : ℝ)⁻¹ := by
      simp [Measure.real_def, measure_univ]
    have hint2 := (integral_mono hp2_int (integrable_const _) hpt2).trans_eq hconst2
    calc ∫ ω, part2 ω ∂μ_n
        ≤ (10 * c1 * C_Lip * c_w + c_w) * (Real.log (n : ℝ)) ^ 1 * (n : ℝ)⁻¹ := by
          simpa only [pow_one] using hint2
      _ ≤ (10 * c1 * C_Lip * c_w + c_w) * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
          gcongr; omega
  have hb3 : ∫ ω, part3 ω ∂μ_n ≤
      2 * M_Y2 * (Real.log (n : ℝ)) ^ logPow *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have hint_sum : ∫ ω, ∑ i : Fin n, Y_n i ω ^ 2 ∂μ_n ≤ (n : ℝ) * M_Y2 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hYi_sq_n i]
      have hterm_y2 : ∀ i : Fin n, ∫ ω, Y_n i ω ^ 2 ∂μ_n = ∫ ω, Y0_n ω ^ 2 ∂μ_n := fun i ↦
        integral_snd_comp_eq_of_map_prod_eq (hX_n i) (hY_n i) hX0_n hY0_n (hmap_n i)
          (continuous_id.pow 2).measurable
      simp only [hterm_y2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
    have h3_le : ∫ ω, part3 ω ∂μ_n ≤ 2 * M_Y2 * (n : ℝ)⁻¹ := by
      dsimp only [part3]
      rw [integral_const_mul, integral_const_mul]
      calc (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∫ ω, ∑ i : Fin n, Y_n i ω ^ 2 ∂μ_n)
          ≤ (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ((n : ℝ) * M_Y2)) := by gcongr
        _ = 2 * M_Y2 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    calc ∫ ω, part3 ω ∂μ_n
        ≤ 2 * M_Y2 * (n : ℝ)⁻¹ := h3_le
      _ = 2 * M_Y2 * 1 * (n : ℝ)⁻¹ := by ring
      _ ≤ 2 * M_Y2 * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
          gcongr; exact one_le_pow₀ hlog1
  have hb4 : ∫ ω, part4 ω ∂μ_n ≤
      (4 * M_m ^ 2 + 16 / c2) * M_exp * (Real.log (n : ℝ)) ^ logPow *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have hexp_b4 : (n : ℝ) * Real.exp (-c2 * β) ≤ (n : ℝ)⁻¹ := by
      have harg : 2 * Real.log (n : ℝ) ≤ c2 * β := by
        have h1 : 2 * Real.log (n : ℝ) ≤ (c1 * c2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hc1 hlog_pos.le
        have hcalc : c2 * β = (c1 * c2) * Real.log (n : ℝ) := by dsimp only [β]; ring
        linarith
      have hn2_eq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, Real.rpow_def_of_pos hn_pos, mul_comm]
        norm_num
      have hexp2 : Real.exp (-c2 * β) ≤ ((n : ℝ) ^ 2)⁻¹ := by
        rw [hn2_eq, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (n : ℝ) * Real.exp (-c2 * β)
          ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp2 hn_pos.le
        _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    have h4_mul := mul_le_mul_of_nonneg_left hpart4_le zero_le_two
    rw [← integral_const_mul] at h4_mul
    have h4_eq : (fun ω ↦ 2 * (((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X_n i ω) - Y_n i ω) ^ 2) *
        (goodSampleEvent Y_n β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω)) = part4 := rfl
    rw [h4_eq] at h4_mul
    calc ∫ ω, part4 ω ∂μ_n
        ≤ 2 * ((2 * M_m ^ 2 * ((n : ℝ) * Real.exp (-c2 * β)) +
            (4 / c2) * Real.log (n : ℝ) * ((n : ℝ) * Real.exp (-c2 * β)) +
            (4 / c2) * (n : ℝ)⁻¹) * ∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n) := h4_mul
      _ ≤ 2 * ((2 * M_m ^ 2 * ((n : ℝ) * Real.exp (-c2 * β)) +
            (4 / c2) * Real.log (n : ℝ) * ((n : ℝ) * Real.exp (-c2 * β)) +
            (4 / c2) * (n : ℝ)⁻¹) * M_exp) := by gcongr
      _ ≤ 2 * ((2 * M_m ^ 2 * (n : ℝ)⁻¹ +
            (4 / c2) * Real.log (n : ℝ) * (n : ℝ)⁻¹ +
            (4 / c2) * (n : ℝ)⁻¹) * M_exp) := by gcongr
      _ = (4 * M_m ^ 2 * 1 + (8 / c2) * Real.log (n : ℝ) + (8 / c2) * 1) * M_exp *
            (n : ℝ)⁻¹ := by ring
      _ ≤ (4 * M_m ^ 2 * Real.log (n : ℝ) + (8 / c2) * Real.log (n : ℝ) +
            (8 / c2) * Real.log (n : ℝ)) * M_exp * (n : ℝ)⁻¹ := by gcongr
      _ = (4 * M_m ^ 2 + 16 / c2) * M_exp * (Real.log (n : ℝ)) ^ 1 * (n : ℝ)⁻¹ := by ring
      _ ≤ (4 * M_m ^ 2 + 16 / c2) * M_exp * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
          gcongr; omega
  have hb5 : ∫ ω, part5 ω ∂μ_n ≤
      C_T4_fail * (Real.log (n : ℝ)) ^ logPow *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have h5_eq : ∫ ω, part5 ω ∂μ_n = 8 * β ^ 2 * μ_n.real goodEventᶜ := by
      dsimp only [part5]
      rw [MeasureTheory.integral_indicator hgood_meas.compl, setIntegral_const, smul_eq_mul,
        mul_comm]
    have hcompl_eq : μ_n.real goodEventᶜ = μ_wm.real goodEvent₀ᶜ := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply hΦ hgood0_meas.compl]
      rfl
    have hdecay := exp_neg_sq_log_mul_pow_le 2 c_fail 1 hn1_nat
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    calc ∫ ω, part5 ω ∂μ_n
        = 8 * β ^ 2 * μ_wm.real goodEvent₀ᶜ := by rw [h5_eq, hcompl_eq]
      _ ≤ 8 * (c1 * Real.log (n : ℝ)) ^ 2 *
            ((n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2)) := by
          gcongr
      _ = 8 * c1 ^ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ c_fail *
            Real.exp (-(Real.log (n : ℝ)) ^ 2)) := by ring
      _ ≤ 8 * c1 ^ 2 * (((2 : ℕ).factorial : ℝ) * Real.exp ((c_fail + 1 + 1) ^ 2) *
            (n : ℝ) ^ (-(1 : ℝ))) := by gcongr
      _ = C_T4_fail * 1 * (n : ℝ)⁻¹ := by
          dsimp only [C_T4_fail]
          rw [Real.rpow_neg_one, hfac2]
          ring
      _ ≤ C_T4_fail * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
          gcongr; exact one_le_pow₀ hlog1
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5
  refine (hmono.trans hsum).trans_eq ?_
  dsimp only [C_T4]
  ring

private lemma expected_l2Error_tail_step
    {Ω_n : Type*} [MeasurableSpace Ω_n] {μ_n : Measure Ω_n} [IsProbabilityMeasure μ_n]
    {d dEff L r r_n_val n logPow W_exp : ℕ}
    (_hdEff : 1 ≤ dEff) (hL : 1 ≤ L) (_hr : 1 ≤ r) (hlogPow : 3 ≤ logPow)
    {p C c2 α c1 B c4 c_fail c_err c_w M_m M_exp M_Y2 : ℝ}
    (hp : 0 < p) (hc2 : 0 < c2) (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2) (hB : 1 ≤ B)
    (hM_m_nn : 0 ≤ M_m) (hM_exp_nn : 0 ≤ M_exp) (hM_Y2_nn : 0 ≤ M_Y2)
    {X0_n : Ω_n → EuclideanSpace ℝ (Fin d)} {Y0_n : Ω_n → ℝ}
    {X_n : Fin n → Ω_n → EuclideanSpace ℝ (Fin d)} {Y_n : Fin n → Ω_n → ℝ}
    {w0_n : Ω_n → WeightVec d L r_n_val} {mask_n : Ω_n → PruneMask L r_n_val}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (C_2 : ℝ) (hn3 : 3 ≤ n)
    (hreg_n : IsRegressionSetting μ_n p C c2 α
      (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))))
      B r X0_n Y0_n X_n Y_n w0_n mask_n m)
    (hexp_le : ∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n ≤ M_exp)
    (hY2_le : ∫ ω, Y0_n ω ^ 2 ∂μ_n ≤ M_Y2)
    (hm_bd : ∀ x ∈ closedCube d (max α 1), |m x| ≤ M_m)
    (hrn_lo : (n : ℝ) ^ (2 * W_exp + 2) ≤ (r_n_val : ℝ))
    (happrox_n : ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
      (w0' : Ω' → WeightVec d L r_n_val) (mask' : Ω' → PruneMask L r_n_val),
      IsUniformWeightInit μ'
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ)))) B w0' →
      IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
      ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n_val → ℝ), MeasurableSet goodEvent ∧
        μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
        Measurable wStar ∧
        (∀ ω, ∑ k : Fin r_n_val, (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ)) ∧
        (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n_val,
          wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
            c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))))
    (hc1_log : 2 / c1 ≤ Real.log (n : ℝ))
    (hcw_le_n : c_w ≤ (n : ℝ))
    (hCLcw_le_n :
      Real.sqrt (step7GradLipConst d L r (max α 1)) * (B + 2) ^ (2 * L) * 2 * c_w ≤ (n : ℝ))
    (mn : Ω_n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hmn_meas : Measurable (fun q : Ω_n × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ c1 * Real.log (n : ℝ))
    (hT2_le : ∫ ω, riskTerm2 μ_n X0_n Y0_n X_n Y_n (c1 * Real.log (n : ℝ)) mn ω ∂μ_n ≤
      C_2 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))))
    (hstep7 : ∀ (outW : Ω_n → Fin r_n_val → ℝ) (ω : Ω_n),
      IsActiveBoundedBy (mask_n ω) r → IsZeroOutputInit (w0_n ω) →
      (∀ l i k, |w0_n ω (.hiddenW l i k)| ≤ B) →
      (∀ i : Fin n, X_n i ω ∈ closedCube d (max α 1)) →
      ∑ k : Fin r_n_val, (outW ω k) ^ 2 ≤ 1 →
      (∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n_val,
        outW ω k * evalLayerNet (pruneProj (mask_n ω) (w0_n ω)) (L - 1) k x - m x| ≤
          c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) →
      Real.sqrt (step7GradLipConst d L r (max α 1)) * Real.sqrt (r_n_val : ℝ) *
        (B + 2) ^ (2 * L) * 2 * (∑ k : Fin r_n_val, (outW ω k) ^ 2) ≤ c1 * Real.log (n : ℝ) →
      riskTerm4 Y_n X_n m (c1 * Real.log (n : ℝ)) mn ω ≤
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((evalNet (withOutputWeights (pruneProj (mask_n ω) (w0_n ω)) (outW ω)) (X_n i ω) -
            Y_n i ω) ^ 2 - (m (X_n i ω) - Y_n i ω) ^ 2)) +
          2 * (5 * (c1 * Real.log (n : ℝ)) *
            (Real.sqrt (step7GradLipConst d L r (max α 1)) * Real.sqrt (r_n_val : ℝ) *
              (B + 2) ^ (2 * L) * 2) + 1 / 2) *
            ∑ k : Fin r_n_val, (outW ω k) ^ 2 +
          (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y_n i ω ^ 2) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X_n i ω) - Y_n i ω) ^ 2) *
            (goodSampleEvent Y_n (c1 * Real.log (n : ℝ)))ᶜ.indicator (fun _ ↦ 1) ω) :
    let a := max α 1
    let C_Lip := Real.sqrt (step7GradLipConst d L r a) * (B + 2) ^ (2 * L) * 2
    let C_T1 := (3 * c1 + M_m) * (1 + 2 / c2) * M_exp
    let C_T3 := ((8 * c1 * (1 + 2 / c2) + 14 / c2) * M_exp + 3 * M_m ^ 2 + 3 * c1 ^ 2)
    let C_T5 := (2 * c1 ^ 2 + 2 * M_m ^ 2) * M_exp
    let C_T4_fail := 8 * c1 ^ 2 * (2 * Real.exp ((c_fail + 1 + 1) ^ 2))
    let C_T4 := 2 * c_err ^ 2 + 10 * c1 * C_Lip * c_w + c_w + 2 * M_Y2 +
      (4 * M_m ^ 2 + 16 / c2) * M_exp + C_T4_fail
    let C_asymp := C_T1 + C_2 + C_T3 + C_T4 + C_T5
    ∫ ω, ∫ x, (mn ω x - m x) ^ 2 ∂(μ_n.map X0_n) ∂μ_n ≤
      C_asymp * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
  intro a C_Lip C_T1 C_T3 C_T5 C_T4_fail C_T4 C_asymp
  have hn1_nat : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1_nat
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le' hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let β : ℝ := c1 * Real.log (n : ℝ)
  have hβ2 : 2 ≤ β := by
    calc (2 : ℝ) = c1 * (2 / c1) := (mul_div_cancel₀ 2 hc1_pos.ne').symm
      _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hc1_log hc1_pos.le
  have hβ_nn : 0 ≤ β := by linarith
  have hm_bd_alpha : ∀ x ∈ closedCube d α, |m x| ≤ M_m := fun x hx ↦
    hm_bd x fun i ↦ ⟨(neg_le_neg (le_max_left α 1)).trans (hx i).1,
      (hx i).2.trans (le_max_left α 1)⟩
  have hdecomp := integral_l2Error_eq_sum_riskTerms hreg_n hc2 hβ_nn hmn_meas hmn_bd
  have hn_inv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    rw [← Real.rpow_neg_one (n : ℝ)]
    have hlt1 : -(1 : ℝ) ≤ -(2 * p) / (2 * p + (dEff : ℝ)) := by
      have hdEff_nn : (0 : ℝ) ≤ dEff := Nat.cast_nonneg dEff
      rw [le_div_iff₀ (by positivity)]
      linarith only [hdEff_nn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hlt1
  have hlog_pow_le : ∀ k : ℕ, k ≤ logPow → (Real.log (n : ℝ)) ^ k ≤ (Real.log (n : ℝ)) ^ logPow :=
    fun k hk ↦ pow_le_pow_right₀ hlog1 hk
  have hT1_le : ∫ ω, riskTerm1 μ_n X0_n Y0_n Y_n m β mn ω ∂μ_n ≤
      C_T1 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have h1 := integral_riskTerm1_le hreg_n hc2 hβ_nn hM_m_nn hm_bd_alpha hmn_meas hmn_bd
    have hexp_t1 : Real.exp (-c2 * β ^ 2 / 2) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      have harg : 2 * Real.log (n : ℝ) ≤ c2 * β ^ 2 / 2 := by
        have hmul : 4 ≤ (c1 * c2) * β := by nlinarith
        have hmul2 : 4 * Real.log (n : ℝ) ≤ (c1 * c2) * β * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hmul hlog_pos.le
        have hcalc : c2 * β ^ 2 / 2 = (c1 * c2) * β * Real.log (n : ℝ) / 2 := by
          dsimp only [β]; ring
        linarith
      have hn2_eq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, Real.rpow_def_of_pos hn_pos, mul_comm]
        norm_num
      rw [hn2_eq, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlin_t1 : (3 * β + M_m) * ((n : ℝ) ^ 2)⁻¹ ≤ (3 * c1 + M_m) * (n : ℝ)⁻¹ := by
      have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have h3b : 3 * β + M_m ≤ (3 * c1 + M_m) * (n : ℝ) := by
        dsimp only [β]
        nlinarith
      calc (3 * β + M_m) * ((n : ℝ) ^ 2)⁻¹
          ≤ ((3 * c1 + M_m) * (n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right h3b (by positivity)
        _ = (3 * c1 + M_m) * (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne']
    calc ∫ ω, riskTerm1 μ_n X0_n Y0_n Y_n m β mn ω ∂μ_n
        ≤ (3 * β + M_m) * (1 + 2 / c2) * (∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n) *
            Real.exp (-c2 * β ^ 2 / 2) := h1
      _ ≤ (3 * β + M_m) * (1 + 2 / c2) * M_exp * Real.exp (-c2 * β ^ 2 / 2) := by gcongr
      _ ≤ (3 * β + M_m) * (1 + 2 / c2) * M_exp * ((n : ℝ) ^ 2)⁻¹ := by gcongr
      _ = ((3 * β + M_m) * ((n : ℝ) ^ 2)⁻¹) * ((1 + 2 / c2) * M_exp) := by ring
      _ ≤ ((3 * c1 + M_m) * (n : ℝ)⁻¹) * ((1 + 2 / c2) * M_exp) := by gcongr
      _ = C_T1 * (n : ℝ)⁻¹ := by dsimp only [C_T1]; ring
      _ ≤ C_T1 * (1 * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ)))) := by
          rw [one_mul]; gcongr
      _ ≤ C_T1 * ((Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ)))) := by
          gcongr; exact one_le_pow₀ hlog1
      _ = C_T1 * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by ring
  have hT3_le : ∫ ω, riskTerm3 μ_n X0_n Y0_n X_n Y_n m β mn ω ∂μ_n ≤
      C_T3 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have h3 := integral_riskTerm3_le hreg_n hc2 hβ_nn hM_m_nn hm_bd_alpha hmn_meas hmn_bd
    have hexp_t3 : Real.exp (-c2 * β ^ 2 / 4) ≤ (n : ℝ)⁻¹ := by
      have harg : Real.log (n : ℝ) ≤ c2 * β ^ 2 / 4 := by
        have hmul : 4 ≤ (c1 * c2) * β := by nlinarith
        have hmul2 : 4 * Real.log (n : ℝ) ≤ (c1 * c2) * β * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hmul hlog_pos.le
        have hcalc : c2 * β ^ 2 / 4 = (c1 * c2) * β * Real.log (n : ℝ) / 4 := by
          dsimp only [β]; ring
        linarith
      rw [← Real.exp_log hn_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpoly_t3 : (8 * β * (1 + 2 / c2) + 14 / c2) * M_exp + 3 * M_m ^ 2 + 3 * β ^ 2 ≤
        C_T3 * (Real.log (n : ℝ)) ^ 2 := by
      have h1_log : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlog1
      have hterm1 : 8 * β * (1 + 2 / c2) * M_exp ≤
          8 * c1 * (1 + 2 / c2) * M_exp * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [β]
        calc 8 * (c1 * Real.log (n : ℝ)) * (1 + 2 / c2) * M_exp
            = 8 * c1 * (1 + 2 / c2) * M_exp * (Real.log (n : ℝ) * 1) := by ring
          _ ≤ 8 * c1 * (1 + 2 / c2) * M_exp * (Real.log (n : ℝ) * Real.log (n : ℝ)) := by
              gcongr
          _ = 8 * c1 * (1 + 2 / c2) * M_exp * (Real.log (n : ℝ)) ^ 2 := by ring
      have hterm2 : ((14 / c2) * M_exp + 3 * M_m ^ 2) * 1 ≤
          ((14 / c2) * M_exp + 3 * M_m ^ 2) * (Real.log (n : ℝ)) ^ 2 := by
        gcongr
      have hterm3 : 3 * β ^ 2 = 3 * c1 ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [β]; ring
      dsimp only [C_T3]
      linarith only [hterm1, hterm2, hterm3]
    have hC_T3_nn : 0 ≤ C_T3 := by dsimp only [C_T3]; positivity
    calc ∫ ω, riskTerm3 μ_n X0_n Y0_n X_n Y_n m β mn ω ∂μ_n
        ≤ ((8 * β * (1 + 2 / c2) + 14 / c2) * (∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n) +
            3 * M_m ^ 2 + 3 * β ^ 2) * Real.exp (-c2 * β ^ 2 / 4) := h3
      _ ≤ ((8 * β * (1 + 2 / c2) + 14 / c2) * M_exp + 3 * M_m ^ 2 + 3 * β ^ 2) *
            Real.exp (-c2 * β ^ 2 / 4) := by gcongr
      _ ≤ (C_T3 * (Real.log (n : ℝ)) ^ 2) * (n : ℝ)⁻¹ :=
          mul_le_mul hpoly_t3 hexp_t3 (Real.exp_pos _).le (by positivity)
      _ ≤ C_T3 * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hlog_pow_le 2 (by omega)) hC_T3_nn)
            hn_inv_le (inv_nonneg.mpr hn_pos.le) (by positivity)
  have hT5_le : ∫ ω, riskTerm5 μ_n X0_n Y_n m β mn ω ∂μ_n ≤
      C_T5 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have h5 := integral_riskTerm5_le hreg_n hc2 hβ_nn hM_m_nn hm_bd_alpha hmn_meas hmn_bd
    have hexp_t5 : (n : ℝ) * Real.exp (-c2 * β) ≤ (n : ℝ)⁻¹ := by
      have harg : 2 * Real.log (n : ℝ) ≤ c2 * β := by
        have h1 : 2 * Real.log (n : ℝ) ≤ (c1 * c2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hc1 hlog_pos.le
        have hcalc : c2 * β = (c1 * c2) * Real.log (n : ℝ) := by dsimp only [β]; ring
        linarith
      have hn2_eq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, Real.rpow_def_of_pos hn_pos, mul_comm]
        norm_num
      have hexp2 : Real.exp (-c2 * β) ≤ ((n : ℝ) ^ 2)⁻¹ := by
        rw [hn2_eq, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (n : ℝ) * Real.exp (-c2 * β)
          ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp2 hn_pos.le
        _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    have hpoly_t5 : 2 * β ^ 2 + 2 * M_m ^ 2 ≤
        (2 * c1 ^ 2 + 2 * M_m ^ 2) * (Real.log (n : ℝ)) ^ 2 := by
      have h1_log : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlog1
      have hterm1 : 2 * β ^ 2 = 2 * c1 ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        dsimp only [β]; ring
      have hterm2 : 2 * M_m ^ 2 * 1 ≤ 2 * M_m ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        gcongr
      linarith only [hterm1, hterm2]
    have hC_T5_nn : 0 ≤ C_T5 := by dsimp only [C_T5]; positivity
    calc ∫ ω, riskTerm5 μ_n X0_n Y_n m β mn ω ∂μ_n
        ≤ (2 * β ^ 2 + 2 * M_m ^ 2) * ((n : ℝ) * Real.exp (-c2 * β)) *
            (∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n) := h5.trans_eq (by ring)
      _ ≤ (2 * β ^ 2 + 2 * M_m ^ 2) * ((n : ℝ) * Real.exp (-c2 * β)) * M_exp := by gcongr
      _ ≤ ((2 * c1 ^ 2 + 2 * M_m ^ 2) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ)⁻¹ * M_exp :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpoly_t5 hexp_t5 (by positivity) (by positivity)) hM_exp_nn
      _ = C_T5 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ)⁻¹ := by dsimp only [C_T5]; ring
      _ ≤ C_T5 * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hlog_pow_le 2 (by omega)) hC_T5_nn)
            hn_inv_le (inv_nonneg.mpr hn_pos.le) (by positivity)
  have hT4_le := expected_l2Error_term4_step hL hlogPow hp hc2 hc1_pos hc1 hB
    hM_exp_nn hM_Y2_nn hn3 hc1_log hcw_le_n hCLcw_le_n hrn_lo
    hreg_n hexp_le hY2_le hm_bd happrox_n hmn_meas hmn_bd hstep7
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hT1_le hT2_le) hT3_le) hT4_le) hT5_le
  rw [hdecomp]
  refine hsum.trans_eq ?_
  dsimp only [C_asymp]
  ring

private lemma expected_l2Error_single_tail
    {Ω_n : Type*} [MeasurableSpace Ω_n] {μ_n : Measure Ω_n} [IsProbabilityMeasure μ_n]
    {d dEff L r r_n_val n logPow W_exp : ℕ}
    (hdEff : 1 ≤ dEff) (hL : 1 ≤ L) (hr : 1 ≤ r) (hlogPow : 3 ≤ logPow)
    {p C c2 α c1 B c4 c_fail c_err c_w M_m M_exp M_Y2 C_2 : ℝ}
    (hp : 0 < p) (hc2 : 0 < c2) (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2)
    (hB : 1 ≤ B) (hc4 : 1 ≤ c4) (hc_err : 0 < c_err)
    (hM_m_nn : 0 ≤ M_m) (hM_exp_nn : 0 ≤ M_exp) (hM_Y2_nn : 0 ≤ M_Y2)
    {X0_n : Ω_n → EuclideanSpace ℝ (Fin d)} {Y0_n : Ω_n → ℝ}
    {X_n : Fin n → Ω_n → EuclideanSpace ℝ (Fin d)} {Y_n : Fin n → Ω_n → ℝ}
    {w0_n : Ω_n → WeightVec d L r_n_val} {mask_n : Ω_n → PruneMask L r_n_val}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn3 : 3 ≤ n)
    (hreg_n : IsRegressionSetting μ_n p C c2 α
      (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))))
      B r X0_n Y0_n X_n Y_n w0_n mask_n m)
    (hexp_le : ∫ ω, Real.exp (c2 * Y0_n ω ^ 2) ∂μ_n ≤ M_exp)
    (hY2_le : ∫ ω, Y0_n ω ^ 2 ∂μ_n ≤ M_Y2)
    (hm_bd : ∀ x ∈ closedCube d (max α 1), |m x| ≤ M_m)
    (hrn_lo : (n : ℝ) ^ (2 * W_exp + 2) ≤ (r_n_val : ℝ))
    (happrox_n : ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
      (w0' : Ω' → WeightVec d L r_n_val) (mask' : Ω' → PruneMask L r_n_val),
      IsUniformWeightInit μ'
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ)))) B w0' →
      IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
      ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n_val → ℝ), MeasurableSet goodEvent ∧
        μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
        Measurable wStar ∧
        (∀ ω, ∑ k : Fin r_n_val, (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n_val : ℝ)) ∧
        (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n_val,
          wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
            c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))))
    (hc1_log : 2 / c1 ≤ Real.log (n : ℝ))
    (hCopt_log :
      optThresholdConst d L r (max α 1) * (B + 2 * c1 + 1) ^ (2 * L) * (2 * c1 + 1) ^ 2 ≤
        Real.log (n : ℝ))
    (hMcerr_log : (M_m + c_err) / c1 ≤ Real.log (n : ℝ))
    (hcw_le_n : c_w ≤ (n : ℝ))
    (hCLcw_le_n :
      Real.sqrt (step7GradLipConst d L r (max α 1)) * (B + 2) ^ (2 * L) * 2 * c_w ≤ (n : ℝ))
    (hrisk2_n :
      let β := c1 * Real.log (n : ℝ)
      let A_bd := c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) + 2 * β
      let B_bd := B + 2 * β
      let C_bd := 2 * β * (r_n_val : ℝ)
      let mn : Ω_n → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
        truncatedEstimate β (mask_n ω) (fun i ↦ X_n i ω) (fun i ↦ Y_n i ω) (w0_n ω) x
      1 ≤ A_bd →
      A_bd ≤ (c4 + 2 * c1) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dEff : ℝ))) →
      1 ≤ B_bd → B_bd ≤ (B + 2 * c1) * Real.log (n : ℝ) →
      1 ≤ C_bd → C_bd ≤ (2 * c1) * (r_n_val : ℝ) * Real.log (n : ℝ) →
      Measurable (fun q : Ω_n × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2) →
      (∀ ω x, |mn ω x| ≤ β) →
      (∀ᵐ ω ∂μ_n, ω ∈ goodSampleEvent Y_n β →
        mn ω ∈ truncClass β (boundedSparseNetClass d L r_n_val r A_bd B_bd C_bd)) →
      ∫ ω, riskTerm2 μ_n X0_n Y0_n X_n Y_n β mn ω ∂μ_n ≤
        C_2 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ)))) :
    let a := max α 1
    let C_Lip := Real.sqrt (step7GradLipConst d L r a) * (B + 2) ^ (2 * L) * 2
    let C_T1 := (3 * c1 + M_m) * (1 + 2 / c2) * M_exp
    let C_T3 := ((8 * c1 * (1 + 2 / c2) + 14 / c2) * M_exp + 3 * M_m ^ 2 + 3 * c1 ^ 2)
    let C_T5 := (2 * c1 ^ 2 + 2 * M_m ^ 2) * M_exp
    let C_T4_fail := 8 * c1 ^ 2 * (2 * Real.exp ((c_fail + 1 + 1) ^ 2))
    let C_T4 := 2 * c_err ^ 2 + 10 * c1 * C_Lip * c_w + c_w + 2 * M_Y2 +
      (4 * M_m ^ 2 + 16 / c2) * M_exp + C_T4_fail
    let C_asymp := C_T1 + C_2 + C_T3 + C_T4 + C_T5
    ∫ ω, ∫ x,
      (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask_n ω)
        (fun i ↦ X_n i ω) (fun i ↦ Y_n i ω) (w0_n ω) x - m x) ^ 2
      ∂(μ_n.map X0_n) ∂μ_n ≤
      C_asymp * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
  intro a C_Lip C_T1 C_T3 C_T5 C_T4_fail C_T4 C_asymp
  have ha1 : 1 ≤ a := le_max_right α 1
  have hn2 : 2 ≤ n := by omega
  have hn1_nat : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le' hn3
  let β : ℝ := c1 * Real.log (n : ℝ)
  have hβ2 : 2 ≤ β := by
    calc (2 : ℝ) = c1 * (2 / c1) := (mul_div_cancel₀ 2 hc1_pos.ne').symm
      _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hc1_log hc1_pos.le
  have hβ1 : 1 ≤ β := by linarith
  have hβ_nn : 0 ≤ β := by linarith
  rcases id hreg_n with ⟨hprob_n, hX0_n, hY0_n, hX_n, hY_n, _, hmap_n, hcube_n, _, _, _,
    hw0_n, hmask_n, _, _⟩
  let mn : Ω_n → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
    truncatedEstimate β (mask_n ω) (fun i ↦ X_n i ω) (fun i ↦ Y_n i ω) (w0_n ω) x
  have hmn_meas : Measurable (fun q : Ω_n × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2) :=
    measurable_uncurry_truncatedEstimate β hmask_n.1 hX_n hY_n hw0_n.1
  have hmn_bd : ∀ ω x, |mn ω x| ≤ β := fun ω x ↦ abs_truncatedEstimate_le hβ_nn _ _ _ _ _
  set C_opt : ℝ := optThresholdConst d L r a * (B + 2 * c1 + 1) ^ (2 * L) * (2 * c1 + 1) ^ 2
  have hthresh : optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * L + 3) := by
    have h1 : B + 2 * β + 1 ≤ (B + 2 * c1 + 1) * Real.log (n : ℝ) := by
      have hB_log : B * 1 ≤ B * Real.log (n : ℝ) := by gcongr
      dsimp only [β]; linarith only [hB_log, hlog1]
    have h2 : 2 * β + 1 ≤ (2 * c1 + 1) * Real.log (n : ℝ) := by
      dsimp only [β]; linarith only [hlog1]
    have hopt_nn : 0 ≤ optThresholdConst d L r a := (optThresholdConst_pos d L r a).le
    calc optThresholdConst d L r a * (B + 2 * β + 1) ^ (2 * L) * (2 * β + 1) ^ 2
        ≤ optThresholdConst d L r a * ((B + 2 * c1 + 1) * Real.log (n : ℝ)) ^ (2 * L) *
            ((2 * c1 + 1) * Real.log (n : ℝ)) ^ 2 := by gcongr
      _ = C_opt * (Real.log (n : ℝ)) ^ (2 * L + 2) := by
          dsimp only [C_opt]
          rw [mul_pow, mul_pow, pow_add]
          ring
      _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * L + 2) :=
          mul_le_mul_of_nonneg_right hCopt_log (by positivity)
      _ = (Real.log (n : ℝ)) ^ (2 * L + 3) := by
          rw [← pow_succ']
  have hrn_W : (n : ℝ) ^ W_exp ≤ (r_n_val : ℝ) :=
    (pow_le_pow_right₀ hn1 (by omega : W_exp ≤ 2 * W_exp + 2)).trans hrn_lo
  have hrn1 : 1 ≤ r_n_val :=
    Nat.one_le_cast.mp ((one_le_pow₀ hn1).trans hrn_W)
  have hT2_le : ∫ ω, riskTerm2 μ_n X0_n Y0_n X_n Y_n β mn ω ∂μ_n ≤
      C_2 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    let A_bd := c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) + 2 * β
    let B_bd := B + 2 * β
    let C_bd := 2 * β * (r_n_val : ℝ)
    have hA1 : 1 ≤ A_bd := by
      have h1 : 1 ≤ c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc4 hlog1)
          (Real.one_le_rpow hn1 (by positivity))
      exact le_add_of_le_of_nonneg h1 (by positivity)
    have hA_le : A_bd ≤ (c4 + 2 * c1) * Real.log (n : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) := by
      have hn_rpow1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) :=
        Real.one_le_rpow hn1 (by positivity)
      have h2b : 2 * β ≤
          2 * c1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) := by
        dsimp only [β]
        calc 2 * (c1 * Real.log (n : ℝ))
            = 2 * c1 * Real.log (n : ℝ) * 1 := by ring
          _ ≤ 2 * c1 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) := by
              gcongr
      dsimp only [A_bd]
      linarith only [h2b]
    have hB1 : 1 ≤ B_bd := by dsimp only [B_bd]; linarith only [hB, hβ_nn]
    have hB_le : B_bd ≤ (B + 2 * c1) * Real.log (n : ℝ) := by
      have hB_log : B * 1 ≤ B * Real.log (n : ℝ) := by gcongr
      dsimp only [B_bd, β]; linarith only [hB_log]
    have hC1 : 1 ≤ C_bd := by
      have hrn_r1 : (1 : ℝ) ≤ (r_n_val : ℝ) := by exact_mod_cast hrn1
      have hprod : 1 ≤ β * (r_n_val : ℝ) := one_le_mul_of_one_le_of_one_le hβ1 hrn_r1
      dsimp only [C_bd]; linarith only [hprod]
    have hC_le : C_bd ≤ (2 * c1) * (r_n_val : ℝ) * Real.log (n : ℝ) := by
      dsimp only [C_bd, β]; exact le_of_eq (by ring)
    have hmem : ∀ᵐ ω ∂μ_n, ω ∈ goodSampleEvent Y_n β →
        mn ω ∈ truncClass β (boundedSparseNetClass d L r_n_val r A_bd B_bd C_bd) := by
      have hX_ae : ∀ᵐ ω ∂μ_n, ∀ i : Fin n, X_n i ω ∈ closedCube d a := by
        rw [ae_all_iff]
        intro i
        rw [ae_iff]
        have hmap_x : μ_n.map (X_n i) = μ_n.map X0_n := by
          have h1 : X_n i = Prod.fst ∘ fun ω ↦ (X_n i ω, Y_n i ω) := rfl
          have h0 : X0_n = Prod.fst ∘ fun ω ↦ (X0_n ω, Y0_n ω) := rfl
          rw [h1, h0, ← Measure.map_map measurable_fst ((hX_n i).prodMk (hY_n i)),
            ← Measure.map_map measurable_fst (hX0_n.prodMk hY0_n), hmap_n i]
        have hae0 := ae_mem_closedCube_of_map_eq_one hcube_n
        have hpre_i : {ω | ¬ (X_n i ω ∈ closedCube d a)} = X_n i ⁻¹' (closedCube d a)ᶜ := rfl
        have hsub_compl : (closedCube d a)ᶜ ⊆ (closedCube d α)ᶜ :=
          Set.compl_subset_compl.mpr fun x hx j ↦
            ⟨(neg_le_neg (le_max_left α 1)).trans (hx j).1,
              (hx j).2.trans (le_max_left α 1)⟩
        rw [hpre_i, ← Measure.map_apply (hX_n i) (measurableSet_closedCube d a).compl, hmap_x]
        exact measure_mono_null hsub_compl (ae_iff.mp hae0)
      filter_upwards [hw0_n.2.1, hmask_n.2.1, hX_ae] with ω hw0_supp hmask_ex hX_cube hω_good
      have hY_abs : ∀ i : Fin n, |Y_n i ω| ≤ β := fun i ↦ by
        have hsq : |Y_n i ω| ^ 2 ≤ β ^ 2 := by
          rw [sq_abs]; exact (hω_good i).trans (le_self_pow₀ hβ1 (by omega))
        exact le_of_sq_le_sq hsq hβ_nn
      have hnet_mem := step2_evalNet_mem_maskedBoundedNetClass hL hr hrn1 hn2 ha1
        (by positivity) hB hβ1 hmask_ex.isActiveBoundedBy hw0_supp
        (fun i ↦ X_n i ω) (fun i ↦ Y_n i ω) hX_cube hY_abs hthresh
      refine ⟨_, ?_, rfl⟩
      exact maskedBoundedNetClass_subset_boundedSparseNetClass
        hmask_ex.isActiveBoundedBy A_bd B_bd C_bd hnet_mem
    exact hrisk2_n hA1 hA_le hB1 hB_le hC1 hC_le hmn_meas hmn_bd hmem
  have herr_w : M_m + c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ))) ≤ β := by
    have hrpow1 : (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (by positivity))
    have hcerr_le : c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ))) ≤ c_err * 1 :=
      mul_le_mul_of_nonneg_left hrpow1 hc_err.le
    have hmc : M_m + c_err ≤ β := by
      calc M_m + c_err = c1 * ((M_m + c_err) / c1) := by field_simp [hc1_pos.ne']
        _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hMcerr_log hc1_pos.le
    linarith only [hcerr_le, hmc]
  have hstep7 : ∀ (outW : Ω_n → Fin r_n_val → ℝ) (ω : Ω_n),
      IsActiveBoundedBy (mask_n ω) r → IsZeroOutputInit (w0_n ω) →
      (∀ l i k, |w0_n ω (.hiddenW l i k)| ≤ B) →
      (∀ i : Fin n, X_n i ω ∈ closedCube d a) →
      ∑ k : Fin r_n_val, (outW ω k) ^ 2 ≤ 1 →
      (∀ x ∈ closedCube d a, |∑ k : Fin r_n_val,
        outW ω k * evalLayerNet (pruneProj (mask_n ω) (w0_n ω)) (L - 1) k x - m x| ≤
          c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))) →
      Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n_val : ℝ) *
        (B + 2) ^ (2 * L) * 2 * (∑ k : Fin r_n_val, (outW ω k) ^ 2) ≤ β →
      riskTerm4 Y_n X_n m β mn ω ≤
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((evalNet (withOutputWeights (pruneProj (mask_n ω) (w0_n ω)) (outW ω)) (X_n i ω) -
            Y_n i ω) ^ 2 - (m (X_n i ω) - Y_n i ω) ^ 2)) +
          2 * (5 * β * (Real.sqrt (step7GradLipConst d L r a) * Real.sqrt (r_n_val : ℝ) *
            (B + 2) ^ (2 * L) * 2) + 1 / 2) *
            ∑ k : Fin r_n_val, (outW ω k) ^ 2 +
          (2 / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Y_n i ω ^ 2) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (m (X_n i ω) - Y_n i ω) ^ 2) *
            (goodSampleEvent Y_n β)ᶜ.indicator (fun _ ↦ 1) ω :=
    fun outW ω hact hzero hw_bd hX_c hout_sq herr_x hCn_bd ↦ by
      have h := step7_riskTerm4_le hL hr hrn1 hn2 ha1 hB hβ1 herr_w X_n Y_n w0_n
        mask_n outW m hm_bd ω hact hzero hw_bd hX_c hthresh hout_sq herr_x hCn_bd
      dsimp only at h
      rw [← mul_sub, ← Finset.sum_sub_distrib] at h
      exact h
  have : IsProbabilityMeasure μ_n := hprob_n
  exact expected_l2Error_tail_step hdEff hL hr hlogPow hp hc2 hc1_pos hc1 hB
    hM_m_nn hM_exp_nn hM_Y2_nn C_2 hn3 hreg_n hexp_le hY2_le hm_bd hrn_lo
    happrox_n hc1_log hcw_le_n hCLcw_le_n mn hmn_meas hmn_bd hT2_le hstep7

lemma expected_l2Error_le_of_cover
    {d dEff L r logPow : ℕ} (_hd : 1 ≤ d) (hdEff : 1 ≤ dEff) (_hdEff_le : dEff ≤ d)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hlogPow : 3 ≤ logPow)
    {p C c2 α c1 B c4 c5 c_fail c_err c_w : ℝ}
    (hp : 0 < p) (hc2 : 0 < c2) (_hα : 0 < α)
    (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2)
    (hB : 1 ≤ B) (hc4 : 1 ≤ c4) (_hc5 : 0 ≤ c5)
    (_hcf : 0 < c_fail) (hc_err : 0 < c_err) (_hc_w : 0 < c_w)
    (W_exp : ℕ) (_hW_ge : 1 ≤ W_exp)
    {r_n : ℕ → ℕ}
    (hrn_upper : ∃ C_r : ℝ, 0 < C_r ∧ ∀ n : ℕ, 2 ≤ n → (r_n n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (hrn_lower : ∃ N_w : ℕ, ∀ n : ℕ, N_w ≤ n → (n : ℝ) ^ (2 * W_exp + 2) ≤ (r_n n : ℝ))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X0 : ∀ n, Ω n → EuclideanSpace ℝ (Fin d)} {Y0 : ∀ n, Ω n → ℝ}
    {X : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin d)} {Y : ∀ n, Fin n → Ω n → ℝ}
    {w0 : ∀ n, Ω n → WeightVec d L (r_n n)} {mask : ∀ n, Ω n → PruneMask L (r_n n)}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (N_reg : ℕ) (hN_reg : 3 ≤ N_reg)
    (hreg : ∀ n, N_reg ≤ n →
      IsRegressionSetting (μ n) p C c2 α
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))))
        B r (X0 n) (Y0 n) (X n) (Y n) (w0 n) (mask n) m)
    (hlaw : ∀ n, 2 ≤ n →
      (μ n).map (fun ω ↦ (X0 n ω, Y0 n ω)) = (μ 2).map (fun ω ↦ (X0 2 ω, Y0 2 ω)))
    (hprefix : ∃ C_pre : ℝ, 0 ≤ C_pre ∧ ∀ n : ℕ, 2 ≤ n → n < N_reg →
      ∫ ω, ∫ x,
        (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask n ω)
          (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x - m x) ^ 2
        ∂((μ n).map (X0 n)) ∂(μ n) ≤
        C_pre * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))))
    (N_approx : ℕ)
    (happrox : ∀ (n r_n' : ℕ), N_approx ≤ n → (n : ℝ) ^ W_exp ≤ (r_n' : ℝ) →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
        (w0' : Ω' → WeightVec d L r_n') (mask' : Ω' → PruneMask L r_n'),
        IsUniformWeightInit μ'
          (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ)))) B w0' →
        IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
        ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n' → ℝ), MeasurableSet goodEvent ∧
          μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
          Measurable wStar ∧
          (∀ ω, ∑ k : Fin r_n', (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n' : ℝ)) ∧
          (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n',
            wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
              c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))))
    (hrisk2 : ∃ C_2 : ℝ, 0 < C_2 ∧ ∃ N_2 : ℕ, 3 ≤ N_2 ∧
      ∀ (n : ℕ), N_reg ≤ n → N_2 ≤ n → [IsProbabilityMeasure (μ n)] →
        let β := c1 * Real.log (n : ℝ)
        let A_bd := c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) + 2 * β
        let B_bd := B + 2 * β
        let C_bd := 2 * β * (r_n n : ℝ)
        let mn : Ω n → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
          truncatedEstimate β (mask n ω) (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x
        1 ≤ A_bd →
        A_bd ≤ (c4 + 2 * c1) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dEff : ℝ))) →
        1 ≤ B_bd → B_bd ≤ (B + 2 * c1) * Real.log (n : ℝ) →
        1 ≤ C_bd → C_bd ≤ (2 * c1) * (r_n n : ℝ) * Real.log (n : ℝ) →
        Measurable (fun q : Ω n × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2) →
        (∀ ω x, |mn ω x| ≤ β) →
        (∀ᵐ ω ∂(μ n), ω ∈ goodSampleEvent (Y n) β →
          mn ω ∈ truncClass β (boundedSparseNetClass d L (r_n n) r A_bd B_bd C_bd)) →
        ∫ ω, riskTerm2 (μ n) (X0 n) (Y0 n) (X n) (Y n) β mn ω ∂(μ n) ≤
          C_2 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ)))) :
    ∃ c6 : ℝ, 0 < c6 ∧
      ∀ n : ℕ, 2 ≤ n →
        ∫ ω, ∫ x,
          (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask n ω)
            (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x - m x) ^ 2
          ∂((μ n).map (X0 n)) ∂(μ n) ≤
          c6 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
  obtain ⟨_, _, _⟩ := hrn_upper
  obtain ⟨N_w, hrn_lo⟩ := hrn_lower
  obtain ⟨C_pre, _, hpre_bd⟩ := hprefix
  obtain ⟨C_2, _, N_2, _, hrisk2_bd⟩ := hrisk2
  have hreg_base := hreg N_reg le_rfl
  have hX0_base := hreg_base.2.1
  have hY0_base := hreg_base.2.2.1
  have hm_smooth := hreg_base.2.2.2.2.2.2.2.2.2.1
  set a : ℝ := max α 1
  obtain ⟨M_m, hM_m_nn, hm_bd⟩ := hm_smooth.exists_bound_on_closedCube a
  set M_exp : ℝ := ∫ ω, Real.exp (c2 * Y0 N_reg ω ^ 2) ∂(μ N_reg)
  have hM_exp_nn : 0 ≤ M_exp := integral_nonneg fun ω ↦ (Real.exp_pos _).le
  set M_Y2 : ℝ := ∫ ω, Y0 N_reg ω ^ 2 ∂(μ N_reg)
  have hM_Y2_nn : 0 ≤ M_Y2 := integral_nonneg fun ω ↦ sq_nonneg _
  set C_opt : ℝ := optThresholdConst d L r a * (B + 2 * c1 + 1) ^ (2 * L) * (2 * c1 + 1) ^ 2
  set C_Lip : ℝ := Real.sqrt (step7GradLipConst d L r a) * (B + 2) ^ (2 * L) * 2
  let N₀ : ℕ := max N_reg (max N_approx (max N_2 (max N_w (max (Nat.ceil (Real.exp (2 / c1)))
    (max (Nat.ceil (Real.exp C_opt)) (max (Nat.ceil (Real.exp ((M_m + c_err) / c1)))
      (max (Nat.ceil c_w) (Nat.ceil (C_Lip * c_w)))))))))
  let C_T1 : ℝ := (3 * c1 + M_m) * (1 + 2 / c2) * M_exp
  let C_T3 : ℝ := ((8 * c1 * (1 + 2 / c2) + 14 / c2) * M_exp + 3 * M_m ^ 2 + 3 * c1 ^ 2)
  let C_T5 : ℝ := (2 * c1 ^ 2 + 2 * M_m ^ 2) * M_exp
  let C_T4_fail : ℝ := 8 * c1 ^ 2 * (2 * Real.exp ((c_fail + 1 + 1) ^ 2))
  let C_T4 : ℝ := 2 * c_err ^ 2 + 10 * c1 * C_Lip * c_w + c_w + 2 * M_Y2 +
    (4 * M_m ^ 2 + 16 / c2) * M_exp + C_T4_fail
  let C_asymp : ℝ := C_T1 + C_2 + C_T3 + C_T4 + C_T5
  have htail_bd : ∀ n : ℕ, N₀ ≤ n →
      ∫ ω, ∫ x,
        (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask n ω)
          (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x - m x) ^ 2
        ∂((μ n).map (X0 n)) ∂(μ n) ≤
        C_asymp * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    intro n hn
    have hn_reg : N_reg ≤ n := (le_max_left _ _).trans hn
    have hn_app : N_approx ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn_2 : N_2 ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hn_w : N_w ≤ n := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have hn3 : 3 ≤ n := hN_reg.trans hn_reg
    have hn2 : 2 ≤ n := by omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hc1_log : 2 / c1 ≤ Real.log (n : ℝ) :=
      log_ge_of_nat_ge_ceil_exp' (max_le (by omega)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))))
    have hCopt_log : C_opt ≤ Real.log (n : ℝ) :=
      log_ge_of_nat_ge_ceil_exp' (max_le (by omega)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn)))))))
    have hMcerr_log : (M_m + c_err) / c1 ≤ Real.log (n : ℝ) :=
      log_ge_of_nat_ge_ceil_exp' (max_le (by omega)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn))))))))
    have hcw_le_n : c_w ≤ (n : ℝ) :=
      (Nat.le_ceil c_w).trans (by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans hn))))))))
    have hCLcw_le_n : C_Lip * c_w ≤ (n : ℝ) :=
      (Nat.le_ceil (C_Lip * c_w)).trans (by
        exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans hn))))))))
    have hreg_n := hreg n hn_reg
    have : IsProbabilityMeasure (μ n) := hreg_n.1
    have hX0_n := hreg_n.2.1
    have hY0_n := hreg_n.2.2.1
    have hsame : (μ n).map (fun ω ↦ (X0 n ω, Y0 n ω)) =
        (μ N_reg).map (fun ω ↦ (X0 N_reg ω, Y0 N_reg ω)) :=
      (hlaw n hn2).trans (hlaw N_reg (by omega)).symm
    have hexp_eq : ∫ ω, Real.exp (c2 * Y0 n ω ^ 2) ∂(μ n) = M_exp :=
      integral_snd_comp_eq_of_map_prod_eq hX0_n hY0_n hX0_base hY0_base hsame
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).measurable
    have hY2_eq : ∫ ω, Y0 n ω ^ 2 ∂(μ n) = M_Y2 :=
      integral_snd_comp_eq_of_map_prod_eq hX0_n hY0_n hX0_base hY0_base hsame
        (continuous_id.pow 2).measurable
    have hrn_W : (n : ℝ) ^ W_exp ≤ (r_n n : ℝ) :=
      (pow_le_pow_right₀ hn1 (by omega : W_exp ≤ 2 * W_exp + 2)).trans (hrn_lo n hn_w)
    exact expected_l2Error_single_tail hdEff hL hr hlogPow hp hc2 hc1_pos hc1 hB hc4 hc_err
      hM_m_nn hM_exp_nn hM_Y2_nn hn3 hreg_n hexp_eq.le hY2_eq.le hm_bd (hrn_lo n hn_w)
      (fun {Ω' : Type} [MeasurableSpace Ω'] μ' w0' mask' hw0' hmask' hind' ↦
        @happrox n (r_n n) hn_app hrn_W Ω' _ μ' w0' mask' hw0' hmask' hind')
      hc1_log hCopt_log hMcerr_log hcw_le_n hCLcw_le_n (hrisk2_bd n hn_reg hn_2)
  let ratio : ℕ → ℝ := fun n ↦
    (∫ ω, ∫ x,
      (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask n ω)
        (fun i ↦ X n i ω) (fun i ↦ Y n i ω) (w0 n ω) x - m x) ^ 2
      ∂((μ n).map (X0 n)) ∂(μ n)) /
      ((Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))))
  let C_mid : ℝ := ∑ k ∈ Finset.Ico N_reg N₀, max (ratio k) 0
  have hC_mid_nn : 0 ≤ C_mid := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hC_asymp_pos : 0 < C_asymp := by
    dsimp only [C_asymp, C_T4]
    have h1 : 0 ≤ C_T1 := by dsimp only [C_T1]; positivity
    have h3 : 0 ≤ C_T3 := by dsimp only [C_T3]; positivity
    have h5 : 0 ≤ C_T5 := by dsimp only [C_T5]; positivity
    have h4 : 0 < C_T4 := by dsimp only [C_T4, C_T4_fail]; positivity
    linarith
  refine ⟨C_asymp + C_pre + C_mid, by linarith, fun n hn2 ↦ ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (Real.log (n : ℝ)) ^ logPow *
      (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) :=
    mul_pos (pow_pos hlog_pos _) (Real.rpow_pos_of_pos hn_pos _)
  rcases lt_or_ge n N_reg with hn_pre | hn_ge_reg
  · have h1 := hpre_bd n hn2 hn_pre
    have h2 : C_pre ≤ C_asymp + C_pre + C_mid := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
      (by positivity))
  · rcases lt_or_ge n N₀ with hn_mid | hn_tail
    · have hmem : n ∈ Finset.Ico N_reg N₀ := Finset.mem_Ico.mpr ⟨hn_ge_reg, hn_mid⟩
      have hle_sum : max (ratio n) 0 ≤ C_mid :=
        Finset.single_le_sum (fun k _ ↦ le_max_right (ratio k) 0) hmem
      have hratio_le : ratio n ≤ C_asymp + C_pre + C_mid := by
        linarith [le_max_left (ratio n) 0]
      exact ((div_le_iff₀ hden_pos).mp hratio_le).trans_eq (by ring)
    · have h1 := htail_bd n hn_tail
      have h2 : C_asymp ≤ C_asymp + C_pre + C_mid := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
        (by positivity))

lemma expected_l2Error_le_of_cover_uniform.{u}
    {d dEff L r logPow : ℕ} (_hd : 1 ≤ d) (hdEff : 1 ≤ dEff) (_hdEff_le : dEff ≤ d)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hlogPow : 3 ≤ logPow)
    {p C c2 α c1 B c4 c5 c_fail c_err c_w : ℝ}
    (hp : 0 < p) (hc2 : 0 < c2) (_hα : 0 < α)
    (hc1_pos : 0 < c1) (hc1 : 2 ≤ c1 * c2)
    (hB : 1 ≤ B) (hc4 : 1 ≤ c4) (_hc5 : 0 ≤ c5)
    (_hcf : 0 < c_fail) (hc_err : 0 < c_err) (_hc_w : 0 < c_w)
    (W_exp : ℕ) (_hW_ge : 1 ≤ W_exp)
    {r_n : ℕ → ℕ}
    (hrn_upper : ∃ C_r : ℝ, 0 < C_r ∧ ∀ n : ℕ, 2 ≤ n → (r_n n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (hrn_lower : ∃ N_w : ℕ, ∀ n : ℕ, N_w ≤ n → (n : ℝ) ^ (2 * W_exp + 2) ≤ (r_n n : ℝ))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_smooth : IsPSmooth p C m)
    (M_exp : ℝ)
    (P_data : ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω], Measure Ω →
      (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → ℝ) →
      (Fin n → Ω → EuclideanSpace ℝ (Fin d)) → (Fin n → Ω → ℝ) →
      (Ω → WeightVec d L (r_n n)) → (Ω → PruneMask L (r_n n)) → Prop)
    (N_reg : ℕ) (hN_reg : 3 ≤ N_reg)
    (hreg : ∀ (n : ℕ), N_reg ≤ n → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
      {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
      P_data n Ω μ X0 Y0 X Y w0 mask →
      IsRegressionSetting μ p C c2 α
        (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))))
        B r X0 Y0 X Y w0 mask m ∧
      ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ ≤ M_exp)
    (B_fin : ℕ → ℝ)
    (hfin : ∀ (n : ℕ), 2 ≤ n → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
      {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
      {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
      P_data n Ω μ X0 Y0 X Y w0 mask →
      ∫ ω, ∫ x,
        (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask ω)
          (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
        ∂(μ.map X0) ∂μ ≤ B_fin n)
    (N_approx : ℕ)
    (happrox : ∀ (n r_n' : ℕ), N_approx ≤ n → (n : ℝ) ^ W_exp ≤ (r_n' : ℝ) →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω')
        (w0' : Ω' → WeightVec d L r_n') (mask' : Ω' → PruneMask L r_n'),
        IsUniformWeightInit μ'
          (c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ)))) B w0' →
        IsUniformPruneLaw μ' r mask' → IndepFun w0' mask' μ' →
        ∃ (goodEvent : Set Ω') (wStar : Ω' → Fin r_n' → ℝ), MeasurableSet goodEvent ∧
          μ'.real goodEventᶜ ≤ (n : ℝ) ^ c_fail * Real.exp (-(Real.log (n : ℝ)) ^ 2) ∧
          Measurable wStar ∧
          (∀ ω, ∑ k : Fin r_n', (wStar ω k) ^ 2 ≤ c_w * (n : ℝ) ^ W_exp / (r_n' : ℝ)) ∧
          (∀ ω ∈ goodEvent, ∀ x ∈ closedCube d (max α 1), |∑ k : Fin r_n',
            wStar ω k * evalLayerNet (pruneProj (mask' ω) (w0' ω)) (L - 1) k x - m x| ≤
              c_err * (n : ℝ) ^ (-p / (2 * p + (dEff : ℝ)))))
    (hrisk2 : ∃ C_2 : ℝ, 0 < C_2 ∧ ∃ N_2 : ℕ, 3 ≤ N_2 ∧
      ∀ (n : ℕ), N_reg ≤ n → N_2 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
          {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
          P_data n Ω μ X0 Y0 X Y w0 mask →
          let β := c1 * Real.log (n : ℝ)
          let A_bd := c4 * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (2 * p + (dEff : ℝ))) + 2 * β
          let B_bd := B + 2 * β
          let C_bd := 2 * β * (r_n n : ℝ)
          let mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
            truncatedEstimate β (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x
          1 ≤ A_bd →
          A_bd ≤ (c4 + 2 * c1) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dEff : ℝ))) →
          1 ≤ B_bd → B_bd ≤ (B + 2 * c1) * Real.log (n : ℝ) →
          1 ≤ C_bd → C_bd ≤ (2 * c1) * (r_n n : ℝ) * Real.log (n : ℝ) →
          Measurable (fun q : Ω × EuclideanSpace ℝ (Fin d) ↦ mn q.1 q.2) →
          (∀ ω x, |mn ω x| ≤ β) →
          (∀ᵐ ω ∂μ, ω ∈ goodSampleEvent Y β →
            mn ω ∈ truncClass β (boundedSparseNetClass d L (r_n n) r A_bd B_bd C_bd)) →
          ∫ ω, riskTerm2 μ X0 Y0 X Y β mn ω ∂μ ≤
            C_2 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ)))) :
    ∃ c6 : ℝ, 0 < c6 ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
          {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
          {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
          {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
          P_data n Ω μ X0 Y0 X Y w0 mask →
          ∫ ω, ∫ x,
            (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask ω)
              (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
            ∂(μ.map X0) ∂μ ≤
            c6 * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
  obtain ⟨_, _, _⟩ := hrn_upper
  obtain ⟨N_w, hrn_lo⟩ := hrn_lower
  obtain ⟨C_2, _, N_2, _, hrisk2_bd⟩ := hrisk2
  set a : ℝ := max α 1
  obtain ⟨M_m, hM_m_nn, hm_bd⟩ := hm_smooth.exists_bound_on_closedCube a
  set M_exp' : ℝ := max M_exp 0
  have hM_exp'_nn : 0 ≤ M_exp' := le_max_right M_exp 0
  set M_Y2' : ℝ := M_exp' / c2
  have hM_Y2'_nn : 0 ≤ M_Y2' := div_nonneg hM_exp'_nn hc2.le
  set C_opt : ℝ := optThresholdConst d L r a * (B + 2 * c1 + 1) ^ (2 * L) * (2 * c1 + 1) ^ 2
  set C_Lip : ℝ := Real.sqrt (step7GradLipConst d L r a) * (B + 2) ^ (2 * L) * 2
  let N₀ : ℕ := max N_reg (max N_approx (max N_2 (max N_w (max (Nat.ceil (Real.exp (2 / c1)))
    (max (Nat.ceil (Real.exp C_opt)) (max (Nat.ceil (Real.exp ((M_m + c_err) / c1)))
      (max (Nat.ceil c_w) (Nat.ceil (C_Lip * c_w)))))))))
  let C_T1 : ℝ := (3 * c1 + M_m) * (1 + 2 / c2) * M_exp'
  let C_T3 : ℝ := ((8 * c1 * (1 + 2 / c2) + 14 / c2) * M_exp' + 3 * M_m ^ 2 + 3 * c1 ^ 2)
  let C_T5 : ℝ := (2 * c1 ^ 2 + 2 * M_m ^ 2) * M_exp'
  let C_T4_fail : ℝ := 8 * c1 ^ 2 * (2 * Real.exp ((c_fail + 1 + 1) ^ 2))
  let C_T4 : ℝ := 2 * c_err ^ 2 + 10 * c1 * C_Lip * c_w + c_w + 2 * M_Y2' +
    (4 * M_m ^ 2 + 16 / c2) * M_exp' + C_T4_fail
  let C_asymp : ℝ := C_T1 + C_2 + C_T3 + C_T4 + C_T5
  have htail_bd : ∀ (n : ℕ), N₀ ≤ n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
        {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
        {w0 : Ω → WeightVec d L (r_n n)} {mask : Ω → PruneMask L (r_n n)},
        P_data n Ω μ X0 Y0 X Y w0 mask →
        ∫ ω, ∫ x,
          (truncatedEstimate (c1 * Real.log (n : ℝ)) (mask ω)
            (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) x - m x) ^ 2
          ∂(μ.map X0) ∂μ ≤
          C_asymp * (Real.log (n : ℝ)) ^ logPow * (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    intro n hn Ω _ μ X0 Y0 X Y w0 mask hP
    have hn_reg : N_reg ≤ n := (le_max_left _ _).trans hn
    have hn_app : N_approx ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn_2 : N_2 ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hn_w : N_w ≤ n := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have hn3 : 3 ≤ n := hN_reg.trans hn_reg
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hc1_log : 2 / c1 ≤ Real.log (n : ℝ) :=
      log_ge_of_nat_ge_ceil_exp' (max_le (by omega)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))))
    have hCopt_log : C_opt ≤ Real.log (n : ℝ) :=
      log_ge_of_nat_ge_ceil_exp' (max_le (by omega)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn)))))))
    have hMcerr_log : (M_m + c_err) / c1 ≤ Real.log (n : ℝ) :=
      log_ge_of_nat_ge_ceil_exp' (max_le (by omega)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn))))))))
    have hcw_le_n : c_w ≤ (n : ℝ) :=
      (Nat.le_ceil c_w).trans (by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans hn))))))))
    have hCLcw_le_n : C_Lip * c_w ≤ (n : ℝ) :=
      (Nat.le_ceil (C_Lip * c_w)).trans (by
        exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans hn))))))))
    obtain ⟨hreg_n, hexp_le₀⟩ := hreg n hn_reg hP
    have : IsProbabilityMeasure μ := hreg_n.1
    have hexp_le : ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ ≤ M_exp' :=
      hexp_le₀.trans (le_max_left M_exp 0)
    have hY2_le : ∫ ω, Y0 ω ^ 2 ∂μ ≤ M_Y2' :=
      integral_sq_le_div_of_exp_sq_le hc2 hreg_n.2.2.1 hreg_n.2.2.2.2.2.2.2.2.1 hexp_le
    have hrn_W : (n : ℝ) ^ W_exp ≤ (r_n n : ℝ) :=
      (pow_le_pow_right₀ hn1 (by omega : W_exp ≤ 2 * W_exp + 2)).trans (hrn_lo n hn_w)
    exact expected_l2Error_single_tail hdEff hL hr hlogPow hp hc2 hc1_pos hc1 hB hc4 hc_err
      hM_m_nn hM_exp'_nn hM_Y2'_nn hn3 hreg_n hexp_le hY2_le hm_bd (hrn_lo n hn_w)
      (fun {Ω' : Type} [MeasurableSpace Ω'] μ' w0' mask' hw0' hmask' hind' ↦
        @happrox n (r_n n) hn_app hrn_W Ω' _ μ' w0' mask' hw0' hmask' hind')
      hc1_log hCopt_log hMcerr_log hcw_le_n hCLcw_le_n (hrisk2_bd n hn_reg hn_2 hP)
  let ratio_fin : ℕ → ℝ := fun k ↦
    B_fin k / ((Real.log (k : ℝ)) ^ logPow * (k : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))))
  let C_pre : ℝ := ∑ k ∈ Finset.Ico 2 N₀, max (ratio_fin k) 0
  have hC_pre_nn : 0 ≤ C_pre := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hC_asymp_pos : 0 < C_asymp := by
    dsimp only [C_asymp, C_T4]
    have h1 : 0 ≤ C_T1 := by dsimp only [C_T1]; positivity
    have h3 : 0 ≤ C_T3 := by dsimp only [C_T3]; positivity
    have h5 : 0 ≤ C_T5 := by dsimp only [C_T5]; positivity
    have h4 : 0 < C_T4 := by dsimp only [C_T4, C_T4_fail]; positivity
    linarith
  refine ⟨C_asymp + C_pre, by linarith, fun n hn2 Ω _ μ X0 Y0 X Y w0 mask hP ↦ ?_⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (Real.log (n : ℝ)) ^ logPow *
      (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) :=
    mul_pos (pow_pos hlog_pos _) (Real.rpow_pos_of_pos hn_pos _)
  rcases lt_or_ge n N₀ with hn_lt | hn_tail
  · have hmem : n ∈ Finset.Ico 2 N₀ := Finset.mem_Ico.mpr ⟨hn2, hn_lt⟩
    have hle_sum : max (ratio_fin n) 0 ≤ C_pre :=
      Finset.single_le_sum (fun k _ ↦ le_max_right (ratio_fin k) 0) hmem
    have hratio_le : ratio_fin n ≤ C_asymp + C_pre := by
      linarith [le_max_left (ratio_fin n) 0]
    have hB_le : B_fin n ≤ (C_asymp + C_pre) * (Real.log (n : ℝ)) ^ logPow *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) :=
      ((div_le_iff₀ hden_pos).mp hratio_le).trans_eq (by ring)
    exact (hfin n hn2 hP).trans hB_le
  · have h1 := htail_bd n hn_tail hP
    have h2 : C_asymp ≤ C_asymp + C_pre := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
      (by positivity))

end UnifiedConvergenceRate

end Papers.arxiv_2608_25743
