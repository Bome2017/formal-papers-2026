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

public import Papers.arxiv_2608_25743.RiskDecomposition

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Independence.Integration

/-!
# Moment, Tail, and Remainder Risk Bounds (`riskTerm3`, `riskTerm5`, Step 7 `E_n^c`)

This module proves the remaining non-concentration expectations needed in the convergence-rate
proofs of Kohler, Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`):

- `measureReal_compl_goodSampleEvent_le`: exponential union bound for
  `μ.real (goodSampleEvent Y β)ᶜ ≤ n * exp (-c2 * β) * E[exp (c2 * Y0^2)]`.
- `integral_riskTerm5_le` (Step 5): bound on `E[T_{5,n}]` over the bad-sample event `E_n^c`.
- `integral_m_sub_mTrunc_sq_le`: conditional Jensen tail bound on `E[(m(X0) - m_β(X0))^2]`.
- `integral_riskTerm3_le` (Step 4): explicit AM-GM and conditional-Jensen bound on `E[T_{3,n}]`.
- `integral_m_sub_Y_sq_mul_ind_compl_le` (Step 7): independence-based bound on
  `E[(n)⁻¹ * ∑ i, (m(X_i) - Y_i)^2 * 1_{E_n^c}]` avoiding the `√P(E_n^c)` loss when
  `c1 * c2 = 2`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.4 (Step 4 / Bauer and Kohler 2019, Lemma 1, lines 4271–4277): `integral_riskTerm3_le`.
- Section 5.4 (Step 5, lines 4280–4312): `measureReal_compl_goodSampleEvent_le`,
  `integral_riskTerm5_le`.
- Section 5.4 (Step 7, lines 4664–4683): `integral_m_sub_Y_sq_mul_ind_compl_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

section RiskBounds

private lemma sq_integral_le_integral_sq' {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hf : Integrable f ν) (hsq : Integrable (fun y : ℝ ↦ f y ^ 2) ν) :
    (∫ y, f y ∂ν) ^ 2 ≤ ∫ y, f y ^ 2 ∂ν := by
  set c := ∫ y, f y ∂ν
  have hnn : 0 ≤ ∫ y, (f y - c) ^ 2 ∂ν := integral_nonneg fun y ↦ sq_nonneg _
  have hexp : ∫ y, (f y - c) ^ 2 ∂ν = (∫ y, f y ^ 2 ∂ν) - c ^ 2 := by
    have heq : (fun y : ℝ ↦ (f y - c) ^ 2) =
        fun y ↦ (f y ^ 2 + (-2 * c) * f y) + c ^ 2 := by ext y; ring
    have h12 : Integrable (fun y : ℝ ↦ f y ^ 2 + (-2 * c) * f y) ν :=
      hsq.add (hf.const_mul (-2 * c))
    rw [heq, integral_add h12 (integrable_const _),
      integral_add hsq (hf.const_mul (-2 * c)), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, c]
    ring
  linarith

private lemma abs_sub_trunc_le_indicator {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    |y - trunc β y| ≤ |y| * ({z : ℝ | β < |z|}.indicator (fun _ ↦ (1 : ℝ)) y) := by
  by_cases hy : β < |y|
  · have hmem : y ∈ {z : ℝ | β < |z|} := hy
    simp only [hmem, indicator_of_mem, mul_one]
    rw [trunc_def]
    rcases lt_or_ge y 0 with hy_neg | hy_nn
    · rw [abs_of_neg hy_neg] at hy ⊢
      rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg hy_nn] at hy ⊢
      rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · have hmem : y ∉ {z : ℝ | β < |z|} := hy
    simp only [hmem, not_false_eq_true, indicator_of_notMem, mul_zero]
    rw [trunc_eq_self (not_lt.mp hy), sub_self, abs_zero]

private lemma sq_sub_trunc_le_indicator {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    (y - trunc β y) ^ 2 ≤
      y ^ 2 * ({z : ℝ | β ^ 2 < z ^ 2}.indicator (fun _ ↦ (1 : ℝ)) y) := by
  by_cases hy : β ^ 2 < y ^ 2
  · have hmem : y ∈ {z : ℝ | β ^ 2 < z ^ 2} := hy
    simp only [hmem, indicator_of_mem, mul_one]
    have hlt : β < |y| := by
      have hsq : |β| ^ 2 < |y| ^ 2 := by simpa [sq_abs] using hy
      have hlt_abs := (sq_lt_sq.mp hy)
      rwa [abs_of_nonneg hβ] at hlt_abs
    have hdiff := abs_sub_trunc_le_indicator hβ y
    have hmem2 : y ∈ {z : ℝ | β < |z|} := hlt
    simp only [hmem2, indicator_of_mem, mul_one] at hdiff
    rw [← sq_abs (y - trunc β y), ← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  · have hmem : y ∉ {z : ℝ | β ^ 2 < z ^ 2} := hy
    simp only [hmem, not_false_eq_true, indicator_of_notMem, mul_zero]
    have hle : |y| ≤ β := by
      have h1 : |y| ^ 2 ≤ β ^ 2 := by simpa [sq_abs] using not_lt.mp hy
      exact le_of_sq_le_sq h1 hβ
    rw [trunc_eq_self hle, sub_self, zero_pow two_ne_zero]

/-- Union bound on the complement of `goodSampleEvent Y β` under `IsRegressionSetting`. -/
theorem measureReal_compl_goodSampleEvent_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) (β : ℝ) :
    μ.real (goodSampleEvent Y β)ᶜ ≤
      (n : ℝ) * Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have ⟨_, hX0, hY0, hX, hY, _, hmap, _, hexp, _⟩ := hreg
  have hcompl : (goodSampleEvent Y β)ᶜ = ⋃ i : Fin n, {ω | β < Y i ω ^ 2} := by
    ext ω
    simp [goodSampleEvent_def]
  rw [hcompl, Measure.real_def]
  have hle_enn : μ (⋃ i : Fin n, {ω | β < Y i ω ^ 2}) ≤
      ∑ i : Fin n, μ {ω | β < Y i ω ^ 2} := measure_iUnion_fintype_le μ _
  have hsum_ne_top : (∑ i : Fin n, μ {ω | β < Y i ω ^ 2}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ _
  have hreal_le : (μ (⋃ i : Fin n, {ω | β < Y i ω ^ 2})).toReal ≤
      ∑ i : Fin n, μ.real {ω | β < Y i ω ^ 2} := by
    calc (μ (⋃ i : Fin n, {ω | β < Y i ω ^ 2})).toReal
        ≤ (∑ i : Fin n, μ {ω | β < Y i ω ^ 2}).toReal :=
          ENNReal.toReal_mono hsum_ne_top hle_enn
      _ = ∑ i : Fin n, μ.real {ω | β < Y i ω ^ 2} :=
          ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _
  refine hreal_le.trans ?_
  have hterm : ∀ i : Fin n,
      μ.real {ω | β < Y i ω ^ 2} ≤ Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
    intro i
    rw [measureReal_sq_gt_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) β]
    exact measureReal_sq_gt_le hc2 hexp β
  calc ∑ i : Fin n, μ.real {ω | β < Y i ω ^ 2}
      ≤ ∑ _ : Fin n, Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
        simp [mul_assoc]

/-- Step 5 bound on `E[T_{5,n}]`: population `L²` error restricted to the bad sample event
`E_n^c`. -/
theorem integral_riskTerm5_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β M_m : ℝ} (hβ : 0 ≤ β) (_hM_nn : 0 ≤ M_m)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    ∫ ω, riskTerm5 μ X0 Y m β mn ω ∂μ ≤
      (2 * β ^ 2 + 2 * M_m ^ 2) * (n : ℝ) * Real.exp (-c2 * β) *
        ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have ⟨hprob, hX0, _, _, hY, _, _, hcube, _, hm_smooth, _⟩ := hreg
  have hm_meas : Measurable m := hm_smooth.measurable
  have hE : MeasurableSet (goodSampleEvent Y β) := measurableSet_goodSampleEvent hY β
  have hcube_ae := @ae_mem_closedCube_of_map_eq_one _ _ μ hprob _ _ _ hcube
  have hint5 := (integrable_riskTerms hreg hc2 hβ hmn_meas hmn_bd).2.2.2.2.2
  have hind_int : Integrable (fun ω ↦ (2 * β ^ 2 + 2 * M_m ^ 2) *
      (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hE.compl).const_mul (2 * β ^ 2 + 2 * M_m ^ 2)
  have hmono : ∫ ω, riskTerm5 μ X0 Y m β mn ω ∂μ ≤
      ∫ ω, (2 * β ^ 2 + 2 * M_m ^ 2) *
        (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    refine integral_mono hint5 hind_int fun ω ↦ ?_
    rw [riskTerm5_def]
    have hmn_x : Measurable (mn ω) := hmn_meas.comp (measurable_const.prodMk measurable_id)
    have hsq_int : Integrable (fun x ↦ (mn ω x - m x) ^ 2) (μ.map X0) := by
      refine (integrable_const (2 * β ^ 2 + 2 * M_m ^ 2)).mono'
        ((hmn_x.sub hm_meas).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hcube_ae] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
        rw [← sq_abs (mn ω x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
      have h2 : m x ^ 2 ≤ M_m ^ 2 := by
        rw [← sq_abs (m x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd x hx) 2
      nlinarith [sq_nonneg (mn ω x + m x)]
    have hl2_le : ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0) ≤ 2 * β ^ 2 + 2 * M_m ^ 2 := by
      have hle_const : ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0) ≤
          ∫ _ : EuclideanSpace ℝ (Fin d), (2 * β ^ 2 + 2 * M_m ^ 2) ∂(μ.map X0) := by
        refine integral_mono_ae hsq_int (integrable_const _) ?_
        filter_upwards [hcube_ae] with x hx
        have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
          rw [← sq_abs (mn ω x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
        have h2 : m x ^ 2 ≤ M_m ^ 2 := by
          rw [← sq_abs (m x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd x hx) 2
        nlinarith [sq_nonneg (mn ω x + m x)]
      have hconst_eq : ∫ _ : EuclideanSpace ℝ (Fin d), (2 * β ^ 2 + 2 * M_m ^ 2) ∂(μ.map X0) =
          2 * β ^ 2 + 2 * M_m ^ 2 := by
        rw [integral_const, smul_eq_mul, Measure.real_def,
          Measure.map_apply hX0 MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ]
        norm_num
      exact hle_const.trans_eq hconst_eq
    have hind_nn : 0 ≤ (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    exact mul_le_mul_of_nonneg_right hl2_le hind_nn
  have heval_ind : ∫ ω, (2 * β ^ 2 + 2 * M_m ^ 2) *
        (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      (2 * β ^ 2 + 2 * M_m ^ 2) * μ.real (goodSampleEvent Y β)ᶜ := by
    rw [integral_const_mul, MeasureTheory.integral_indicator hE.compl, setIntegral_const,
      smul_eq_mul, mul_one]
  have hstep : (2 * β ^ 2 + 2 * M_m ^ 2) * μ.real (goodSampleEvent Y β)ᶜ ≤
      (2 * β ^ 2 + 2 * M_m ^ 2) *
        ((n : ℝ) * Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
    mul_le_mul_of_nonneg_left (measureReal_compl_goodSampleEvent_le hreg hc2 β) (by positivity)
  exact ((hmono.trans_eq heval_ind).trans hstep).trans_eq (by ring)

/-- Conditional-Jensen tail bound on `E[(m(X0) - mTrunc μ X0 Y0 β (X0))^2]`. -/
theorem integral_m_sub_mTrunc_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) {c2 : ℝ} (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω))
    {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x, (m x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0) ≤
      (2 / c2) * Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have hY0_int := integrable_of_exp_sq hY0 hc2 hexp
  have hY0_sq := integrable_sq_of_exp_sq hY0 hc2 hexp
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXY : Measurable (fun ω ↦ (X0 ω, Y0 ω)) := hX0.prodMk hY0
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) ρ :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hXY.aemeasurable).mpr hY0_int
  have hprod_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ :=
    (integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable
      hXY.aemeasurable).mpr hY0_sq
  let tail : ℝ → ℝ := fun y ↦ y ^ 2 * ({z : ℝ | β ^ 2 < z ^ 2}.indicator (fun _ ↦ (1 : ℝ)) y)
  have htail_set : MeasurableSet {z : ℝ | β ^ 2 < z ^ 2} :=
    measurableSet_lt measurable_const (measurable_id.pow_const 2)
  have htail_meas : Measurable tail :=
    (measurable_id.pow_const 2).mul (measurable_one.indicator htail_set)
  have hprod_tail_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ tail p.2) ρ := by
    refine hprod_sq.mono' (htail_meas.comp measurable_snd).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    have hnn : 0 ≤ tail p.2 :=
      mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_of_nonneg hnn]
    by_cases hp : β ^ 2 < p.2 ^ 2
    · have hmem : p.2 ∈ {z : ℝ | β ^ 2 < z ^ 2} := hp
      simp [tail, hmem]
    · have hmem : p.2 ∉ {z : ℝ | β ^ 2 < z ^ 2} := hp
      simp [tail, hmem, sq_nonneg]
  have hkern_int : ∀ᵐ x ∂(μ.map X0), Integrable (fun y : ℝ ↦ y) (ρ.condKernel x) := by
    rw [← hfst]; exact hprod_int.condKernel_ae
  have hkern_sq : ∀ᵐ x ∂(μ.map X0), Integrable (fun y : ℝ ↦ y ^ 2) (ρ.condKernel x) := by
    rw [← hfst]; exact hprod_sq.condKernel_ae
  have hkern_tail_int : Integrable (fun x ↦ ∫ y, tail y ∂(ρ.condKernel x)) (μ.map X0) := by
    rw [← hfst]; exact hprod_tail_int.integral_condKernel
  have hm_ae := m_ae_eq_integral_condKernel hX0 hY0 hY0_int hm hm_cond
  have hm_sq : Integrable (fun x ↦ m x ^ 2) (μ.map X0) := by
    have hkern_sq_int : Integrable (fun x ↦ ∫ y, y ^ 2 ∂(ρ.condKernel x)) (μ.map X0) := by
      rw [← hfst]; exact hprod_sq.integral_condKernel
    refine hkern_sq_int.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hkern_int, hkern_sq, hm_ae] with x hx_int hx_sq hx_eq
    have hprob : IsProbabilityMeasure (ρ.condKernel x) := IsMarkovKernel.isProbabilityMeasure x
    rw [Real.norm_of_nonneg (sq_nonneg _), hx_eq]
    exact sq_integral_le_integral_sq' id hx_int hx_sq
  have hmT_sq : Integrable (fun x ↦ mTrunc μ X0 Y0 β x ^ 2) (μ.map X0) := by
    refine Integrable.of_bound ((measurable_mTrunc μ X0 Y0 β).pow_const 2).aestronglyMeasurable
      (β ^ 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (mTrunc μ X0 Y0 β x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mTrunc_le μ X0 Y0 hβ x) 2
  have hlhs_int : Integrable (fun x ↦ (m x - mTrunc μ X0 Y0 β x) ^ 2) (μ.map X0) := by
    refine (hm_sq.const_mul 2 |>.add (hmT_sq.const_mul 2)).mono'
      ((hm.sub (measurable_mTrunc μ X0 Y0 β)).pow_const 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (m x + mTrunc μ X0 Y0 β x)]
  have hae_le : ∀ᵐ x ∂(μ.map X0),
      (m x - mTrunc μ X0 Y0 β x) ^ 2 ≤ ∫ y, tail y ∂(ρ.condKernel x) := by
    filter_upwards [hkern_int, hkern_sq, hm_ae] with x hx_int hx_sq hx_eq
    have hprob : IsProbabilityMeasure (ρ.condKernel x) := IsMarkovKernel.isProbabilityMeasure x
    have htr_int : Integrable (trunc β) (ρ.condKernel x) :=
      Integrable.of_bound (continuous_trunc β).aestronglyMeasurable β
        (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le hβ y)
    have htr_sq : Integrable (fun y ↦ trunc β y ^ 2) (ρ.condKernel x) :=
      Integrable.of_bound ((continuous_trunc β).pow 2).aestronglyMeasurable (β ^ 2)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (trunc β y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_le hβ y) 2)
    have hdiff_sq : Integrable (fun y ↦ (y - trunc β y) ^ 2) (ρ.condKernel x) := by
      refine (hx_sq.const_mul 2 |>.add (htr_sq.const_mul 2)).mono'
        ((measurable_id.sub (measurable_trunc β)).pow_const 2).aestronglyMeasurable ?_
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (y + trunc β y)]
    have htail_x_int : Integrable tail (ρ.condKernel x) := by
      refine hx_sq.mono' htail_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ tail y :=
        mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Real.norm_of_nonneg hnn]
      by_cases hy : β ^ 2 < y ^ 2
      · have hmem : y ∈ {z : ℝ | β ^ 2 < z ^ 2} := hy; simp [tail, hmem]
      · have hmem : y ∉ {z : ℝ | β ^ 2 < z ^ 2} := hy; simp [tail, hmem, sq_nonneg]
    rw [hx_eq, mTrunc_def, ← integral_sub hx_int htr_int]
    refine (sq_integral_le_integral_sq' (fun y ↦ y - trunc β y) (hx_int.sub htr_int)
      hdiff_sq).trans ?_
    exact integral_mono hdiff_sq htail_x_int fun y ↦ sq_sub_trunc_le_indicator hβ y
  have h1 : ∫ x, (m x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0) ≤
      ∫ x, ∫ y, tail y ∂(ρ.condKernel x) ∂(μ.map X0) :=
    integral_mono_ae hlhs_int hkern_tail_int hae_le
  have h2 : ∫ x, ∫ y, tail y ∂(ρ.condKernel x) ∂(μ.map X0) =
      ∫ ω, Y0 ω ^ 2 * ({ω | β ^ 2 < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    rw [← hfst, Measure.integral_condKernel hprod_tail_int]
    exact integral_map hXY.aemeasurable (htail_meas.comp measurable_snd).aestronglyMeasurable
  exact (h1.trans_eq h2).trans (integral_sq_mul_indicator_sq_gt_le hY0 hc2 hexp (β ^ 2))

private lemma riskTerm3_summand_eq (a y yB m_x mB_x : ℝ) :
    2 * ((a - yB) ^ 2 - (mB_x - yB) ^ 2 - ((a - y) ^ 2 - (m_x - y) ^ 2)) =
      4 * (y - yB) * (a - mB_x) + 2 * (m_x - mB_x) * (m_x + mB_x - 2 * y) := by
  ring

/-- Step 4 bound on `E[T_{3,n}]`: empirical truncation difference on `E_n`. -/
theorem integral_riskTerm3_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β M_m : ℝ} (hβ : 0 ≤ β) (_hM_nn : 0 ≤ M_m)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    ∫ ω, riskTerm3 μ X0 Y0 X Y m β mn ω ∂μ ≤
      ((8 * β * (1 + 2 / c2) + 14 / c2) * (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
        3 * M_m ^ 2 + 3 * β ^ 2) * Real.exp (-c2 * β ^ 2 / 4) := by
  have ⟨hprob, hX0, hY0, hX, hY, _, hmap, hcube, hexp, hm_smooth, hm_cond, _⟩ := hreg
  have hm_meas : Measurable m := hm_smooth.measurable
  have hmT_meas : Measurable (mTrunc μ X0 Y0 β) := measurable_mTrunc μ X0 Y0 β
  have hY0_abs := integrable_abs_of_exp_sq hY0 hc2 hexp
  have hY0_sq := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hint3 := (integrable_riskTerms hreg hc2 hβ hmn_meas hmn_bd).2.2.2.1
  set s : ℝ := Real.exp (c2 * β ^ 2 / 8)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_sq : s ^ 2 = Real.exp (c2 * β ^ 2 / 4) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsinv_sq : (s⁻¹) ^ 2 = Real.exp (-c2 * β ^ 2 / 4) := by
    rw [inv_pow, hs_sq, ← Real.exp_neg]; congr 1; ring
  let gA : Fin n → Ω → ℝ := fun i ω ↦
    8 * β * (|Y i ω| * ({z : ℝ | β < |z|}.indicator (fun _ ↦ (1 : ℝ)) (Y i ω)))
  let gB1 : Fin n → Ω → ℝ := fun i ω ↦
    s ^ 2 * (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)) ^ 2
  let gB2 : Fin n → Ω → ℝ := fun i ω ↦
    (s⁻¹) ^ 2 * (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω) ^ 2
  have htail_set : MeasurableSet {z : ℝ | β < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail_meas : Measurable (fun y : ℝ ↦
      |y| * ({z : ℝ | β < |z|}.indicator (fun _ ↦ (1 : ℝ)) y)) :=
    continuous_abs.measurable.mul (measurable_one.indicator htail_set)
  have hgA_int : ∀ i : Fin n, Integrable (gA i) μ := fun i ↦ by
    have hYi_abs : Integrable (fun ω ↦ |Y i ω|) μ :=
      (integrable_comp_iff_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)
        (continuous_abs.measurable.comp measurable_snd)).mpr hY0_abs
    refine (hYi_abs.mono' (htail_meas.comp (hY i)).aestronglyMeasurable ?_).const_mul (8 * β)
    refine Eventually.of_forall fun ω ↦ ?_
    have hnn : 0 ≤ |Y i ω| * ({z : ℝ | β < |z|}.indicator (fun _ ↦ (1 : ℝ)) (Y i ω)) :=
      mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg hnn]
    by_cases hmem : β < |Y i ω|
    · have hm' : Y i ω ∈ {z : ℝ | β < |z|} := hmem; simp [hm']
    · have hm' : Y i ω ∉ {z : ℝ | β < |z|} := hmem; simp [hm', abs_nonneg]
  have hcube_ae := @ae_mem_closedCube_of_map_eq_one _ _ μ hprob _ _ _ hcube
  have hX_ae : ∀ i : Fin n, ∀ᵐ ω ∂μ, X i ω ∈ closedCube d α := fun i ↦ by
    have hmapX := map_fst_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)
    exact ae_of_ae_map (hX i).aemeasurable (hmapX ▸ hcube_ae)
  have hgB1_int : ∀ i : Fin n, Integrable (gB1 i) μ := fun i ↦ by
    have hm1 : Measurable (fun ω ↦ (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)) ^ 2) :=
      ((hm_meas.sub hmT_meas).comp (hX i)).pow_const 2
    refine (Integrable.mono' (integrable_const (2 * M_m ^ 2 + 2 * β ^ 2))
      hm1.aestronglyMeasurable ?_).const_mul (s ^ 2)
    filter_upwards [hX_ae i] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
      rw [← sq_abs (m (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (X i ω) hω) 2
    have h2 : mTrunc μ X0 Y0 β (X i ω) ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (mTrunc μ X0 Y0 β (X i ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_mTrunc_le μ X0 Y0 hβ (X i ω)) 2
    nlinarith [sq_nonneg (m (X i ω) + mTrunc μ X0 Y0 β (X i ω))]
  have hgB2_int : ∀ i : Fin n, Integrable (gB2 i) μ := fun i ↦ by
    have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
    have hm2 : Measurable (fun ω ↦ (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω) ^ 2) :=
      (((hm_meas.add hmT_meas).comp (hX i)).sub ((hY i).const_mul 2)).pow_const 2
    refine (((integrable_const (3 * M_m ^ 2 + 3 * β ^ 2)).add (hYi_sq.const_mul 12)).mono'
      hm2.aestronglyMeasurable ?_).const_mul ((s⁻¹) ^ 2)
    filter_upwards [hX_ae i] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have h1 : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
      rw [← sq_abs (m (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (X i ω) hω) 2
    have h2 : mTrunc μ X0 Y0 β (X i ω) ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (mTrunc μ X0 Y0 β (X i ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_mTrunc_le μ X0 Y0 hβ (X i ω)) 2
    nlinarith [sq_nonneg (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)),
      sq_nonneg (m (X i ω) + 2 * Y i ω),
      sq_nonneg (mTrunc μ X0 Y0 β (X i ω) + 2 * Y i ω)]
  have hrhs_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω)) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((hgA_int i).add (hgB1_int i)).add (hgB2_int i)).const_mul (n : ℝ)⁻¹
  have hmono : ∫ ω, riskTerm3 μ X0 Y0 X Y m β mn ω ∂μ ≤
      ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω) ∂μ := by
    refine integral_mono hint3 hrhs_int fun ω ↦ ?_
    rw [riskTerm3_def]
    have hrew : 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
            (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          (4 * (Y i ω - trunc β (Y i ω)) * (mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω)) +
            2 * (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)) *
              (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_comm 2 (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact riskTerm3_summand_eq (mn ω (X i ω)) (Y i ω) (trunc β (Y i ω)) (m (X i ω))
        (mTrunc μ X0 Y0 β (X i ω))
    have hpt_sum : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (4 * (Y i ω - trunc β (Y i ω)) * (mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω)) +
            2 * (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)) *
              (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      have hA_i : 4 * (Y i ω - trunc β (Y i ω)) * (mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω)) ≤
          gA i ω := by
        have hdiff_bd : |mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω)| ≤ 2 * β :=
          (abs_sub _ _).trans (by linarith [hmn_bd ω (X i ω), abs_mTrunc_le μ X0 Y0 hβ (X i ω)])
        calc 4 * (Y i ω - trunc β (Y i ω)) * (mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω))
            ≤ |4 * (Y i ω - trunc β (Y i ω)) * (mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω))| :=
              le_abs_self _
          _ = 4 * |Y i ω - trunc β (Y i ω)| * |mn ω (X i ω) - mTrunc μ X0 Y0 β (X i ω)| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ ≤ 4 * (|Y i ω| * ({z : ℝ | β < |z|}.indicator (fun _ ↦ (1 : ℝ)) (Y i ω))) *
                (2 * β) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_sub_trunc_le_indicator hβ (Y i ω))
                (by norm_num)) hdiff_bd (abs_nonneg _) (by
                  refine mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) ?_)
                  exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          _ = gA i ω := by dsimp only [gA]; ring
      have hB_i : 2 * (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)) *
            (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω) ≤ gB1 i ω + gB2 i ω := by
        set u := m (X i ω) - mTrunc μ X0 Y0 β (X i ω)
        set v := m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω
        have ham : 2 * u * v ≤ (s * u) ^ 2 + (s⁻¹ * v) ^ 2 := by
          have hsq : 0 ≤ (s * u - s⁻¹ * v) ^ 2 := sq_nonneg _
          have hs_cancel : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
          nlinarith [show (s * u) * (s⁻¹ * v) = u * v by rw [mul_mul_mul_comm, hs_cancel, one_mul]]
        refine ham.trans_eq ?_
        dsimp only [gB1, gB2, u, v]
        rw [mul_pow, mul_pow]
      linarith
    have hrhs_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω) := by
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
      have ha : 0 ≤ gA i ω := mul_nonneg (by positivity)
        (mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      have hb1 : 0 ≤ gB1 i ω := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hb2 : 0 ≤ gB2 i ω := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hind_nn : 0 ≤ (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hind_le : (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
      by_cases hω : ω ∈ goodSampleEvent Y β <;> simp [hω]
    rw [hrew]
    calc _ ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω)) *
            (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_le_mul_of_nonneg_right hpt_sum hind_nn
      _ ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω)) * 1 :=
          mul_le_mul_of_nonneg_left hind_le hrhs_nn
      _ = _ := mul_one _
  have hterm_bd : ∀ i : Fin n, ∫ ω, (gA i ω + gB1 i ω + gB2 i ω) ∂μ ≤
      ((8 * β * (1 + 2 / c2) + 14 / c2) * (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
        3 * M_m ^ 2 + 3 * β ^ 2) * Real.exp (-c2 * β ^ 2 / 4) := by
    intro i
    have hadd1 : ∫ ω, ((gA i ω + gB1 i ω) + gB2 i ω) ∂μ =
        ∫ ω, (gA i ω + gB1 i ω) ∂μ + ∫ ω, gB2 i ω ∂μ :=
      integral_add ((hgA_int i).add (hgB1_int i)) (hgB2_int i)
    have hadd2 : ∫ ω, (gA i ω + gB1 i ω) ∂μ = ∫ ω, gA i ω ∂μ + ∫ ω, gB1 i ω ∂μ :=
      integral_add (hgA_int i) (hgB1_int i)
    rw [hadd1, hadd2]
    have hA_int : ∫ ω, gA i ω ∂μ ≤
        8 * β * (1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 4) *
          ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
      have heq_map : ∫ ω, gA i ω ∂μ =
          8 * β * ∫ ω, |Y0 ω| * ({ω | β < |Y0 ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
        dsimp only [gA]
        rw [integral_const_mul]
        congr 1
        have hcomp := integral_comp_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)
          (htail_meas.comp measurable_snd)
        simpa [Set.indicator, Set.mem_ofPred_eq] using hcomp
      rw [heq_map]
      have htail_bd := integral_abs_mul_indicator_abs_gt_le hY0 hc2 hexp hβ
      have hexp_le : Real.exp (-c2 * β ^ 2 / 2) ≤ Real.exp (-c2 * β ^ 2 / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ c2 * β ^ 2 := mul_nonneg hc2.le (sq_nonneg β)
        linarith
      have hexp_int_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
        integral_nonneg fun ω ↦ (Real.exp_pos _).le
      calc 8 * β * ∫ ω, |Y0 ω| * ({ω | β < |Y0 ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ
          ≤ 8 * β * ((1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 2) *
              ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
            mul_le_mul_of_nonneg_left htail_bd (by positivity)
        _ ≤ 8 * β * ((1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 4) *
              ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hexp_int_nn) (by positivity)
        _ = 8 * β * (1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 4) *
              ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by ring
    have hB1_int : ∫ ω, gB1 i ω ∂μ ≤
        (2 / c2) * Real.exp (-c2 * β ^ 2 / 4) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
      have heq_map : ∫ ω, gB1 i ω ∂μ =
          Real.exp (c2 * β ^ 2 / 4) * ∫ x, (m x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0) := by
        dsimp only [gB1]
        rw [integral_const_mul, hs_sq]
        congr 1
        have hcomp := integral_comp_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)
          (show Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
              (m p.1 - mTrunc μ X0 Y0 β p.1) ^ 2) from
            ((hm_meas.comp measurable_fst).sub (hmT_meas.comp measurable_fst)).pow_const 2)
        have hmx := integral_map hX0.aemeasurable
          ((hm_meas.sub hmT_meas).pow_const 2).aestronglyMeasurable (μ := μ)
        exact hcomp.trans (by simpa [Pi.sub_apply] using hmx.symm)
      rw [heq_map]
      have hjens := integral_m_sub_mTrunc_sq_le hX0 hY0 hc2 hexp hm_meas hm_cond hβ
      calc Real.exp (c2 * β ^ 2 / 4) * ∫ x, (m x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)
          ≤ Real.exp (c2 * β ^ 2 / 4) *
              ((2 / c2) * Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
            mul_le_mul_of_nonneg_left hjens (Real.exp_pos _).le
        _ = (2 / c2) * (Real.exp (c2 * β ^ 2 / 4) * Real.exp (-c2 * β ^ 2 / 2)) *
              ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by ring
        _ = (2 / c2) * Real.exp (-c2 * β ^ 2 / 4) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
            rw [← Real.exp_add]; congr 2; ring_nf
    have hB2_int : ∫ ω, gB2 i ω ∂μ ≤
        Real.exp (-c2 * β ^ 2 / 4) *
          (3 * M_m ^ 2 + 3 * β ^ 2 + (12 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) := by
      dsimp only [gB2]
      rw [integral_const_mul, hsinv_sq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
      have hm2 : Integrable (fun ω ↦ (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω) ^ 2) μ :=
        by
        have h0 : Integrable (gB2 i) μ := hgB2_int i
        have hpos : (s⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hs_pos.ne')
        refine (h0.const_mul ((s⁻¹) ^ 2)⁻¹).congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [gB2]
        rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
      have hbound_int : Integrable (fun ω ↦ 3 * M_m ^ 2 + 3 * β ^ 2 + 12 * Y i ω ^ 2) μ :=
        (integrable_const _).add (hYi_sq.const_mul 12)
      have h1 : ∫ ω, (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω) ^ 2 ∂μ ≤
          ∫ ω, (3 * M_m ^ 2 + 3 * β ^ 2 + 12 * Y i ω ^ 2) ∂μ := by
        refine integral_mono_ae hm2 hbound_int ?_
        filter_upwards [hX_ae i] with ω hω
        have hm1 : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
          rw [← sq_abs (m (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (X i ω) hω) 2
        have hm2' : mTrunc μ X0 Y0 β (X i ω) ^ 2 ≤ β ^ 2 := by
          rw [← sq_abs (mTrunc μ X0 Y0 β (X i ω))]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_mTrunc_le μ X0 Y0 hβ (X i ω)) 2
        nlinarith [sq_nonneg (m (X i ω) - mTrunc μ X0 Y0 β (X i ω)),
          sq_nonneg (m (X i ω) + 2 * Y i ω),
          sq_nonneg (mTrunc μ X0 Y0 β (X i ω) + 2 * Y i ω)]
      have h2 : ∫ ω, (3 * M_m ^ 2 + 3 * β ^ 2 + 12 * Y i ω ^ 2) ∂μ =
          3 * M_m ^ 2 + 3 * β ^ 2 + 12 * ∫ ω, Y0 ω ^ 2 ∂μ := by
        rw [integral_add (integrable_const _) (hYi_sq.const_mul 12), integral_const, smul_eq_mul,
          Measure.real_def, hprob.measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul,
          integral_sq_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)]
      have h3 : ∫ ω, Y0 ω ^ 2 ∂μ ≤ c2⁻¹ * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hY0_sq (hexp.const_mul c2⁻¹) fun ω ↦ ?_
        have hlin : c2 * Y0 ω ^ 2 ≤ Real.exp (c2 * Y0 ω ^ 2) := by
          linarith [Real.add_one_le_exp (c2 * Y0 ω ^ 2)]
        calc Y0 ω ^ 2 = c2⁻¹ * (c2 * Y0 ω ^ 2) := by field_simp [hc2.ne']
          _ ≤ c2⁻¹ * Real.exp (c2 * Y0 ω ^ 2) :=
              mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hc2.le)
      calc ∫ ω, (m (X i ω) + mTrunc μ X0 Y0 β (X i ω) - 2 * Y i ω) ^ 2 ∂μ
          ≤ 3 * M_m ^ 2 + 3 * β ^ 2 + 12 * ∫ ω, Y0 ω ^ 2 ∂μ := h1.trans_eq h2
        _ ≤ 3 * M_m ^ 2 + 3 * β ^ 2 + 12 * (c2⁻¹ * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num))
        _ = 3 * M_m ^ 2 + 3 * β ^ 2 + (12 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by ring
    calc ∫ ω, gA i ω ∂μ + ∫ ω, gB1 i ω ∂μ + ∫ ω, gB2 i ω ∂μ
        ≤ 8 * β * (1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 4) *
            (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
          (2 / c2) * Real.exp (-c2 * β ^ 2 / 4) * (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
          Real.exp (-c2 * β ^ 2 / 4) *
            (3 * M_m ^ 2 + 3 * β ^ 2 + (12 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
          add_le_add (add_le_add hA_int hB1_int) hB2_int
      _ = ((8 * β * (1 + 2 / c2) + 14 / c2) * (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
            3 * M_m ^ 2 + 3 * β ^ 2) * Real.exp (-c2 * β ^ 2 / 4) := by ring
  let K : ℝ := ((8 * β * (1 + 2 / c2) + 14 / c2) * (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
    3 * M_m ^ 2 + 3 * β ^ 2) * Real.exp (-c2 * β ^ 2 / 4)
  have hK_nn : 0 ≤ K := by
    have hexp_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ (Real.exp_pos _).le
    dsimp only [K]
    positivity
  have hrhs_eval : ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (gA i ω + gB1 i ω + gB2 i ω) ∂μ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (gA i ω + gB1 i ω + gB2 i ω) ∂μ := by
    rw [integral_const_mul, integral_finsetSum (f := fun i ω ↦ gA i ω + gB1 i ω + gB2 i ω)
      Finset.univ fun i _ ↦ ((hgA_int i).add (hgB1_int i)).add (hgB2_int i)]
  refine hmono.trans ?_
  rw [hrhs_eval]
  have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (gA i ω + gB1 i ω + gB2 i ω) ∂μ ≤
      (n : ℝ)⁻¹ * ∑ _ : Fin n, K :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_bd i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine hsum_le.trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact hK_nn
  | succ m' =>
    have hn_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hn_ne, one_mul]

/-- Step 7 independence-based bound on the empirical regression remainder over `E_n^c`:
avoids the `√P(E_n^c)` Cauchy-Schwarz loss when `c1 * c2 = 2`. -/
theorem integral_m_sub_Y_sq_mul_ind_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β M_m : ℝ} (_hβ : 0 ≤ β) (_hM_nn : 0 ≤ M_m)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((m (X i ω) - Y i ω) ^ 2 * (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω) ∂μ ≤
      (2 * M_m ^ 2 * Real.exp (-c2 * β) +
        (4 / c2) * Real.exp (-c2 * β / 2) +
        (n : ℝ) * (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
          Real.exp (-c2 * β)) *
        ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have ⟨hprob, hX0, hY0, hX, hY, hXY_ind, hmap, hcube, hexp, hm_smooth, _⟩ := hreg
  have hm_meas : Measurable m := hm_smooth.measurable
  have hY0_sq := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hE : MeasurableSet (goodSampleEvent Y β) := measurableSet_goodSampleEvent hY β
  have hcube_ae := @ae_mem_closedCube_of_map_eq_one _ _ μ hprob _ _ _ hcube
  have hX_ae : ∀ i : Fin n, ∀ᵐ ω ∂μ, X i ω ∈ closedCube d α := fun i ↦ by
    have hmapX := map_fst_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)
    exact ae_of_ae_map (hX i).aemeasurable (hmapX ▸ hcube_ae)
  have hm_sub_Y_int : ∀ i : Fin n, Integrable (fun ω ↦ (m (X i ω) - Y i ω) ^ 2) μ := fun i ↦ by
    have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
    refine ((integrable_const (2 * M_m ^ 2)).add (hYi_sq.const_mul 2)).mono'
      (((hm_meas.comp (hX i)).sub (hY i)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hX_ae i] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have hm_sq : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
      rw [← sq_abs (m (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (X i ω) hω) 2
    nlinarith [sq_nonneg (m (X i ω) + Y i ω)]
  have hm_sub_Y_compl_int : ∀ i : Fin n, Integrable (fun ω ↦
      (m (X i ω) - Y i ω) ^ 2 * (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω) μ := fun i ↦ by
    refine (hm_sub_Y_int i).mul_bdd (c := (1 : ℝ))
      (measurable_one.indicator hE.compl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ (goodSampleEvent Y β)ᶜ <;> simp [hω]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hm_sub_Y_compl_int i]
  have hterm : ∀ i : Fin n,
      ∫ ω, (m (X i ω) - Y i ω) ^ 2 * (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω ∂μ ≤
        (2 * M_m ^ 2 * Real.exp (-c2 * β) +
          (4 / c2) * Real.exp (-c2 * β / 2) +
          (n : ℝ) * (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
            Real.exp (-c2 * β)) *
          ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := fun i ↦ by
    let indY : Fin n → Ω → ℝ := fun j ω ↦
      ({z : ℝ | β < z ^ 2}.indicator (fun _ ↦ (1 : ℝ)) (Y j ω))
    have hgt_set : MeasurableSet {z : ℝ | β < z ^ 2} :=
      measurableSet_lt measurable_const (measurable_id.pow_const 2)
    have hindY_int : ∀ j : Fin n, Integrable (fun ω ↦
        (m (X i ω) - Y i ω) ^ 2 * indY j ω) μ := fun j ↦ by
      have hm_ind : Measurable (indY j) := (measurable_one.indicator hgt_set).comp (hY j)
      refine (hm_sub_Y_int i).mul_bdd (c := (1 : ℝ)) hm_ind.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [indY]
      by_cases hmem : Y j ω ∈ {z : ℝ | β < z ^ 2} <;> simp [hmem]
    have hind_sum_int : Integrable (fun ω ↦
        ∑ j : Fin n, (m (X i ω) - Y i ω) ^ 2 * indY j ω) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hindY_int j
    have hmono : ∫ ω, (m (X i ω) - Y i ω) ^ 2 *
          (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω ∂μ ≤
        ∫ ω, ∑ j : Fin n, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ := by
      refine integral_mono (hm_sub_Y_compl_int i) hind_sum_int fun ω ↦ ?_
      have hind_le : (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ≤
          ∑ j : Fin n, indY j ω := by
        by_cases hω : ω ∈ goodSampleEvent Y β
        · have hnot : ω ∉ (goodSampleEvent Y β)ᶜ := not_not.mpr hω
          simp only [hnot, not_false_eq_true, indicator_of_notMem]
          exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
        · simp only [goodSampleEvent_def, Set.mem_ofPred_eq, not_forall, not_le] at hω
          obtain ⟨j₀, hj₀⟩ := hω
          have hmem : ω ∈ (goodSampleEvent Y β)ᶜ := by
            simp only [Set.mem_compl_iff, mem_goodSampleEvent_iff, not_forall, not_le]
            exact ⟨j₀, hj₀⟩
          simp only [hmem, indicator_of_mem]
          have hsingle : indY j₀ ω = 1 := by
            have hm' : Y j₀ ω ∈ {z : ℝ | β < z ^ 2} := hj₀
            simp [indY, hm']
          calc (1 : ℝ) = indY j₀ ω := hsingle.symm
            _ ≤ ∑ j : Fin n, indY j ω := Finset.single_le_sum
                (fun j _ ↦ show 0 ≤ indY j ω from indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (Finset.mem_univ j₀)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hind_le (sq_nonneg _)
    have hsplit : ∫ ω, ∑ j : Fin n, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ =
        ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY i ω ∂μ +
          ∑ j ∈ Finset.univ.erase i, ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hindY_int j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY i ω ∂μ ≤
        (2 * M_m ^ 2 * Real.exp (-c2 * β) + (4 / c2) * Real.exp (-c2 * β / 2)) *
          ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
      have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
      have hind1_int : Integrable (fun ω ↦ 2 * M_m ^ 2 * indY i ω) μ :=
        ((integrable_const (1 : ℝ)).indicator (hY i hgt_set)).const_mul (2 * M_m ^ 2)
      have hind2_int : Integrable (fun ω ↦ 2 * (Y i ω ^ 2 * indY i ω)) μ := by
        refine (hYi_sq.mul_bdd (c := (1 : ℝ))
          ((measurable_one.indicator hgt_set).comp (hY i)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)).const_mul 2
        rw [Real.norm_eq_abs]
        by_cases hm' : Y i ω ∈ {z : ℝ | β < z ^ 2} <;> simp [hm']
      have h1 : ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY i ω ∂μ ≤
          ∫ ω, (2 * M_m ^ 2 * indY i ω + 2 * (Y i ω ^ 2 * indY i ω)) ∂μ := by
        refine integral_mono_ae (hindY_int i) (hind1_int.add hind2_int) ?_
        filter_upwards [hX_ae i] with ω hω
        have hm_sq : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
          rw [← sq_abs (m (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (X i ω) hω) 2
        have hsq : (m (X i ω) - Y i ω) ^ 2 ≤ 2 * M_m ^ 2 + 2 * Y i ω ^ 2 := by
          nlinarith [sq_nonneg (m (X i ω) + Y i ω)]
        have hind_nn : 0 ≤ indY i ω := indicator_nonneg (fun _ _ ↦ zero_le_one) _
        calc (m (X i ω) - Y i ω) ^ 2 * indY i ω
            ≤ (2 * M_m ^ 2 + 2 * Y i ω ^ 2) * indY i ω :=
              mul_le_mul_of_nonneg_right hsq hind_nn
          _ = 2 * M_m ^ 2 * indY i ω + 2 * (Y i ω ^ 2 * indY i ω) := by ring
      rw [integral_add hind1_int hind2_int, integral_const_mul, integral_const_mul] at h1
      have hprob_i : ∫ ω, indY i ω ∂μ = μ.real {ω | β < Y i ω ^ 2} := by
        have hset : {ω | β < Y i ω ^ 2} = Y i ⁻¹' {z | β < z ^ 2} := rfl
        have hind_eq : (fun ω ↦ indY i ω) = {ω | β < Y i ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [indY, Set.indicator]
        rw [hind_eq, hset, MeasureTheory.integral_indicator (hY i hgt_set), setIntegral_const,
          smul_eq_mul, mul_one, ← hset]
      have hsq_tail_eq : ∫ ω, Y i ω ^ 2 * indY i ω ∂μ =
          ∫ ω, Y0 ω ^ 2 * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
        have hind_eq : (fun ω ↦ Y i ω ^ 2 * indY i ω) =
            fun ω ↦ Y i ω ^ 2 * ({ω | β < Y i ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
          ext ω; simp [indY, Set.indicator]
        rw [hind_eq]
        exact integral_sq_mul_indicator_sq_gt_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) β
      rw [hprob_i, measureReal_sq_gt_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) β,
        hsq_tail_eq] at h1
      have htail1 := measureReal_sq_gt_le hc2 hexp β
      have htail2 := integral_sq_mul_indicator_sq_gt_le hY0 hc2 hexp β
      calc ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY i ω ∂μ
          ≤ 2 * M_m ^ 2 * μ.real {ω | β < Y0 ω ^ 2} +
              2 * ∫ ω, Y0 ω ^ 2 * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := h1
        _ ≤ 2 * M_m ^ 2 * (Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) +
              2 * ((2 / c2) * Real.exp (-c2 * β / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
            add_le_add (mul_le_mul_of_nonneg_left htail1 (by positivity))
              (mul_le_mul_of_nonneg_left htail2 (by norm_num))
        _ = (2 * M_m ^ 2 * Real.exp (-c2 * β) + (4 / c2) * Real.exp (-c2 * β / 2)) *
              ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by ring
    have hoff_diag : ∀ j ∈ Finset.univ.erase i,
        ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ ≤
          (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
            Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := fun j hj ↦ by
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hind_ij : (fun ω ↦ (X i ω, Y i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, Y j ω)) :=
        hXY_ind.indepFun hne
      let φ₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ (m q.1 - q.2) ^ 2
      let φ₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
        fun q ↦ {z : ℝ | β < z ^ 2}.indicator (fun _ ↦ (1 : ℝ)) q.2
      have hφ₁ : Measurable φ₁ := ((hm_meas.comp measurable_fst).sub measurable_snd).pow_const 2
      have hφ₂ : Measurable φ₂ := (measurable_one.indicator hgt_set).comp measurable_snd
      have hfact : ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ =
          (∫ ω, (m (X i ω) - Y i ω) ^ 2 ∂μ) * (∫ ω, indY j ω ∂μ) :=
        hind_ij.integral_fun_comp_mul_comp ((hX i).prodMk (hY i)).aemeasurable
          ((hX j).prodMk (hY j)).aemeasurable hφ₁.aestronglyMeasurable hφ₂.aestronglyMeasurable
      have hsq_bd : ∫ ω, (m (X i ω) - Y i ω) ^ 2 ∂μ ≤
          2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
        have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
        have h1 : ∫ ω, (m (X i ω) - Y i ω) ^ 2 ∂μ ≤
            ∫ ω, (2 * M_m ^ 2 + 2 * Y i ω ^ 2) ∂μ := by
          refine integral_mono_ae (hm_sub_Y_int i)
            ((integrable_const (2 * M_m ^ 2)).add (hYi_sq.const_mul 2)) ?_
          filter_upwards [hX_ae i] with ω hω
          have hm_sq : m (X i ω) ^ 2 ≤ M_m ^ 2 := by
            rw [← sq_abs (m (X i ω))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (X i ω) hω) 2
          nlinarith [sq_nonneg (m (X i ω) + Y i ω)]
        have h2 : ∫ ω, (2 * M_m ^ 2 + 2 * Y i ω ^ 2) ∂μ =
            2 * M_m ^ 2 + 2 * ∫ ω, Y0 ω ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) (hYi_sq.const_mul 2), integral_const, smul_eq_mul,
            Measure.real_def, hprob.measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul,
            integral_sq_eq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i)]
        have h3 : ∫ ω, Y0 ω ^ 2 ∂μ ≤ c2⁻¹ * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
          rw [← integral_const_mul]
          refine integral_mono hY0_sq (hexp.const_mul c2⁻¹) fun ω ↦ ?_
          have hlin : c2 * Y0 ω ^ 2 ≤ Real.exp (c2 * Y0 ω ^ 2) := by
            linarith [Real.add_one_le_exp (c2 * Y0 ω ^ 2)]
          calc Y0 ω ^ 2 = c2⁻¹ * (c2 * Y0 ω ^ 2) := by field_simp [hc2.ne']
            _ ≤ c2⁻¹ * Real.exp (c2 * Y0 ω ^ 2) :=
                mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hc2.le)
        calc ∫ ω, (m (X i ω) - Y i ω) ^ 2 ∂μ
            ≤ 2 * M_m ^ 2 + 2 * ∫ ω, Y0 ω ^ 2 ∂μ := h1.trans_eq h2
          _ ≤ 2 * M_m ^ 2 + 2 * (c2⁻¹ * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 zero_le_two)
          _ = 2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by ring
      have hind_bd : ∫ ω, indY j ω ∂μ ≤
          Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
        have hset : {ω | β < Y j ω ^ 2} = Y j ⁻¹' {z | β < z ^ 2} := rfl
        have hind_eq : (fun ω ↦ indY j ω) = {ω | β < Y j ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [indY, Set.indicator]
        rw [hind_eq, hset, MeasureTheory.integral_indicator (hY j hgt_set), setIntegral_const,
          smul_eq_mul, mul_one, ← hset,
          measureReal_sq_gt_eq_of_map_prod_eq hX0 hY0 (hX j) (hY j) (hmap j) β]
        exact measureReal_sq_gt_le hc2 hexp β
      have hsq_nn : 0 ≤ ∫ ω, (m (X i ω) - Y i ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
      have hind_nn : 0 ≤ ∫ ω, indY j ω ∂μ :=
        integral_nonneg fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
      rw [hfact, mul_assoc]
      exact mul_le_mul hsq_bd hind_bd hind_nn (by
        have hexp_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
          integral_nonneg fun ω ↦ (Real.exp_pos _).le
        positivity)
    have hsum_off : ∑ j ∈ Finset.univ.erase i, ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ ≤
        (n : ℝ) * (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
          Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
      have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans (by simp))
      have hexp_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
        integral_nonneg fun ω ↦ (Real.exp_pos _).le
      have hC_nn : 0 ≤ (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
          Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by positivity
      calc ∑ j ∈ Finset.univ.erase i, ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ
          ≤ ∑ _ ∈ Finset.univ.erase i,
              (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
                Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
            Finset.sum_le_sum hoff_diag
        _ = ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) *
              ((2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
                Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
                Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) :=
            mul_le_mul_of_nonneg_right hcard hC_nn
        _ = (n : ℝ) * (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
              Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by ring
    calc ∫ ω, (m (X i ω) - Y i ω) ^ 2 * (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω ∂μ
        ≤ ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY i ω ∂μ +
            ∑ j ∈ Finset.univ.erase i, ∫ ω, (m (X i ω) - Y i ω) ^ 2 * indY j ω ∂μ :=
          hmono.trans_eq hsplit
      _ ≤ (2 * M_m ^ 2 * Real.exp (-c2 * β) + (4 / c2) * Real.exp (-c2 * β / 2)) *
              ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ +
            (n : ℝ) * (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
              Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
          add_le_add hdiag hsum_off
      _ = _ := by ring
  let K : ℝ := (2 * M_m ^ 2 * Real.exp (-c2 * β) +
      (4 / c2) * Real.exp (-c2 * β / 2) +
      (n : ℝ) * (2 * M_m ^ 2 + (2 / c2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) *
        Real.exp (-c2 * β)) *
      ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ
  have hK_nn : 0 ≤ K := by
    have hexp_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ (Real.exp_pos _).le
    dsimp only [K]
    positivity
  have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, (m (X i ω) - Y i ω) ^ 2 * (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω ∂μ ≤
      (n : ℝ)⁻¹ * ∑ _ : Fin n, K :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine hsum_le.trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    have hexp_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ (Real.exp_pos _).le
    positivity
  | succ m' =>
    have hn_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hn_ne, one_mul]

end RiskBounds

end Papers.arxiv_2608_25743
