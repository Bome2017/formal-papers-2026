module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2605_26547.MartingaleBounds

/-!
# Stitched Sub-Gaussian Product Martingale Boundary

Stitched time-uniform high-probability boundary for adaptive product martingales with predictable
contraction factors `q_k ∈ (0, 1]` and conditional sub-Gaussian martingale differences, proved via
exponential supermartingales, Ville's inequality (`MartingaleBounds`), and geometric variance
peeling.

## Main declarations

* `Papers.arxiv_2605_26547.zoStitchedConst`: explicit universal constant `C_st(C)`.
* `Papers.arxiv_2605_26547.zoProdPrefix`: prefix contraction product `P_K = ∏_{t < K} q_t`.
* `Papers.arxiv_2605_26547.zoStitchedSum`: stitched martingale sum
  `S_K = P_K ∑_{k < K} ϑ_k / P_{k+1}`.
* `Papers.arxiv_2605_26547.zoStitchedVar`: stitched variance proxy
  `A_K = P_K^2 ∑_{k < K} v_k / P_{k+1}^2`.
* `Papers.arxiv_2605_26547.measureReal_stitched_product_mg`: stitched sub-Gaussian product
  boundary.

## Source correspondence

* `\label{lem:stitched_product_mg}` (`zo_hp_stochastic_subgaussian_arxiv.tex:L2367-2586`):
  `Papers.arxiv_2605_26547.measureReal_stitched_product_mg`.
* `\eqref{eq:stitched_product_mg_raw_boundary}` (`L2505-2514`):
  `Papers.arxiv_2605_26547.measureReal_stitched_product_raw`.
* `\eqref{eq:variance_envelope_loglog_transfer}` (`L2550-2571`):
  `Papers.arxiv_2605_26547.mul_log_one_add_log_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Definitions and basic algebraic properties -/

section StitchedDefs

/-- Explicit universal constant `C_st(C)` in the stitched sub-Gaussian product boundary. -/
@[expose] def zoStitchedConst (C : ℝ) : ℝ :=
  3 * Real.sqrt (2 * (max C 0 + 2))

/-- Positivity of `zoStitchedConst C` for every `C : ℝ`. -/
theorem zoStitchedConst_pos (C : ℝ) : 0 < zoStitchedConst C := by
  dsimp only [zoStitchedConst]
  have h : 0 < 2 * (max C 0 + 2) := by
    have := le_max_right C 0
    linarith
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr h)

/-- Prefix product `P_K = ∏ t ∈ Finset.range K, q t`. -/
@[expose] def zoProdPrefix {Ω : Type*} (q : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  ∏ t ∈ Finset.range K, q t ω

/-- Stitched martingale sum `S_K = P_K * ∑ k ∈ Finset.range K, ϑ k / P_{k + 1}`. -/
@[expose] def zoStitchedSum {Ω : Type*} (q ϑ : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  zoProdPrefix q K ω * ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω

/-- Stitched variance proxy `A_K = P_K ^ 2 * ∑ k ∈ Finset.range K, v k / P_{k + 1} ^ 2`. -/
@[expose] def zoStitchedVar {Ω : Type*} (q v : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  zoProdPrefix q K ω ^ 2 * ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2

@[simp] theorem zoProdPrefix_zero {Ω : Type*} (q : ℕ → Ω → ℝ) (ω : Ω) :
    zoProdPrefix q 0 ω = 1 := by
  simp [zoProdPrefix]

theorem zoProdPrefix_succ {Ω : Type*} (q : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    zoProdPrefix q (K + 1) ω = zoProdPrefix q K ω * q K ω := by
  simp [zoProdPrefix, Finset.prod_range_succ]

theorem zoProdPrefix_pos {Ω : Type*} {q : ℕ → Ω → ℝ} {T K : ℕ} (hKT : K ≤ T)
    (hq : ∀ k < T, ∀ ω, 0 < q k ω) (ω : Ω) :
    0 < zoProdPrefix q K ω :=
  Finset.prod_pos fun t ht ↦ hq t (lt_of_lt_of_le (Finset.mem_range.mp ht) hKT) ω

theorem zoProdPrefix_le_one {Ω : Type*} {q : ℕ → Ω → ℝ} {T K : ℕ} (hKT : K ≤ T)
    (hq : ∀ k < T, ∀ ω, 0 < q k ω ∧ q k ω ≤ 1) (ω : Ω) :
    zoProdPrefix q K ω ≤ 1 := by
  induction K with
  | zero => simp [zoProdPrefix]
  | succ K ih =>
    rw [zoProdPrefix_succ]
    have hK : K < T := hKT
    nlinarith [ih hK.le, (hq K hK ω).1, (hq K hK ω).2]

end StitchedDefs

/-! ### Helper lemmas for supermartingales, zero-variance increments, and peeling -/

section StitchedHelpers

private lemma integrable_mul_of_condExp_le_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℕ mΩ} (t : ℕ) {W G : Ω → ℝ} {C : ℝ}
    (hW_meas : StronglyMeasurable[ℋ t] W) (hW_nonneg : ∀ ω, 0 ≤ W ω) (hW_int : Integrable W P)
    (hG_nonneg : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G P)
    (hG_cond : P[G | ℋ t] ≤ᵐ[P] fun _ ↦ C) :
    Integrable (fun ω ↦ W ω * G ω) P := by
  have hm : ℋ t ≤ mΩ := ℋ.le t
  have hC0 : 0 ≤ C := by
    have h0 : 0 ≤ ∫ ω, P[G | ℋ t] ω ∂P :=
      integral_nonneg_of_ae (condExp_nonneg (ae_of_all _ hG_nonneg))
    have hle := integral_mono_ae integrable_condExp (integrable_const C) hG_cond
    simpa [integral_const, probReal_univ] using h0.trans hle
  refine ⟨(hW_meas.mono hm).aestronglyMeasurable.mul hG_int.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ mul_nonneg (hW_nonneg ω) (hG_nonneg ω))]
  let WL : ℕ → Ω → ℝ := fun L ω ↦ min (W ω) (L : ℝ)
  have hWL_m (L : ℕ) : StronglyMeasurable[ℋ t] (WL L) := by
    let _ : MeasurableSpace Ω := ℋ t
    exact hW_meas.inf stronglyMeasurable_const
  have hmono : Monotone (fun L ω ↦ ENNReal.ofReal (WL L ω * G ω)) := fun L₁ L₂ hL ω ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.mpr hL)) (hG_nonneg ω))
  have hsup (ω : Ω) : (⨆ L : ℕ, ENNReal.ofReal (WL L ω * G ω)) =
      ENNReal.ofReal (W ω * G ω) := by
    refine le_antisymm (iSup_le fun L ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hG_nonneg ω))) ?_
    obtain ⟨L, hL⟩ := exists_nat_ge (W ω)
    exact le_iSup_of_le L (by rw [show WL L ω = W ω from min_eq_left hL])
  simp_rw [← hsup]
  have haem (L : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (WL L ω * G ω)) P :=
    ((((hWL_m L).mono hm).aestronglyMeasurable.mul
      hG_int.aestronglyMeasurable).aemeasurable).ennreal_ofReal
  rw [lintegral_iSup' haem (ae_of_all _ fun ω L₁ L₂ hL ↦ hmono hL ω)]
  have hbound (L : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (WL L ω * G ω) ∂P ≤ ENNReal.ofReal ((∫ ω, W ω ∂P) * C) := by
    have hWL_nonneg (ω : Ω) : 0 ≤ WL L ω := le_min (hW_nonneg ω) (Nat.cast_nonneg L)
    have hWLG_int : Integrable (WL L * G) P := by
      refine hG_int.bdd_mul (c := (L : ℝ)) ((hWL_m L).mono hm).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hWL_nonneg ω)]
      exact min_le_right _ _
    have hpull : P[WL L * G | ℋ t] =ᵐ[P] WL L * P[G | ℋ t] :=
      condExp_mul_of_stronglyMeasurable_left (hWL_m L) hWLG_int hG_int
    have hcond_le : P[WL L * G | ℋ t] ≤ᵐ[P] fun ω ↦ W ω * C := by
      filter_upwards [hpull, hG_cond] with ω hp hle
      rw [hp, Pi.mul_apply]
      calc WL L ω * P[G | ℋ t] ω ≤ WL L ω * C := mul_le_mul_of_nonneg_left hle (hWL_nonneg ω)
        _ ≤ W ω * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC0
    have hint_le : ∫ ω, WL L ω * G ω ∂P ≤ (∫ ω, W ω ∂P) * C := by
      have h1 : ∫ ω, (WL L * G) ω ∂P = ∫ ω, P[WL L * G | ℋ t] ω ∂P :=
        (integral_condExp hm).symm
      have h2 := integral_mono_ae integrable_condExp (hW_int.mul_const C) hcond_le
      rw [integral_mul_const] at h2
      exact h1.trans_le h2
    exact (ofReal_integral_eq_lintegral_ofReal hWLG_int
      (ae_of_all _ fun ω ↦ mul_nonneg (hWL_nonneg ω) (hG_nonneg ω))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hint_le)
  exact (iSup_le hbound).trans_lt ENNReal.ofReal_lt_top

private lemma ae_nonpos_of_condExp_exp_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℕ mΩ} (k : ℕ) {S : Set Ω} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet[ℋ k] S) {X : Ω → ℝ} (hX_m : Measurable X)
    (h_exp : ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp ((if ω ∈ S then (n : ℝ) else 0) * X ω)) P ∧
      P[fun ω ↦ Real.exp ((if ω ∈ S then (n : ℝ) else 0) * X ω) | ℋ k] ≤ᵐ[P] fun _ ↦ 1) :
    ∀ᵐ ω ∂P, ω ∈ S → X ω ≤ 0 := by
  have hS0 : MeasurableSet S := ℋ.le k S hS
  have hnull_m (m : ℕ) :
      P {ω | ω ∈ S ∧ (1 : ℝ) / ((m : ℝ) + 1) ≤ X ω} = 0 := by
    let A : Set Ω := {ω | ω ∈ S ∧ (1 : ℝ) / ((m : ℝ) + 1) ≤ X ω}
    have hA_m : MeasurableSet A := hS0.inter (hX_m measurableSet_Ici)
    have hA_sub : A ⊆ S := fun _ hω ↦ hω.1
    have hbound (n : ℕ) :
        Real.exp ((n : ℝ) / ((m : ℝ) + 1)) * P.real A ≤ 1 := by
      let f : Ω → ℝ := fun ω ↦ Real.exp ((if ω ∈ S then (n : ℝ) else 0) * X ω)
      have hf_int : Integrable f P := (h_exp n).1
      have h1 : Real.exp ((n : ℝ) / ((m : ℝ) + 1)) * P.real A =
          ∫ _ in A, Real.exp ((n : ℝ) / ((m : ℝ) + 1)) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in A, Real.exp ((n : ℝ) / ((m : ℝ) + 1)) ∂P ≤ ∫ ω in A, f ω ∂P := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn hA_m ?_
        intro ω hω
        dsimp only [f]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hω.1).elim), Real.exp_le_exp]
        calc (n : ℝ) / ((m : ℝ) + 1) = (n : ℝ) * (1 / ((m : ℝ) + 1)) := by ring
          _ ≤ (n : ℝ) * X ω := mul_le_mul_of_nonneg_left hω.2 (Nat.cast_nonneg n)
      have h3 : ∫ ω in A, f ω ∂P ≤ ∫ ω in S, f ω ∂P :=
        setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Eventually.of_forall hA_sub)
      have h4 : ∫ ω in S, f ω ∂P ≤ P.real S := by
        rw [← setIntegral_condExp (ℋ.le k) hf_int hS]
        have hle := integral_mono_ae (μ := P.restrict S)
          integrable_condExp.integrableOn (integrable_const (1 : ℝ)).integrableOn
          (ae_restrict_of_ae (s := S) (h_exp n).2)
        exact hle.trans_eq (by simp [smul_eq_mul])
      have hPS : P.real S ≤ 1 :=
        (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
      exact h1.trans_le (h2.trans (h3.trans (h4.trans hPS)))
    have hPA_le (n : ℕ) : P.real A ≤ Real.exp (-((n : ℝ) / ((m : ℝ) + 1))) := by
      have hexp_pos : 0 < Real.exp ((n : ℝ) / ((m : ℝ) + 1)) := Real.exp_pos _
      rw [Real.exp_neg, ← one_div, le_div_iff₀' hexp_pos]
      simpa [mul_one] using hbound n
    have htend : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((m : ℝ) + 1)⁻¹) atTop atTop :=
        Tendsto.atTop_mul_const (inv_pos.mpr hm_pos) tendsto_natCast_atTop_atTop
      convert tendsto_neg_atTop_atBot.comp ht using 1
      ext n
      simp [div_eq_mul_inv]
    have hPA_zero : P.real A = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hPA_le) measureReal_nonneg
    rw [measureReal_def] at hPA_zero
    exact (ENNReal.toReal_eq_zero_iff _).mp hPA_zero |>.resolve_right (measure_ne_top P A)
  have hunion : {ω | ω ∈ S ∧ 0 < X ω} ⊆ ⋃ m : ℕ, {ω | ω ∈ S ∧ (1 : ℝ) / ((m : ℝ) + 1) ≤ X ω} := by
    intro ω ⟨hωS, hωX⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hωX
    exact Set.mem_iUnion.mpr ⟨m, hωS, hm.le⟩
  have hzero : P {ω | ω ∈ S ∧ 0 < X ω} = 0 :=
    measure_mono_null hunion (measure_iUnion_null hnull_m)
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp [not_le]

private lemma ae_zero_of_var_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℕ mΩ} {T : ℕ} {σ : ℝ} {v ϑ : ℕ → Ω → ℝ}
    (hv_meas : ∀ k < T, StronglyMeasurable[ℋ k] (v k))
    (hϑ_meas : ∀ k < T, StronglyMeasurable[ℋ (k + 1)] (ϑ k))
    (hϑ_exp : ∀ k < T, ∀ θ : Ω → ℝ, StronglyMeasurable[ℋ k] θ →
      Integrable (fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω)) P ∧
      P[fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω) | ℋ k] ≤ᵐ[P] fun _ ↦ 1) :
    ∀ᵐ ω ∂P, ∀ k < T, v k ω = 0 → ϑ k ω = 0 := by
  classical
  have hk_ae (k : ℕ) (hk : k < T) : ∀ᵐ ω ∂P, v k ω = 0 → ϑ k ω = 0 := by
    let S : Set Ω := {ω | v k ω = 0}
    have hS : MeasurableSet[ℋ k] S := (hv_meas k hk).measurable (measurableSet_singleton 0)
    have hϑ_m : Measurable (ϑ k) := ((hϑ_meas k hk).mono (ℋ.le (k + 1))).measurable
    have hpos : ∀ᵐ ω ∂P, ω ∈ S → ϑ k ω ≤ 0 := by
      refine ae_nonpos_of_condExp_exp_le_one k hS hϑ_m fun n ↦ ?_
      let θ : Ω → ℝ := fun ω ↦ if ω ∈ S then (n : ℝ) else 0
      have hθ_m : StronglyMeasurable[ℋ k] θ :=
        stronglyMeasurable_const.ite hS stronglyMeasurable_const
      have hsub (ω : Ω) :
          θ ω * ϑ k ω - θ ω ^ 2 * σ ^ 2 * v k ω = (if ω ∈ S then (n : ℝ) else 0) * ϑ k ω := by
        by_cases hω : ω ∈ S
        · have hv0 : v k ω = 0 := hω
          simp [θ, hω, hv0]
        · simp [θ, hω]
      simpa only [hsub] using hϑ_exp k hk θ hθ_m
    have hneg : ∀ᵐ ω ∂P, ω ∈ S → -ϑ k ω ≤ 0 := by
      refine ae_nonpos_of_condExp_exp_le_one k hS hϑ_m.neg fun n ↦ ?_
      let θ : Ω → ℝ := fun ω ↦ if ω ∈ S then -(n : ℝ) else 0
      have hθ_m : StronglyMeasurable[ℋ k] θ :=
        stronglyMeasurable_const.ite hS stronglyMeasurable_const
      have hsub (ω : Ω) :
          θ ω * ϑ k ω - θ ω ^ 2 * σ ^ 2 * v k ω =
            (if ω ∈ S then (n : ℝ) else 0) * (-ϑ k ω) := by
        by_cases hω : ω ∈ S
        · have hv0 : v k ω = 0 := hω
          simp only [θ, ite_eq_left_iff.mpr (fun h ↦ (h hω).elim), hv0, mul_zero, sub_zero]
          ring
        · simp [θ, hω]
      simpa only [hsub] using hϑ_exp k hk θ hθ_m
    filter_upwards [hpos, hneg] with ω hp hn hωS
    exact le_antisymm (hp hωS) (by linarith [hn hωS])
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range T, v k ω = 0 → ϑ k ω = 0 :=
    (Finset.eventually_all (Finset.range T)).mpr fun k hk ↦ hk_ae k (Finset.mem_range.mp hk)
  filter_upwards [hall] with ω hω k hk
  exact hω k (Finset.mem_range.mpr hk)

private lemma exp_supermartingale_of_subgaussian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℕ mΩ} {T : ℕ} {σ lam : ℝ} {q v ϑ : ℕ → Ω → ℝ}
    (hq_meas : ∀ k < T, StronglyMeasurable[ℋ k] (q k))
    (hv_meas : ∀ k < T, StronglyMeasurable[ℋ k] (v k))
    (hϑ_meas : ∀ k < T, StronglyMeasurable[ℋ (k + 1)] (ϑ k))
    (hϑ_exp : ∀ k < T, ∀ θ : Ω → ℝ, StronglyMeasurable[ℋ k] θ →
      Integrable (fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω)) P ∧
      P[fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω) | ℋ k] ≤ᵐ[P] fun _ ↦ 1) :
    let Mtilde : ℕ → Ω → ℝ :=
      fun K ω ↦ ∑ k ∈ Finset.range (min K T), ϑ k ω / zoProdPrefix q (k + 1) ω
    let Vtilde : ℕ → Ω → ℝ :=
      fun K ω ↦ ∑ k ∈ Finset.range (min K T), v k ω / zoProdPrefix q (k + 1) ω ^ 2
    let L : ℕ → Ω → ℝ :=
      fun K ω ↦ Real.exp (lam * Mtilde K ω - lam ^ 2 * σ ^ 2 * Vtilde K ω)
    Supermartingale L ℋ P := by
  intro Mtilde Vtilde L
  have hP_meas (k : ℕ) (hk : k < T) : StronglyMeasurable[ℋ k] (zoProdPrefix q (k + 1)) := by
    have hfn : zoProdPrefix q (k + 1) = ∏ t ∈ Finset.range (k + 1), q t := by
      ext ω; simp [zoProdPrefix]
    rw [hfn]
    refine Finset.stronglyMeasurable_prod (Finset.range (k + 1)) fun t ht ↦ ?_
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    exact (hq_meas t (lt_of_le_of_lt htk hk)).mono (ℋ.mono htk)
  have hL_adp : StronglyAdapted ℋ L := fun K ↦ by
    have hM_m : StronglyMeasurable[ℋ K] (Mtilde K) := by
      have hfn : Mtilde K =
          ∑ k ∈ Finset.range (min K T), (fun ω ↦ ϑ k ω / zoProdPrefix q (k + 1) ω) := by
        ext ω; simp [Mtilde]
      rw [hfn]
      refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
      have hk_min : k < min K T := Finset.mem_range.mp hk
      have hkT : k < T := lt_of_lt_of_le hk_min (min_le_right K T)
      have hk1K : k + 1 ≤ K := Nat.succ_le_of_lt (lt_of_lt_of_le hk_min (min_le_left K T))
      exact ((hϑ_meas k hkT).mono (ℋ.mono hk1K)).div
        ((hP_meas k hkT).mono (ℋ.mono (Nat.le_of_succ_le hk1K)))
    have hV_m : StronglyMeasurable[ℋ K] (Vtilde K) := by
      have hfn : Vtilde K =
          ∑ k ∈ Finset.range (min K T), (fun ω ↦ v k ω / zoProdPrefix q (k + 1) ω ^ 2) := by
        ext ω; simp [Vtilde]
      rw [hfn]
      refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
      have hk_min : k < min K T := Finset.mem_range.mp hk
      have hkT : k < T := lt_of_lt_of_le hk_min (min_le_right K T)
      have hkK : k ≤ K := (lt_of_lt_of_le hk_min (min_le_left K T)).le
      exact ((hv_meas k hkT).mono (ℋ.mono hkK)).div
        (((hP_meas k hkT).pow 2).mono (ℋ.mono hkK))
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hM_m.const_mul lam).sub (hV_m.const_mul (lam ^ 2 * σ ^ 2)))
  have hstep (k : ℕ) (hk : k < T) :=
    let θ : Ω → ℝ := fun ω ↦ lam / zoProdPrefix q (k + 1) ω
    have hθ_m : StronglyMeasurable[ℋ k] θ := stronglyMeasurable_const.div (hP_meas k hk)
    hϑ_exp k hk θ hθ_m
  have hL_fact (k : ℕ) (hk : k < T) (ω : Ω) :
      L (k + 1) ω = L k ω * Real.exp
        ((lam / zoProdPrefix q (k + 1) ω) * ϑ k ω -
          (lam / zoProdPrefix q (k + 1) ω) ^ 2 * σ ^ 2 * v k ω) := by
    simp only [L, Mtilde, Vtilde, Nat.min_eq_left (Nat.succ_le_of_lt hk),
      Nat.min_eq_left hk.le, Finset.sum_range_succ, ← Real.exp_add]
    congr 1
    ring
  have hL_int : ∀ K, Integrable (L K) P := fun K ↦ by
    induction K with
    | zero =>
      have hL0 : L 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [L, Mtilde, Vtilde]
      rw [hL0]
      exact integrable_const 1
    | succ k ih =>
      by_cases hk : k < T
      · have hfn : L (k + 1) = fun ω ↦ L k ω * Real.exp
            ((lam / zoProdPrefix q (k + 1) ω) * ϑ k ω -
              (lam / zoProdPrefix q (k + 1) ω) ^ 2 * σ ^ 2 * v k ω) :=
          funext (hL_fact k hk)
        rw [hfn]
        exact integrable_mul_of_condExp_le_const k (hL_adp k) (fun _ ↦ Real.exp_nonneg _) ih
          (fun _ ↦ Real.exp_nonneg _) (hstep k hk).1 (hstep k hk).2
      · have hTk : T ≤ k := Nat.le_of_not_lt hk
        have heq : L (k + 1) = L k := by
          ext ω
          dsimp only [L, Mtilde, Vtilde]
          rw [Nat.min_eq_right (Nat.le_succ_of_le hTk), Nat.min_eq_right hTk]
        rwa [heq]
  refine supermartingale_nat hL_adp hL_int fun k ↦ ?_
  by_cases hk : k < T
  · let G : Ω → ℝ := fun ω ↦ Real.exp
      ((lam / zoProdPrefix q (k + 1) ω) * ϑ k ω -
        (lam / zoProdPrefix q (k + 1) ω) ^ 2 * σ ^ 2 * v k ω)
    have hfact : L (k + 1) = L k * G := funext (hL_fact k hk)
    have hLG_int : Integrable (L k * G) P := hfact ▸ hL_int (k + 1)
    have hpull : P[L (k + 1) | ℋ k] =ᵐ[P] L k * P[G | ℋ k] :=
      hfact ▸ condExp_mul_of_stronglyMeasurable_left (hL_adp k) hLG_int (hstep k hk).1
    filter_upwards [hpull, (hstep k hk).2] with ω hp hle
    rw [hp, Pi.mul_apply]
    calc L k ω * P[G | ℋ k] ω ≤ L k ω * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = L k ω := mul_one _
  · have hTk : T ≤ k := Nat.le_of_not_lt hk
    have heq : L (k + 1) = L k := by
      ext ω
      dsimp only [L, Mtilde, Vtilde]
      rw [Nat.min_eq_right (Nat.le_succ_of_le hTk), Nat.min_eq_right hTk]
    rw [heq]
    exact (condExp_of_stronglyMeasurable (ℋ.le k) (hL_adp k) (hL_int k)).eventuallyEq.le

private lemma hasSum_one_div_succ_mul_succ_two :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by positivity)]
  have hsum (N : ℕ) :
      ∑ j ∈ Finset.range N, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  simp_rw [hsum]
  have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub ht

private lemma exists_epoch_of_pos_le {U V : ℝ} (hV0 : 0 < V) (hVU : V ≤ U) :
    ∃ j : ℕ, U / (2 : ℝ) ^ (j + 1) < V ∧ V ≤ U / (2 : ℝ) ^ j := by
  have _hU0 : 0 < U := hV0.trans_le hVU
  have hex : ∃ j : ℕ, U / (2 : ℝ) ^ (j + 1) < V := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (U / V) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hlt : U / V < (2 : ℝ) ^ (j + 1) := hj.trans (by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
    rw [div_lt_iff₀ hV0] at hlt
    linarith
  classical
  let j : ℕ := Nat.find hex
  refine ⟨j, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · simpa [hj0] using hVU
  · have hprev : ¬ U / (2 : ℝ) ^ ((j - 1) + 1) < V :=
      Nat.find_min hex (Nat.sub_lt hjpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hjpos] at hprev
    exact not_lt.mp hprev

/-- Deterministic log-log variance-envelope transfer inequality
(`\eqref{eq:variance_envelope_loglog_transfer}`): for `0 < a ≤ b` and `0 < U`,
`a * log (1 + log (exp 1 + U / a)) ≤ b * (1 + log (1 + log (exp 1 + U / b)))`. -/
theorem mul_log_one_add_log_le {a b U : ℝ} (ha : 0 < a) (hab : a ≤ b) (hU : 0 < U) :
    a * Real.log (1 + Real.log (Real.exp 1 + U / a)) ≤
      b * (1 + Real.log (1 + Real.log (Real.exp 1 + U / b))) := by
  let s : ℝ := b / a
  let x : ℝ := U / b
  have hs1 : 1 ≤ s := (one_le_div ha).mpr hab
  have hs0 : 0 < s := by positivity
  have hx0 : 0 < x := div_pos hU (ha.trans_le hab)
  have hUx : U / a = s * x := by
    dsimp [s, x]
    field_simp [ha.ne', (ha.trans_le hab).ne']
  have hex_pos : 1 ≤ Real.log (Real.exp 1 + x) := by
    have hle : Real.exp 1 ≤ Real.exp 1 + x := le_add_of_nonneg_right hx0.le
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle
  have hlog_sx : Real.log (Real.exp 1 + U / a) ≤ Real.log s + Real.log (Real.exp 1 + x) := by
    rw [hUx, ← Real.log_mul hs0.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have he : Real.exp 1 ≤ s * Real.exp 1 := le_mul_of_one_le_left (Real.exp_pos 1).le hs1
    linarith [mul_add s (Real.exp 1) x]
  have h1_le : 1 + Real.log (Real.exp 1 + U / a) ≤
      (1 + Real.log (Real.exp 1 + x)) * (1 + Real.log s) := by
    let p : ℝ := 1 + Real.log (Real.exp 1 + x)
    let q : ℝ := Real.log s
    have _hp1 : 1 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := Real.log_nonneg hs1
    have hpq : p + q ≤ p * (1 + q) := by nlinarith
    linarith
  have hloglog : Real.log (1 + Real.log (Real.exp 1 + U / a)) ≤
      Real.log (1 + Real.log (Real.exp 1 + x)) + Real.log (1 + Real.log s) := by
    have hpos1 : 0 < 1 + Real.log (Real.exp 1 + U / a) := by
      have : 1 ≤ Real.log (Real.exp 1 + U / a) := by
        have hle : Real.exp 1 ≤ Real.exp 1 + U / a := le_add_of_nonneg_right (by positivity)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle
      linarith
    have hpos2 : 0 < 1 + Real.log (Real.exp 1 + x) := by linarith
    have hpos3 : 0 < 1 + Real.log s := by linarith [Real.log_nonneg hs1]
    rw [← Real.log_mul hpos2.ne' hpos3.ne']
    exact Real.log_le_log hpos1 h1_le
  have hlog_s_le : Real.log (1 + Real.log s) ≤ s := by
    have h1 : 1 + Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
    have h2 : Real.log (1 + Real.log s) ≤ 1 + Real.log s - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [Real.log_nonneg hs1])
    have _h3 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
    linarith
  have ha_eq : a = b / s := by
    dsimp [s]
    field_simp [ha.ne', (ha.trans_le hab).ne']
  have hterm1 : (b / s) * Real.log (1 + Real.log (Real.exp 1 + x)) ≤
      b * Real.log (1 + Real.log (Real.exp 1 + x)) := by
    have hnn : 0 ≤ Real.log (1 + Real.log (Real.exp 1 + x)) :=
      Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right (div_le_self (ha.trans_le hab).le hs1) hnn
  have hterm2 : (b / s) * Real.log (1 + Real.log s) ≤ b := by
    have hbs0 : 0 ≤ b / s := div_nonneg (ha.trans_le hab).le hs0.le
    calc (b / s) * Real.log (1 + Real.log s) ≤ (b / s) * s :=
          mul_le_mul_of_nonneg_left hlog_s_le hbs0
      _ = b := div_mul_cancel₀ b hs0.ne'
  calc a * Real.log (1 + Real.log (Real.exp 1 + U / a))
      ≤ a * (Real.log (1 + Real.log (Real.exp 1 + x)) + Real.log (1 + Real.log s)) :=
        mul_le_mul_of_nonneg_left hloglog ha.le
    _ = (b / s) * Real.log (1 + Real.log (Real.exp 1 + x)) +
          (b / s) * Real.log (1 + Real.log s) := by
        rw [ha_eq]; ring
    _ ≤ b * Real.log (1 + Real.log (Real.exp 1 + x)) + b := add_le_add hterm1 hterm2
    _ = b * (1 + Real.log (1 + Real.log (Real.exp 1 + U / b))) := by dsimp [x]; ring

private lemma log_succ_mul_succ_two_le {j : ℕ} {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hV_le : V ≤ U / (2 : ℝ) ^ j) :
    Real.log (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
      2 + 2 * Real.log (1 + Real.log (Real.exp 1 + U / V)) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    calc Real.exp (1 / 2 : ℝ) ≤ (1 / 2 : ℝ)⁻¹ :=
          (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1
      _ = 2 := by norm_num
  have hexp_j : Real.exp ((j : ℝ) / 2) ≤ (2 : ℝ) ^ j := by
    have heq : ((j : ℝ) / 2) = (j : ℝ) * (1 / 2 : ℝ) := by ring
    rw [heq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half j
  have h2j_le_UV : (2 : ℝ) ^ j ≤ U / V := by
    rw [le_div_iff₀ hV]
    rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) j)] at hV_le
    linarith
  have hj_half_le : (j : ℝ) / 2 ≤ Real.log (Real.exp 1 + U / V) := by
    calc (j : ℝ) / 2 = Real.log (Real.exp ((j : ℝ) / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp 1 + U / V) := by
          refine Real.log_le_log (Real.exp_pos _) ?_
          linarith [Real.exp_pos 1, hexp_j, h2j_le_UV]
  have h1_le : 1 ≤ Real.log (Real.exp 1 + U / V) := by
    have : Real.exp 1 ≤ Real.exp 1 + U / V := le_add_of_nonneg_right (div_nonneg hU.le hV.le)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hj2_le : (j : ℝ) + 2 ≤ 2 * (1 + Real.log (Real.exp 1 + U / V)) := by linarith
  have hprod_le : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤
      4 * (1 + Real.log (Real.exp 1 + U / V)) ^ 2 := by
    have hj12 : (j : ℝ) + 1 ≤ (j : ℝ) + 2 := by linarith
    calc ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hj12 (by positivity)
      _ ≤ (2 * (1 + Real.log (Real.exp 1 + U / V))) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hj2_le 2
      _ = 4 * (1 + Real.log (Real.exp 1 + U / V)) ^ 2 := by ring
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h4e : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [this]
      nlinarith
    have := Real.log_lt_log (by norm_num) h4e
    rw [Real.log_exp] at this
    exact this.le
  calc Real.log (((j : ℝ) + 1) * ((j : ℝ) + 2))
      ≤ Real.log (4 * (1 + Real.log (Real.exp 1 + U / V)) ^ 2) :=
        Real.log_le_log (by positivity) hprod_le
    _ = Real.log 4 + 2 * Real.log (1 + Real.log (Real.exp 1 + U / V)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
    _ ≤ 2 + 2 * Real.log (1 + Real.log (Real.exp 1 + U / V)) := add_le_add_left hlog4 _

/-- Raw stitched boundary (`\eqref{eq:stitched_product_mg_raw_boundary}`): for any deterministic
`U > 0` and `0 < δ < 1`, with probability at least `1 - δ` (more precisely, outside a union of
bad events of total probability at most `δ`), every `K ≤ T` with `0 < Vtilde K ω ≤ U` satisfies
`Mtilde K ω ≤ 3 * σ * sqrt (Vtilde K ω * (2 * (1 + log (1 / δ)) + 2 * log (1 + log (e + U / Vt))))`.
-/
theorem measureReal_stitched_product_raw
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℕ mΩ} {T : ℕ} {σ δ U : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hU : 0 < U)
    {q v ϑ : ℕ → Ω → ℝ}
    (hq_meas : ∀ k < T, StronglyMeasurable[ℋ k] (q k))
    (hv_meas : ∀ k < T, StronglyMeasurable[ℋ k] (v k))
    (hϑ_meas : ∀ k < T, StronglyMeasurable[ℋ (k + 1)] (ϑ k))
    (hϑ_exp : ∀ k < T, ∀ θ : Ω → ℝ, StronglyMeasurable[ℋ k] θ →
      Integrable (fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω)) P ∧
      P[fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω) | ℋ k] ≤ᵐ[P] fun _ ↦ 1) :
    P.real {ω | ∃ K ≤ T,
      let Vtilde := ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2
      let Mtilde := ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω
      0 < Vtilde ∧ Vtilde ≤ U ∧
      3 * σ * Real.sqrt (Vtilde * (2 * (1 + Real.log (1 / δ)) +
        2 * Real.log (1 + Real.log (Real.exp 1 + U / Vtilde)))) < Mtilde} ≤ δ := by
  let Mtilde : ℕ → Ω → ℝ :=
    fun K ω ↦ ∑ k ∈ Finset.range (min K T), ϑ k ω / zoProdPrefix q (k + 1) ω
  let Vtilde : ℕ → Ω → ℝ :=
    fun K ω ↦ ∑ k ∈ Finset.range (min K T), v k ω / zoProdPrefix q (k + 1) ω ^ 2
  let deltaJ : ℕ → ℝ := fun j ↦ δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))
  let rJ : ℕ → ℝ := fun j ↦ Real.log (1 / deltaJ j)
  let uJ : ℕ → ℝ := fun j ↦ U / (2 : ℝ) ^ j
  let lamJ : ℕ → ℝ := fun j ↦ Real.sqrt (rJ j / (σ ^ 2 * uJ j))
  let BadJ : ℕ → Set Ω := fun j ↦
    {ω | ∃ K ≤ T, Real.exp (rJ j) ≤
      Real.exp (lamJ j * Mtilde K ω - lamJ j ^ 2 * σ ^ 2 * Vtilde K ω)}
  have hdeltaJ_pos (j : ℕ) : 0 < deltaJ j := by dsimp [deltaJ]; positivity
  have hdeltaJ_lt_one (j : ℕ) : deltaJ j < 1 := by
    dsimp [deltaJ]
    rw [div_lt_one (by positivity)]
    have h2 : (2 : ℝ) ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
      have _hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    linarith
  have hrJ_pos (j : ℕ) : 0 < rJ j :=
    Real.log_pos ((one_lt_div (hdeltaJ_pos j)).mpr (hdeltaJ_lt_one j))
  have huJ_pos (j : ℕ) : 0 < uJ j := by dsimp [uJ]; positivity
  have hlamJ_pos (j : ℕ) : 0 < lamJ j := by
    dsimp [lamJ]
    exact Real.sqrt_pos.mpr (div_pos (hrJ_pos j) (mul_pos (sq_pos_of_pos hσ) (huJ_pos j)))
  have hBadJ_le (j : ℕ) : P.real (BadJ j) ≤ deltaJ j := by
    let L : ℕ → Ω → ℝ := fun K ω ↦
      Real.exp (lamJ j * Mtilde K ω - lamJ j ^ 2 * σ ^ 2 * Vtilde K ω)
    have hL_super : Supermartingale L ℋ P :=
      exp_supermartingale_of_subgaussian hq_meas hv_meas hϑ_meas hϑ_exp
    have hL_nonneg : ∀ K, 0 ≤ᵐ[P] L K := fun _ ↦ ae_of_all _ fun _ ↦ Real.exp_nonneg _
    have hL0 : L 0 =ᵐ[P] 1 := ae_of_all _ fun ω ↦ by
      simp [L, Mtilde, Vtilde]
    have hville := measureReal_exists_le_supermartingale_ge_le_of_ae_eq_one
      hL_super hL_nonneg hL0 T (Real.exp_pos (rJ j))
    refine hville.trans_eq ?_
    rw [one_div, ← Real.exp_neg]
    change Real.exp (-Real.log (1 / deltaJ j)) = deltaJ j
    rw [Real.log_div one_ne_zero (hdeltaJ_pos j).ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log (hdeltaJ_pos j)]
  have hsub : {ω | ∃ K ≤ T,
      let Vt := ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2
      let Mt := ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω
      0 < Vt ∧ Vt ≤ U ∧
      3 * σ * Real.sqrt (Vt * (2 * (1 + Real.log (1 / δ)) +
        2 * Real.log (1 + Real.log (Real.exp 1 + U / Vt)))) < Mt} ⊆ ⋃ j : ℕ, BadJ j := by
    intro ω ⟨K, hKT, hVt0, hVtU, hMt_gt⟩
    obtain ⟨j, hj_low, hj_high⟩ := exists_epoch_of_pos_le hVt0 hVtU
    refine Set.mem_iUnion.mpr ⟨j, K, hKT, ?_⟩
    rw [Real.exp_le_exp]
    by_contra! hlt
    have hM_eq : Mtilde K ω = ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω := by
      dsimp [Mtilde]; rw [Nat.min_eq_left hKT]
    have hV_eq : Vtilde K ω = ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2 := by
      dsimp [Vtilde]; rw [Nat.min_eq_left hKT]
    rw [hM_eq, hV_eq] at hlt
    set Vt : ℝ := ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2
    set Mt : ℝ := ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω
    have hMt_le : Mt ≤ lamJ j * σ ^ 2 * Vt + rJ j / lamJ j := by
      have h1 : lamJ j * Mt < rJ j + lamJ j ^ 2 * σ ^ 2 * Vt := by linarith
      have h2 := (lt_div_iff₀' (hlamJ_pos j)).mpr h1
      calc Mt ≤ (rJ j + lamJ j ^ 2 * σ ^ 2 * Vt) / lamJ j := h2.le
        _ = lamJ j * σ ^ 2 * Vt + rJ j / lamJ j := by
            have hne : lamJ j ≠ 0 := (hlamJ_pos j).ne'
            field_simp [hne]; ring
    have hlam_simp : lamJ j * σ ^ 2 * Vt + rJ j / lamJ j =
        σ * Real.sqrt (rJ j) * (Vt / Real.sqrt (uJ j) + Real.sqrt (uJ j)) := by
      have _hsu : 0 < σ * Real.sqrt (uJ j) := mul_pos hσ (Real.sqrt_pos.mpr (huJ_pos j))
      have hlam_eq : lamJ j = Real.sqrt (rJ j) / (σ * Real.sqrt (uJ j)) := by
        dsimp [lamJ]
        rw [Real.sqrt_div (hrJ_pos j).le, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      rw [hlam_eq]
      have hne1 : Real.sqrt (rJ j) ≠ 0 := (Real.sqrt_pos.mpr (hrJ_pos j)).ne'
      have hne2 : Real.sqrt (uJ j) ≠ 0 := (Real.sqrt_pos.mpr (huJ_pos j)).ne'
      field_simp [hσ.ne', hne1, hne2]
      rw [Real.sq_sqrt (hrJ_pos j).le, Real.sq_sqrt (huJ_pos j).le]
      ring
    have hsqrt_le : Vt / Real.sqrt (uJ j) + Real.sqrt (uJ j) ≤ 3 * Real.sqrt Vt := by
      have hVt_le_u : Vt ≤ uJ j := hj_high
      have hu_le_2Vt : uJ j ≤ 2 * Vt := by
        have : uJ j / 2 < Vt := by
          dsimp [uJ]
          simpa [pow_succ, div_div] using hj_low
        linarith
      have hterm1 : Vt / Real.sqrt (uJ j) ≤ Real.sqrt (2 * Vt) := by
        calc Vt / Real.sqrt (uJ j) ≤ uJ j / Real.sqrt (uJ j) :=
              div_le_div_of_nonneg_right hVt_le_u (Real.sqrt_nonneg _)
          _ = Real.sqrt (uJ j) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr (huJ_pos j)).ne',
                Real.mul_self_sqrt (huJ_pos j).le]
          _ ≤ Real.sqrt (2 * Vt) := Real.sqrt_le_sqrt hu_le_2Vt
      have hterm2 : Real.sqrt (uJ j) ≤ Real.sqrt (2 * Vt) := Real.sqrt_le_sqrt hu_le_2Vt
      have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc Vt / Real.sqrt (uJ j) + Real.sqrt (uJ j)
          ≤ Real.sqrt (2 * Vt) + Real.sqrt (2 * Vt) := add_le_add hterm1 hterm2
        _ = (2 * Real.sqrt 2) * Real.sqrt Vt := by
            rw [Real.sqrt_mul (by norm_num) Vt]; ring
        _ ≤ 3 * Real.sqrt Vt := mul_le_mul_of_nonneg_right h2sqrt2 (Real.sqrt_nonneg Vt)
    have hrJ_le : rJ j ≤ 2 * (1 + Real.log (1 / δ)) +
        2 * Real.log (1 + Real.log (Real.exp 1 + U / Vt)) := by
      have hlog_eq : rJ j = Real.log (1 / δ) + Real.log (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
        dsimp [rJ, deltaJ]
        rw [one_div_div, div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hδ0.ne'),
          ← one_div, add_comm]
      have hj_log := log_succ_mul_succ_two_le hU hVt0 hj_high
      have hlog_δ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
      linarith
    have hMt_final : Mt ≤ 3 * σ * Real.sqrt (Vt * (2 * (1 + Real.log (1 / δ)) +
        2 * Real.log (1 + Real.log (Real.exp 1 + U / Vt)))) := by
      calc Mt ≤ σ * Real.sqrt (rJ j) * (3 * Real.sqrt Vt) := by
            refine hMt_le.trans ?_
            rw [hlam_simp]
            exact mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hσ.le (Real.sqrt_nonneg _))
        _ = 3 * σ * Real.sqrt (Vt * rJ j) := by
            rw [Real.sqrt_mul hVt0.le]; ring
        _ ≤ 3 * σ * Real.sqrt (Vt * (2 * (1 + Real.log (1 / δ)) +
              2 * Real.log (1 + Real.log (Real.exp 1 + U / Vt)))) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left hrJ_le hVt0.le
    linarith
  have hP_union : P (⋃ j : ℕ, BadJ j) ≤ ENNReal.ofReal δ := by
    have hterm (j : ℕ) : P (BadJ j) ≤ ENNReal.ofReal (deltaJ j) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (BadJ j)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hBadJ_le j)
    have hsum_delta : HasSum deltaJ δ := by
      simpa only [mul_one] using
        (hasSum_one_div_succ_mul_succ_two.mul_left δ).congr_fun fun j ↦ by
          dsimp [deltaJ]; ring
    calc P (⋃ j : ℕ, BadJ j) ≤ ∑' j : ℕ, P (BadJ j) := measure_iUnion_le BadJ
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (deltaJ j) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' j : ℕ, deltaJ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hdeltaJ_pos j).le) hsum_delta.summable).symm
      _ = ENNReal.ofReal δ := by rw [hsum_delta.tsum_eq]
  have hreal_union : P.real (⋃ j : ℕ, BadJ j) ≤ δ := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hδ0.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_union
  exact (measureReal_mono hsub).trans hreal_union

end StitchedHelpers

/-! ### Stitched sub-Gaussian product boundary -/

section StitchedProductMartingale

/-- Stitched sub-Gaussian product boundary:
given a filtration `ℋ`, predictable weights `q_k ∈ (0, 1]`, predictable variance proxies
`v_k ≥ 0`, and `ℋ_{k+1}`-measurable increments `ϑ_k` satisfying conditional sub-Gaussian
exponential moment bounds with parameter `σ > 0`, together with deterministic variance envelopes
`Abar K > 0`, confidence factor `G ≥ 1 + log (1 / δ)` satisfying the log-log growth condition,
and an event `𝒫_T` on which `P_K⁻¹ ^ 2 ≤ (T + T₀) ^ C_P`, the probability that `ω ∈ 𝒫_T` and
there exists `1 ≤ K ≤ T` with `A_K ≤ Abar K` and `S_K > C_st(C) * σ * sqrt (Abar K * G)` is at
most `δ`. -/
theorem measureReal_stitched_product_mg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : Filtration ℕ mΩ} {T : ℕ} (hT : 1 ≤ T)
    {T₀ C_P σ δ C G : ℝ} (hT0 : 0 < T₀) (_hCP : 0 ≤ C_P) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 ≤ C) (hG : 1 + Real.log (1 / δ) ≤ G)
    {q v ϑ : ℕ → Ω → ℝ}
    (hq_meas : ∀ k < T, StronglyMeasurable[ℋ k] (q k))
    (hq_mem : ∀ k < T, ∀ ω, 0 < q k ω ∧ q k ω ≤ 1)
    (hv_meas : ∀ k < T, StronglyMeasurable[ℋ k] (v k))
    (hv_nonneg : ∀ k < T, ∀ ω, 0 ≤ v k ω)
    (hϑ_meas : ∀ k < T, StronglyMeasurable[ℋ (k + 1)] (ϑ k))
    (hϑ_exp : ∀ k < T, ∀ θ : Ω → ℝ, StronglyMeasurable[ℋ k] θ →
      Integrable (fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω)) P ∧
      P[fun ω ↦ Real.exp (θ ω * ϑ k ω - (θ ω) ^ 2 * σ ^ 2 * v k ω) | ℋ k] ≤ᵐ[P] fun _ ↦ 1)
    {Abar : ℕ → ℝ} (hAbar : ∀ K, 1 ≤ K → K ≤ T → 0 < Abar K)
    (hG_log : ∀ K, 1 ≤ K → K ≤ T →
      Real.log (1 + Real.log (Real.exp 1 +
        (((T : ℝ) + T₀) ^ C_P *
          (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar) / Abar K)) ≤ C * G)
    (𝒫_T : Set Ω)
    (hP_env : ∀ ω ∈ 𝒫_T, ∀ K, 1 ≤ K → K ≤ T →
      (zoProdPrefix q K ω)⁻¹ ^ 2 ≤ ((T : ℝ) + T₀) ^ C_P) :
    P.real (𝒫_T ∩ {ω | ∃ K, 1 ≤ K ∧ K ≤ T ∧ zoStitchedVar q v K ω ≤ Abar K ∧
      zoStitchedConst C * σ * Real.sqrt (Abar K * G) < zoStitchedSum q ϑ K ω}) ≤ δ := by
  let Ustar : ℝ :=
    ((T : ℝ) + T₀) ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar
  have hTT0_pos : 0 < (T : ℝ) + T₀ := by positivity
  have hsup_pos : 0 < (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar := by
    obtain ⟨K, hK, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hT) Abar
    rw [hmax]
    exact hAbar K (Finset.mem_Icc.mp hK).1 (Finset.mem_Icc.mp hK).2
  have hUstar_pos : 0 < Ustar := mul_pos (Real.rpow_pos_of_pos hTT0_pos C_P) hsup_pos
  let RawBad : Set Ω := {ω | ∃ K ≤ T,
    let Vtilde := ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2
    let Mtilde := ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω
    0 < Vtilde ∧ Vtilde ≤ Ustar ∧
    3 * σ * Real.sqrt (Vtilde * (2 * (1 + Real.log (1 / δ)) +
      2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vtilde)))) < Mtilde}
  let ZeroBad : Set Ω := {ω | ∃ k < T, v k ω = 0 ∧ ϑ k ω ≠ 0}
  have hRaw : P.real RawBad ≤ δ :=
    measureReal_stitched_product_raw hσ hδ0 hδ1 hUstar_pos hq_meas hv_meas hϑ_meas hϑ_exp
  have hZero : P ZeroBad = 0 := by
    have hae := ae_zero_of_var_zero hv_meas hϑ_meas hϑ_exp
    rw [ae_iff] at hae
    convert hae using 2
    ext ω
    simp [ZeroBad]
  have hsub : 𝒫_T ∩ {ω | ∃ K, 1 ≤ K ∧ K ≤ T ∧ zoStitchedVar q v K ω ≤ Abar K ∧
      zoStitchedConst C * σ * Real.sqrt (Abar K * G) < zoStitchedSum q ϑ K ω} ⊆
      RawBad ∪ ZeroBad := by
    intro ω ⟨hωP, K, hK1, hKT, hAK_le, hSK_gt⟩
    by_cases hωZ : ω ∈ ZeroBad
    · exact Or.inr hωZ
    · refine Or.inl ⟨K, hKT, ?_⟩
      dsimp only
      set Vt : ℝ := ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2
      set Mt : ℝ := ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω
      set PK : ℝ := zoProdPrefix q K ω
      have hPK_pos : 0 < PK := zoProdPrefix_pos hKT (fun k hk ω' ↦ (hq_mem k hk ω').1) ω
      have hPK_le : PK ≤ 1 := zoProdPrefix_le_one hKT hq_mem ω
      have hVt_nonneg : 0 ≤ Vt := Finset.sum_nonneg fun k hk ↦
        div_nonneg (hv_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) hKT) ω) (sq_nonneg _)
      have hVt_pos : 0 < Vt := by
        refine lt_of_le_of_ne hVt_nonneg (fun hVt0 ↦ ?_)
        have hsum0 : ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2 = 0 := hVt0.symm
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦
          div_nonneg (hv_nonneg k (lt_of_lt_of_le (Finset.mem_range.mp hk) hKT) ω)
            (sq_nonneg _))] at hsum0
        have hϑ0 : ∀ k ∈ Finset.range K, ϑ k ω = 0 := fun k hk ↦ by
          have hkT : k < T := lt_of_lt_of_le (Finset.mem_range.mp hk) hKT
          have hP_pos : 0 < zoProdPrefix q (k + 1) ω :=
            zoProdPrefix_pos (Nat.succ_le_of_lt hkT) (fun t ht ω' ↦ (hq_mem t ht ω').1) ω
          have hv0 : v k ω = 0 :=
            (div_eq_zero_iff.mp (hsum0 k hk)).resolve_right (pow_ne_zero 2 hP_pos.ne')
          by_contra hne
          exact hωZ ⟨k, hkT, hv0, hne⟩
        have hSK0 : zoStitchedSum q ϑ K ω = 0 := by
          dsimp [zoStitchedSum]
          rw [Finset.sum_eq_zero fun k hk ↦ by rw [hϑ0 k hk, zero_div], mul_zero]
        have hG1 : 1 ≤ G := by
          linarith [Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)]
        have hrhs_pos : 0 < zoStitchedConst C * σ * Real.sqrt (Abar K * G) :=
          mul_pos (mul_pos (zoStitchedConst_pos C) hσ)
            (Real.sqrt_pos.mpr (mul_pos (hAbar K hK1 hKT) (by linarith)))
        linarith
      have hAK_pos : 0 < zoStitchedVar q v K ω := by
        dsimp [zoStitchedVar]
        exact mul_pos (sq_pos_of_pos hPK_pos) hVt_pos
      have hVt_eq_AK : Vt = PK⁻¹ ^ 2 * zoStitchedVar q v K ω := by
        dsimp [zoStitchedVar]
        change Vt = PK⁻¹ ^ 2 * (PK ^ 2 * Vt)
        field_simp [hPK_pos.ne']
      have hVtU : Vt ≤ Ustar := by
        have hA_sup : Abar K ≤ (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar :=
          Finset.le_sup' Abar (Finset.mem_Icc.mpr ⟨hK1, hKT⟩)
        calc Vt = PK⁻¹ ^ 2 * zoStitchedVar q v K ω := hVt_eq_AK
          _ ≤ ((T : ℝ) + T₀) ^ C_P * Abar K :=
              mul_le_mul (hP_env ω hωP K hK1 hKT) hAK_le hAK_pos.le
                (Real.rpow_pos_of_pos hTT0_pos C_P).le
          _ ≤ Ustar := mul_le_mul_of_nonneg_left hA_sup (Real.rpow_pos_of_pos hTT0_pos C_P).le
      refine ⟨hVt_pos, hVtU, ?_⟩
      by_contra! hMt_le
      have hAK_le_Vt : zoStitchedVar q v K ω ≤ Vt := by
        dsimp [zoStitchedVar]
        change PK ^ 2 * Vt ≤ Vt
        have hPK2_le : PK ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_of_pos hPK_pos]
          exact hPK_le
        exact mul_le_of_le_one_left hVt_pos.le hPK2_le
      have hlog_mono :
          Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt)) ≤
            Real.log (1 + Real.log (Real.exp 1 + Ustar / zoStitchedVar q v K ω)) := by
        have hdiv : Ustar / Vt ≤ Ustar / zoStitchedVar q v K ω :=
          div_le_div_of_nonneg_left hUstar_pos.le hAK_pos hAK_le_Vt
        have h1 : 1 ≤ Real.log (Real.exp 1 + Ustar / Vt) := by
          have : Real.exp 1 ≤ Real.exp 1 + Ustar / Vt :=
            le_add_of_nonneg_right (div_nonneg hUstar_pos.le hVt_pos.le)
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
        refine Real.log_le_log (by linarith) (add_le_add le_rfl ?_)
        exact Real.log_le_log (by positivity) (add_le_add le_rfl hdiv)
      have hG1 : 1 ≤ G := by
        linarith [Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)]
      have htransfer := mul_log_one_add_log_le hAK_pos hAK_le hUstar_pos
      have hinner : zoStitchedVar q v K ω * (2 * (1 + Real.log (1 / δ)) +
          2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt))) ≤
          2 * (C + 2) * (Abar K * G) := by
        have h1 : zoStitchedVar q v K ω * (1 + Real.log (1 / δ)) ≤ Abar K * G :=
          mul_le_mul hAK_le hG (by linarith [Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)])
            (hAbar K hK1 hKT).le
        have h2 : zoStitchedVar q v K ω * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt)) ≤
            Abar K * (1 + C * G) := by
          calc zoStitchedVar q v K ω * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt))
              ≤ zoStitchedVar q v K ω *
                  Real.log (1 + Real.log (Real.exp 1 + Ustar / zoStitchedVar q v K ω)) :=
                mul_le_mul_of_nonneg_left hlog_mono hAK_pos.le
            _ ≤ Abar K * (1 + Real.log (1 + Real.log (Real.exp 1 + Ustar / Abar K))) := htransfer
            _ ≤ Abar K * (1 + C * G) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl (hG_log K hK1 hKT))
                  (hAbar K hK1 hKT).le
        have _h1CG : 1 + C * G ≤ (C + 1) * G := by nlinarith
        calc zoStitchedVar q v K ω * (2 * (1 + Real.log (1 / δ)) +
              2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt)))
            = 2 * (zoStitchedVar q v K ω * (1 + Real.log (1 / δ))) +
                2 * (zoStitchedVar q v K ω * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt))) :=
              by ring
          _ ≤ 2 * (Abar K * G) + 2 * (Abar K * (1 + C * G)) := by linarith
          _ ≤ 2 * (Abar K * G) + 2 * (Abar K * ((C + 1) * G)) := by
              have : 0 ≤ Abar K := (hAbar K hK1 hKT).le
              nlinarith
          _ = 2 * (C + 2) * (Abar K * G) := by ring
      have hSK_le : zoStitchedSum q ϑ K ω ≤ zoStitchedConst C * σ * Real.sqrt (Abar K * G) := by
        have hconst_eq : zoStitchedConst C = 3 * Real.sqrt (2 * (C + 2)) := by
          dsimp [zoStitchedConst]; rw [max_eq_left hC]
        calc zoStitchedSum q ϑ K ω = PK * Mt := rfl
          _ ≤ PK * (3 * σ * Real.sqrt (Vt * (2 * (1 + Real.log (1 / δ)) +
                2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt))))) :=
              mul_le_mul_of_nonneg_left hMt_le hPK_pos.le
          _ = 3 * σ * Real.sqrt (zoStitchedVar q v K ω * (2 * (1 + Real.log (1 / δ)) +
                2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt)))) := by
              dsimp [zoStitchedVar]
              change PK * (3 * σ * Real.sqrt (Vt * _)) =
                3 * σ * Real.sqrt (PK ^ 2 * Vt * _)
              rw [show PK ^ 2 * Vt * (2 * (1 + Real.log (1 / δ)) +
                  2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt))) =
                  PK ^ 2 * (Vt * (2 * (1 + Real.log (1 / δ)) +
                  2 * Real.log (1 + Real.log (Real.exp 1 + Ustar / Vt)))) by ring,
                Real.sqrt_mul (sq_nonneg PK), Real.sqrt_sq hPK_pos.le]
              ring
          _ ≤ 3 * σ * Real.sqrt (2 * (C + 2) * (Abar K * G)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by positivity)
          _ = zoStitchedConst C * σ * Real.sqrt (Abar K * G) := by
              rw [hconst_eq, Real.sqrt_mul (by linarith)]; ring
      linarith
  have hP_union : P.real (RawBad ∪ ZeroBad) ≤ δ := by
    have hle : P (RawBad ∪ ZeroBad) ≤ P RawBad := by
      calc P (RawBad ∪ ZeroBad) ≤ P RawBad + P ZeroBad := measure_union_le RawBad ZeroBad
        _ = P RawBad := by rw [hZero, add_zero]
    rw [measureReal_def]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top P _)
      (measure_ne_top P _)).mpr hle).trans hRaw
  exact (measureReal_mono hsub).trans hP_union

end StitchedProductMartingale

end Papers.arxiv_2605_26547

end
