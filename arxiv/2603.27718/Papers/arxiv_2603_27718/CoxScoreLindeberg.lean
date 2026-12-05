module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.CDF
public import Papers.arxiv_2603_27718.CoxScoreUStat
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2603_27718.GaussianWeakConvergence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Quantile

/-!
# Lindeberg–Feller Central Limit Theorem for the Cox Partial-Likelihood Score

This module proves asymptotic normality `b⁻¹/² ⟨S_b(β*), v⟩ → N(0, I_∞(β*)[v])` and uniform
probability integral transform convergence for the uncensored Cox partial-likelihood score
(Section 7, `secSynthetic`, `examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716;
note line 711 prints product index `l` with `\mathscr{R}_j`) of H. S. Battey and N. Reid,
*Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».tendstoInDistribution_coxScore_of_isCoxPHLaw`: asymptotic normality
  and uniform PIT convergence for i.i.d. proportional-hazards survival data under
  `IsBaselineSurvival` and `IsCoxPHLaw`.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

section TruncatedMartingaleApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

private lemma measurable_coxWeightedScore_pi (n : ℕ) (β_star v : E)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun X : Fin n → ℝ × E ↦
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v) f
        (fun k ↦ (X k).1)) := by
  have heq : (fun X : Fin n → ℝ × E ↦
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v) f
        (fun k ↦ (X k).1)) =
      fun X ↦ ∑ i : Fin n, f (X i).1 * (inner ℝ (X i).2 v -
        (∑ j : Fin n, if (X i).1 ≤ (X j).1 then
            coxRelativeRisk β_star (X j).2 * inner ℝ (X j).2 v else 0) /
          (∑ j : Fin n, if (X i).1 ≤ (X j).1 then coxRelativeRisk β_star (X j).2 else 0)) := by
    ext X; rw [coxWeightedScore_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coxWeightedMean_apply]
    have h1 : ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i,
        coxRelativeRisk β_star (X j).2 * inner ℝ (X j).2 v =
        ∑ j : Fin n, if (X i).1 ≤ (X j).1 then
          coxRelativeRisk β_star (X j).2 * inner ℝ (X j).2 v else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
    have h2 : ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i, coxRelativeRisk β_star (X j).2 =
        ∑ j : Fin n, if (X i).1 ≤ (X j).1 then coxRelativeRisk β_star (X j).2 else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
    rw [h1, h2]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have he_i : Measurable (fun X : Fin n → ℝ × E ↦ (X i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have hw_i : Measurable (fun X : Fin n → ℝ × E ↦ inner ℝ (X i).2 v) :=
    (continuous_id.inner continuous_const).measurable.comp
      (measurable_snd.comp (measurable_pi_apply i))
  refine (hf.comp he_i).mul (hw_i.sub ((Finset.measurable_sum _ fun j _ ↦ ?_).div
    (Finset.measurable_sum _ fun j _ ↦ ?_)))
  · exact Measurable.ite (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply j)))
      ((measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply j))).mul
        ((continuous_id.inner continuous_const).measurable.comp
          (measurable_snd.comp (measurable_pi_apply j)))) measurable_const
  · exact Measurable.ite (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply j)))
      (measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply j)))
      measurable_const

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma coxWeightedScore_one_sub_Icc_eq_Ioi {n : ℕ} {e : Fin n → ℝ} (he : ∀ k, 0 ≤ e k)
    (z : Fin n → E) (β_star v : E) (τ : ℝ) :
    coxWeightedScore (fun k ↦ coxRelativeRisk β_star (z k)) (fun k ↦ inner ℝ (z k) v)
      (fun _ ↦ 1) e -
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (z k)) (fun k ↦ inner ℝ (z k) v)
        ((Icc (0 : ℝ) τ).indicator (fun _ ↦ 1)) e =
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (z k)) (fun k ↦ inner ℝ (z k) v)
        ((Ioi τ).indicator (fun _ ↦ 1)) e := by
  rw [coxWeightedScore_apply, coxWeightedScore_apply, coxWeightedScore_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_mul]; congr 1
  by_cases hle : e k ≤ τ
  · simp [he k, hle, mem_Icc, mem_Ioi]
  · simp [hle, not_le.mp hle, mem_Icc, mem_Ioi]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma coxWeightedScore_Ioi_abs_le {n : ℕ} {e : Fin n → ℝ} {z : Fin n → E} {C : ℝ}
    (hz : ∀ j, ‖z j‖ ≤ C) (β_star v : E) (τ : ℝ) :
    |coxWeightedScore (fun k ↦ coxRelativeRisk β_star (z k)) (fun k ↦ inner ℝ (z k) v)
        ((Ioi τ).indicator (fun _ ↦ 1)) e| ≤ (n : ℝ) * (2 * (‖v‖ * C)) := by
  rw [coxWeightedScore_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hf1 : |(Ioi τ).indicator (fun _ ↦ (1 : ℝ)) (e i)| ≤ 1 := by
    by_cases h : e i ∈ Ioi τ <;> simp [h]
  have hwi : |inner ℝ (z i) v| ≤ ‖v‖ * C := by
    rw [real_inner_comm]
    exact (abs_real_inner_le_norm v (z i)).trans (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg v))
  have hm_le := coxWeightedMean_abs_le hz β_star v i (e := e)
  have hsub : |inner ℝ (z i) v - coxWeightedMean (fun k ↦ coxRelativeRisk β_star (z k))
      (fun k ↦ inner ℝ (z k) v) e i| ≤ 2 * (‖v‖ * C) := by
    have h1 := abs_sub (inner ℝ (z i) v)
      (coxWeightedMean (fun k ↦ coxRelativeRisk β_star (z k)) (fun k ↦ inner ℝ (z k) v) e i)
    linarith
  rw [abs_mul]
  exact (mul_le_mul hf1 hsub (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma integral_sq_coxWeightedScore_Ioi_pi_le {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) {τ : ℝ} (hτ : 0 ≤ τ) (b : ℕ) :
    ∫ X : Fin b → ℝ × E,
      (coxWeightedScore (fun i ↦ coxRelativeRisk β_star (X i).2) (fun i ↦ inner ℝ (X i).2 v)
        ((Ioi τ).indicator (fun _ ↦ 1)) (fun i ↦ (X i).1)) ^ 2
        ∂(Measure.pi fun _ : Fin b ↦ ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap)) ≤
      4 * (‖v‖ * C) ^ 2 * (b : ℝ) * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * τ)) := by
  let ν := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
  let P_b := Measure.pi fun _ : Fin b ↦ ν
  let F : (Fin b → ℝ × E) → ℝ := fun X ↦
    (coxWeightedScore (fun i ↦ coxRelativeRisk β_star (X i).2) (fun i ↦ inner ℝ (X i).2 v)
      ((Ioi τ).indicator (fun _ ↦ 1)) (fun i ↦ (X i).1)) ^ 2
  have hF_meas : Measurable F :=
    (measurable_coxWeightedScore_pi b β_star v
      (measurable_const.indicator measurableSet_Ioi)).pow_const 2
  have hF_int : Integrable F P_b := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (((b : ℝ) * (2 * (‖v‖ * C))) ^ 2) ?_
    filter_upwards [ae_pi_mem_of_ae (S := {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C})
      (ae_pos_and_norm_le_coxExpSwap hC β_star) b] with X hX
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (coxWeightedScore_Ioi_abs_le (fun j ↦ (hX j).2) β_star v τ) 2
  let φ : (Fin b → E) × (Fin b → ℝ) → (Fin b → ℝ × E) := fun p i ↦ (p.2 i, p.1 i)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hP_eq : P_b = ((Measure.pi fun _ : Fin b ↦ μ_Z) ⊗ₘ coxExpPiKernel b β_star).map φ :=
    pi_coxExpKernel_eq_map b μ_Z β_star
  have hF_comp : Integrable (fun q ↦ F (φ q))
      ((Measure.pi fun _ : Fin b ↦ μ_Z) ⊗ₘ coxExpPiKernel b β_star) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable hφ.aemeasurable).mp (hP_eq ▸ hF_int)
  change ∫ X, F X ∂P_b ≤ _
  rw [hP_eq, integral_map hφ.aemeasurable hF_meas.aestronglyMeasurable,
    Measure.integral_compProd hF_comp]
  calc ∫ z : Fin b → E, (∫ e : Fin b → ℝ, F (φ (z, e)) ∂(coxExpPiKernel b β_star z))
        ∂(Measure.pi fun _ : Fin b ↦ μ_Z)
      ≤ ∫ _z : Fin b → E,
          (4 * (‖v‖ * C) ^ 2 * (b : ℝ) * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * τ)))
        ∂(Measure.pi fun _ : Fin b ↦ μ_Z) := by
        refine integral_mono_ae hF_comp.integral_compProd (integrable_const _) ?_
        filter_upwards [ae_pi_mem_of_ae (S := {z : E | ‖z‖ ≤ C}) hC b] with z hz
        rw [coxExpPiKernel_apply]
        have hw : ∀ i : Fin b, |inner ℝ (z i) v| ≤ ‖v‖ * C := fun i ↦ by
          rw [real_inner_comm]
          exact (abs_real_inner_le_norm v (z i)).trans
            (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg v))
        refine (integral_coxWeightedScore_sq_indicator_Ioi_le
          (fun i ↦ coxRelativeRisk β_star (z i)) (fun i ↦ inner ℝ (z i) v)
          (fun i ↦ coxRelativeRisk_pos β_star (z i)) hw hτ).trans ?_
        calc 4 * (‖v‖ * C) ^ 2 * ∑ i : Fin b, Real.exp (-(coxRelativeRisk β_star (z i) * τ))
            ≤ 4 * (‖v‖ * C) ^ 2 *
                ∑ _i : Fin b, Real.exp (-(Real.exp (-(‖β_star‖ * C)) * τ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                rw [Real.exp_le_exp]
                linarith [mul_le_mul_of_nonneg_right
                  (exp_neg_le_coxRelativeRisk_of_norm_le β_star (z i) (hz i)) hτ]) (by positivity)
          _ = 4 * (‖v‖ * C) ^ 2 * (b : ℝ) * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * τ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 4 * (‖v‖ * C) ^ 2 * (b : ℝ) * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * τ)) := by simp

private lemma map_pi_comp_local {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x : Fin n → α ↦ fun i ↦ f (x i)) =
      Measure.pi fun _ : Fin n ↦ μ.map f := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hm : Measurable (fun x : Fin n → α ↦ fun i ↦ f (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin n → α ↦ fun i ↦ f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ f ⁻¹' s i := by ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hf (hs i)).symm

private lemma tendstoInDistribution_coxWeightedScore_one_canonical
    {μ : Measure (ℝ × E)} [IsProbabilityMeasure (μ.map Prod.snd)] {μ₀ : Measure ℝ} {β_star v : E}
    (hph : IsCoxPHLaw μ μ₀ β_star)
    (hI_pos : 0 < coxAsympInfo μ β_star β_star v)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    let μ_Z := μ.map Prod.snd
    let ν : Measure (ℝ × E) := (μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap
    let I_inf : ℝ := coxAsympInfo μ β_star β_star v
    TendstoInDistribution
      (fun n (X : Fin (b n) → ℝ × E) ↦ (√(I_inf * (b n : ℝ)))⁻¹ *
        coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v)
          (fun _ ↦ 1) (fun k ↦ (X k).1))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (b n) ↦ ν) (gaussianReal 0 1) := by
  intro μ_Z ν I_inf
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let P_n : (n : ℕ) → Measure (Fin (b n) → ℝ × E) := fun n ↦ Measure.pi fun _ : Fin (b n) ↦ ν
  let Y : (n : ℕ) → (Fin (b n) → ℝ × E) → ℝ := fun n X ↦
    (√(I_inf * (b n : ℝ)))⁻¹ *
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v)
        (fun _ ↦ 1) (fun k ↦ (X k).1)
  let X_tr : ℕ → (n : ℕ) → (Fin (b n) → ℝ × E) → ℝ := fun J n X ↦
    (√(I_inf * (b n : ℝ)))⁻¹ *
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v)
        ((Icc (0 : ℝ) ((J : ℝ) + 1)).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)
  let v_J : ℕ → ℝ≥0 := fun J ↦
    ⟨(∫ p, coxMartingaleTerm μ_Z β_star v ((J : ℝ) + 1) p ^ 2 ∂ν) / I_inf,
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hI_pos.le⟩
  have hY_aem : ∀ n, AEMeasurable (Y n) (P_n n) := fun n ↦
    ((measurable_coxWeightedScore_pi (b n) β_star v measurable_const).const_mul _).aemeasurable
  have hXZ : ∀ J : ℕ, TendstoInDistribution (X_tr J) atTop (id : ℝ → ℝ) P_n
      (gaussianReal 0 (v_J J)) := by
    intro J
    set τ : ℝ := (J : ℝ) + 1
    have hτ_pos : 0 < τ := by positivity
    let g := coxMartingaleTerm μ_Z β_star v τ
    have hg_meas := measurable_coxMartingaleTerm hC β_star v τ
    set B_m : ℝ := (1 + τ * Real.exp (‖β_star‖ * C)) * (2 * (‖v‖ * C))
    have hg_ae_bdd : ∀ᵐ p ∂ν, |g p| ≤ B_m :=
      (ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨_, _⟩ ⟨_, hz⟩ ↦
        coxMartingaleTerm_abs_le hC_nn hC β_star v hτ_pos.le hz
    let M_arr : (n : ℕ) → ℕ → (Fin (b n) → ℝ × E) → ℝ := fun n j X ↦
      if hj : j < b n then (√(I_inf * (b n : ℝ)))⁻¹ * g (X ⟨j, hj⟩) else 0
    have hL : IsLindebergArray M_arr b P_n := by
      rw [isLindebergArray_iff]
      refine ⟨fun n j hj ↦ ?_, fun ε hε ↦ ?_⟩
      · have heq : M_arr n j = fun X ↦ (√(I_inf * (b n : ℝ)))⁻¹ * g (X ⟨j, hj⟩) := by
          ext X; dsimp only [M_arr]; simp [hj]
        rw [heq]
        have hm_j : Measurable (fun X : Fin (b n) → ℝ × E ↦
            (√(I_inf * (b n : ℝ)))⁻¹ * g (X ⟨j, hj⟩)) :=
          (hg_meas.comp (measurable_pi_apply (⟨j, hj⟩ : Fin (b n)))).const_mul _
        refine MemLp.of_bound hm_j.aestronglyMeasurable ((√(I_inf * (b n : ℝ)))⁻¹ * B_m) ?_
        filter_upwards [(measurePreserving_eval (fun _ : Fin (b n) ↦ ν)
          (⟨j, hj⟩ : Fin (b n))).quasiMeasurePreserving.ae hg_ae_bdd] with X hX
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · refine tendsto_const_nhds.congr' ?_
        have hlim : Tendsto (fun n : ℕ ↦ (√(I_inf * (b n : ℝ)))⁻¹ * B_m) atTop (𝓝 0) := by
          have h1 := Tendsto.const_mul_atTop hI_pos (tendsto_natCast_atTop_atTop.comp hb)
          simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).mul_const B_m
        filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
        symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : j < b n := Finset.mem_range.mp hj
        have hnull : P_n n {X | ε < |M_arr n j X|} = 0 := by
          have hsub : ∀ᵐ X ∂(P_n n), X ∉ {X | ε < |M_arr n j X|} := by
            filter_upwards [(measurePreserving_eval (fun _ : Fin (b n) ↦ ν)
              (⟨j, hj'⟩ : Fin (b n))).quasiMeasurePreserving.ae hg_ae_bdd] with X hX
            simp only [not_lt, M_arr, hj', ↓reduceDIte, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            exact (mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans hn.le
          exact measure_mono_null (fun _ hX ↦ hX) (by simpa [ae_iff] using hsub)
        rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    have hindep : ∀ n, iIndepFun ((Finset.range (b n)).restrict (M_arr n)) (P_n n) := fun n ↦ by
      let e_fin : ↥(Finset.range (b n)) ≃ Fin (b n) :=
        ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have hpre := (iIndepFun_pi (μ := fun _ : Fin (b n) ↦ ν)
        (X := fun (_ : Fin (b n)) (p : ℝ × E) ↦ (√(I_inf * (b n : ℝ)))⁻¹ * g p)
        (fun _ ↦ (hg_meas.const_mul _).aemeasurable)).precomp e_fin.injective
      convert hpre using 1
      ext ⟨j, hj⟩ X; simp [Finset.restrict, M_arr, e_fin, Finset.mem_range.mp hj]
    have hmean : ∀ n, ∀ j < b n, ∫ X, M_arr n j X ∂(P_n n) = 0 := fun n j hj ↦ by
      have heq : M_arr n j = fun X ↦ (√(I_inf * (b n : ℝ)))⁻¹ * g (X ⟨j, hj⟩) := by
        ext X; dsimp only [M_arr]; simp [hj]
      rw [heq, integral_const_mul]
      have hlaw : HasLaw (fun X : Fin (b n) → ℝ × E ↦ X ⟨j, hj⟩) ν (P_n n) :=
        ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
      change (√(I_inf * (b n : ℝ)))⁻¹ * ∫ X, (g ∘ fun X' : Fin (b n) → ℝ × E ↦ X' ⟨j, hj⟩) X
        ∂(P_n n) = 0
      rw [hlaw.integral_comp hg_meas.aestronglyMeasurable,
        integral_coxMartingaleTerm_eq_zero hph v hτ_pos.le, mul_zero]
    have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (b n), ∫ X, M_arr n j X ^ 2 ∂(P_n n))
        atTop (𝓝 (v_J J : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
      have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (by omega)
      symm
      have hterm : ∀ j ∈ Finset.range (b n),
          ∫ X, M_arr n j X ^ 2 ∂(P_n n) = (I_inf * (b n : ℝ))⁻¹ * ∫ p, g p ^ 2 ∂ν := fun j hj ↦ by
        have hj' : j < b n := Finset.mem_range.mp hj
        have heq : (fun X ↦ M_arr n j X ^ 2) =
          fun X ↦ (I_inf * (b n : ℝ))⁻¹ * g (X ⟨j, hj'⟩) ^ 2 := by
          ext X; dsimp only [M_arr]; simp only [hj', ↓reduceDIte]
          rw [mul_pow, inv_pow, Real.sq_sqrt (mul_nonneg hI_pos.le hb_pos.le)]
        rw [heq, integral_const_mul]
        have hlaw : HasLaw (fun X : Fin (b n) → ℝ × E ↦ X ⟨j, hj'⟩) ν (P_n n) :=
          ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval _ _).map_eq⟩
        change _ * ∫ X, ((fun p ↦ g p ^ 2) ∘ fun X' : Fin (b n) →
          ℝ × E ↦ X' ⟨j, hj'⟩) X ∂(P_n n) = _
        rw [hlaw.integral_comp (hg_meas.pow_const 2).aestronglyMeasurable]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change (b n : ℝ) * ((I_inf * (b n : ℝ))⁻¹ *
          ∫ p, coxMartingaleTerm μ_Z β_star v ((J : ℝ) + 1) p ^ 2 ∂ν) =
        (∫ p, coxMartingaleTerm μ_Z β_star v ((J : ℝ) + 1) p ^ 2 ∂ν) / I_inf
      field_simp [hb_pos.ne', hI_pos.ne']
    have hM_clt := hL.tendstoInDistribution_sum hindep hmean hvar
      (HasLaw.id (μ := gaussianReal 0 (v_J J)))
    have hX_aem : ∀ n, AEMeasurable (X_tr J n) (P_n n) := fun n ↦
      ((measurable_coxWeightedScore_pi (b n) β_star v
        (measurable_const.indicator measurableSet_Icc)).const_mul _).aemeasurable
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hM_clt hX_aem fun ε hε ↦ ?_
    refine ((tendstoInMeasure_coxWeightedScore_Icc_sub_martingale hph v hτ_pos
      (ε * √I_inf) (mul_pos hε (Real.sqrt_pos.mpr hI_pos))).comp hb).congr' ?_
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n _
    refine congrArg (P_n n).real ?_
    ext X
    have hsum_eq : ∑ j ∈ Finset.range (b n), M_arr n j X =
        (√(I_inf * (b n : ℝ)))⁻¹ * ∑ i : Fin (b n), g (X i) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ M_arr n i X)]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [M_arr]; simp [i.2]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.dist_eq, hsum_eq]; dsimp only [X_tr, g]
    have hI_s : 0 < √I_inf := Real.sqrt_pos.mpr hI_pos
    rw [← mul_sub, Real.sqrt_mul hI_pos.le _, mul_inv, mul_assoc,
      abs_mul (√I_inf)⁻¹ ((√(b n : ℝ))⁻¹ * _), abs_of_pos (inv_pos.mpr hI_s), le_inv_mul_iff₀ hI_s]
    change ε * √I_inf ≤ _ ↔ √I_inf * ε ≤ _
    rw [mul_comm (√I_inf) ε]
  have hv_lim : Tendsto v_J atTop (𝓝 (1 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have h_add : Tendsto (fun J : ℕ ↦ (J : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 := ((tendsto_integral_sq_coxMartingaleTerm_atTop hph v).comp h_add).div_const I_inf
    have hlim_eq : coxAsympInfo μ β_star β_star v / I_inf = 1 := div_self hI_pos.ne'
    rw [hlim_eq] at h1
    exact h1.congr fun _ ↦ rfl
  have hL2 : ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      MemLp (fun X ↦ Y n X - X_tr J n X) 2 (P_n n) :=
    Filter.Eventually.of_forall fun J ↦ Filter.Eventually.of_forall fun n ↦ by
      have hm : Measurable (fun X ↦ Y n X - X_tr J n X) :=
        ((measurable_coxWeightedScore_pi (b n) β_star v measurable_const).const_mul _).sub
          ((measurable_coxWeightedScore_pi (b n) β_star v
            (measurable_const.indicator measurableSet_Icc)).const_mul _)
      refine MemLp.of_bound hm.aestronglyMeasurable
        ((√(I_inf * (b n : ℝ)))⁻¹ * ((b n : ℝ) * (2 * (‖v‖ * C)))) ?_
      filter_upwards [ae_pi_mem_of_ae (S := {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C})
        (ae_pos_and_norm_le_coxExpSwap hC β_star) (b n)] with X hX
      rw [Real.norm_eq_abs]; dsimp only [Y, X_tr]
      rw [← mul_sub, coxWeightedScore_one_sub_Icc_eq_Ioi (fun k ↦ (hX k).1.le),
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (coxWeightedScore_Ioi_abs_le (fun j ↦ (hX j).2) β_star v ((J : ℝ) + 1))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsq_le : ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫ X, (Y n X - X_tr J n X) ^ 2 ∂(P_n n) ≤
        (4 * (‖v‖ * C) ^ 2 / I_inf) * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * ((J : ℝ) + 1))) := by
    intro J
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hae_eq : (fun X ↦ (Y n X - X_tr J n X) ^ 2) =ᵐ[P_n n]
        fun X ↦ (I_inf * (b n : ℝ))⁻¹ *
          (coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v)
            ((Ioi ((J : ℝ) + 1)).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)) ^ 2 := by
      filter_upwards [ae_pi_mem_of_ae (S := {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C})
        (ae_pos_and_norm_le_coxExpSwap hC β_star) (b n)] with X hX
      dsimp only [Y, X_tr]
      rw [← mul_sub, coxWeightedScore_one_sub_Icc_eq_Ioi (fun k ↦ (hX k).1.le),
        mul_pow, inv_pow, Real.sq_sqrt (mul_nonneg hI_pos.le hb_pos.le)]
    rw [integral_congr_ae hae_eq, integral_const_mul]
    calc (I_inf * (b n : ℝ))⁻¹ * _
        ≤ (I_inf * (b n : ℝ))⁻¹ *
            (4 * (‖v‖ * C) ^ 2 * (b n : ℝ) *
              Real.exp (-(Real.exp (-(‖β_star‖ * C)) * ((J : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (integral_sq_coxWeightedScore_Ioi_pi_le hC β_star v
            (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1) (b n)) (by positivity)
      _ = (4 * (‖v‖ * C) ^ 2 / I_inf) *
            Real.exp (-(Real.exp (-(‖β_star‖ * C)) * ((J : ℝ) + 1))) := by
          field_simp [hb_pos.ne', hI_pos.ne']
  have hbdd : ∀ᶠ J : ℕ in atTop,
      atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ X, (Y n X - X_tr J n X) ^ 2 ∂(P_n n)) :=
    Filter.Eventually.of_forall fun J ↦ isBoundedUnder_of_eventually_le (hsq_le J)
  have h_lim : Tendsto
      (fun J : ℕ ↦ limsup (fun n ↦ ∫ X, (Y n X - X_tr J n X) ^ 2 ∂(P_n n)) atTop)
      atTop (𝓝 0) := by
    have hB_lim : Tendsto (fun J : ℕ ↦
        (4 * (‖v‖ * C) ^ 2 / I_inf) * Real.exp (-(Real.exp (-(‖β_star‖ * C)) * ((J : ℝ) + 1))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun J : ℕ ↦ -(Real.exp (-(‖β_star‖ * C)) * ((J : ℝ) + 1))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (Real.exp_pos _)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 * (‖v‖ * C) ^ 2 / I_inf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
      (fun J ↦ le_limsup_of_frequently_le
        (Frequently.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (isBoundedUnder_of_eventually_le (hsq_le J)))
      (fun J ↦ limsup_le_of_le
        (isCoboundedUnder_le_of_le atTop fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hsq_le J))
  exact tendstoInDistribution_gaussianReal_of_integral_sq_approx hY_aem hXZ
    (fun J ↦ HasLaw.id (μ := gaussianReal 0 (v_J J))) (HasLaw.id (μ := gaussianReal 0 1))
    tendsto_const_nhds hv_lim hL2 hbdd h_lim

/-- Asymptotic normality and uniform probability integral transform convergence of the uncensored
Cox partial-likelihood score for i.i.d. proportional-hazards survival data under
`IsBaselineSurvival` and `IsCoxPHLaw` (Section 7, `secSynthetic`, `examplePH`, `eqPartialLik`,
`inducedRepl20261115.tex`, lines 682–716). -/
theorem tendstoInDistribution_coxScore_of_isCoxPHLaw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnonconst : ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    {obs : (n : ℕ) → Ω n → Fin (b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (b n) ↦ μ) (P n)) :
    let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
    TendstoInDistribution
      (fun n ω ↦ (√(I_inf * (b n : ℝ)))⁻¹ *
        inner ℝ (coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star) v)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
    TendstoInDistribution
      (fun n ω ↦ cdf (gaussianReal 0 1) ((√(I_inf * (b n : ℝ)))⁻¹ *
        inner ℝ (coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star) v))
      atTop (id : ℝ → ℝ) P (uniformMeasure 0 1) := by
  intro I_inf
  let proj : ℝ × Bool × E → ℝ × E := fun x ↦ (x.1, x.2.2)
  have hproj_meas : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let μ' : Measure (ℝ × E) := μ.map proj
  have hprob' : IsProbabilityMeasure μ' := ((isCoxPHLaw_def μ' μ₀ β_star).mp hph).1
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp hprob'
  have _ : IsProbabilityMeasure (μ'.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob'
  have hI_pos : 0 < I_inf := by
    rw [coxAsympInfo_pos_iff hph β_star v]
    have hmap_snd : μ'.map Prod.snd = μ.map fun x : ℝ × Bool × E ↦ x.2.2 := by
      rw [Measure.map_map measurable_snd hproj_meas]; rfl
    rwa [hmap_snd]
  have hcan := tendstoInDistribution_coxWeightedScore_one_canonical hph hI_pos hb
  let ν : Measure (ℝ × E) := ((μ'.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap
  let Y : (n : ℕ) → (Fin (b n) → ℝ × E) → ℝ := fun n X ↦
    (√(I_inf * (b n : ℝ)))⁻¹ *
      coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v)
        (fun _ ↦ 1) (fun k ↦ (X k).1)
  let T : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (√(I_inf * (b n : ℝ)))⁻¹ *
      inner ℝ (coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2) β_star) v
  have hlam_meas : Measurable (cumHazardFun μ₀) := by
    have heq : cumHazardFun μ₀ = fun t ↦ -Real.log (survivalFun μ₀ t) :=
      funext fun t ↦ cumHazardFun_def μ₀ t
    rw [heq]; exact (Real.measurable_log.comp (antitone_survivalFun μ₀).measurable).neg
  let ψ : ℝ × Bool × E → ℝ × E := fun x ↦ (cumHazardFun μ₀ x.1, x.2.2)
  have hψ_meas : Measurable ψ :=
    (hlam_meas.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hmap_ψ : μ.map ψ = ν := by
    have h1 : Measurable (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) :=
      (hlam_meas.comp measurable_fst).prodMk measurable_snd
    have hcomp : ψ = (fun p : ℝ × E ↦ (cumHazardFun μ₀ p.1, p.2)) ∘ proj := rfl
    rw [hcomp, ← Measure.map_map h1 hproj_meas]
    exact map_cumHazardFun_prod_of_isCoxPHLaw h₀ hph
  have hT_eq_ae : ∀ n, T n =ᵐ[P n] fun ω ↦ Y n (fun k ↦ ψ (obs n ω k)) := fun n ↦ by
    have hobs' : HasLaw (fun ω k ↦ proj (obs n ω k)) (Measure.pi fun _ : Fin (b n) ↦ μ') (P n) := by
      have hm : Measurable (fun f : Fin (b n) → ℝ × Bool × E ↦ fun k ↦ proj (f k)) :=
        measurable_pi_iff.mpr fun k ↦ hproj_meas.comp (measurable_pi_apply k)
      refine ⟨hm.comp_aemeasurable (hobs n).aemeasurable, ?_⟩
      change (P n).map ((fun f : Fin (b n) → ℝ × Bool × E ↦ fun k ↦ proj (f k)) ∘ obs n) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hobs n).aemeasurable,
        (hobs n).map_eq]
      exact map_pi_comp_local hproj_meas (b n)
    have hord := ae_order_iff_cumHazardFun_pi h₀ hph hobs'
    have hunc : ∀ᵐ ω ∂(P n), ∀ k : Fin (b n), (obs n ω k).2.1 = true :=
      ae_of_ae_map (hobs n).aemeasurable (by
        rw [(hobs n).map_eq]
        exact ae_pi_mem_of_ae (S := {x : ℝ × Bool × E | x.2.1 = true}) huncens (b n))
    filter_upwards [hord, hunc] with ω hω_ord hω_unc
    dsimp only [T, Y, ψ]; congr 1
    have hδ : (fun k ↦ (obs n ω k).2.1) = fun _ ↦ true := funext hω_unc
    rw [hδ, coxScore_congr_order hω_ord, ← coxWeightedScore_one_eq_inner_coxScore]
  have hT_aem : ∀ n, AEMeasurable (T n) (P n) := fun n ↦ by
    have hY_meas : Measurable (Y n) :=
      (measurable_coxWeightedScore_pi (b n) β_star v measurable_const).const_mul _
    have hΦ_meas : Measurable (fun f : Fin (b n) → ℝ × Bool × E ↦ fun k ↦ ψ (f k)) :=
      measurable_pi_iff.mpr fun k ↦ hψ_meas.comp (measurable_pi_apply k)
    exact (hY_meas.comp_aemeasurable (hΦ_meas.comp_aemeasurable (hobs n).aemeasurable)).congr
      (hT_eq_ae n).symm
  have hT_map : ∀ n, (P n).map (T n) = (Measure.pi fun _ : Fin (b n) ↦ ν).map (Y n) := fun n ↦ by
    have hY_meas : Measurable (Y n) :=
      (measurable_coxWeightedScore_pi (b n) β_star v measurable_const).const_mul _
    have hΦ_meas : Measurable (fun f : Fin (b n) → ℝ × Bool × E ↦ fun k ↦ ψ (f k)) :=
      measurable_pi_iff.mpr fun k ↦ hψ_meas.comp (measurable_pi_apply k)
    rw [Measure.map_congr (hT_eq_ae n)]
    change (P n).map (Y n ∘ ((fun f : Fin (b n) → ℝ × Bool × E ↦ fun k ↦ ψ (f k)) ∘ obs n)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hY_meas.aemeasurable
      (hΦ_meas.comp_aemeasurable (hobs n).aemeasurable)]
    congr 1
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable (hobs n).aemeasurable,
      (hobs n).map_eq, map_pi_comp_local hψ_meas (b n), hmap_ψ]
  have hT_clt : TendstoInDistribution T atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine ⟨hT_aem, aemeasurable_id, ?_⟩
    have hpm : (fun n ↦ (⟨(P n).map (T n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ ⟨(Measure.pi fun _ : Fin (b n) ↦ ν).map (Y n), inferInstance⟩ := by
      ext1 n; ext1; exact hT_map n
    rw [hpm]; exact hcan.tendsto
  refine ⟨hT_clt, ?_⟩
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hc := hT_clt.continuous_comp hcont
  have hunif_eq : uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine ⟨hc.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hlim : (⟨(gaussianReal 0 1).map (fun x ↦ cdf (gaussianReal 0 1) x), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(uniformMeasure 0 1).map id, inferInstance⟩ := by
    ext1; simp [Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1), hunif_eq, Measure.map_id]
  exact hlim ▸ hc.tendsto

end TruncatedMartingaleApproximation

end Papers.arxiv_2603_27718
