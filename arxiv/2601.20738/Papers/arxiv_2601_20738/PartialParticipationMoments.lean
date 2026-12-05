module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.PartialParticipation

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Partial-Participation Active-Subset Moments and Measurability for SA-PEF

Formalization of $L^2(\mu)$ membership for active-client averaged residuals and accumulated local
updates, cumulative active-subset stochastic-noise variance reduction ($1/m$), and second-moment
bounds for $\bar{g}_r$ and the shifted active update $\alpha_r \bar{e}_r - \bar{g}_r$ from
`arXiv:2601.20738v1` (Appendix A.3) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_20738.IsLocalStochasticNoise.integral_norm_subset_avg_sum_sq_le`:
  cumulative active-subset stochastic noise variance bound $T\sigma^2/m$.
* `Papers.arxiv_2601_20738.memLp_ppActiveAvgResidual`,
  `Papers.arxiv_2601_20738.memLp_ppActiveAvgUpdate`: $L^2(\mu)$ membership of active-subset
  averages.
* `Papers.arxiv_2601_20738.ppActiveAvgUpdate_second_moment_le`: second-moment bound on
  $\bar{g}_r$ exhibiting mini-batch $1/m$ variance reduction.
* `Papers.arxiv_2601_20738.ppActiveShiftedUpdate_second_moment_le`: second-moment bound on the
  shifted active update $\Delta_r^{\mathrm{act}} = \alpha_r \bar{e}_r - \bar{g}_r$.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* Appendix A.3 (lines 1473–1519): active-subset stochastic noise
  averaging and second-moment bounds on $\bar{g}_r$ and $\Delta_r^{\mathrm{act}}$.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

section ActiveSubsetSecondMoment
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

private lemma norm_sub_sq_le_two_mul' {F : Type*} [SeminormedAddCommGroup F] (a b : F) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_sub_le a b
  nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sum_sq_le_card_mul_ppr {F ι : Type*} [SeminormedAddCommGroup F]
    (S : Finset ι) (v : ι → F) : ‖∑ k ∈ S, v k‖ ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖v k‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖v k‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2).trans h

private lemma norm_subset_avg_sq_le' {F ι : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {S : Finset ι} (hcard : S.card = m) (v : ι → F) :
    ‖(m : ℝ)⁻¹ • ∑ k ∈ S, v k‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ k ∈ S, ‖v k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmpos.le), mul_pow]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_sq_le_card_mul_ppr S v).trans_eq (by rw [hcard]))
    (sq_nonneg _)).trans_eq (by rw [sq, mul_assoc, inv_mul_cancel_left₀ hmpos.ne'])

private lemma integral_norm_subset_avg_sq_le [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : Fin K → ℕ → Ω → E}
    (h : IsLocalStochasticNoise ℱ μ σ ξ) {m : ℕ} {S : Finset (Fin K)} (hm : 1 ≤ m)
    (hcard : S.card = m) (t : ℕ) :
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hint_p : ∀ k₁ k₂ : Fin K, Integrable (fun ω ↦ ⟪ξ k₁ t ω, ξ k₂ t ω⟫) μ := fun k₁ k₂ ↦
    (h.isMartingaleDifference k₂).integrable_inner_left (h.memLp k₁ t) (h.memLp k₂ t)
  have hsum : (∑ k₁ ∈ S, ∫ ω, ‖ξ k₁ t ω‖ ^ 2 ∂μ) ≤ (m : ℝ) * σ ^ 2 :=
    (sum_le_sum fun k₁ _ ↦ h.integral_norm_sq_le k₁ t).trans_eq (by simp [hcard, nsmul_eq_mul])
  calc ∫ ω, ‖(m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2 ∂μ
      = ((m : ℝ)⁻¹) ^ 2 * ∑ k₁ ∈ S, ∑ k₂ ∈ S, ∫ ω, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ ∂μ := by
        rw [show (fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2) = fun ω ↦ ((m : ℝ)⁻¹) ^ 2 *
            ∑ k₁ ∈ S, ∑ k₂ ∈ S, ⟪ξ k₁ t ω, ξ k₂ t ω⟫ from funext fun ω ↦ by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmpos.le), mul_pow,
                ← real_inner_self_eq_norm_sq, sum_inner,
                sum_congr rfl fun k₁ _ ↦ inner_sum S (fun k₂ ↦ ξ k₂ t ω) (ξ k₁ t ω)],
          integral_const_mul, integral_finsetSum S fun k₁ _ ↦
            integrable_finsetSum S fun k₂ _ ↦ hint_p k₁ k₂]
        exact congrArg (((m : ℝ)⁻¹) ^ 2 * ·) (sum_congr rfl fun k₁ _ ↦
          integral_finsetSum S fun k₂ _ ↦ hint_p k₁ k₂)
    _ = ((m : ℝ)⁻¹) ^ 2 * ∑ k₁ ∈ S, ∫ ω, ‖ξ k₁ t ω‖ ^ 2 ∂μ :=
        congrArg (((m : ℝ)⁻¹) ^ 2 * ·) (sum_congr rfl fun k₁ hk₁ ↦ (Finset.sum_eq_single k₁
          (fun _ _ hne ↦ h.integral_inner_eq_zero_of_ne t hne.symm)
          (fun hno ↦ absurd hk₁ hno)).trans (by simp_rw [real_inner_self_eq_norm_sq]))
    _ ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = σ ^ 2 / (m : ℝ) := by rw [sq, mul_assoc, inv_mul_cancel_left₀ hmpos.ne', div_eq_inv_mul]

private lemma isMartingaleDifference_finset_sum_ppr [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ι : Type*} (s : Finset ι) {d : ι → ℕ → Ω → E}
    (hd : ∀ i ∈ s, MeasureTheory.IsMartingaleDifference (d i) ℱ μ) :
    MeasureTheory.IsMartingaleDifference (fun n ω ↦ ∑ i ∈ s, d i n ω) ℱ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact MeasureTheory.isMartingaleDifference_zero ℱ μ
  | @insert a s ha ih =>
    convert (hd a (mem_insert_self a s)).add (ih fun i hi ↦ hd i (mem_insert_of_mem hi)) using 1
    ext n ω; exact sum_insert ha

/-- Cumulative active-subset averaged noise variance bound across $T$ local steps: for an active
subset $S \subseteq \mathrm{Fin}\,K$ of size $m \ge 1$, cross-client and martingale-difference
orthogonality give $\int \|\sum_{t=0}^{T-1} \frac{1}{m}\sum_{k \in S} \xi_{k,t}\|^2 \, d\mu \le
\frac{T \sigma^2}{m}$. -/
theorem IsLocalStochasticNoise.integral_norm_subset_avg_sum_sq_le [CompleteSpace E]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℝ} {ξ : Fin K → ℕ → Ω → E} (h : IsLocalStochasticNoise ℱ μ σ ξ)
    {m : ℕ} {S : Finset (Fin K)} (hm : 1 ≤ m) (hcard : S.card = m) (T : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2 ∂μ ≤
      (T : ℝ) * σ ^ 2 / (m : ℝ) := by
  have hpyth := ((isMartingaleDifference_finset_sum_ppr S fun k _ ↦
    h.isMartingaleDifference k).const_smul (m : ℝ)⁻¹).integral_norm_martingaleSum_sq_eq
    (fun t ↦ (by simpa using memLp_finsetSum S fun k _ ↦ h.memLp k t :
      MemLp (fun ω ↦ ∑ k ∈ S, ξ k t ω) 2 μ).const_smul (m : ℝ)⁻¹) T
  simp only [MeasureTheory.martingaleSum_def] at hpyth
  change ∫ ω, ‖∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2 ∂μ ≤ _; rw [hpyth]
  exact (sum_le_sum fun t _ ↦ integral_norm_subset_avg_sq_le h hm hcard t).trans_eq
    (by simp [sum_const, nsmul_eq_mul, mul_div_assoc])

private lemma norm_subset_avg_localAccUpdate_sq_le {L : ℝ} {f : Fin K → E → ℝ}
    {gradF : Fin K → E → E} (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (ξ : Fin K → ℕ → Ω → E) (w : Ω → E) (e : Fin K → Ω → E) (α_r : ℝ) {η_r : ℝ}
    (hη : 0 ≤ η_r) (T m : ℕ) {S : Finset (Fin K)} (hcard : S.card = m) (ω : Ω) :
    ‖(m : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ≤
      2 * η_r ^ 2 * ((m : ℝ)⁻¹ * ∑ k ∈ S, (2 * (T : ℝ) ^ 2 * ‖gradF k (w ω)‖ ^ 2 +
        2 * L ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T,
          ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2)) +
      2 * η_r ^ 2 * ‖∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2 := by
  have heq : (m : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate gradF ξ w e α_r η_r T k ω = η_r •
      (((m : ℝ)⁻¹ • ∑ k ∈ S, ∑ t ∈ Finset.range T,
        gradF k (localIter gradF ξ w e α_r η_r k t ω)) +
        (∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω)) := by
    simp_rw [localAccUpdate_eq_sum, sum_add_distrib, ← smul_sum, smul_add]
    rw [sum_add_distrib, smul_add, smul_add, smul_comm (m : ℝ)⁻¹ η_r, smul_comm (m : ℝ)⁻¹ η_r]
    congr 3; exact sum_comm
  have h1 : ‖(m : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ≤
      2 * η_r ^ 2 * ‖(m : ℝ)⁻¹ • ∑ k ∈ S, ∑ t ∈ Finset.range T,
        gradF k (localIter gradF ξ w e α_r η_r k t ω)‖ ^ 2 +
      2 * η_r ^ 2 * ‖∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2 := by
    rw [heq, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    have hy := norm_sub_sq_le_two_mul' ((m : ℝ)⁻¹ • ∑ k ∈ S, ∑ t ∈ Finset.range T,
      gradF k (localIter gradF ξ w e α_r η_r k t ω))
      (-(∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω))
    rw [sub_neg_eq_add, norm_neg] at hy; nlinarith [sq_nonneg η_r]
  have hclient : ∀ k : Fin K,
      ‖∑ t ∈ Finset.range T, gradF k (localIter gradF ξ w e α_r η_r k t ω)‖ ^ 2 ≤
        2 * (T : ℝ) ^ 2 * ‖gradF k (w ω)‖ ^ 2 + 2 * L ^ 2 * (T : ℝ) *
          ∑ t ∈ Finset.range T, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 := fun k ↦ by
    let wt : ℕ → E := fun t ↦ localIter gradF ξ w e α_r η_r k t ω
    have hdec : (∑ t ∈ Finset.range T, gradF k (wt t)) = ((T : ℝ) • gradF k (w ω)) -
        (-(∑ t ∈ Finset.range T, (gradF k (wt t) - gradF k (w ω)))) := by
      rw [sub_neg_eq_add, show ((T : ℝ) • gradF k (w ω)) = ∑ _t ∈ Finset.range T, gradF k (w ω) by
        rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ], ← sum_add_distrib]
      exact sum_congr rfl fun t _ ↦ (add_sub_cancel _ _).symm
    have hsplit := norm_sub_sq_le_two_mul' ((T : ℝ) • gradF k (w ω))
      (-(∑ t ∈ Finset.range T, (gradF k (wt t) - gradF k (w ω))))
    rw [← hdec, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg T), mul_pow] at hsplit
    have hcs2 := (norm_sum_sq_le_card_mul_ppr (Finset.range T)
      (fun t ↦ gradF k (wt t) - gradF k (w ω))).trans_eq (by rw [card_range])
    have hlip : ∑ t ∈ Finset.range T, ‖gradF k (wt t) - gradF k (w ω)‖ ^ 2 ≤
        L ^ 2 * ∑ t ∈ Finset.range T, ‖wt t - w ω‖ ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun t _ ↦ ?_; have hl := (hf k).lipschitz (wt t) (w ω)
      nlinarith [mul_nonneg (hf k).nonneg (norm_nonneg (wt t - w ω)),
        norm_nonneg (gradF k (wt t) - gradF k (w ω))]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hg_bound := (norm_subset_avg_sq_le' hcard _).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ ↦ hclient k) (inv_nonneg.mpr (Nat.cast_nonneg m)))
  nlinarith [sq_nonneg η_r]

private lemma memLp_gradF_comp_ppr {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k)) {w : Ω → E}
    (hw_m : StronglyMeasurable[m] w) (hw_L2 : MemLp w 2 μ) (k : Fin K) :
    MemLp (fun ω ↦ gradF k (w ω)) 2 μ := by
  have hlip : LipschitzWith (Real.toNNReal L) (gradF k) := lipschitzWith_iff_norm_sub_le.mpr
    fun x y ↦ ((hf k).lipschitz x y).trans_eq (by rw [Real.coe_toNNReal L (hf k).nonneg])
  convert (MemLp.of_le_mul hw_L2 (((hlip.continuous.comp_stronglyMeasurable hw_m).sub
    (stronglyMeasurable_const : StronglyMeasurable[m] fun _ : Ω ↦ gradF k 0)).mono
    hm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      simpa [sub_zero] using (hf k).lipschitz (w ω) 0)).add (memLp_const (gradF k 0)) using 1
  ext ω; exact (sub_add_cancel _ _).symm

private lemma avg_integral_norm_gradF_sq_le_ppr {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ] {L β ν : ℝ} {f : Fin K → E → ℝ}
    {gradF : Fin K → E → E} (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hHet : IsGradientDissimilar gradF β ν) {w : Ω → E} (hw_m : StronglyMeasurable[m] w)
    (hw_L2 : MemLp w 2 μ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ ≤
      β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) + ν ^ 2 := by
  have hint_gk : ∀ k : Fin K, Integrable (fun ω ↦ ‖gradF k (w ω)‖ ^ 2) μ := fun k ↦
    (memLp_gradF_comp_ppr hm hf hw_m hw_L2 k).integrable_norm_pow (by norm_num)
  have hint_glob := integrable_norm_globalGrad_sq hm hf hw_m hw_L2
  rw [← integral_finsetSum univ fun k _ ↦ hint_gk k, ← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum univ fun k _ ↦ hint_gk k).const_mul (K : ℝ)⁻¹)
    ((hint_glob.const_mul (β ^ 2)).add (integrable_const (ν ^ 2)))
    fun ω ↦ (isGradientDissimilar_iff.mp hHet).2.2 (w ω)).trans_eq ?_
  change (∫ ω, (fun ω ↦ β ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2) ω + (fun _ ↦ ν ^ 2) ω ∂μ) = _
  rw [integral_add (hint_glob.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- $L^2(\mu)$ membership of the active-client averaged residual `ppActiveAvgResidual M e`. -/
theorem memLp_ppActiveAvgResidual {m_alg m_next : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m m_alg m_next μ M) (hm_next : m_next ≤ mΩ)
    {e : Fin K → Ω → E} (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ) :
    MemLp (ppActiveAvgResidual M e) 2 μ := by
  rw [ppActiveAvgResidual_def]; exact hM.memLp_eval hm_next
    (V := fun S ω ↦ (S.card : ℝ)⁻¹ • ∑ k ∈ S, e k ω)
    fun S _ ↦ (memLp_finsetSum S fun k _ ↦ he_L2 k).const_smul _

/-- $L^2(\mu)$ membership of the active-client averaged accumulated update
`ppActiveAvgUpdate M g ξ w e α_r η_r T`. -/
theorem memLp_ppActiveAvgUpdate {m_next : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {m T : ℕ} {L σ : ℝ}
    {f : Fin K → E → ℝ} {g : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E} {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m (ℱ T) m_next μ M) (hm_next : m_next ≤ mΩ)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) : MemLp (ppActiveAvgUpdate M g ξ w e α_r η_r T) 2 μ := by
  rw [ppActiveAvgUpdate_def]; exact hM.memLp_eval hm_next
    (V := fun S ω ↦ (S.card : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate g ξ w e α_r η_r T k ω)
    fun S _ ↦ (memLp_finsetSum S fun k _ ↦
      memLp_localAccUpdate hf hξ hw_m hw_L2 he_m he_L2 α_r η_r T k).const_smul _

/-- Second-moment bound for the active-client averaged accumulated update
$\bar{g}_r = \frac{1}{m}\sum_{k \in \mathcal{M}_r} g_r^{(k)}$, exhibiting mini-batch $1/m$
stochastic noise variance reduction. -/
theorem ppActiveAvgUpdate_second_moment_le [CompleteSpace E] {m_next : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {m T : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L σ β ν : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E}
    {ξ : Fin K → ℕ → Ω → E} {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m (ℱ T) m_next μ M) (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, ‖ppActiveAvgUpdate M g ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
      12 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) +
      4 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2) *
        (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
      (2 * η_r ^ 2 * (T : ℝ) / (m : ℝ) + 48 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2 +
      (4 * η_r ^ 2 * (T : ℝ) ^ 2 + 672 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4) * ν ^ 2 := by
  obtain ⟨hm1, hmK, hcardM, _⟩ := isUniformClientSample_iff.mp hM
  let Z : Finset (Fin K) → Ω → ℝ :=
    fun S ω ↦ ‖(m : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate g ξ w e α_r η_r T k ω‖ ^ 2
  have hacc_m := stronglyMeasurable_localAccUpdate hf hξ hw_m he_m α_r η_r T
  have hacc_L2 := memLp_localAccUpdate hf hξ hw_m hw_L2 he_m he_L2 α_r η_r T
  have hZ_i : ∀ S ∈ (univ : Finset (Fin K)).powersetCard m, Integrable (Z S) μ := fun S _ ↦
    ((memLp_finsetSum S fun k _ ↦ hacc_L2 k).const_smul (m : ℝ)⁻¹).integrable_norm_pow
      (by norm_num)
  rw [show (fun ω ↦ ‖ppActiveAvgUpdate M g ξ w e α_r η_r T ω‖ ^ 2) = fun ω ↦ Z (M ω) ω by
      ext ω; simp [Z, ppActiveAvgUpdate_apply, hcardM ω],
    hM.integral_eval_eq (Z := Z) hm_next (fun S _ ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable <| by
        rw [show (fun ω ↦ (m : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate g ξ w e α_r η_r T k ω) =
          (m : ℝ)⁻¹ • ∑ k ∈ S, localAccUpdate g ξ w e α_r η_r T k by ext; simp]
        exact (stronglyMeasurable_sum S fun k _ ↦ hacc_m k).const_smul (m : ℝ)⁻¹) hZ_i]
  have hint_gk : ∀ k : Fin K, Integrable (fun ω ↦ ‖g k (w ω)‖ ^ 2) μ := fun k ↦
    (memLp_gradF_comp_ppr (ℱ.le 0) hf hw_m hw_L2 k).integrable_norm_pow (by norm_num)
  have hint_drift : ∀ k t, Integrable (fun ω ↦ ‖localIter g ξ w e α_r η_r k t ω - w ω‖ ^ 2) μ :=
    fun k t ↦ ((memLp_localIter hf hξ hw_m hw_L2 he_m he_L2 α_r η_r k t).sub
      hw_L2).integrable_norm_pow (by norm_num)
  let v : Fin K → ℝ := fun k ↦ 2 * (T : ℝ) ^ 2 * (∫ ω, ‖g k (w ω)‖ ^ 2 ∂μ) +
    2 * L ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖localIter g ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ
  have hS_bound : ∀ S ∈ (univ : Finset (Fin K)).powersetCard m, ∫ ω, Z S ω ∂μ ≤
      2 * η_r ^ 2 * ((m : ℝ)⁻¹ * ∑ k ∈ S, v k) + 2 * η_r ^ 2 * ((T : ℝ) * σ ^ 2 / (m : ℝ)) :=
    fun S hS ↦ by
      have hcard : S.card = m := (mem_powersetCard.mp hS).2
      have hint_ξS : Integrable
          (fun ω ↦ ‖∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω‖ ^ 2) μ :=
        (by simpa using memLp_finsetSum (Finset.range T) fun t _ ↦
          (memLp_finsetSum S fun k _ ↦ hξ.memLp k t).const_smul (m : ℝ)⁻¹ :
          MemLp (fun ω ↦ ∑ t ∈ Finset.range T, (m : ℝ)⁻¹ • ∑ k ∈ S, ξ k t ω) 2
            μ).integrable_norm_pow (by norm_num)
      have hint_k : ∀ k ∈ S, Integrable (fun ω ↦ 2 * (T : ℝ) ^ 2 * ‖g k (w ω)‖ ^ 2 +
          2 * L ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T,
            ‖localIter g ξ w e α_r η_r k t ω - w ω‖ ^ 2) μ := fun k _ ↦
        ((hint_gk k).const_mul _).add
          ((integrable_finsetSum (Finset.range T) fun t _ ↦ hint_drift k t).const_mul _)
      have hint_rhs := ((integrable_finsetSum S hint_k).const_mul (m : ℝ)⁻¹).const_mul (2 * η_r ^ 2)
      have hmono := integral_mono (hZ_i S hS) (hint_rhs.add (hint_ξS.const_mul (2 * η_r ^ 2)))
        fun ω ↦ norm_subset_avg_localAccUpdate_sq_le hf ξ w e α_r hη T m hcard ω
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint_rhs (hint_ξS.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_finsetSum S hint_k, sum_congr rfl fun k _ ↦ by
          have hds := integrable_finsetSum (Finset.range T) fun t _ ↦ hint_drift k t
          rw [integral_add ((hint_gk k).const_mul _) (hds.const_mul _), integral_const_mul,
            integral_const_mul, integral_finsetSum (Finset.range T) fun t _ ↦ hint_drift k t]]
        at hmono
      have hnoise := hξ.integral_norm_subset_avg_sum_sq_le hm1 hcard T; nlinarith [sq_nonneg η_r]
  have hCpos : (0 : ℝ) < (Nat.choose K m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmK)
  have hcomb := inv_choose_smul_sum_avg_subset_eq (E := ℝ) hm1 hmK v
  simp only [smul_eq_mul] at hcomb
  have hmul_le := mul_le_mul_of_nonneg_left (sum_le_sum hS_bound) (inv_nonneg.mpr hCpos.le)
  rw [sum_add_distrib, ← mul_sum, sum_const, show ((univ : Finset (Fin K)).powersetCard m).card =
      Nat.choose K m by rw [card_powersetCard, card_univ, Fintype.card_fin],
    nsmul_eq_mul, mul_add, mul_left_comm (Nat.choose K m : ℝ)⁻¹ (2 * η_r ^ 2), hcomb,
    ← mul_assoc (Nat.choose K m : ℝ)⁻¹, inv_mul_cancel₀ hCpos.ne', one_mul] at hmul_le
  rw [show 2 * η_r ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, v k) + 2 * η_r ^ 2 * ((T : ℝ) * σ ^ 2 /
      (m : ℝ)) = 4 * η_r ^ 2 * (T : ℝ) ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖g k (w ω)‖ ^ 2 ∂μ) +
      4 * η_r ^ 2 * L ^ 2 * (T : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
        ∫ ω, ‖localIter g ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) +
      2 * η_r ^ 2 * ((T : ℝ) * σ ^ 2 / (m : ℝ)) by
    simp only [v, sum_add_distrib, ← mul_sum, mul_add]; ring] at hmul_le
  exact (hmul_le.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (avg_integral_norm_gradF_sq_le_ppr (ℱ.le 0) hf hHet hw_m hw_L2)
      (by positivity))
    (mul_le_mul_of_nonneg_left
      (sum_local_model_drift_le hM.total_pos hT hf hξ hHet hw_m hw_L2 he_m he_L2 α_r hη hηLT)
      (by positivity))) le_rfl)).trans_eq (by ring)

/-- Second-moment bound for the active-client shifted average update
$\Delta_r^{\mathrm{act}} := \alpha_r \bar{e}_r - \bar{g}_r$. -/
theorem ppActiveShiftedUpdate_second_moment_le [CompleteSpace E] {m_next : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {m T : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L σ β ν : ℝ} {f : Fin K → E → ℝ} {g : Fin K → E → E}
    {ξ : Fin K → ℕ → Ω → E} {M : Ω → Finset (Fin K)}
    (hM : IsUniformClientSample m (ℱ T) m_next μ M) (hm_next : m_next ≤ mΩ) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ) (hHet : IsGradientDissimilar g β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_m : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_m : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k)) (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, ‖α_r • ppActiveAvgResidual M e ω - ppActiveAvgUpdate M g ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
      (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2) *
        (∫ ω, ‖globalGrad g (w ω)‖ ^ 2 ∂μ) +
      (4 * η_r ^ 2 * (T : ℝ) / (m : ℝ) + 96 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2 +
      (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4) * ν ^ 2 := by
  obtain ⟨hm1, hmK, hcardM, _⟩ := isUniformClientSample_iff.mp hM
  have he_act_L2 := memLp_ppActiveAvgResidual hM hm_next he_L2
  have hg_act_L2 := memLp_ppActiveAvgUpdate hM hm_next hf hξ hw_m hw_L2 he_m he_L2 α_r η_r
  have hint_res := he_act_L2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hint_g := hg_act_L2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hsplit : ∫ ω, ‖α_r • ppActiveAvgResidual M e ω -
        ppActiveAvgUpdate M g ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
      2 * α_r ^ 2 * (∫ ω, ‖ppActiveAvgResidual M e ω‖ ^ 2 ∂μ) +
      2 * (∫ ω, ‖ppActiveAvgUpdate M g ξ w e α_r η_r T ω‖ ^ 2 ∂μ) := by
    have hmono := integral_mono (((he_act_L2.const_smul α_r).sub hg_act_L2).integrable_norm_pow
      (by norm_num)) ((hint_res.const_mul (2 * α_r ^ 2)).add (hint_g.const_mul 2)) fun ω ↦ by
        have hy := norm_sub_sq_le_two_mul' (α_r • ppActiveAvgResidual M e ω)
          (ppActiveAvgUpdate M g ξ w e α_r η_r T ω)
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
        exact hy.trans_eq (by simp only [Pi.add_apply]; ring)
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at hmono
    rwa [integral_add (f := fun ω ↦ 2 * α_r ^ 2 * ‖ppActiveAvgResidual M e ω‖ ^ 2)
      (g := fun ω ↦ 2 * ‖ppActiveAvgUpdate M g ξ w e α_r η_r T ω‖ ^ 2) (hint_res.const_mul _)
      (hint_g.const_mul _), integral_const_mul, integral_const_mul] at hmono
  let Ze : Finset (Fin K) → Ω → ℝ := fun S ω ↦ (m : ℝ)⁻¹ * ∑ k ∈ S, ‖e k ω‖ ^ 2
  have hZe_i : ∀ S ∈ (univ : Finset (Fin K)).powersetCard m, Integrable (Ze S) μ := fun S _ ↦
    (integrable_finsetSum S fun k _ ↦ (he_L2 k).integrable_norm_pow (by norm_num)).const_mul _
  have hres_bound : ∫ ω, ‖ppActiveAvgResidual M e ω‖ ^ 2 ∂μ ≤ ∫ ω, avgResidualEnergy e ω ∂μ :=
    calc ∫ ω, ‖ppActiveAvgResidual M e ω‖ ^ 2 ∂μ
        ≤ ∫ ω, Ze (M ω) ω ∂μ := integral_mono hint_res (hM.integrable_eval hm_next hZe_i)
          fun ω ↦ by
            rw [ppActiveAvgResidual_apply, hcardM ω]; exact norm_subset_avg_sq_le' (hcardM ω) _
      _ = ((Nat.choose K m : ℝ)⁻¹) * ∑ S ∈ (univ : Finset (Fin K)).powersetCard m,
            ∫ ω, Ze S ω ∂μ := hM.integral_eval_eq (Z := Ze) hm_next (fun S _ ↦ by
          dsimp only [Ze]
          rw [show (fun ω ↦ (m : ℝ)⁻¹ * ∑ k ∈ S, ‖e k ω‖ ^ 2) =
            (m : ℝ)⁻¹ • ∑ k ∈ S, (fun ω ↦ ‖e k ω‖ ^ 2) by ext; simp]
          exact (stronglyMeasurable_sum S fun k _ ↦ ((continuous_pow 2).comp
            continuous_norm).comp_stronglyMeasurable
            ((he_m k).mono (ℱ.mono (Nat.zero_le T)))).const_smul (m : ℝ)⁻¹) hZe_i
      _ = ((Nat.choose K m : ℝ)⁻¹) * ∑ S ∈ (univ : Finset (Fin K)).powersetCard m,
            (m : ℝ)⁻¹ * ∑ k ∈ S, ∫ ω, ‖e k ω‖ ^ 2 ∂μ :=
          congrArg _ (sum_congr rfl fun S _ ↦ (integral_const_mul _ _).trans
            (congrArg _ (integral_finsetSum S fun k _ ↦
              (he_L2 k).integrable_norm_pow (by norm_num))))
      _ = (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
          simpa only [smul_eq_mul] using inv_choose_smul_sum_avg_subset_eq (E := ℝ) hm1 hmK
            fun k : Fin K ↦ ∫ ω, ‖e k ω‖ ^ 2 ∂μ
      _ = ∫ ω, avgResidualEnergy e ω ∂μ := (integral_avgResidualEnergy_eq he_L2).symm
  exact (hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hres_bound (by positivity))
    (mul_le_mul_of_nonneg_left (ppActiveAvgUpdate_second_moment_le hM hm_next hT hf hξ hHet
      hw_m hw_L2 he_m he_L2 α_r hη hηLT) (by norm_num)))).trans_eq (by ring)

end ActiveSubsetSecondMoment

end Papers.arxiv_2601_20738
end
