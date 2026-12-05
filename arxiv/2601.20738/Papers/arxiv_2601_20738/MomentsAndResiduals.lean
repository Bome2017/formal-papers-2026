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

public import Papers.arxiv_2601_20738.LocalDrift

/-!
# Shifted Average Update Second Moment and Residual Recursion for SA-PEF

Formalization of the second-moment bound for the shifted client-averaged update $\alpha_r \bar{e}_r
- \bar{g}_r$, the client-averaged second moments of $g_r^{(k)}$ and $u_{r+1}^{(k)}$, and the
one-round compression-residual energy recursion under a $\delta$-contractive compressor from
`arXiv:2601.20738v1`.

## Main declarations

* `Papers.arxiv_2601_20738.integral_norm_sum_avg_local_grad_sq_le`,
  `Papers.arxiv_2601_20738.avgLocalUpdate_second_moment_le`,
  `Papers.arxiv_2601_20738.shifted_avg_update_second_moment_le`,
  `Papers.arxiv_2601_20738.shifted_avg_update_second_moment_const_le`: second-moment bounds for
  the client-averaged local update $\bar{g}_r$ and shifted update $\alpha_r\bar{e}_r - \bar{g}_r$.
* `Papers.arxiv_2601_20738.residGradForcing`, `Papers.arxiv_2601_20738.residNoiseForcing`,
  `Papers.arxiv_2601_20738.avg_localAccUpdate_second_moment_le`,
  `Papers.arxiv_2601_20738.avg_preCompUpdate_second_moment_le`,
  `Papers.arxiv_2601_20738.residual_energy_recursion_le`,
  `Papers.arxiv_2601_20738.residual_energy_recursion_const_le`: residual forcing terms and
  one-round residual energy recursion under a $\delta$-contractive compressor.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{lem:step-ahead-moment-fixed}` and `\label{eq:young-split}` (Appendix A.2, lines
  1190–1297): `integral_norm_sum_avg_local_grad_sq_le`, `avgLocalUpdate_second_moment_le`,
  `shifted_avg_update_second_moment_le`, `shifted_avg_update_second_moment_const_le`.
* `\label{lem:residual-A}` and `\label{eq:resid-core}` (Appendix A.2, lines 1303–1401):
  `residGradForcing`, `residNoiseForcing`, `avg_localAccUpdate_second_moment_le`,
  `avg_preCompUpdate_second_moment_le`, `residual_energy_recursion_le`,
  `residual_energy_recursion_const_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide errata notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

private lemma norm_add_sq_le_two_mul_add_two_mul' {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sub_sq_le_two_mul_add_two_mul' {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul_add_two_mul' a (-b)

private lemma norm_finset_sum_range_sq_le' {E : Type*} [SeminormedAddCommGroup E]
    (T : ℕ) (v : ℕ → E) :
    ‖∑ t ∈ Finset.range T, v t‖ ^ 2 ≤ (T : ℝ) * ∑ t ∈ Finset.range T, ‖v t‖ ^ 2 := by
  have htri : ‖∑ t ∈ Finset.range T, v t‖ ≤ ∑ t ∈ Finset.range T, ‖v t‖ :=
    norm_sum_le (Finset.range T) v
  have htri_sq : ‖∑ t ∈ Finset.range T, v t‖ ^ 2 ≤ (∑ t ∈ Finset.range T, ‖v t‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ t ∈ Finset.range T, v t),
      Finset.sum_nonneg fun t (_ : t ∈ Finset.range T) ↦ norm_nonneg (v t)]
  have hcs : (∑ t ∈ Finset.range T, (1 : ℝ) * ‖v t‖) ^ 2 ≤
      (∑ _t ∈ Finset.range T, (1 : ℝ) ^ 2) * ∑ t ∈ Finset.range T, ‖v t‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖v t‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  exact htri_sq.trans hcs

private lemma integrable_finset_sum_real' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_finset_sum_real' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_real' s h2), ih h2]

private lemma avg_fin_linear_le' {K : ℕ} (hK : 0 < K) {a b₁ b₂ : Fin K → ℝ} {c₁ c₂ c₃ : ℝ}
    (h : ∀ k : Fin K, a k ≤ c₁ * b₁ k + c₂ * b₂ k + c₃) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, a k ≤
      c₁ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₁ k) +
      c₂ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₂ k) + c₃ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKinv : (K : ℝ)⁻¹ * (K : ℝ) = 1 := inv_mul_cancel₀ hKpos.ne'
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, a k
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (c₁ * b₁ k + c₂ * b₂ k + c₃) := by
        gcongr with k; exact h k
    _ = c₁ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₁ k) +
        c₂ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₂ k) +
        ((K : ℝ)⁻¹ * (K : ℝ)) * c₃ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = c₁ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₁ k) +
        c₂ * ((K : ℝ)⁻¹ * ∑ k : Fin K, b₂ k) + c₃ := by rw [hKinv, one_mul]

private lemma memLp_comp_hasLipschitzGrad' {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) {u : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ gradF (u ω)) 2 μ := by
  have hlip : LipschitzWith (Real.toNNReal L) gradF := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [Real.coe_toNNReal L hf.nonneg]
    exact hf.lipschitz x y
  have hsub_meas : StronglyMeasurable[m] (fun ω ↦ gradF (u ω) - gradF 0) :=
    (hlip.continuous.comp_stronglyMeasurable hu_meas).sub stronglyMeasurable_const
  have hsub_L2 : MemLp (fun ω ↦ gradF (u ω) - gradF 0) 2 μ :=
    MemLp.of_le_mul hu_L2 (hsub_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by simpa [sub_zero] using hf.lipschitz (u ω) 0)
  have hconst_L2 : MemLp (fun _ : Ω ↦ gradF 0) 2 μ := memLp_const (gradF 0)
  convert hsub_L2.add hconst_L2 using 1
  ext ω; exact (sub_add_cancel (gradF (u ω)) (gradF 0)).symm

private lemma avg_integral_norm_gradF_sq_le' {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L β ν : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} (hw_meas : StronglyMeasurable[m] w) (hw_L2 : MemLp w 2 μ) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ ≤
      β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) + ν ^ 2 := by
  have hint_gk : ∀ k : Fin K, Integrable (fun ω ↦ ‖gradF k (w ω)‖ ^ 2) μ := fun k ↦
    (memLp_comp_hasLipschitzGrad' hm (hf k) hw_meas hw_L2).integrable_norm_pow (by norm_num)
  have hint_glob : Integrable (fun ω ↦ ‖globalGrad gradF (w ω)‖ ^ 2) μ :=
    integrable_norm_globalGrad_sq hm hf hw_meas hw_L2
  rw [← integral_finset_sum_real' Finset.univ fun k _ ↦ hint_gk k, ← integral_const_mul]
  calc
    ∫ ω, (K : ℝ)⁻¹ * (∑ k : Fin K, ‖gradF k (w ω)‖ ^ 2) ∂μ
      ≤ ∫ ω, (β ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2 + ν ^ 2) ∂μ :=
        integral_mono
          ((integrable_finset_sum_real' Finset.univ fun k _ ↦ hint_gk k).const_mul (K : ℝ)⁻¹)
          ((hint_glob.const_mul (β ^ 2)).add (integrable_const (ν ^ 2)))
          fun ω ↦ (isGradientDissimilar_iff.mp hHet).2.2 (w ω)
    _ = β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) + ν ^ 2 := by
        rw [integral_add (f := fun ω ↦ β ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2)
            (g := fun _ ↦ ν ^ 2) (hint_glob.const_mul (β ^ 2)) (integrable_const (ν ^ 2)),
          integral_const_mul, integral_const, probReal_univ, one_smul]

/-! ### Second Moment of the Shifted Average Update -/

section ShiftedAverageUpdateMoment

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

private lemma avgLocalUpdate_eq_smul_add (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) :
    avgLocalUpdate gradF ξ w e α_r η_r T ω =
      η_r • ((∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
          gradF k (localIter gradF ξ w e α_r η_r k t ω)) +
        (∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω)) := by
  rw [avgLocalUpdate_def]
  simp_rw [localAccUpdate_eq_sum, Finset.sum_add_distrib, smul_add]
  rw [Finset.sum_add_distrib, smul_add]
  congr 1
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
    exact Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun k _ ↦ smul_comm (K : ℝ)⁻¹ η_r _
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
    exact Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun k _ ↦ smul_comm (K : ℝ)⁻¹ η_r _

private lemma norm_sum_avg_local_grad_sq_le {L : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (ξ : Fin K → ℕ → Ω → E) (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) :
    ‖∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
        gradF k (localIter gradF ξ w e α_r η_r k t ω)‖ ^ 2 ≤
      2 * (T : ℝ) ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2 +
      2 * L ^ 2 * (T : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
        ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) := by
  let wt : Fin K → ℕ → E := fun k t ↦ localIter gradF ξ w e α_r η_r k t ω
  let Δbar : ℕ → E := fun t ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, (gradF k (wt k t) - gradF k (w ω))
  have hsplit : (∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (wt k t)) =
      ((T : ℝ) • globalGrad gradF (w ω)) + ∑ t ∈ Finset.range T, Δbar t := by
    have hterm : ∀ t : ℕ, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (wt k t) =
        globalGrad gradF (w ω) + Δbar t := fun t ↦ by
      dsimp only [Δbar]
      rw [globalGrad_apply, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ (add_sub_cancel (gradF k (w ω)) (gradF k (wt k t))).symm
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have h1 : ‖∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (wt k t)‖ ^ 2 ≤
      2 * (T : ℝ) ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2 +
      2 * ‖∑ t ∈ Finset.range T, Δbar t‖ ^ 2 := by
    rw [hsplit]
    have hyoung := norm_add_sq_le_two_mul_add_two_mul'
      ((T : ℝ) • globalGrad gradF (w ω)) (∑ t ∈ Finset.range T, Δbar t)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg T), mul_pow] at hyoung
    linarith
  have h2 := norm_finset_sum_range_sq_le' T Δbar
  have h3 : ∀ t : ℕ, ‖Δbar t‖ ^ 2 ≤
      L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖wt k t - w ω‖ ^ 2) := fun t ↦ by
    have havg := norm_avgVec_sq_le (fun k : Fin K ↦ gradF k (wt k t) - gradF k (w ω))
    rw [avgVec_def] at havg
    refine havg.trans ?_
    calc
      (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF k (wt k t) - gradF k (w ω)‖ ^ 2
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (L ^ 2 * ‖wt k t - w ω‖ ^ 2) := by
          gcongr with k
          have hlip := (hf k).lipschitz (wt k t) (w ω)
          have hL0 : 0 ≤ L * ‖wt k t - w ω‖ := mul_nonneg (hf k).nonneg (norm_nonneg _)
          nlinarith [norm_nonneg (gradF k (wt k t) - gradF k (w ω))]
      _ = L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖wt k t - w ω‖ ^ 2) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (K : ℝ)⁻¹, mul_assoc]
  have hsum_Δ : ∑ t ∈ Finset.range T, ‖Δbar t‖ ^ 2 ≤
      L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T, ‖wt k t - w ω‖ ^ 2) := by
    calc
      ∑ t ∈ Finset.range T, ‖Δbar t‖ ^ 2
        ≤ ∑ t ∈ Finset.range T, L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖wt k t - w ω‖ ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ h3 t
      _ = L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T, ‖wt k t - w ω‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- Expected squared norm bound for the summed client-averaged local gradients:
$\int \|\sum_{t=0}^{T-1} \frac{1}{K}\sum_{k=1}^K \nabla f_k(w_{r+1/2, t}^{(k)})\|^2 \, d\mu \le
2 T^2 \int \|\nabla f(w)\|^2 \, d\mu + \frac{2 L^2 T}{K} \sum_{k=1}^K \sum_{t=0}^{T-1} \int
\|w_{r+1/2, t}^{(k)} - w\|^2 \, d\mu$. -/
theorem integral_norm_sum_avg_local_grad_sq_le [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
        gradF k (localIter gradF ξ w e α_r η_r k t ω)‖ ^ 2 ∂μ ≤
      2 * (T : ℝ) ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      2 * L ^ 2 * (T : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
        ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) := by
  have hint_lhs : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
      gradF k (localIter gradF ξ w e α_r η_r k t ω)‖ ^ 2) μ := by
    have hL2 : MemLp (fun ω ↦ ∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
        gradF k (localIter gradF ξ w e α_r η_r k t ω)) 2 μ := by
      simpa using memLp_finsetSum (Finset.range T) fun t _ ↦
        (by
          have hsum : MemLp (fun ω ↦ ∑ k : Fin K,
              gradF k (localIter gradF ξ w e α_r η_r k t ω)) 2 μ := by
            simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
              memLp_gradF_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t
          exact hsum.const_smul (K : ℝ)⁻¹)
    exact hL2.integrable_norm_pow (by norm_num)
  have hint_glob : Integrable (fun ω ↦ ‖globalGrad gradF (w ω)‖ ^ 2) μ :=
    integrable_norm_globalGrad_sq (ℱ.le 0) hf hw_meas hw_L2
  have hint_drift : ∀ k : Fin K, ∀ t : ℕ,
      Integrable (fun ω ↦ ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) μ := fun k t ↦
    ((memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t).sub
      hw_L2).integrable_norm_pow (by norm_num)
  have hint_drift_sum : Integrable (fun ω ↦ ∑ k : Fin K, ∑ t ∈ Finset.range T,
      ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) μ :=
    integrable_finset_sum_real' Finset.univ fun k _ ↦
      integrable_finset_sum_real' (Finset.range T) fun t _ ↦ hint_drift k t
  calc
    ∫ ω, ‖∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
        gradF k (localIter gradF ξ w e α_r η_r k t ω)‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * (T : ℝ) ^ 2 * ‖globalGrad gradF (w ω)‖ ^ 2 +
          2 * L ^ 2 * (T : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
            ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2)) ∂μ :=
        integral_mono hint_lhs
          ((hint_glob.const_mul (2 * (T : ℝ) ^ 2)).add
            ((hint_drift_sum.const_mul (K : ℝ)⁻¹).const_mul (2 * L ^ 2 * (T : ℝ))))
          fun ω ↦ norm_sum_avg_local_grad_sq_le hf ξ w e α_r η_r T ω
    _ = 2 * (T : ℝ) ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
        2 * L ^ 2 * (T : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
          ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) := by
        rw [integral_add (hint_glob.const_mul (2 * (T : ℝ) ^ 2))
            ((hint_drift_sum.const_mul (K : ℝ)⁻¹).const_mul (2 * L ^ 2 * (T : ℝ))),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finset_sum_real' Finset.univ fun k _ ↦
            integrable_finset_sum_real' (Finset.range T) fun t _ ↦ hint_drift k t]
        congr 3
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact integral_finset_sum_real' (Finset.range T) fun t _ ↦ hint_drift k t

/-- Second-moment bound for the client-averaged local update $\bar{g}_r$:
$\int \|\bar{g}_r\|^2 \, d\mu \le 4 \eta_r^2 T^2 (1 + 36 L^2 \eta_r^2 T^2 \beta^2) \int \|\nabla
f(w)\|^2 \, d\mu + \frac{2 \eta_r^2 T \sigma^2}{K} + 48 L^2 \eta_r^4 T^3 (\sigma^2 + 14 T \nu^2) +
12 \alpha_r^2 \eta_r^2 L^2 T^2 \int \bar{E}_r \, d\mu$. -/
theorem avgLocalUpdate_second_moment_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
      4 * η_r ^ 2 * (T : ℝ) ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2) *
        (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      2 * η_r ^ 2 * (T : ℝ) * σ ^ 2 / (K : ℝ) +
      48 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 * (σ ^ 2 + 14 * (T : ℝ) * ν ^ 2) +
      12 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
  let gSum : Ω → E := fun ω ↦ ∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
    gradF k (localIter gradF ξ w e α_r η_r k t ω)
  let ξSum : Ω → E := fun ω ↦ ∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω
  have hgSum_L2 : MemLp gSum 2 μ := by
    simpa [gSum] using memLp_finsetSum (Finset.range T) fun t _ ↦
      (by
        have hsum : MemLp (fun ω ↦ ∑ k : Fin K,
            gradF k (localIter gradF ξ w e α_r η_r k t ω)) 2 μ := by
          simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
            memLp_gradF_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t
        exact hsum.const_smul (K : ℝ)⁻¹)
  have hξSum_L2 : MemLp ξSum 2 μ := by
    simpa [ξSum] using memLp_finsetSum (Finset.range T) fun t _ ↦ hξ.memLp_avg t
  have hint_lhs : Integrable (fun ω ↦ ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2) μ :=
    (memLp_avgLocalUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r
      T).integrable_norm_pow (by norm_num)
  have hint_g : Integrable (fun ω ↦ ‖gSum ω‖ ^ 2) μ := hgSum_L2.integrable_norm_pow (by norm_num)
  have hint_ξ : Integrable (fun ω ↦ ‖ξSum ω‖ ^ 2) μ := hξSum_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω : Ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ≤
      2 * η_r ^ 2 * ‖gSum ω‖ ^ 2 + 2 * η_r ^ 2 * ‖ξSum ω‖ ^ 2 := fun ω ↦ by
    rw [avgLocalUpdate_eq_smul_add, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    have hyoung := norm_add_sq_le_two_mul_add_two_mul' (gSum ω) (ξSum ω)
    nlinarith [sq_nonneg η_r]
  have hsplit : ∫ ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
      2 * η_r ^ 2 * (∫ ω, ‖gSum ω‖ ^ 2 ∂μ) + 2 * η_r ^ 2 * (∫ ω, ‖ξSum ω‖ ^ 2 ∂μ) := by
    calc
      ∫ ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * η_r ^ 2 * ‖gSum ω‖ ^ 2 + 2 * η_r ^ 2 * ‖ξSum ω‖ ^ 2) ∂μ :=
          integral_mono hint_lhs
            ((hint_g.const_mul (2 * η_r ^ 2)).add (hint_ξ.const_mul (2 * η_r ^ 2))) hpt
      _ = 2 * η_r ^ 2 * (∫ ω, ‖gSum ω‖ ^ 2 ∂μ) + 2 * η_r ^ 2 * (∫ ω, ‖ξSum ω‖ ^ 2 ∂μ) := by
          rw [integral_add (hint_g.const_mul (2 * η_r ^ 2)) (hint_ξ.const_mul (2 * η_r ^ 2)),
            integral_const_mul, integral_const_mul]
  have hg_bound := integral_norm_sum_avg_local_grad_sq_le (T := T)
    hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r
  have hdrift_bound := sum_local_model_drift_le hK hT hf hξ hHet
    hw_meas hw_L2 he_meas he_L2 α_r hη hηLT
  have hξ_bound := hξ.integral_norm_avg_sum_sq_le hK T
  have hcoeff1 : 0 ≤ 2 * η_r ^ 2 := by positivity
  have hcoeff2 : 0 ≤ 2 * L ^ 2 * (T : ℝ) := by positivity
  have hg_comb :=
    hg_bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdrift_bound hcoeff2) _)
  calc
    ∫ ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ
      ≤ 2 * η_r ^ 2 * (∫ ω, ‖gSum ω‖ ^ 2 ∂μ) + 2 * η_r ^ 2 * (∫ ω, ‖ξSum ω‖ ^ 2 ∂μ) := hsplit
    _ ≤ 2 * η_r ^ 2 *
          (2 * (T : ℝ) ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
            2 * L ^ 2 * (T : ℝ) *
              (12 * η_r ^ 2 * (T : ℝ) ^ 2 * σ ^ 2 +
                168 * η_r ^ 2 * (T : ℝ) ^ 3 * ν ^ 2 +
                36 * η_r ^ 2 * (T : ℝ) ^ 3 * β ^ 2 * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
                3 * (T : ℝ) * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ))) +
        2 * η_r ^ 2 * ((T : ℝ) * σ ^ 2 / (K : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hg_comb hcoeff1)
          (mul_le_mul_of_nonneg_left hξ_bound hcoeff1)
    _ = 4 * η_r ^ 2 * (T : ℝ) ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2) *
          (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
        2 * η_r ^ 2 * (T : ℝ) * σ ^ 2 / (K : ℝ) +
        48 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 * (σ ^ 2 + 14 * (T : ℝ) * ν ^ 2) +
        12 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by ring

/-- **Second-moment bound for the shifted average update** $\alpha_r \bar{e}_r - \bar{g}_r$:
$\int \|\alpha_r \bar{e}_r - \bar{g}_r\|^2 \, d\mu \le 2 \alpha_r^2 \int \bar{E}_r \, d\mu +
8 \eta_r^2 T^2 (1 + 36 L^2 \eta_r^2 T^2 \beta^2) \int \|\nabla f(w)\|^2 \, d\mu +
\frac{4 \eta_r^2 T \sigma^2}{K} + 96 L^2 \eta_r^4 T^3 (\sigma^2 + 14 T \nu^2) +
24 \alpha_r^2 \eta_r^2 L^2 T^2 \int \bar{E}_r \, d\mu$. -/
theorem shifted_avg_update_second_moment_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, ‖α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
      2 * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) +
      8 * η_r ^ 2 * (T : ℝ) ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2) *
        (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      4 * η_r ^ 2 * (T : ℝ) * σ ^ 2 / (K : ℝ) +
      96 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 * (σ ^ 2 + 14 * (T : ℝ) * ν ^ 2) +
      24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
  have hint_lhs :
      Integrable (fun ω ↦ ‖α_r • avgResidual e ω -
        avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2) μ :=
    (((memLp_avgResidual he_L2).const_smul α_r).sub
      (memLp_avgLocalUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r
        T)).integrable_norm_pow (by norm_num)
  have hint_E : Integrable (avgResidualEnergy e) μ := integrable_avgResidualEnergy he_L2
  have hint_g : Integrable (fun ω ↦ ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2) μ :=
    (memLp_avgLocalUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r
      T).integrable_norm_pow (by norm_num)
  have hpt : ∀ ω : Ω,
      ‖α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ≤
        2 * α_r ^ 2 * avgResidualEnergy e ω +
        2 * ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 := fun ω ↦ by
    have hyoung := norm_sub_sq_le_two_mul_add_two_mul'
      (α_r • avgResidual e ω) (avgLocalUpdate gradF ξ w e α_r η_r T ω)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hyoung
    have hjensen := norm_avgResidual_sq_le_avgResidualEnergy e ω
    nlinarith [sq_nonneg α_r]
  have hsplit :
      ∫ ω, ‖α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ ≤
        2 * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) +
        2 * (∫ ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ) := by
    calc
      ∫ ω, ‖α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * α_r ^ 2 * avgResidualEnergy e ω +
            2 * ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2) ∂μ :=
          integral_mono hint_lhs ((hint_E.const_mul (2 * α_r ^ 2)).add (hint_g.const_mul 2)) hpt
      _ = 2 * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) +
          2 * (∫ ω, ‖avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ) := by
          rw [integral_add (hint_E.const_mul (2 * α_r ^ 2)) (hint_g.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hg :=
    avgLocalUpdate_second_moment_le hK hT hf hξ hHet hw_meas hw_L2 he_meas he_L2 α_r hη hηLT
  refine hsplit.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hg zero_le_two) _).trans_eq ?_)
  ring

/-- Deterministic round-start specialization of `shifted_avg_update_second_moment_le`. -/
theorem shifted_avg_update_second_moment_const_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    (w_r : E) (e_r : Fin K → E)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, ‖α_r • avgResidual (fun k _ ↦ e_r k) ω -
        avgLocalUpdate gradF ξ (fun _ ↦ w_r) (fun k _ ↦ e_r k) α_r η_r T ω‖ ^ 2 ∂μ ≤
      2 * α_r ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) +
      8 * η_r ^ 2 * (T : ℝ) ^ 2 * (1 + 36 * L ^ 2 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2) *
        ‖globalGrad gradF w_r‖ ^ 2 +
      4 * η_r ^ 2 * (T : ℝ) * σ ^ 2 / (K : ℝ) +
      96 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 * (σ ^ 2 + 14 * (T : ℝ) * ν ^ 2) +
      24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) := by
  have h := shifted_avg_update_second_moment_le hK hT hf hξ hHet
    (w := fun _ ↦ w_r) (e := fun k _ ↦ e_r k)
    stronglyMeasurable_const (memLp_const w_r)
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ memLp_const (e_r k))
    α_r hη hηLT
  simpa [avgResidualEnergy_def, integral_const, probReal_univ] using h

end ShiftedAverageUpdateMoment

/-! ### Residual Recursion under a $\delta$-Contractive Compressor -/

section ResidualRecursion

/-- Gradient forcing term $B_r^{(\nabla)} := 8 \eta_r^2 T^2 \beta^2 \|\nabla f(w_r)\|^2 +
288 L^2 \eta_r^4 T^4 \beta^2 \|\nabla f(w_r)\|^2$ in the one-round residual recursion. -/
noncomputable def residGradForcing (L β η_r : ℝ) (T : ℕ) (gradNormSq : ℝ) : ℝ :=
  8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * gradNormSq +
    288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2 * gradNormSq

/-- Defining equation for `residGradForcing`. -/
theorem residGradForcing_def (L β η_r : ℝ) (T : ℕ) (gradNormSq : ℝ) :
    residGradForcing L β η_r T gradNormSq =
      8 * η_r ^ 2 * (T : ℝ) ^ 2 * β ^ 2 * gradNormSq +
        288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2 * gradNormSq := by rfl

/-- Factored representation of `residGradForcing`:
$B_r^{(\nabla)} = \beta^2 (8 \eta_r T + 288 L^2 \eta_r^3 T^3)(\eta_r T \|\nabla f(w_r)\|^2)$. -/
theorem residGradForcing_eq_mul (L β η_r : ℝ) (T : ℕ) (gradNormSq : ℝ) :
    residGradForcing L β η_r T gradNormSq =
      β ^ 2 * (8 * η_r * (T : ℝ) + 288 * L ^ 2 * η_r ^ 3 * (T : ℝ) ^ 3) *
        (η_r * (T : ℝ) * gradNormSq) := by
  unfold residGradForcing; ring

/-- Nonnegativity of `residGradForcing` whenever `gradNormSq ≥ 0`. -/
theorem residGradForcing_nonneg {L β η_r : ℝ} {T : ℕ} {gradNormSq : ℝ}
    (hg : 0 ≤ gradNormSq) : 0 ≤ residGradForcing L β η_r T gradNormSq := by
  rw [residGradForcing_def]; positivity

/-- Heterogeneity and stochastic-noise forcing term $B_r^{(\nu, \sigma)} := 8 \eta_r^2 T^2 \nu^2 +
4 \eta_r^2 T \sigma^2 + 96 L^2 \eta_r^4 T^3 \sigma^2 + 1344 L^2 \eta_r^4 T^4 \nu^2$ in the
one-round residual recursion. -/
noncomputable def residNoiseForcing (L σ ν η_r : ℝ) (T : ℕ) : ℝ :=
  8 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
    4 * η_r ^ 2 * (T : ℝ) * σ ^ 2 +
    96 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 * σ ^ 2 +
    1344 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * ν ^ 2

/-- Defining equation for `residNoiseForcing`. -/
theorem residNoiseForcing_def (L σ ν η_r : ℝ) (T : ℕ) :
    residNoiseForcing L σ ν η_r T =
      8 * η_r ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
        4 * η_r ^ 2 * (T : ℝ) * σ ^ 2 +
        96 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 * σ ^ 2 +
        1344 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * ν ^ 2 := by rfl

/-- Nonnegativity of `residNoiseForcing`. -/
theorem residNoiseForcing_nonneg (L σ ν η_r : ℝ) (T : ℕ) :
    0 ≤ residNoiseForcing L σ ν η_r T := by
  rw [residNoiseForcing_def]; positivity

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- Client-averaged second-moment bound for the accumulated local updates $g_r^{(k)}$:
$\frac{1}{K}\sum_{k=1}^K \int \|g_r^{(k)}\|^2 \, d\mu \le \frac{1}{2}(B_r^{(\nabla)} +
B_r^{(\nu, \sigma)}) + 12 \alpha_r^2 \eta_r^2 L^2 T^2 \int \bar{E}_r \, d\mu$. -/
theorem avg_localAccUpdate_second_moment_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ ≤
      (1 / 2) * (residGradForcing L β η_r T (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
        residNoiseForcing L σ ν η_r T) +
      12 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) := by
  have hclient : ∀ k : Fin K,
      ∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ ≤
        4 * η_r ^ 2 * (T : ℝ) ^ 2 * (∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ) +
        4 * η_r ^ 2 * L ^ 2 * (T : ℝ) *
          (∑ t ∈ Finset.range T, ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) +
        2 * η_r ^ 2 * (T : ℝ) * σ ^ 2 := fun k ↦ by
    let wt : ℕ → Ω → E := fun t ↦ localIter gradF ξ w e α_r η_r k t
    let ξSum : Ω → E := fun ω ↦ ∑ t ∈ Finset.range T, ξ k t ω
    have hint_lhs : Integrable (fun ω ↦ ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2) μ :=
      (memLp_localAccUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T
        k).integrable_norm_pow (by norm_num)
    have hint_gw : Integrable (fun ω ↦ ‖gradF k (w ω)‖ ^ 2) μ :=
      (memLp_comp_hasLipschitzGrad' (ℱ.le 0) (hf k) hw_meas hw_L2).integrable_norm_pow
        (by norm_num)
    have hint_drift : ∀ t : ℕ, Integrable (fun ω ↦ ‖wt t ω - w ω‖ ^ 2) μ := fun t ↦
      ((memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t).sub
        hw_L2).integrable_norm_pow (by norm_num)
    have hint_drift_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖wt t ω - w ω‖ ^ 2) μ :=
      integrable_finset_sum_real' (Finset.range T) fun t _ ↦ hint_drift t
    have hint_ξ : Integrable (fun ω ↦ ‖ξSum ω‖ ^ 2) μ := by
      have hξ_L2 : MemLp ξSum 2 μ := by
        simpa [ξSum] using memLp_finsetSum (Finset.range T) fun t _ ↦ hξ.memLp k t
      exact hξ_L2.integrable_norm_pow (by norm_num)
    have hpt : ∀ ω : Ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ≤
        (4 * η_r ^ 2 * (T : ℝ) ^ 2 * ‖gradF k (w ω)‖ ^ 2 +
          4 * η_r ^ 2 * L ^ 2 * (T : ℝ) * (∑ t ∈ Finset.range T, ‖wt t ω - w ω‖ ^ 2)) +
        2 * η_r ^ 2 * ‖ξSum ω‖ ^ 2 := fun ω ↦ by
      have hacc : localAccUpdate gradF ξ w e α_r η_r T k ω =
          η_r • ((∑ t ∈ Finset.range T, gradF k (wt t ω)) + ξSum ω) := by
        rw [localAccUpdate_eq_sum, Finset.sum_add_distrib]
      have h1 : ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ≤
          2 * η_r ^ 2 * ‖∑ t ∈ Finset.range T, gradF k (wt t ω)‖ ^ 2 +
          2 * η_r ^ 2 * ‖ξSum ω‖ ^ 2 := by
        rw [hacc, norm_smul, Real.norm_of_nonneg hη, mul_pow]
        have hyoung := norm_add_sq_le_two_mul_add_two_mul'
          (∑ t ∈ Finset.range T, gradF k (wt t ω)) (ξSum ω)
        nlinarith [sq_nonneg η_r]
      have hdecomp : (∑ t ∈ Finset.range T, gradF k (wt t ω)) =
          ((T : ℝ) • gradF k (w ω)) + ∑ t ∈ Finset.range T, (gradF k (wt t ω) - gradF k (w ω)) := by
        have hconst : ((T : ℝ) • gradF k (w ω)) = ∑ _t ∈ Finset.range T, gradF k (w ω) := by
          rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hconst, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦
          (add_sub_cancel (gradF k (w ω)) (gradF k (wt t ω))).symm
      have h2 : ‖∑ t ∈ Finset.range T, gradF k (wt t ω)‖ ^ 2 ≤
          2 * (T : ℝ) ^ 2 * ‖gradF k (w ω)‖ ^ 2 +
          2 * ‖∑ t ∈ Finset.range T, (gradF k (wt t ω) - gradF k (w ω))‖ ^ 2 := by
        rw [hdecomp]
        have hyoung := norm_add_sq_le_two_mul_add_two_mul'
          ((T : ℝ) • gradF k (w ω)) (∑ t ∈ Finset.range T, (gradF k (wt t ω) - gradF k (w ω)))
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg T), mul_pow] at hyoung
        linarith
      have h3 : ‖∑ t ∈ Finset.range T, (gradF k (wt t ω) - gradF k (w ω))‖ ^ 2 ≤
          L ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T, ‖wt t ω - w ω‖ ^ 2 := by
        have hcs := norm_finset_sum_range_sq_le' T fun t ↦ gradF k (wt t ω) - gradF k (w ω)
        have hsum_lip : ∑ t ∈ Finset.range T, ‖gradF k (wt t ω) - gradF k (w ω)‖ ^ 2 ≤
            L ^ 2 * ∑ t ∈ Finset.range T, ‖wt t ω - w ω‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hlip := (hf k).lipschitz (wt t ω) (w ω)
          have hL0 : 0 ≤ L * ‖wt t ω - w ω‖ := mul_nonneg (hf k).nonneg (norm_nonneg _)
          nlinarith [norm_nonneg (gradF k (wt t ω) - gradF k (w ω))]
        have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
        nlinarith
      nlinarith [sq_nonneg η_r]
    have hint_a := hint_gw.const_mul (4 * η_r ^ 2 * (T : ℝ) ^ 2)
    have hint_b := hint_drift_sum.const_mul (4 * η_r ^ 2 * L ^ 2 * (T : ℝ))
    have hint_c := hint_ξ.const_mul (2 * η_r ^ 2)
    have hint_ab : Integrable (fun ω ↦
        4 * η_r ^ 2 * (T : ℝ) ^ 2 * ‖gradF k (w ω)‖ ^ 2 +
        4 * η_r ^ 2 * L ^ 2 * (T : ℝ) * (∑ t ∈ Finset.range T, ‖wt t ω - w ω‖ ^ 2)) μ :=
      hint_a.add hint_b
    have hξ_int := hξ.integral_norm_sum_sq_le k T
    calc
      ∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((4 * η_r ^ 2 * (T : ℝ) ^ 2 * ‖gradF k (w ω)‖ ^ 2 +
            4 * η_r ^ 2 * L ^ 2 * (T : ℝ) * (∑ t ∈ Finset.range T, ‖wt t ω - w ω‖ ^ 2)) +
          2 * η_r ^ 2 * ‖ξSum ω‖ ^ 2) ∂μ :=
          integral_mono hint_lhs (hint_ab.add hint_c) hpt
      _ = 4 * η_r ^ 2 * (T : ℝ) ^ 2 * (∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ) +
          4 * η_r ^ 2 * L ^ 2 * (T : ℝ) *
            (∑ t ∈ Finset.range T, ∫ ω, ‖wt t ω - w ω‖ ^ 2 ∂μ) +
          2 * η_r ^ 2 * (∫ ω, ‖ξSum ω‖ ^ 2 ∂μ) := by
          rw [integral_add hint_ab hint_c, integral_add hint_a hint_b,
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_finset_sum_real' (Finset.range T) fun t _ ↦ hint_drift t]
      _ ≤ 4 * η_r ^ 2 * (T : ℝ) ^ 2 * (∫ ω, ‖gradF k (w ω)‖ ^ 2 ∂μ) +
          4 * η_r ^ 2 * L ^ 2 * (T : ℝ) *
            (∑ t ∈ Finset.range T, ∫ ω, ‖wt t ω - w ω‖ ^ 2 ∂μ) +
          2 * η_r ^ 2 * (T : ℝ) * σ ^ 2 := by
          nlinarith [sq_nonneg η_r]
  have havg_step := avg_fin_linear_le' hK hclient
  have hhet_int := avg_integral_norm_gradF_sq_le' (ℱ.le 0) hf hHet hw_meas hw_L2
  have hdrift := sum_local_model_drift_le hK hT hf hξ hHet hw_meas hw_L2 he_meas he_L2 α_r hη hηLT
  have h1 := mul_le_mul_of_nonneg_left hhet_int (by positivity : 0 ≤ 4 * η_r ^ 2 * (T : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ 4 * η_r ^ 2 * L ^ 2 * (T : ℝ))
  rw [residGradForcing_def, residNoiseForcing_def]
  linarith

/-- Client-averaged second-moment bound for the pre-compression updates $u_{r+1}^{(k)} =
(1 - \alpha_r)e_r^{(k)} + g_r^{(k)}$:
$\frac{1}{K}\sum_{k=1}^K \int \|u_{r+1}^{(k)}\|^2 \, d\mu \le (2(1 - \alpha_r)^2 + 24 \alpha_r^2
\eta_r^2 L^2 T^2) \int \bar{E}_r \, d\mu + B_r^{(\nabla)} + B_r^{(\nu, \sigma)}$. -/
theorem avg_preCompUpdate_second_moment_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ ≤
      (2 * (1 - α_r) ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      residGradForcing L β η_r T (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      residNoiseForcing L σ ν η_r T := by
  have hclient : ∀ k : Fin K,
      ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ ≤
        2 * (1 - α_r) ^ 2 * (∫ ω, ‖e k ω‖ ^ 2 ∂μ) +
        2 * (∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ) := fun k ↦ by
    have hint_lhs : Integrable (fun ω ↦ ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2) μ :=
      (memLp_preCompUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T
        k).integrable_norm_pow (by norm_num)
    have hint_e : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ := (he_L2 k).integrable_norm_pow (by norm_num)
    have hint_g : Integrable (fun ω ↦ ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2) μ :=
      (memLp_localAccUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T
        k).integrable_norm_pow (by norm_num)
    have hpt : ∀ ω : Ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ≤
        2 * (1 - α_r) ^ 2 * ‖e k ω‖ ^ 2 +
        2 * ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 := fun ω ↦ by
      rw [preCompUpdate_def]
      have hyoung := norm_add_sq_le_two_mul_add_two_mul'
        ((1 - α_r) • e k ω) (localAccUpdate gradF ξ w e α_r η_r T k ω)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hyoung
      linarith
    calc
      ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * (1 - α_r) ^ 2 * ‖e k ω‖ ^ 2 +
            2 * ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2) ∂μ :=
          integral_mono hint_lhs
            ((hint_e.const_mul (2 * (1 - α_r) ^ 2)).add (hint_g.const_mul 2)) hpt
      _ = 2 * (1 - α_r) ^ 2 * (∫ ω, ‖e k ω‖ ^ 2 ∂μ) +
          2 * (∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ) := by
          rw [integral_add (hint_e.const_mul (2 * (1 - α_r) ^ 2)) (hint_g.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hsplit :
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ ≤
        2 * (1 - α_r) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) +
        2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ) := by
    calc
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
            (2 * (1 - α_r) ^ 2 * (∫ ω, ‖e k ω‖ ^ 2 ∂μ) +
              2 * (∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ)) := by
          gcongr with k; exact hclient k
      _ = 2 * (1 - α_r) ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ) +
          2 * ((K : ℝ)⁻¹ * ∑ k : Fin K,
            ∫ ω, ‖localAccUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ) := by
          rw [integral_avgResidualEnergy_eq he_L2, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have hg := avg_localAccUpdate_second_moment_le hK hT hf hξ hHet
    hw_meas hw_L2 he_meas he_L2 α_r hη hηLT
  refine hsplit.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hg zero_le_two) _).trans_eq ?_)
  ring

/-- **One-round residual energy recursion under a $\delta$-contractive compressor**:
for $\delta \ge 1$ and $0 \le \eta_r \le \frac{1}{8LT}$, the expected average residual energy at
round $r + 1$ satisfies
$\int \bar{E}_{r+1} \, d\mu \le \rho_r(\delta, \alpha_r, \eta_r L T) \int \bar{E}_r \, d\mu +
(1 - 1/\delta)\left(B_r^{(\nabla)} + B_r^{(\nu, \sigma)}\right)$. -/
theorem residual_energy_recursion_le [CompleteSpace E] {m₁ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν δ : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {C : Fin K → Ω → E → E}
    (hK : 0 < K) (hT : 1 ≤ T) (hδ : 1 ≤ δ)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m₁ μ (C k))
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, avgResidualEnergy (nextResidual gradF ξ w e α_r η_r T C) ω ∂μ ≤
      rhoFactor δ α_r (η_r * L * (T : ℝ)) * (∫ ω, avgResidualEnergy e ω ∂μ) +
      (1 - 1 / δ) *
        (residGradForcing L β η_r T (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
          residNoiseForcing L σ ν η_r T) := by
  have hδpos : 0 < δ := zero_lt_one.trans_le hδ
  have h1δ_nonneg : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one hδpos).mpr hδ)
  have hnext_L2 : ∀ k : Fin K, MemLp (nextResidual gradF ξ w e α_r η_r T C k) 2 μ :=
    fun k ↦ memLp_nextResidual hf hξ hC hw_meas hw_L2 he_meas he_L2 α_r η_r k
  rw [integral_avgResidualEnergy_eq hnext_L2]
  have hcomp_k : ∀ k : Fin K,
      ∫ ω, ‖nextResidual gradF ξ w e α_r η_r T C k ω‖ ^ 2 ∂μ ≤
        (1 - 1 / δ) * ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ := fun k ↦ by
    have hu_meas := stronglyMeasurable_preCompUpdate hf hξ hw_meas he_meas α_r η_r T k
    have hu_L2 := memLp_preCompUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k
    have hCk := (hC k).integral_norm_sub_sq_le (ℱ.le T) hu_meas hu_L2
    have hrev : (fun ω ↦ ‖nextResidual gradF ξ w e α_r η_r T C k ω‖ ^ 2) =
        fun ω ↦ ‖C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω) -
          preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 := by
      ext ω; rw [nextResidual_def, norm_sub_rev]
    rw [hrev]
    exact hCk
  have havg_comp :
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖nextResidual gradF ξ w e α_r η_r T C k ω‖ ^ 2 ∂μ ≤
        (1 - 1 / δ) *
          ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ) := by
    calc
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖nextResidual gradF ξ w e α_r η_r T C k ω‖ ^ 2 ∂μ
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
            (1 - 1 / δ) * ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ := by
          gcongr with k; exact hcomp_k k
      _ = (1 - 1 / δ) *
            ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖preCompUpdate gradF ξ w e α_r η_r T k ω‖ ^ 2 ∂μ) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (K : ℝ)⁻¹, mul_assoc]
  have hpre := avg_preCompUpdate_second_moment_le hK hT hf hξ hHet
    hw_meas hw_L2 he_meas he_L2 α_r hη hηLT
  have hmul := mul_le_mul_of_nonneg_left hpre h1δ_nonneg
  refine havg_comp.trans (hmul.trans_eq ?_)
  rw [rhoFactor_def]
  ring

/-- Deterministic round-start specialization of `residual_energy_recursion_le`. -/
theorem residual_energy_recursion_const_le [CompleteSpace E] {m₁ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν δ : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {C : Fin K → Ω → E → E}
    (hK : 0 < K) (hT : 1 ≤ T) (hδ : 1 ≤ δ)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m₁ μ (C k))
    (w_r : E) (e_r : Fin K → E)
    (α_r : ℝ) {η_r : ℝ} (hη : 0 ≤ η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8) :
    ∫ ω, avgResidualEnergy
        (nextResidual gradF ξ (fun _ ↦ w_r) (fun k _ ↦ e_r k) α_r η_r T C) ω ∂μ ≤
      rhoFactor δ α_r (η_r * L * (T : ℝ)) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) +
      (1 - 1 / δ) *
        (residGradForcing L β η_r T (‖globalGrad gradF w_r‖ ^ 2) +
          residNoiseForcing L σ ν η_r T) := by
  have h := residual_energy_recursion_le hK hT hδ hf hξ hHet hC
    (w := fun _ ↦ w_r) (e := fun k _ ↦ e_r k)
    stronglyMeasurable_const (memLp_const w_r)
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ memLp_const (e_r k))
    α_r hη hηLT
  simpa [avgResidualEnergy_def, integral_const, probReal_univ] using h

end ResidualRecursion

end Papers.arxiv_2601_20738
end
