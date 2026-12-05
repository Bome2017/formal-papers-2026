module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19648.Assumptions

/-!
# Standard Martingale-Difference Stochastic Approximation (Theorem 1)

Adaptedness, deterministic contraction, one-step mean-square recursion, finite-time
`O(1 / (k + K₀))` mean-square error bounds for Robbins–Monro stochastic approximation under
martingale-difference noise with bounded conditional second moments, and
formalized Case 1 errata counterexamples under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_19648.stronglyMeasurable_saIter_of_adapted`,
  `Papers.arxiv_2603_19648.stronglyMeasurable_saIter`,
  `Papers.arxiv_2603_19648.stronglyAdapted_saIter`: strong `ℱ k`-measurability and adaptedness
  propagation for `saIter`.
* `Papers.arxiv_2603_19648.norm_sub_step_sq_le`: deterministic one-step contraction
  `‖x - xStar - b • F x‖ ^ 2 ≤ (1 - μ * b) * ‖x - xStar‖ ^ 2`.
* `Papers.arxiv_2603_19648.integral_norm_saIter_succ_sub_sq_le_of_step_le`,
  `Papers.arxiv_2603_19648.integral_norm_saIter_succ_sub_sq_le`: one-step mean-square recursion
  under `IsBoundedSecondMomentMDS`.
* `Papers.arxiv_2603_19648.sa_standard_mse_bound`,
  `Papers.arxiv_2603_19648.sa_standard_converges`,
  `Papers.arxiv_2603_19648.sa_standard_mse_bound_existsUnique`,
  `Papers.arxiv_2603_19648.sa_standard_converges_existsUnique`: explicit Appendix B bound and
  sequential quantifier formulations of Theorem 1.
* `Papers.arxiv_2603_19648.lemma_aux1_missing_pos_false`,
  `Papers.arxiv_2603_19648.thm_standard_uniform_quantifier_false`,
  `Papers.arxiv_2603_19648.thm_standard_uniform_quantifier_false_euclidean`: counterexamples for
  the missing `a > 0` hypothesis in `\label{lemma:aux1}` and the uniform constant quantifier order
  in `\label{thm:standard}`.

## Source correspondence

* `\label{thm:standard}` (`main.tex:162-165`, `arXiv:2603.19648v1`):
  `sa_standard_mse_bound`, `sa_standard_converges`, `sa_standard_mse_bound_existsUnique`,
  `sa_standard_converges_existsUnique`.
* Appendix B.1 (`main.tex:693-744`, `arXiv:2603.19648v1`):
  `norm_sub_step_sq_le`, `integral_norm_saIter_succ_sub_sq_le`, `sa_standard_mse_bound`.

## Formalization Notes

* `\label{lemma:aux1}` (`main.tex:789-792`, `arXiv:2603.19648v1`) omits `a > 0` in the statement
  (`lemma_aux1_missing_pos_false`).
* `\label{thm:standard}` (`main.tex:162-165`, `arXiv:2603.19648v1`) phrases `∃ C₁, C₂, C₃` before
  `∀ β > C₁, K₀ ≥ C₂`, whereas Appendix B (`main.tex:742-744`) constructs `C₂` depending on `β`
  and `C₃` depending on `(β, K₀)` (`thm_standard_uniform_quantifier_false`).
-/

public section

namespace Papers.arxiv_2603_19648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

/-! ### Adaptedness and Deterministic One-Step Contraction -/

section Helpers

/-- If `F` is continuous and each noise variable `η k` is strongly `ℱ (k + 1)`-measurable, then
for every `k : ℕ` the `k`-th stochastic approximation iterate is strongly `ℱ k`-measurable. -/
theorem stronglyMeasurable_saIter_of_adapted {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {ℱ : Filtration ℕ mΩ}
    {F : H → H} (hF : Continuous F) (β K₀ : ℝ) {η : ℕ → Ω → H}
    (hη : ∀ k, StronglyMeasurable[ℱ (k + 1)] (η k)) (x₀ : H) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ saIter F β K₀ (fun j ↦ η j ω) x₀ k) := by
  induction k with
  | zero => simpa only [saIter_zero] using stronglyMeasurable_const
  | succ k ih =>
    simp only [saIter_succ]
    have hk : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ saIter F β K₀ (fun j ↦ η j ω) x₀ k) :=
      ih.mono (ℱ.mono (Nat.le_succ k))
    exact hk.sub (((hF.comp_stronglyMeasurable hk).add (hη k)).const_smul _)

/-- Strong `ℱ k`-measurability of `saIter` for any filtration `ℱ` (including `noiseFiltration`
when `η` satisfies `IsBoundedSecondMomentMDS η ℱ P σ`) under continuous `F`. -/
theorem stronglyMeasurable_saIter {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {F : H → H} (hF : Continuous F) (β K₀ : ℝ)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ) (x₀ : H) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ saIter F β K₀ (fun j ↦ η j ω) x₀ k) :=
  stronglyMeasurable_saIter_of_adapted hF β K₀
    (isBoundedSecondMomentMDS_iff.mp hη).1.stronglyMeasurable_succ x₀ k

/-- Strong adaptedness of `saIter` to any filtration `ℱ` under `IsBoundedSecondMomentMDS` and
continuous drift `F`. -/
theorem stronglyAdapted_saIter {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {F : H → H} (hF : Continuous F) (β K₀ : ℝ)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ) (x₀ : H) :
    StronglyAdapted ℱ (fun k ω ↦ saIter F β K₀ (fun j ↦ η j ω) x₀ k) :=
  fun k ↦ stronglyMeasurable_saIter hF β K₀ hη x₀ k

/-- Deterministic one-step contraction inequality: if `F` is `μ`-strongly monotone and
`L`-Lipschitz with `F xStar = 0`, `0 ≤ b`, and `L ^ 2 * b ≤ μ`, then
`‖x - xStar - b • F x‖ ^ 2 ≤ (1 - μ * b) * ‖x - xStar‖ ^ 2`. -/
theorem norm_sub_step_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {xStar : H} (hroot : F xStar = 0) {b : ℝ} (hb_nn : 0 ≤ b) (hb_L : L ^ 2 * b ≤ μ)
    (x : H) :
    ‖x - xStar - b • F x‖ ^ 2 ≤ (1 - μ * b) * ‖x - xStar‖ ^ 2 := by
  have hlip : ‖F x‖ ≤ L * ‖x - xStar‖ := by
    simpa only [hroot, sub_zero] using hF.lipschitz x xStar
  have hlip_sq : ‖F x‖ ^ 2 ≤ L ^ 2 * ‖x - xStar‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hmono : μ * ‖x - xStar‖ ^ 2 ≤ ⟪x - xStar, F x⟫_ℝ := by
    simpa only [hroot, sub_zero, real_inner_comm] using hF.strongMono x xStar
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_nn, mul_pow,
    real_inner_smul_right]
  have h1 : 2 * b * (μ * ‖x - xStar‖ ^ 2) ≤ 2 * b * ⟪x - xStar, F x⟫_ℝ :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  have h2 : b ^ 2 * ‖F x‖ ^ 2 ≤ b ^ 2 * (L ^ 2 * ‖x - xStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg b)
  have hb2 : L ^ 2 * b ^ 2 ≤ μ * b := by
    have := mul_le_mul_of_nonneg_right hb_L hb_nn
    linarith
  have hb2_norm : b ^ 2 * L ^ 2 * ‖x - xStar‖ ^ 2 ≤ μ * b * ‖x - xStar‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖x - xStar‖)
    linarith
  linarith

private lemma linear_rec_le_prod_sum {u c d : ℕ → ℝ} (hc : ∀ k, 0 ≤ 1 - c k)
    (hrec : ∀ k, u (k + 1) ≤ (1 - c k) * u k + d k) (k : ℕ) :
    u k ≤ u 0 * ∏ i ∈ Finset.range k, (1 - c i) +
      ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hrec k
    have hmul : (1 - c k) * u k ≤ (1 - c k) * (u 0 * ∏ i ∈ Finset.range k, (1 - c i) +
        ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j)) :=
      mul_le_mul_of_nonneg_left ih (hc k)
    have hprod : (1 - c k) * (u 0 * ∏ i ∈ Finset.range k, (1 - c i)) =
        u 0 * ∏ i ∈ Finset.range (k + 1), (1 - c i) := by
      rw [Finset.prod_range_succ]; ring
    have hsum : (1 - c k) *
          ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j) + d k =
        ∑ i ∈ Finset.range (k + 1), d i * ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - c j) := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < k := Finset.mem_range.mp hi
      rw [Finset.prod_Ico_succ_top (by omega)]
      ring
    linarith

end Helpers

/-! ### One-Step Mean-Square Recursion and Theorem 1 -/

section StandardSA

/-- One-step mean-square error recursion for stochastic approximation under bounded second-moment
martingale-difference noise, assuming `0 ≤ β`, `0 < K₀`, and `L ^ 2 * β_k ≤ μ`. -/
theorem integral_norm_saIter_succ_sub_sq_le_of_step_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ)
    {x₀ xStar : H} (hroot : F xStar = 0) {β K₀ : ℝ} (hβ : 0 ≤ β) (hK₀ : 0 < K₀)
    {k : ℕ} (hstep : L ^ 2 * saStepSize β K₀ k ≤ μ) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ (k + 1) - xStar‖ ^ 2 ∂P ≤
      (1 - μ * saStepSize β K₀ k) *
        ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P +
      saStepSize β K₀ k ^ 2 * σ ^ 2 := by
  have ⟨hη_mds, hη_L2, _⟩ := isBoundedSecondMomentMDS_iff.mp hη
  let b : ℝ := saStepSize β K₀ k
  have hb_nn : 0 ≤ b := saStepSize_nonneg hβ hK₀ k
  let x : Ω → H := fun ω ↦ saIter F β K₀ (fun j ↦ η j ω) x₀ k
  let X : Ω → H := fun ω ↦ x ω - xStar - b • F (x ω)
  have hx_meas : StronglyMeasurable[ℱ k] x :=
    stronglyMeasurable_saIter hF.continuous β K₀ hη x₀ k
  have hFx_meas : StronglyMeasurable[ℱ k] (fun ω ↦ F (x ω)) :=
    hF.continuous.comp_stronglyMeasurable hx_meas
  have hΔ_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x ω - xStar) :=
    hx_meas.sub stronglyMeasurable_const
  have hX_meas : StronglyMeasurable[ℱ k] X :=
    hΔ_meas.sub (hFx_meas.const_smul b)
  have hΔ_L2 : MemLp (fun ω ↦ x ω - xStar) 2 P :=
    memLp_two_saIter_sub hF β K₀ hη_L2 x₀ hroot k
  have hΔ_sq_int : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hΔ_L2.aestronglyMeasurable).mp hΔ_L2
  have hFx_aems : AEStronglyMeasurable (fun ω ↦ F (x ω)) P :=
    (hFx_meas.mono (ℱ.le k)).aestronglyMeasurable
  have hFx_sq_int : Integrable (fun ω ↦ ‖F (x ω)‖ ^ 2) P := by
    refine (hΔ_sq_int.const_mul (L ^ 2)).mono' (hFx_aems.norm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hlip : ‖F (x ω)‖ ≤ L * ‖x ω - xStar‖ := by
      simpa only [hroot, sub_zero] using hF.lipschitz (x ω) xStar
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hFx_L2 : MemLp (fun ω ↦ F (x ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hFx_aems).mpr hFx_sq_int
  have hX_L2 : MemLp X 2 P := hΔ_L2.sub (hFx_L2.const_smul b)
  have hX_sq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX_L2.aestronglyMeasurable).mp hX_L2
  have hη_sq_int : Integrable (fun ω ↦ ‖η k ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hη_L2 k).aestronglyMeasurable).mp (hη_L2 k)
  have hcross_int : Integrable (fun ω ↦ 2 * b * ⟪X ω, η k ω⟫_ℝ) P :=
    (hη_mds.integrable_inner_left hX_L2 (hη_L2 k)).const_mul (2 * b)
  have hcross_zero : ∫ ω, ⟪X ω, η k ω⟫_ℝ ∂P = 0 :=
    hη_mds.integral_inner_left_eq_zero hX_meas hX_L2 (hη_L2 k)
  have hpt : ∀ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ (k + 1) - xStar‖ ^ 2 =
      (‖X ω‖ ^ 2 - 2 * b * ⟪X ω, η k ω⟫_ℝ) + b ^ 2 * ‖η k ω‖ ^ 2 := fun ω ↦ by
    have hstep_eq : saIter F β K₀ (fun j ↦ η j ω) x₀ (k + 1) - xStar = X ω - b • η k ω := by
      dsimp only [X, x, b]
      rw [saIter_succ, smul_add]
      abel
    rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_nn, mul_pow,
      real_inner_smul_right]
    ring
  have hint_eq : ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ (k + 1) - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖X ω‖ ^ 2 ∂P + b ^ 2 * ∫ ω, ‖η k ω‖ ^ 2 ∂P := by
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ ‖X ω‖ ^ 2 - 2 * b * ⟪X ω, η k ω⟫_ℝ)
        (hX_sq_int.sub hcross_int) (hη_sq_int.const_mul (b ^ 2)),
      integral_sub (f := fun ω ↦ ‖X ω‖ ^ 2) hX_sq_int hcross_int,
      integral_const_mul, hcross_zero, mul_zero, sub_zero, integral_const_mul]
  have hX_int_le : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ (1 - μ * b) * ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P := by
    refine (integral_mono hX_sq_int (hΔ_sq_int.const_mul (1 - μ * b)) fun ω ↦ ?_).trans_eq
      (integral_const_mul _ _)
    exact norm_sub_step_sq_le hF hroot hb_nn hstep (x ω)
  have hnoise_le : b ^ 2 * ∫ ω, ‖η k ω‖ ^ 2 ∂P ≤ b ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left (hη.integral_norm_sq_le k) (sq_nonneg b)
  change ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ (k + 1) - xStar‖ ^ 2 ∂P ≤
    (1 - μ * b) * ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P + b ^ 2 * σ ^ 2
  linarith

/-- One-step mean-square error recursion for stochastic approximation under `constC1 μ ≤ β` and
`constC2 β μ L ≤ K₀`. -/
theorem integral_norm_saIter_succ_sub_sq_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ)
    {x₀ xStar : H} (hroot : F xStar = 0) {β K₀ : ℝ}
    (hβ : constC1 μ ≤ β) (hK₀ : constC2 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ (k + 1) - xStar‖ ^ 2 ∂P ≤
      (1 - μ * saStepSize β K₀ k) *
        ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P +
      saStepSize β K₀ k ^ 2 * σ ^ 2 := by
  have hβ_pos : 0 < β := (beta_pos_of_constC1 hF.mu_pos hβ).1
  obtain ⟨hK₀_pos, hL_step, _⟩ := step_bounds_of_constC2 hβ_pos hF.mu_pos hF.L_pos hK₀ k
  exact integral_norm_saIter_succ_sub_sq_le_of_step_le hF hη hroot hβ_pos.le hK₀_pos hL_step

/-- Explicit finite-time mean-square error bound for stochastic approximation under a `μ`-strongly
monotone `L`-Lipschitz operator and bounded second-moment martingale-difference noise: for
`β ≥ constC1 μ` and `K₀ ≥ constC2 β μ L`,
`𝔼[‖x_k - x^*‖^2] ≤ constC3 x₀ xStar β K₀ μ σ / (k + K₀)` for all `k : ℕ`. -/
theorem sa_standard_mse_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ)
    {x₀ xStar : H} (hroot : F xStar = 0) {β K₀ : ℝ}
    (hβ : constC1 μ ≤ β) (hK₀ : constC2 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      constC3 x₀ xStar β K₀ μ σ / ((k : ℝ) + K₀) := by
  obtain ⟨hβ_pos, hβ_gt⟩ := beta_pos_of_constC1 hF.mu_pos hβ
  have hbounds := step_bounds_of_constC2 hβ_pos hF.mu_pos hF.L_pos hK₀
  have hK₀_pos : 0 < K₀ := (hbounds 0).1
  have hμ_step_le : ∀ i : ℕ, μ * (β / ((i : ℝ) + K₀)) ≤ 1 := fun i ↦ by
    simpa only [saStepSize_apply] using (hbounds i).2.2
  let e : ℕ → ℝ := fun n ↦ ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ n - xStar‖ ^ 2 ∂P
  have hunroll := linear_rec_le_prod_sum
    (u := e)
    (c := fun i ↦ μ * saStepSize β K₀ i)
    (d := fun i ↦ saStepSize β K₀ i ^ 2 * σ ^ 2)
    (fun i ↦ sub_nonneg.mpr (hbounds i).2.2)
    (fun i ↦ integral_norm_saIter_succ_sub_sq_le hF hη hroot hβ hK₀ i)
    k
  have he0 : e 0 = ‖x₀ - xStar‖ ^ 2 := by
    simp [e, saIter_zero]
  have hprod_le : ∏ i ∈ Finset.range k, (1 - μ * saStepSize β K₀ i) ≤ K₀ / ((k : ℝ) + K₀) := by
    simpa only [saStepSize_apply] using aux_prod_le hF.mu_pos hK₀_pos hβ_gt hμ_step_le k
  have hsum_le :
      ∑ i ∈ Finset.range k, (saStepSize β K₀ i ^ 2 * σ ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - μ * saStepSize β K₀ j) ≤
        (2 * β * σ ^ 2 / μ) / ((k : ℝ) + K₀) := by
    have haux := aux_sum_prod_le hβ_pos hK₀_pos (sq_pos_of_pos hβ_pos) one_lt_two hF.mu_pos
      (by simpa only [constC1_def, sub_self, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using hβ)
      hμ_step_le k
    have hmul_aux := mul_le_mul_of_nonneg_left haux (sq_nonneg σ)
    have hlhs :
        σ ^ 2 * ∑ i ∈ Finset.range k,
            (β ^ 2 / ((i : ℝ) + K₀) ^ (2 : ℝ)) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (β / ((j : ℝ) + K₀)) * μ) =
          ∑ i ∈ Finset.range k, (saStepSize β K₀ i ^ 2 * σ ^ 2) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - μ * saStepSize β K₀ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod_eq :
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (β / ((j : ℝ) + K₀)) * μ) =
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - μ * saStepSize β K₀ j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [saStepSize_apply, mul_comm]
      rw [hprod_eq, saStepSize_apply, Real.rpow_two, div_pow]
      ring
    have hk_pos : 0 < (k : ℝ) + K₀ := by positivity
    have hrhs :
        σ ^ 2 * ((2 / μ) * ((β ^ 2 / ((k : ℝ) + K₀) ^ (2 : ℝ)) / (β / ((k : ℝ) + K₀)))) =
          (2 * β * σ ^ 2 / μ) / ((k : ℝ) + K₀) := by
      rw [Real.rpow_two]
      field_simp [hF.mu_pos.ne', hβ_pos.ne', hk_pos.ne']
    linarith
  have hterm1 : e 0 * ∏ i ∈ Finset.range k, (1 - μ * saStepSize β K₀ i) ≤
      (K₀ * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + K₀) := by
    rw [he0]
    have hmul := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg ‖x₀ - xStar‖)
    linarith [show ‖x₀ - xStar‖ ^ 2 * (K₀ / ((k : ℝ) + K₀)) =
      (K₀ * ‖x₀ - xStar‖ ^ 2) / ((k : ℝ) + K₀) by ring]
  change e k ≤ constC3 x₀ xStar β K₀ μ σ / ((k : ℝ) + K₀)
  rw [constC3_def, add_div]
  linarith

/-- Sequential quantifier finite-time mean-square error bound for stochastic approximation under a
`μ`-strongly monotone `L`-Lipschitz operator and bounded second-moment martingale-difference
noise: there exists `C₁` such that for every `β > C₁`, there exists `C₂` such that for every
`K₀ ≥ C₂`, there exists `C₃` such that `𝔼[‖x_k - x^*‖^2] ≤ C₃ / (k + K₀)` for all `k : ℕ`. -/
theorem sa_standard_converges {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) :
    ∃ C₁ : ℝ, ∀ β : ℝ, C₁ < β → ∃ C₂ : ℝ, ∀ K₀ : ℝ, C₂ ≤ K₀ → ∃ C₃ : ℝ, ∀ k : ℕ,
      ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤ C₃ / ((k : ℝ) + K₀) :=
  ⟨constC1 μ, fun β hβ ↦ ⟨constC2 β μ L, fun K₀ hK₀ ↦
    ⟨constC3 x₀ xStar β K₀ μ σ, fun k ↦ sa_standard_mse_bound hF hη hroot hβ.le hK₀ k⟩⟩⟩

/-- Unique-root explicit-constant mean-square error bound on any nontrivial Hilbert space:
`F` admits a unique root `xStar`, and for `β ≥ constC1 μ` and `K₀ ≥ constC2 β μ L` the mean-square
error satisfies `𝔼[‖x_k - x^*‖^2] ≤ constC3 x₀ xStar β K₀ μ σ / (k + K₀)` for all `k : ℕ`. -/
theorem sa_standard_mse_bound_existsUnique {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ) (x₀ : H) :
    ∃! xStar : H, F xStar = 0 ∧
      ∀ {β K₀ : ℝ}, constC1 μ ≤ β → constC2 β μ L ≤ K₀ → ∀ k : ℕ,
        ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
          constC3 x₀ xStar β K₀ μ σ / ((k : ℝ) + K₀) := by
  obtain ⟨xStar, hroot, huniq⟩ := existsUnique_zero_of_isStronglyMonotoneLipschitz hF
  exact ⟨xStar, ⟨hroot, fun hβ hK₀ k ↦ sa_standard_mse_bound hF hη hroot hβ hK₀ k⟩,
    fun y ⟨hy, _⟩ ↦ huniq y hy⟩

/-- Unique-root sequential quantifier mean-square error bound on any nontrivial Hilbert space:
`F` admits a unique root `xStar`, and the sequential `O(1 / (k + K₀))` mean-square error bound
holds around `xStar`. -/
theorem sa_standard_converges_existsUnique {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ) (x₀ : H) :
    ∃! xStar : H, F xStar = 0 ∧
      (∃ C₁ : ℝ, ∀ β : ℝ, C₁ < β → ∃ C₂ : ℝ, ∀ K₀ : ℝ, C₂ ≤ K₀ → ∃ C₃ : ℝ, ∀ k : ℕ,
        ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤ C₃ / ((k : ℝ) + K₀)) := by
  obtain ⟨xStar, hroot, huniq⟩ := existsUnique_zero_of_isStronglyMonotoneLipschitz hF
  exact ⟨xStar, ⟨hroot, sa_standard_converges hF hη x₀ hroot⟩, fun y ⟨hy, _⟩ ↦ huniq y hy⟩

end StandardSA

/-! ### Case 1 Errata Counterexamples -/

section Counterexamples

/-- Counterexample showing that without `0 < a`, the hypotheses `0 < phi`, `0 < K₀`,
`1 / a < phi`, and `∀ i, a * (phi / (i + K₀)) ≤ 1` are satisfied at `a = -1`, `phi = 1`,
`K₀ = 1`, yet at `k = 1` the product `∏ i ∈ Finset.range k, (1 - a * (phi / (i + K₀)))` equals
`2 > 1 / 2 = K₀ / (k + K₀)`. -/
theorem lemma_aux1_missing_pos_false :
    ∃ a phi K₀ : ℝ, ∃ k : ℕ,
      0 < phi ∧ 0 < K₀ ∧ 1 / a < phi ∧
        (∀ i : ℕ, a * (phi / ((i : ℝ) + K₀)) ≤ 1) ∧
        K₀ / ((k : ℝ) + K₀) <
          ∏ i ∈ Finset.range k, (1 - a * (phi / ((i : ℝ) + K₀))) := by
  refine ⟨-1, 1, 1, 1, one_pos, one_pos, by norm_num, fun i ↦ ?_, by norm_num⟩
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hneg : (-1 : ℝ) * (1 / ((i : ℝ) + 1)) ≤ 0 := by
    have : 0 ≤ (1 : ℝ) / ((i : ℝ) + 1) := by positivity
    linarith
  linarith

private lemma isStronglyMonotoneLipschitz_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsStronglyMonotoneLipschitz (id : H → H) 1 1 := by
  rw [isStronglyMonotoneLipschitz_iff]
  refine ⟨one_pos, one_pos, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · simp
  · simp

private lemma isBoundedSecondMomentMDS_zero_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsBoundedSecondMomentMDS (fun (_ : ℕ) (_ : Unit) ↦ (0 : H))
      (⊥ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (Measure.dirac ()) 1 := by
  rw [isBoundedSecondMomentMDS_iff]
  refine ⟨isMartingaleDifference_zero _ _, fun _ ↦ MemLp.zero, fun k ↦ ?_⟩
  have hzero : (fun _ : Unit ↦ ‖(0 : H)‖ ^ 2) = (0 : Unit → ℝ) := by
    ext; simp
  rw [hzero, condExp_zero]
  exact ae_of_all _ fun _ ↦ by norm_num

/-- Counterexample showing that the uniform quantifier order
`∃ C₁ C₂ C₃, ∀ β > C₁, ∀ K₀ ≥ C₂, ∀ k, 𝔼[‖x_k - x^*‖^2] ≤ C₃ / (k + K₀)` fails even on
`H = ℝ`, `F = id`, `x₀ = 1`, `xStar = 0`, noiseless `η = 0`, `ℱ = ⊥`, `P = Measure.dirac ()`
(both with and without explicit `0 < β`, `0 < K₀`). -/
theorem thm_standard_uniform_quantifier_false :
    IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 ∧
      IsBoundedSecondMomentMDS (fun _ _ ↦ (0 : ℝ)) ⊥ (Measure.dirac ()) 1 ∧
      ¬ (∃ C₁ C₂ C₃ : ℝ, ∀ β > C₁, ∀ K₀ ≥ C₂, ∀ k : ℕ,
        ∫ _ω, ‖saIter id β K₀ (fun _ ↦ (0 : ℝ)) (1 : ℝ) k - 0‖ ^ 2 ∂(Measure.dirac ()) ≤
          C₃ / ((k : ℝ) + K₀)) ∧
      ¬ (∃ C₁ C₂ C₃ : ℝ, ∀ β > C₁, 0 < β → ∀ K₀ ≥ C₂, 0 < K₀ → ∀ k : ℕ,
        ∫ _ω, ‖saIter id β K₀ (fun _ ↦ (0 : ℝ)) (1 : ℝ) k - 0‖ ^ 2 ∂(Measure.dirac ()) ≤
          C₃ / ((k : ℝ) + K₀)) := by
  have hunif :
      ¬ (∃ C₁ C₂ C₃ : ℝ, ∀ β > C₁, 0 < β → ∀ K₀ ≥ C₂, 0 < K₀ → ∀ k : ℕ,
        ∫ _ω, ‖saIter id β K₀ (fun _ ↦ (0 : ℝ)) (1 : ℝ) k - 0‖ ^ 2 ∂(Measure.dirac ()) ≤
          C₃ / ((k : ℝ) + K₀)) := by
    rintro ⟨C₁, C₂, C₃, hbound⟩
    let β : ℝ := max C₁ 0 + 1
    let K₀ : ℝ := max C₂ (max C₃ 0 + 1)
    have hβ_gt : C₁ < β := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hK₀_ge : C₂ ≤ K₀ := le_max_left _ _
    have hK₀_pos : 0 < K₀ :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) (le_max_right _ _)
    have hC₃_lt : C₃ < K₀ :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)) (le_max_right _ _)
    have h0 := hbound β hβ_gt hβ_pos K₀ hK₀_ge hK₀_pos 0
    simp only [saIter_zero, sub_zero, norm_one, one_pow, integral_dirac, Nat.cast_zero,
      zero_add] at h0
    have hlt1 : C₃ / K₀ < 1 := (div_lt_one hK₀_pos).mpr hC₃_lt
    linarith
  refine ⟨isStronglyMonotoneLipschitz_id, isBoundedSecondMomentMDS_zero_bot, ?_, hunif⟩
  intro ⟨C₁, C₂, C₃, hbound⟩
  exact hunif ⟨C₁, C₂, C₃, fun β hβ _ K₀ hK₀ _ k ↦ hbound β hβ K₀ hK₀ k⟩

/-- Multi-dimensional (`EuclideanSpace ℝ (Fin 2)`) counterexample showing that failure of the
uniform quantifier order `∃ C₁ C₂ C₃, ∀ β > C₁, ∀ K₀ ≥ C₂, ∀ k, ...` is independent of ambient
dimension. -/
theorem thm_standard_uniform_quantifier_false_euclidean :
    IsStronglyMonotoneLipschitz (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 1 ∧
      IsBoundedSecondMomentMDS (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ⊥ (Measure.dirac ()) 1 ∧
      ¬ (∃ C₁ C₂ C₃ : ℝ, ∀ β > C₁, 0 < β → ∀ K₀ ≥ C₂, 0 < K₀ → ∀ k : ℕ,
        ∫ _ω, ‖saIter id β K₀ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
            (EuclideanSpace.single 0 1) k - 0‖ ^ 2 ∂(Measure.dirac ()) ≤
          C₃ / ((k : ℝ) + K₀)) := by
  refine ⟨isStronglyMonotoneLipschitz_id, isBoundedSecondMomentMDS_zero_bot, ?_⟩
  rintro ⟨C₁, C₂, C₃, hbound⟩
  let β : ℝ := max C₁ 0 + 1
  let K₀ : ℝ := max C₂ (max C₃ 0 + 1)
  have hβ_gt : C₁ < β := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hβ_pos : 0 < β := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hK₀_ge : C₂ ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) (le_max_right _ _)
  have hC₃_lt : C₃ < K₀ :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)) (le_max_right _ _)
  have h0 := hbound β hβ_gt hβ_pos K₀ hK₀_ge hK₀_pos 0
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  simp only [saIter_zero, sub_zero, he0, one_pow, integral_dirac, Nat.cast_zero, zero_add] at h0
  have hlt1 : C₃ / K₀ < 1 := (div_lt_one hK₀_pos).mpr hC₃_lt
  linarith

end Counterexamples

/-! ### Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness for `sa_standard_mse_bound` on `EuclideanSpace ℝ (Fin 2)` with
nontrivial zero-mean Rademacher martingale-difference noise over `Bool` (`η 0 ≠ 0`), nonzero
initialization `x₀`, and `constC1 1 ≤ 3`, `constC2 3 1 1 ≤ 6`. -/
theorem exists_nontrivial_sa_standard_mse_bound :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (η : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      IsStronglyMonotoneLipschitz (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 1 ∧
      IsBoundedSecondMomentMDS η ℱ P 1 ∧
      η 0 ≠ 0 ∧ x₀ ≠ 0 ∧ constC1 1 ≤ 3 ∧ constC2 3 1 1 ≤ 6 ∧
      ∀ k : ℕ, ∫ ω, ‖saIter id 3 6 (fun j ↦ η j ω) x₀ k - 0‖ ^ 2 ∂P ≤
        constC3 x₀ (0 : EuclideanSpace ℝ (Fin 2)) 3 6 1 1 / ((k : ℝ) + 6) := by
  obtain ⟨P, ℱ, d, hP, hd, hd0f, hd0t, hdn, _⟩ := exists_nontrivial_isMartingaleDifference_bool
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let η : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k b ↦ d k b • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hnorm : ‖e₀‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hd_abs_le : ∀ k b, |d k b| ≤ 1 := fun k b ↦ by
    cases k with
    | zero => cases b <;> [rw [hd0f]; rw [hd0t]] <;> norm_num
    | succ k => rw [hdn k b]; norm_num
  have hη_norm_le : ∀ k b, ‖η k b‖ ≤ 1 := fun k b ↦ by
    dsimp only [η]
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact hd_abs_le k b
  have hη_mds : IsMartingaleDifference η ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hd.stronglyMeasurable_succ k).smul stronglyMeasurable_const,
      fun k ↦ (hd.integrable k).smul_const e₀, fun k ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) ((hd.integrable k).smul_const e₀)
      (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) ?_
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    intro s hs _
    have hs_meas : MeasurableSet s := ℱ.le k s hs
    have hset : ∫ b in s, d k b • e₀ ∂P = (∫ b in s, d k b ∂P) • e₀ :=
      integral_smul_const (μ := P.restrict s) (d k) e₀
    have hce := setIntegral_condExp (ℱ.le k) (hd.integrable k) hs
    have hce_zero : ∫ b in s, P[d k | ℱ k] b ∂P = 0 := by
      have hcongr : ∫ b in s, P[d k | ℱ k] b ∂P = ∫ _b in s, (0 : ℝ) ∂P :=
        setIntegral_congr_ae hs_meas ((hd.condExp_ae_eq_zero k).mono fun _ hb _ ↦ hb)
      simp [hcongr]
    rw [hset, ← hce, hce_zero, zero_smul]
    simp
  have hη_L2 : ∀ k, MemLp (η k) 2 P := fun k ↦
    MemLp.of_bound ((hd.integrable k).smul_const e₀).aestronglyMeasurable 1
      (ae_of_all _ (hη_norm_le k))
  have hη_ce : ∀ k, P[fun b ↦ ‖η k b‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2 := fun k ↦ by
    have hint : Integrable (fun b ↦ ‖η k b‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hη_L2 k).aestronglyMeasurable).mp (hη_L2 k)
    have hmono := condExp_mono (m := ℱ k) hint (integrable_const ((1 : ℝ) ^ 2))
      (ae_of_all _ fun b ↦ pow_le_pow_left₀ (norm_nonneg _) (hη_norm_le k b) 2)
    rwa [condExp_const (ℱ.le k) ((1 : ℝ) ^ 2)] at hmono
  have hη_bm : IsBoundedSecondMomentMDS η ℱ P 1 :=
    isBoundedSecondMomentMDS_iff.mpr ⟨hη_mds, hη_L2, hη_ce⟩
  have hη0_ne : η 0 ≠ 0 := by
    intro h0
    have hval : d 0 true • e₀ = 0 := congrFun h0 true
    rw [hd0t, one_smul] at hval
    exact he₀_ne hval
  have hC1 : constC1 1 ≤ 3 := by rw [constC1_def]; norm_num
  have hC2 : constC2 3 1 1 ≤ 6 := by rw [constC2_def]; norm_num
  refine ⟨P, ℱ, η, e₀, hP, isStronglyMonotoneLipschitz_id, hη_bm, hη0_ne, he₀_ne, hC1, hC2,
    fun k ↦ sa_standard_mse_bound isStronglyMonotoneLipschitz_id hη_bm rfl hC1 hC2 k⟩

end NonVacuityWitness

end Papers.arxiv_2603_19648
