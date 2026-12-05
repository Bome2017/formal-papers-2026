module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, "Last-Iterate Guarantees for Learning in
Co-coercive Games", arXiv:2604.19065 (v1), https://arxiv.org/abs/2604.19065v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_19065.MomentBounds
public import Papers.arxiv_2604_19065.Trajectory

/-!
# Convergence Theorems for Stochastic Gradient Play in Co-coercive Games (Section IV)

This module assembles the three main convergence theorems of Chandak, Tamizholi, and Bambos,
*Last-Iterate Guarantees for Learning in Co-coercive Games* (arXiv:2604.19065v1), Section IV
(`\label{sec:results}`, lines 289–325) and Appendix A (lines 413–535), together with Lemma 5
(`\label{lemma:last-iter-bound-z}`, lines 387–398 and 801–863) and end-to-end instantiations on
the concrete co-coercive game examples from Section II-A:

1. **Theorem 1 — Almost sure convergence to the Nash equilibrium set** (`\label{thm:as}`,
   lines 301–303 and Appendix A-A, lines 415–438):
   - `ae_tendsto_infDist_nashEqSet_zero`: under `IsCocoerciveGameOp lam v`,
     `(nashEqSet v).Nonempty`, `IsAdmissibleStepsize lam T₀ b`, and
     `IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ` on a finite-dimensional real inner
     product space (`[ProperSpace E]`) and probability space, almost every sample path `t ↦ x_t(ω)`
     is bounded, satisfies `‖U_t(ω)‖ → 0`, `‖v(z_t(ω))‖ → 0`, `‖v(x_t(ω))‖ → 0`, and converges to
     `nashEqSet v` (`Metric.infDist (x_t(ω)) (nashEqSet v) → 0`).
   - `ae_exists_mem_nashEqSet_and_tendsto`: under the additional assumption that
     `nashEqSet v` is separable (automatic whenever `E` is second-countable, e.g.,
     `[FiniteDimensional ℝ E]`), almost every trajectory converges pointwise to a specific
     sample-dependent Nash equilibrium `x^*(ω) ∈ nashEqSet v`.
   - `ae_tendsto_infDist_nashEqSet_zero_of_gameGrad` and
     `ae_exists_mem_nashEqSet_and_tendsto_gameGrad`: continuous-game (`ContinuousGame N d`)
     corollaries.
2. **Theorem 2 — Time-average mean-square residual bound** (`\label{thm:time-avg}`,
   lines 305–309 and Appendix A-B, lines 440–461):
   `time_avg_integral_norm_v_sgdIter_sq_le` and `exists_pos_time_avg_integral_norm_v_sgdIter_sq_le`
   giving $\frac{1}{t+1}\sum_{i=0}^t \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le
   \frac{C_1}{(t+1)^{1-b}}$.
3. **Lemma 5 — Modified-iterate last-iterate mean-square bounds**
   (`\label{lemma:last-iter-bound-z}`, lines 387–398 and Appendix B-E, lines 801–863):
   `integral_norm_v_modIter_sq_le_of_lt_two_thirds`,
   `integral_norm_v_modIter_sq_le_of_eq_two_thirds`,
   `integral_norm_v_modIter_sq_le_of_eq_two_thirds_log_add_two`,
   `integral_norm_v_modIter_sq_le_of_two_thirds_lt`, and
   `exists_pos_integral_norm_v_modIter_sq_le_piecewise`.
4. **Theorem 3 — Last-iterate mean-square residual bounds** (`\label{thm:last-iterate}`,
   lines 312–324 and Appendix A-C, lines 493–535):
   `integral_norm_v_sgdIter_sq_le_of_lt_two_thirds`,
   `integral_norm_v_sgdIter_sq_le_of_eq_two_thirds`,
   `integral_norm_v_sgdIter_sq_le_of_eq_two_thirds_log_add_two`,
   `integral_norm_v_sgdIter_sq_le_of_two_thirds_lt`,
   `exists_pos_integral_norm_v_sgdIter_sq_le_piecewise`, and
   `exists_pos_lastIter_piecewise_of_gameGrad`.
5. **Non-vacuous concrete instantiations**: `twoPlayerQuadMatrix` (`\lambda = 1/2`) and
   `aggregateContinuousGame` (`\lambda = 1 / (\gamma N)`) with admissible stepsize `T₀ = 4`,
   `b = 2/3` and noiseless or martingale noise models.

## Main declarations

- `Papers.arxiv_2604_19065.ae_isBounded_and_summable_sgdIter`,
  `Papers.arxiv_2604_19065.ae_tendsto_infDist_nashEqSet_zero`,
  `Papers.arxiv_2604_19065.ae_exists_mem_nashEqSet_and_tendsto`,
  `Papers.arxiv_2604_19065.ae_tendsto_infDist_nashEqSet_zero_of_gameGrad`,
  `Papers.arxiv_2604_19065.ae_exists_mem_nashEqSet_and_tendsto_gameGrad`
- `Papers.arxiv_2604_19065.time_avg_integral_norm_v_sgdIter_sq_le`,
  `Papers.arxiv_2604_19065.exists_pos_time_avg_integral_norm_v_sgdIter_sq_le`,
  `Papers.arxiv_2604_19065.exists_pos_time_avg_of_gameGrad`
- `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_le_of_lt_two_thirds`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_le_of_eq_two_thirds`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_le_of_eq_two_thirds_log_add_two`,
  `Papers.arxiv_2604_19065.integral_norm_v_modIter_sq_le_of_two_thirds_lt`,
  `Papers.arxiv_2604_19065.exists_pos_integral_norm_v_modIter_sq_le_piecewise`
- `Papers.arxiv_2604_19065.integral_norm_v_sgdIter_sq_le_of_lt_two_thirds`,
  `Papers.arxiv_2604_19065.integral_norm_v_sgdIter_sq_le_of_eq_two_thirds`,
  `Papers.arxiv_2604_19065.integral_norm_v_sgdIter_sq_le_of_eq_two_thirds_log_add_two`,
  `Papers.arxiv_2604_19065.integral_norm_v_sgdIter_sq_le_of_two_thirds_lt`,
  `Papers.arxiv_2604_19065.exists_pos_integral_norm_v_sgdIter_sq_le_piecewise`,
  `Papers.arxiv_2604_19065.exists_pos_lastIter_piecewise_of_gameGrad`
- `Papers.arxiv_2604_19065.ae_tendsto_infDist_twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.lastIter_aggregateContinuousGame`,
  `Papers.arxiv_2604_19065.not_exists_pos_lastIter_log_add_one_at_zero_twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.not_exists_pos_modLastIter_log_add_one_at_zero_twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.exists_nonzero_noise_twoPlayerQuadMatrix_convergence`

## Source correspondence

- `\label{thm:as}` (Section IV, lines 301–303 & Appendix A-A, lines 415–438):
  `ae_tendsto_infDist_nashEqSet_zero`, `ae_exists_mem_nashEqSet_and_tendsto`,
  `ae_tendsto_infDist_nashEqSet_zero_of_gameGrad`, `ae_exists_mem_nashEqSet_and_tendsto_gameGrad`.
- `\label{thm:time-avg}` (Section IV, lines 305–309 & Appendix A-B, lines 440–461):
  `time_avg_integral_norm_v_sgdIter_sq_le`, `exists_pos_time_avg_integral_norm_v_sgdIter_sq_le`,
  `exists_pos_time_avg_of_gameGrad`.
- `\label{lemma:last-iter-bound-z}` (Section V, lines 387–398 & Appendix B-E, lines 801–863):
  `integral_norm_v_modIter_sq_le_of_lt_two_thirds`,
  `integral_norm_v_modIter_sq_le_of_eq_two_thirds`,
  `integral_norm_v_modIter_sq_le_of_eq_two_thirds_log_add_two`,
  `integral_norm_v_modIter_sq_le_of_two_thirds_lt`,
  `exists_pos_integral_norm_v_modIter_sq_le_piecewise`.
- `\label{thm:last-iterate}` (Section IV, lines 312–324 & Appendix A-C, lines 493–535):
  `integral_norm_v_sgdIter_sq_le_of_lt_two_thirds`,
  `integral_norm_v_sgdIter_sq_le_of_eq_two_thirds`,
  `integral_norm_v_sgdIter_sq_le_of_eq_two_thirds_log_add_two`,
  `integral_norm_v_sgdIter_sq_le_of_two_thirds_lt`,
  `exists_pos_integral_norm_v_sgdIter_sq_le_piecewise`,
  `exists_pos_lastIter_piecewise_of_gameGrad`.

## Formalization Notes

Note on `b = 2/3` at `t = 0`: in Section IV Theorem 3 (`\label{thm:last-iterate}`,
lines 313–322), Section V Lemma 5 (`\label{lemma:last-iter-bound-z}`, lines 388–397),
Appendix A-C (lines 530–532), and Appendix B-E (line 859, where $\Gamma_7 =
\frac{\Gamma_4 T_0^{2/3}}{\log 2} + 6\Gamma_5 T_0^{2/3}$ uses $\log(t + 1) \ge \log 2$,
requiring $t \ge 1$), the source states $\frac{\Gamma_7 \log(t+1)}{(t+1)^{1/3}}$ and
$\frac{C_3 \log(t+1)}{(t+1)^{1/3}}$ for "all $t \ge 0$"; at $t = 0$, $\log(0 + 1) = 0$ so the
RHS vanishes, whereas $\mathbb{E}[\|\mathbf{v}(\mathbf{x}_0)\|^2] =
\mathbb{E}[\|\mathbf{v}(\mathbf{z}_0)\|^2]$ is strictly positive whenever $\mathbf{x}_0 \notin
\mathcal{X}^*$ with positive probability. Compiling counterexamples on `twoPlayerQuadMatrix`
are provided in `not_exists_pos_lastIter_log_add_one_at_zero_twoPlayerQuadMatrix` and
`not_exists_pos_modLastIter_log_add_one_at_zero_twoPlayerQuadMatrix`. The literal $\log(t + 1)$
bound holds for all $t \ge 1$ (`_of_eq_two_thirds`), and replacing $\log(t + 1)$ by $\log(t + 2)$
restores validity for all $t \ge 0$ (`_of_eq_two_thirds_log_add_two`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2604_19065

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### 1. Theorem 1: Almost Sure Convergence to the Nash Equilibrium Set -/

section AlmostSureConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {lam T₀ b σ : ℝ} {v : E → E} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- Almost-everywhere Robbins–Siegmund pathwise properties for `sgdIter` and `avgNoise`:
for any anchor $x^* \in \mathcal{X}^*$, $\mu$-a.e. $\omega$ has convergent
$t \mapsto \|\mathbf{x}_t(\omega) - x^*\|^2$, bounded trajectory range, summable
$\sum_t \beta_t \|\mathbf{v}(\mathbf{x}_t(\omega))\|^2$ and
$\sum_t \beta_t \|\mathbf{U}_t(\omega)\|^2$, and
$t \mapsto \|\mathbf{U}_t(\omega)\|^2$ converges. -/
theorem ae_isBounded_and_summable_sgdIter [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    ∀ᵐ ω ∂μ,
      (∃ l ≥ 0, Tendsto (fun t ↦ ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2)
        atTop (𝓝 l)) ∧
      Bornology.IsBounded (Set.range (fun t ↦ sgdIter v (stepsize T₀ b) x₀ M t ω)) ∧
      Summable (fun t ↦ stepsize T₀ b t * ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2) ∧
      Summable (fun t ↦ stepsize T₀ b t * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) ∧
      (∃ lu ≥ 0, Tendsto (fun t ↦ ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) atTop (𝓝 lu)) := by
  have hASM_x := isAlmostSupermartingale_norm_sgdIter_sub_sq hv hβ hM hxStar
  have hA_int : ∀ t, Integrable (fun _ : Ω ↦ 2 * (stepsize T₀ b t) ^ 2 * σ ^ 2) μ :=
    fun _ ↦ integrable_const _
  have hC_int : ∀ t, Integrable
      (fun _ : Ω ↦ (stepsize T₀ b t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2)) μ :=
    fun _ ↦ integrable_const _
  have hA_sum : Summable (fun t ↦ ∫ _ : Ω, (2 * (stepsize T₀ b t) ^ 2 * σ ^ 2) ∂μ) := by
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h := (summable_sq_stepsize hβ.T₀_pos hβ.half_lt_b).mul_left (2 * σ ^ 2)
    exact h.congr fun t ↦ by ring
  have hC_sum : Summable (fun t ↦
      ∫ _ : Ω, ((stepsize T₀ b t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2)) ∂μ) := by
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h := (summable_sq_stepsize hβ.T₀_pos hβ.half_lt_b).mul_right
      (σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2))
    exact h.congr fun t ↦ by ring
  obtain ⟨-, -, hB_ae, hV_ae⟩ :=
    hASM_x.ae_summable_and_exists_tendsto_of_summable_integral hA_int hC_int hA_sum hC_sum
  have hASM_u := isAlmostSupermartingale_norm_avgNoise_sq hv hβ hM
  have h0_int : ∀ _ : ℕ, Integrable (fun _ : Ω ↦ (0 : ℝ)) μ := fun _ ↦ integrable_zero _ _ _
  have hCu_int : ∀ t, Integrable (fun ω ↦ (stepsize T₀ b t) ^ 2 * σ ^ 2 *
      (1 + ‖sgdIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2)) μ := fun t ↦
    ((integrable_const (1 : ℝ)).add (integrable_norm_sgdIter_sq hv hM t)).const_mul _
  have h0_sum : Summable (fun _ : ℕ ↦ ∫ _ : Ω, (0 : ℝ) ∂μ) := by
    simp
  have hCu_sum : Summable (fun t ↦ ∫ ω, (stepsize T₀ b t) ^ 2 * σ ^ 2 *
      (1 + ‖sgdIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2) ∂μ) := by
    have hbd : ∀ t, ∫ ω, (stepsize T₀ b t) ^ 2 * σ ^ 2 *
        (1 + ‖sgdIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2) ∂μ ≤
        (stepsize T₀ b t) ^ 2 * σ ^ 2 *
          (1 + 2 * constΓ₁ T₀ b σ x₀ μ xStar + 2 * ‖xStar‖ ^ 2) := fun t ↦ by
      rw [integral_const_mul,
        integral_add (integrable_const _) (integrable_norm_sgdIter_sq hv hM t),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hint_x : ∫ ω, ‖sgdIter v (stepsize T₀ b) x₀ M t ω‖ ^ 2 ∂μ ≤
          2 * constΓ₁ T₀ b σ x₀ μ xStar + 2 * ‖xStar‖ ^ 2 := by
        have hint₁ : Integrable
            (fun ω ↦ 2 * ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2) μ :=
          (integrable_norm_sgdIter_sub_sq hv hM t xStar).const_mul 2
        have hint₂ : Integrable (fun _ : Ω ↦ 2 * ‖xStar‖ ^ 2) μ := integrable_const _
        have hmono := integral_mono (integrable_norm_sgdIter_sq hv hM t) (hint₁.add hint₂)
          (fun ω ↦ norm_sq_le_two_mul_norm_sub_sq_add
            (sgdIter v (stepsize T₀ b) x₀ M t ω) xStar)
        change _ ≤ ∫ ω, (2 * ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2 +
            2 * ‖xStar‖ ^ 2) ∂μ at hmono
        rw [integral_add hint₁ hint₂, integral_const_mul, integral_const,
          probReal_univ, smul_eq_mul, one_mul] at hmono
        linarith [integral_norm_sgdIter_sub_sq_le_constΓ₁ hv hβ hM hxStar t]
      have hnonneg : 0 ≤ (stepsize T₀ b t) ^ 2 * σ ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hint_x hnonneg]
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ by positivity) hbd ?_
    have hΓ₁ := constΓ₁_nonneg T₀ b σ x₀ μ xStar
    have h := (summable_sq_stepsize hβ.T₀_pos hβ.half_lt_b).mul_right
      (σ ^ 2 * (1 + 2 * constΓ₁ T₀ b σ x₀ μ xStar + 2 * ‖xStar‖ ^ 2))
    exact h.congr fun t ↦ by ring
  obtain ⟨-, -, hBu_ae, hVu_ae⟩ :=
    hASM_u.ae_summable_and_exists_tendsto_of_summable_integral h0_int hCu_int h0_sum hCu_sum
  have hlam : 0 < lam := hv.1
  filter_upwards [hV_ae, hB_ae, hBu_ae, hVu_ae] with ω hVω hBω hBuω hVuω
  have hbdd := isBounded_range_of_tendsto_norm_sub_sq hVω
  have hvx_sum : Summable
      (fun t ↦ stepsize T₀ b t * ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2) := by
    have hsm := hBω.mul_left (1 / lam)
    refine hsm.congr fun t ↦ ?_
    field_simp [hlam.ne']
  exact ⟨hVω, hbdd, hvx_sum, hBuω, hVuω⟩

/-- **Theorem 1** (`\label{thm:as}`, Section IV, lines 301–303 & Appendix A-A, lines 415–438):
in any proper real inner product space $E$ (such as finite-dimensional Euclidean space), under
`IsCocoerciveGameOp lam v`, `(nashEqSet v).Nonempty`, `IsAdmissibleStepsize lam T₀ b`, and
`IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ` on a probability space, almost every sample
path `t ↦ x_t(ω)` of `sgdIter` is bounded, satisfies `‖U_t(ω)‖ → 0`, `‖v(z_t(ω))‖ → 0`,
`‖v(x_t(ω))‖ → 0`, and converges to the Nash equilibrium set `nashEqSet v`, i.e.,
`Metric.infDist (sgdIter v (stepsize T₀ b) x₀ M t ω) (nashEqSet v) → 0` almost surely. -/
theorem ae_tendsto_infDist_nashEqSet_zero [ProperSpace E] [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hne : (nashEqSet v).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∀ᵐ ω ∂μ,
      Bornology.IsBounded (Set.range (fun t ↦ sgdIter v (stepsize T₀ b) x₀ M t ω)) ∧
      Tendsto (fun t ↦ ‖avgNoise (stepsize T₀ b) M t ω‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (sgdIter v (stepsize T₀ b) x₀ M t ω) (nashEqSet v))
        atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hne
  filter_upwards [ae_isBounded_and_summable_sgdIter hv hβ hM hxStar] with ω hω
  obtain ⟨hVω, -, hvx_sum, hu_sum, hu_conv⟩ := hω
  have hz_step : ∀ t, ‖v (sgdIter v (stepsize T₀ b) x₀ M (t + 1) ω -
      avgNoise (stepsize T₀ b) M (t + 1) ω)‖ ^ 2 ≤
      ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω - avgNoise (stepsize T₀ b) M t ω)‖ ^ 2 +
        (stepsize T₀ b t / lam) *
          ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω) -
            v (sgdIter v (stepsize T₀ b) x₀ M t ω - avgNoise (stepsize T₀ b) M t ω) +
            avgNoise (stepsize T₀ b) M t ω‖ ^ 2 := fun t ↦
    norm_v_modIter_succ_sq_le hv (hβ.stepsize_pos t) (hβ.stepsize_le_lam t) ω
  simpa only [← modIter_def] using
    pathwise_tendsto_infDist_nashEqSet_zero hv hβ hVω hvx_sum hu_sum hu_conv hz_step

/-- Pointwise almost-sure convergence refinement of **Theorem 1** when `nashEqSet v` is separable
(automatic in any second-countable / finite-dimensional Euclidean space): almost every sample path
converges to a sample-dependent Nash equilibrium `x^*(ω) ∈ nashEqSet v`. -/
theorem ae_exists_mem_nashEqSet_and_tendsto [ProperSpace E] [IsProbabilityMeasure μ]
    (hsep : TopologicalSpace.SeparableSpace (nashEqSet v))
    (hv : IsCocoerciveGameOp lam v) (hne : (nashEqSet v).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ nashEqSet v,
      Tendsto (fun t ↦ sgdIter v (stepsize T₀ b) x₀ M t ω) atTop (𝓝 xStar) := by
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (nashEqSet v)
  let D_E : Set E := Subtype.val '' D
  have hD_E_sub : D_E ⊆ nashEqSet v := fun _ ⟨⟨y, hy⟩, _, heq⟩ ↦ heq ▸ hy
  have hD_E_count : D_E.Countable := hD_count.image Subtype.val
  have hD_E_dense : nashEqSet v ⊆ closure D_E := fun y hy ↦ by
    have hmem : (⟨y, hy⟩ : nashEqSet v) ∈ closure D := hD_dense ⟨y, hy⟩
    rw [Metric.mem_closure_iff] at hmem ⊢
    intro ε hε
    obtain ⟨⟨d, hd⟩, hdD, hdist⟩ := hmem ε hε
    exact ⟨d, ⟨⟨d, hd⟩, hdD, rfl⟩, hdist⟩
  have h_all_D : ∀ᵐ ω ∂μ, ∀ y ∈ D_E,
      ∃ ly, Tendsto (fun t ↦ ‖sgdIter v (stepsize T₀ b) x₀ M t ω - y‖ ^ 2) atTop (𝓝 ly) := by
    rw [ae_ball_iff hD_E_count]
    intro y hy
    filter_upwards [ae_isBounded_and_summable_sgdIter hv hβ hM (hD_E_sub hy)] with ω hω
    obtain ⟨⟨l, -, hl⟩, -⟩ := hω
    exact ⟨l, hl⟩
  filter_upwards [ae_tendsto_infDist_nashEqSet_zero hv hne hβ hM, h_all_D] with ω hinf hDω
  obtain ⟨hbdd, -, -, hvx, -⟩ := hinf
  exact exists_mem_nashEqSet_and_tendsto_of_subset_closure hv hbdd hvx hD_E_dense hDω

/-- Continuous-game (`ContinuousGame N d`) corollary of **Theorem 1**:
under `IsCocoerciveGameOp lam G.gameGrad`, `(nashEqSet G.gameGrad).Nonempty`,
`IsAdmissibleStepsize lam T₀ b`, and `IsMartingaleNoiseModel`, the iterates `sgdIter G.gameGrad`
converge almost surely to `nashEqSet G.gameGrad` (and pointwise to a random Nash equilibrium). -/
theorem ae_tendsto_infDist_nashEqSet_zero_of_gameGrad {N d : ℕ} [IsProbabilityMeasure μ]
    (G : ContinuousGame N d) (hv : IsCocoerciveGameOp lam G.gameGrad)
    (hne : (nashEqSet G.gameGrad).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    {x₀ : Ω → ProfileSpace N d} {M : ℕ → Ω → ProfileSpace N d}
    (hM : IsMartingaleNoiseModel G.gameGrad (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ Metric.infDist (sgdIter G.gameGrad (stepsize T₀ b) x₀ M t ω)
        (nashEqSet G.gameGrad)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_infDist_nashEqSet_zero hv hne hβ hM] with ω hω
  exact hω.2.2.2.2

/-- Pointwise Nash equilibrium almost-sure convergence for `ContinuousGame N d`. -/
theorem ae_exists_mem_nashEqSet_and_tendsto_gameGrad {N d : ℕ} [IsProbabilityMeasure μ]
    (G : ContinuousGame N d) (hv : IsCocoerciveGameOp lam G.gameGrad)
    (hne : (nashEqSet G.gameGrad).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    {x₀ : Ω → ProfileSpace N d} {M : ℕ → Ω → ProfileSpace N d}
    (hM : IsMartingaleNoiseModel G.gameGrad (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ nashEqSet G.gameGrad,
      IsNashEquilibrium G.u xStar ∧
      Tendsto (fun t ↦ sgdIter G.gameGrad (stepsize T₀ b) x₀ M t ω) atTop (𝓝 xStar) := by
  have : TopologicalSpace.SeparableSpace (nashEqSet G.gameGrad) := inferInstance
  filter_upwards [ae_exists_mem_nashEqSet_and_tendsto this hv hne hβ hM] with ω hω
  obtain ⟨xStar, hxStar, hlim⟩ := hω
  exact ⟨xStar, hxStar,
    (G.isNashEquilibrium_iff_mem_nashEqSet hv xStar).mpr hxStar, hlim⟩

end AlmostSureConvergence

/-! ### 2. Theorem 2: Time-Average Mean-Square Residual Bound -/

section TimeAverageRate

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {lam T₀ b σ : ℝ} {v : E → E} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- **Theorem 2, explicit constant** (`\label{thm:time-avg}`, Section IV, lines 305–309 &
Appendix A-B, lines 440–461): for any $\mathbf{x}^* \in \mathcal{X}^*$ and all $t \ge 0$,
$\frac{1}{t+1}\sum_{i=0}^t \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le
\frac{C_1}{(t+1)^{1-b}}$ with $C_1 = \Gamma_2 T_0^b$. -/
theorem time_avg_integral_norm_v_sgdIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1),
        ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
      timeAvgConstC₁ T₀ b (constΓ₂ lam T₀ b σ x₀ μ xStar) / ((t : ℝ) + 1) ^ (1 - b) :=
  time_avg_le_of_weighted_sum_le hβ (constΓ₂_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (sum_stepsize_mul_integral_norm_v_sgdIter_sq_le_constΓ₂ hv hβ hM hxStar) t

/-- **Theorem 2, existential form** (`\label{thm:time-avg}`, Section IV, lines 305–309):
there exists $C_1 > 0$ such that for all $t \ge 0$,
$\frac{1}{t+1}\sum_{i=0}^t \mathbb{E}[\|\mathbf{v}(\mathbf{x}_i)\|^2] \le
\frac{C_1}{(t+1)^{1-b}}$. -/
theorem exists_pos_time_avg_integral_norm_v_sgdIter_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hne : (nashEqSet v).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∃ C₁ > 0, ∀ t : ℕ,
      (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1),
          ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
        C₁ / ((t : ℝ) + 1) ^ (1 - b) := by
  obtain ⟨xStar, hxStar⟩ := hne
  obtain ⟨Γ₂, hΓ₂_pos, hΓ₂_bound⟩ :=
    exists_pos_sum_stepsize_mul_integral_norm_v_sgdIter_sq_le hv hβ hM hxStar
  refine ⟨timeAvgConstC₁ T₀ b Γ₂, timeAvgConstC₁_pos hβ.T₀_pos hΓ₂_pos, fun t ↦ ?_⟩
  exact time_avg_le_of_weighted_sum_le hβ hΓ₂_pos.le
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hΓ₂_bound t

/-- Continuous-game (`ContinuousGame N d`) corollary of **Theorem 2**. -/
theorem exists_pos_time_avg_of_gameGrad {N d : ℕ} [IsProbabilityMeasure μ]
    (G : ContinuousGame N d) (hv : IsCocoerciveGameOp lam G.gameGrad)
    (hne : (nashEqSet G.gameGrad).Nonempty) (hβ : IsAdmissibleStepsize lam T₀ b)
    {x₀ : Ω → ProfileSpace N d} {M : ℕ → Ω → ProfileSpace N d}
    (hM : IsMartingaleNoiseModel G.gameGrad (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∃ C₁ > 0, ∀ t : ℕ,
      (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1),
          ∫ ω, ‖G.gameGrad (sgdIter G.gameGrad (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ) ≤
        C₁ / ((t : ℝ) + 1) ^ (1 - b) :=
  exists_pos_time_avg_integral_norm_v_sgdIter_sq_le hv hne hβ hM

end TimeAverageRate

/-! ### 3. Lemma 5 and Theorem 3: Last-Iterate Mean-Square Residual Bounds -/

section LastIterateRate

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {lam T₀ b σ : ℝ} {v : E → E} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- **Lemma 5, Regime 1** ($b \in (1/2, 2/3)$, Appendix B-E, lines 848–858):
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] \le \frac{\Gamma_6}{(t+1)^{2b-1}}$ for all $t \ge 0$. -/
theorem integral_norm_v_modIter_sq_le_of_lt_two_thirds [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b) (hb : b < 2 / 3)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      modLastIterConstΓ₆ T₀ b (constΓ₄ lam T₀ b σ x₀ μ xStar)
          (constΓ₅ lam T₀ b σ x₀ μ xStar) /
        ((t : ℝ) + 1) ^ (2 * b - 1) :=
  Ez_le_of_lt_two_thirds hβ hb (constΓ₄_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (constΓ₅_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) t

/-- **Lemma 5, Regime 2** ($b = 2/3$, Appendix B-E, lines 848–859) with $\log(t + 1)$ for all
$t \ge 1$: $\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] \le
\frac{\Gamma_7 \log(t + 1)}{(t + 1)^{1/3}}$. -/
theorem integral_norm_v_modIter_sq_le_of_eq_two_thirds [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ (2 / 3))
    (hM : IsMartingaleNoiseModel v (stepsize T₀ (2 / 3)) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖v (modIter v (stepsize T₀ (2 / 3)) x₀ M t ω)‖ ^ 2 ∂μ ≤
      modLastIterConstΓ₇ T₀ (constΓ₄ lam T₀ (2 / 3) σ x₀ μ xStar)
          (constΓ₅ lam T₀ (2 / 3) σ x₀ μ xStar) * Real.log ((t : ℝ) + 1) /
        ((t : ℝ) + 1) ^ (1 / 3 : ℝ) :=
  Ez_le_of_eq_two_thirds hβ (constΓ₄_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar)
    (constΓ₅_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) ht

/-- **Lemma 5, Regime 2 (all $t \ge 0$)** ($b = 2/3$) with shifted logarithm $\log(t + 2)$:
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] \le \frac{\Gamma_7 \log(t + 2)}{(t + 1)^{1/3}}$
for all $t \ge 0$. -/
theorem integral_norm_v_modIter_sq_le_of_eq_two_thirds_log_add_two [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ (2 / 3))
    (hM : IsMartingaleNoiseModel v (stepsize T₀ (2 / 3)) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (modIter v (stepsize T₀ (2 / 3)) x₀ M t ω)‖ ^ 2 ∂μ ≤
      modLastIterConstΓ₇ T₀ (constΓ₄ lam T₀ (2 / 3) σ x₀ μ xStar)
          (constΓ₅ lam T₀ (2 / 3) σ x₀ μ xStar) * Real.log ((t : ℝ) + 2) /
        ((t : ℝ) + 1) ^ (1 / 3 : ℝ) :=
  Ez_le_of_eq_two_thirds_log_add_two hβ (constΓ₄_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar)
    (constΓ₅_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) t

/-- **Lemma 5, Regime 3** ($b \in (2/3, 1)$, Appendix B-E, lines 848–860):
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2] \le \frac{\Gamma_8}{(t+1)^{1-b}}$ for all $t \ge 0$. -/
theorem integral_norm_v_modIter_sq_le_of_two_thirds_lt [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b) (hb : 2 / 3 < b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      modLastIterConstΓ₈ T₀ b (constΓ₄ lam T₀ b σ x₀ μ xStar)
          (constΓ₅ lam T₀ b σ x₀ μ xStar) /
        ((t : ℝ) + 1) ^ (1 - b) :=
  Ez_le_of_two_thirds_lt hβ hb (constΓ₄_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (constΓ₅_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) t

/-- **Lemma 5, combined existential form** (`\label{lemma:last-iter-bound-z}`, Section V,
lines 387–398): there exist $\Gamma_6, \Gamma_7, \Gamma_8 > 0$ such that for all $t \ge 0$
(with $t \ge 1$ for the $\log(t + 1)$ bound when $b = 2/3$, and all $t \ge 0$ with $\log(t + 2)$),
$\mathbb{E}[\|\mathbf{v}(\mathbf{z}_t)\|^2]$ satisfies the three-regime bound. -/
theorem exists_pos_integral_norm_v_modIter_sq_le_piecewise [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hne : (nashEqSet v).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∃ Γ₆ > 0, ∃ Γ₇ > 0, ∃ Γ₈ > 0,
      (b < 2 / 3 → ∀ t : ℕ,
        ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          Γ₆ / ((t : ℝ) + 1) ^ (2 * b - 1)) ∧
      (b = 2 / 3 → ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          Γ₇ * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) ∧
      (b = 2 / 3 → ∀ t : ℕ,
        ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          Γ₇ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) ∧
      (2 / 3 < b → ∀ t : ℕ,
        ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          Γ₈ / ((t : ℝ) + 1) ^ (1 - b)) := by
  obtain ⟨xStar, hxStar⟩ := hne
  obtain ⟨Γ₄, hΓ₄_pos, hΓ₄⟩ :=
    exists_pos_sum_stepsize_mul_integral_norm_v_modIter_sq_le hv hβ hM hxStar
  obtain ⟨Γ₅, hΓ₅_pos, hΓ₅⟩ := exists_pos_integral_norm_v_modIter_sq_ge hv hβ hM hxStar
  have hdiff : ∀ t i, i ≤ t →
      (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) -
        Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤
      ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ := fun t i hit ↦ hΓ₅ t i hit
  by_cases hb1 : b < 2 / 3
  · refine ⟨modLastIterConstΓ₆ T₀ b Γ₄ Γ₅,
      modLastIterConstΓ₆_pos hβ.T₀_pos hb1 hΓ₄_pos hΓ₅_pos.le,
      1, zero_lt_one, 1, zero_lt_one, fun _ t ↦ ?_, fun h ↦ absurd h hb1.ne,
      fun h ↦ absurd h hb1.ne, fun h ↦ absurd h (not_lt.mpr hb1.le)⟩
    exact Ez_le_of_lt_two_thirds hβ hb1 hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff t
  · by_cases hb2 : b = 2 / 3
    · subst hb2
      refine ⟨1, zero_lt_one, modLastIterConstΓ₇ T₀ Γ₄ Γ₅,
        modLastIterConstΓ₇_pos hβ.T₀_pos hΓ₄_pos hΓ₅_pos.le,
        1, zero_lt_one, fun h ↦ absurd h (lt_irrefl _), fun _ t ht ↦ ?_, fun _ t ↦ ?_,
        fun h ↦ absurd h (lt_irrefl _)⟩
      · exact Ez_le_of_eq_two_thirds hβ hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff ht
      · exact Ez_le_of_eq_two_thirds_log_add_two hβ hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff t
    · have hb3 : 2 / 3 < b := lt_of_le_of_ne (not_lt.mp hb1) (Ne.symm hb2)
      refine ⟨1, zero_lt_one, 1, zero_lt_one, modLastIterConstΓ₈ T₀ b Γ₄ Γ₅,
        modLastIterConstΓ₈_pos hβ.T₀_pos hβ.b_lt_one hΓ₄_pos hΓ₅_pos.le,
        fun h ↦ absurd h (not_lt.mpr hb3.le), fun h ↦ absurd h hb2,
        fun h ↦ absurd h hb2, fun _ t ↦ ?_⟩
      exact Ez_le_of_two_thirds_lt hβ hb3 hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff t

/-- **Theorem 3, Regime 1** ($b \in (1/2, 2/3)$, Appendix A-C, lines 511–530):
$\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le \frac{C_2}{(t+1)^{2b-1}}$ for all $t \ge 0$. -/
theorem integral_norm_v_sgdIter_sq_le_of_lt_two_thirds [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b) (hb : b < 2 / 3)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      lastIterConstC₂ lam T₀ b (constΓ₃ T₀ b σ x₀ μ xStar)
          (constΓ₄ lam T₀ b σ x₀ μ xStar) (constΓ₅ lam T₀ b σ x₀ μ xStar) /
        ((t : ℝ) + 1) ^ (2 * b - 1) := by
  refine Ex_le_of_lt_two_thirds hβ hb (constΓ₃_nonneg T₀ b σ x₀ μ xStar)
    (constΓ₄_nonneg hv.1 T₀ b σ x₀ μ xStar) (constΓ₅_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (Ex := fun k ↦ ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M k ω)‖ ^ 2 ∂μ)
    (Ez := fun k ↦ ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M k ω)‖ ^ 2 ∂μ)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) (fun k ↦ ?_) t
  exact (integral_norm_v_sgdIter_sq_le hv hβ hM hxStar k).trans_eq (by ring)

/-- **Theorem 3, Regime 2** ($b = 2/3$, Appendix A-C, lines 511–532) with $\log(t + 1)$ for all
$t \ge 1$: $\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le
\frac{C_3 \log(t + 1)}{(t + 1)^{1/3}}$. -/
theorem integral_norm_v_sgdIter_sq_le_of_eq_two_thirds [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ (2 / 3))
    (hM : IsMartingaleNoiseModel v (stepsize T₀ (2 / 3)) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖v (sgdIter v (stepsize T₀ (2 / 3)) x₀ M t ω)‖ ^ 2 ∂μ ≤
      lastIterConstC₃ lam T₀ (constΓ₃ T₀ (2 / 3) σ x₀ μ xStar)
          (constΓ₄ lam T₀ (2 / 3) σ x₀ μ xStar) (constΓ₅ lam T₀ (2 / 3) σ x₀ μ xStar) *
        Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  refine Ex_le_of_eq_two_thirds hβ (constΓ₃_nonneg T₀ (2 / 3) σ x₀ μ xStar)
    (constΓ₄_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar) (constΓ₅_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar)
    (Ex := fun k ↦ ∫ ω, ‖v (sgdIter v (stepsize T₀ (2 / 3)) x₀ M k ω)‖ ^ 2 ∂μ)
    (Ez := fun k ↦ ∫ ω, ‖v (modIter v (stepsize T₀ (2 / 3)) x₀ M k ω)‖ ^ 2 ∂μ)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) (fun k ↦ ?_) ht
  exact (integral_norm_v_sgdIter_sq_le hv hβ hM hxStar k).trans_eq (by ring)

/-- **Theorem 3, Regime 2 (all $t \ge 0$)** ($b = 2/3$) with shifted logarithm $\log(t + 2)$:
$\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le \frac{C_3 \log(t + 2)}{(t + 1)^{1/3}}$
for all $t \ge 0$. -/
theorem integral_norm_v_sgdIter_sq_le_of_eq_two_thirds_log_add_two [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ (2 / 3))
    (hM : IsMartingaleNoiseModel v (stepsize T₀ (2 / 3)) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (sgdIter v (stepsize T₀ (2 / 3)) x₀ M t ω)‖ ^ 2 ∂μ ≤
      lastIterConstC₃ lam T₀ (constΓ₃ T₀ (2 / 3) σ x₀ μ xStar)
          (constΓ₄ lam T₀ (2 / 3) σ x₀ μ xStar) (constΓ₅ lam T₀ (2 / 3) σ x₀ μ xStar) *
        Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  refine Ex_le_of_eq_two_thirds_log_add_two hβ (constΓ₃_nonneg T₀ (2 / 3) σ x₀ μ xStar)
    (constΓ₄_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar) (constΓ₅_nonneg hv.1 T₀ (2 / 3) σ x₀ μ xStar)
    (Ex := fun k ↦ ∫ ω, ‖v (sgdIter v (stepsize T₀ (2 / 3)) x₀ M k ω)‖ ^ 2 ∂μ)
    (Ez := fun k ↦ ∫ ω, ‖v (modIter v (stepsize T₀ (2 / 3)) x₀ M k ω)‖ ^ 2 ∂μ)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) (fun k ↦ ?_) t
  exact (integral_norm_v_sgdIter_sq_le hv hβ hM hxStar k).trans_eq (by ring)

/-- **Theorem 3, Regime 3** ($b \in (2/3, 1)$, Appendix A-C, lines 511–534):
$\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le \frac{C_4}{(t+1)^{1-b}}$ for all $t \ge 0$. -/
theorem integral_norm_v_sgdIter_sq_le_of_two_thirds_lt [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b) (hb : 2 / 3 < b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) (t : ℕ) :
    ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
      lastIterConstC₄ lam T₀ b (constΓ₃ T₀ b σ x₀ μ xStar)
          (constΓ₄ lam T₀ b σ x₀ μ xStar) (constΓ₅ lam T₀ b σ x₀ μ xStar) /
        ((t : ℝ) + 1) ^ (1 - b) := by
  refine Ex_le_of_two_thirds_lt hβ hb (constΓ₃_nonneg T₀ b σ x₀ μ xStar)
    (constΓ₄_nonneg hv.1 T₀ b σ x₀ μ xStar) (constΓ₅_nonneg hv.1 T₀ b σ x₀ μ xStar)
    (Ex := fun k ↦ ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M k ω)‖ ^ 2 ∂μ)
    (Ez := fun k ↦ ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M k ω)‖ ^ 2 ∂μ)
    (sum_stepsize_mul_integral_norm_v_modIter_sq_le_constΓ₄ hv hβ hM hxStar)
    (fun _ _ hit ↦ integral_norm_v_modIter_sq_ge hv hβ hM hxStar hit) (fun k ↦ ?_) t
  exact (integral_norm_v_sgdIter_sq_le hv hβ hM hxStar k).trans_eq (by ring)

/-- **Theorem 3** (`\label{thm:last-iterate}`, Section IV, lines 312–324 & Appendix A-C,
lines 493–535): there exist $C_2, C_3, C_4 > 0$ such that
- for $b \in (1/2, 2/3)$ and all $t \ge 0$, $\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le
  \frac{C_2}{(t+1)^{2b-1}}$;
- for $b = 2/3$ and all $t \ge 1$, $\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le
  \frac{C_3 \log(t+1)}{(t+1)^{1/3}}$ (and for all $t \ge 0$ with $\log(t + 2)$);
- for $b \in (2/3, 1)$ and all $t \ge 0$, $\mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] \le
  \frac{C_4}{(t+1)^{1-b}}$. -/
theorem exists_pos_integral_norm_v_sgdIter_sq_le_piecewise [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hne : (nashEqSet v).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      (b < 2 / 3 → ∀ t : ℕ,
        ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₂ / ((t : ℝ) + 1) ^ (2 * b - 1)) ∧
      (b = 2 / 3 → ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₃ * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) ∧
      (b = 2 / 3 → ∀ t : ℕ,
        ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₃ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) ∧
      (2 / 3 < b → ∀ t : ℕ,
        ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₄ / ((t : ℝ) + 1) ^ (1 - b)) := by
  obtain ⟨xStar, hxStar⟩ := hne
  obtain ⟨Γ₃, hΓ₃_pos, hΓ₃⟩ := exists_pos_integral_norm_avgNoise_sq_le hv hβ hM hxStar
  obtain ⟨Γ₄, hΓ₄_pos, hΓ₄⟩ :=
    exists_pos_sum_stepsize_mul_integral_norm_v_modIter_sq_le hv hβ hM hxStar
  obtain ⟨Γ₅, hΓ₅_pos, hΓ₅⟩ := exists_pos_integral_norm_v_modIter_sq_ge hv hβ hM hxStar
  have hdiff : ∀ t i, i ≤ t →
      (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) -
        Γ₅ * (∑ j ∈ Finset.Ico i t, (stepsize T₀ b j) ^ 2) ≤
      ∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M i ω)‖ ^ 2 ∂μ := fun t i hit ↦ hΓ₅ t i hit
  have hx_le : ∀ t,
      ∫ ω, ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ) +
          (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t) := fun t ↦ by
    have hint_vz : Integrable
        (fun ω ↦ 2 * ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2) μ :=
      (integrable_norm_v_modIter_sq hv hM t).const_mul 2
    have hint_u : Integrable
        (fun ω ↦ (2 / lam ^ 2) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) μ :=
      (integrable_norm_avgNoise_sq hM t).const_mul (2 / lam ^ 2)
    have hmono := integral_mono (integrable_norm_v_sgdIter_sq hv hM t) (hint_vz.add hint_u)
      (norm_v_sgdIter_sq_le hv (stepsize T₀ b) x₀ M t)
    change _ ≤ ∫ ω, (2 * ‖v (modIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 +
        (2 / lam ^ 2) * ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2) ∂μ at hmono
    rw [integral_add hint_vz hint_u, integral_const_mul, integral_const_mul] at hmono
    have hu_le : (2 / lam ^ 2) * (∫ ω, ‖avgNoise (stepsize T₀ b) M t ω‖ ^ 2 ∂μ) ≤
        (2 / lam ^ 2) * (Γ₃ * stepsize T₀ b t) :=
      mul_le_mul_of_nonneg_left (hΓ₃ t).2 (by positivity)
    linarith
  by_cases hb1 : b < 2 / 3
  · refine ⟨lastIterConstC₂ lam T₀ b Γ₃ Γ₄ Γ₅,
      lastIterConstC₂_pos hβ.T₀_pos hb1 hΓ₃_pos.le hΓ₄_pos hΓ₅_pos.le,
      1, zero_lt_one, 1, zero_lt_one, fun _ t ↦ ?_, fun h ↦ absurd h hb1.ne,
      fun h ↦ absurd h hb1.ne, fun h ↦ absurd h (not_lt.mpr hb1.le)⟩
    exact Ex_le_of_lt_two_thirds hβ hb1 hΓ₃_pos.le hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff hx_le t
  · by_cases hb2 : b = 2 / 3
    · subst hb2
      refine ⟨1, zero_lt_one, lastIterConstC₃ lam T₀ Γ₃ Γ₄ Γ₅,
        lastIterConstC₃_pos hβ.T₀_pos hΓ₃_pos.le hΓ₄_pos hΓ₅_pos.le,
        1, zero_lt_one, fun h ↦ absurd h (lt_irrefl _), fun _ t ht ↦ ?_, fun _ t ↦ ?_,
        fun h ↦ absurd h (lt_irrefl _)⟩
      · exact Ex_le_of_eq_two_thirds hβ hΓ₃_pos.le hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff hx_le ht
      · exact Ex_le_of_eq_two_thirds_log_add_two hβ hΓ₃_pos.le hΓ₄_pos.le hΓ₅_pos.le
          hΓ₄ hdiff hx_le t
    · have hb3 : 2 / 3 < b := lt_of_le_of_ne (not_lt.mp hb1) (Ne.symm hb2)
      refine ⟨1, zero_lt_one, 1, zero_lt_one, lastIterConstC₄ lam T₀ b Γ₃ Γ₄ Γ₅,
        lastIterConstC₄_pos hβ.T₀_pos hβ.b_lt_one hΓ₃_pos.le hΓ₄_pos hΓ₅_pos.le,
        fun h ↦ absurd h (not_lt.mpr hb3.le), fun h ↦ absurd h hb2,
        fun h ↦ absurd h hb2, fun _ t ↦ ?_⟩
      exact Ex_le_of_two_thirds_lt hβ hb3 hΓ₃_pos.le hΓ₄_pos.le hΓ₅_pos.le hΓ₄ hdiff hx_le t

/-- Continuous-game (`ContinuousGame N d`) corollary of **Theorem 3**. -/
theorem exists_pos_lastIter_piecewise_of_gameGrad {N d : ℕ} [IsProbabilityMeasure μ]
    (G : ContinuousGame N d) (hv : IsCocoerciveGameOp lam G.gameGrad)
    (hne : (nashEqSet G.gameGrad).Nonempty) (hβ : IsAdmissibleStepsize lam T₀ b)
    {x₀ : Ω → ProfileSpace N d} {M : ℕ → Ω → ProfileSpace N d}
    (hM : IsMartingaleNoiseModel G.gameGrad (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      (b < 2 / 3 → ∀ t : ℕ,
        ∫ ω, ‖G.gameGrad (sgdIter G.gameGrad (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₂ / ((t : ℝ) + 1) ^ (2 * b - 1)) ∧
      (b = 2 / 3 → ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖G.gameGrad (sgdIter G.gameGrad (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₃ * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) ∧
      (b = 2 / 3 → ∀ t : ℕ,
        ∫ ω, ‖G.gameGrad (sgdIter G.gameGrad (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₃ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) ∧
      (2 / 3 < b → ∀ t : ℕ,
        ∫ ω, ‖G.gameGrad (sgdIter G.gameGrad (stepsize T₀ b) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₄ / ((t : ℝ) + 1) ^ (1 - b)) :=
  exists_pos_integral_norm_v_sgdIter_sq_le_piecewise hv hne hβ hM

end LastIterateRate

/-! ### 4. Concrete Instantiations on Section II-A Benchmark Games -/

section ConcreteWitnesses

/-- End-to-end almost-sure convergence and $\mathcal{O}(\log(t+2)/(t+1)^{1/3})$ last-iterate
guarantee on the two-player non-separable quadratic game `quadGrad twoPlayerQuadMatrix`
(Section II-A.1) with $\lambda = 1/2$, $T_0 = 4$, $b = 2/3$, and any affine-variance martingale
noise model. -/
theorem ae_tendsto_infDist_twoPlayerQuadMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {σ : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {M : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hM : IsMartingaleNoiseModel (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M ℱ μ σ) :
    (∀ᵐ ω ∂μ, ∃ xStar ∈ nashEqSet (quadGrad twoPlayerQuadMatrix),
      Tendsto (fun t ↦ sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M t ω)
        atTop (𝓝 xStar)) ∧
    (∃ C₃ > 0, ∀ t : ℕ,
      ∫ ω, ‖quadGrad twoPlayerQuadMatrix
          (sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M t ω)‖ ^ 2 ∂μ ≤
        C₃ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
  have hv := isCocoerciveGameOp_twoPlayerQuadMatrix
  have hne := nonempty_nashEqSet_twoPlayerQuadMatrix
  have hβ := isAdmissibleStepsize_half_four_two_thirds
  have hsep : TopologicalSpace.SeparableSpace (nashEqSet (quadGrad twoPlayerQuadMatrix)) :=
    inferInstance
  refine ⟨ae_exists_mem_nashEqSet_and_tendsto hsep hv hne hβ hM, ?_⟩
  obtain ⟨-, -, C₃, hC₃_pos, -, -, -, -, hbd, -⟩ :=
    exists_pos_integral_norm_v_sgdIter_sq_le_piecewise hv hne hβ hM
  exact ⟨C₃, hC₃_pos, hbd rfl⟩

/-- End-to-end time-average and last-iterate mean-square convergence witness on the $N$-player
aggregate potential game `aggregateContinuousGame N φ γ` (Section II-A.2) with $\gamma = 1$,
$N \ge 1$, $\lambda = 1 / N$, $b = 2/3$, and deterministic or martingale noise. -/
theorem lastIter_aggregateContinuousGame {N d : ℕ} [NeZero N] (φ : ActionSpace d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (xInit : ProfileSpace N d) :
    let G := aggregateContinuousGame N φ 1
    let lam : ℝ := 1 / (1 * (N : ℝ))
    let T₀ : ℝ := max 1 (max (lam ^ (-(1 / (2 / 3 : ℝ))))
      ((2 * (2 / 3 : ℝ)) ^ (1 / (1 - (2 / 3 : ℝ)))))
    ∃ C₃ > 0, ∀ t : ℕ,
      ∫ ω, ‖G.gameGrad (sgdIter G.gameGrad (stepsize T₀ (2 / 3))
          (fun _ : Ω ↦ xInit) (0 : ℕ → Ω → ProfileSpace N d) t ω)‖ ^ 2 ∂μ ≤
        C₃ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  intro G lam T₀
  have hv_agg : IsCocoerciveGameOp lam (aggregateGrad (N := N) φ 1) :=
    isCocoerciveGameOp_aggregateGrad φ one_pos
  have hv : IsCocoerciveGameOp lam G.gameGrad := by
    rwa [show G.gameGrad = aggregateGrad (N := N) φ 1 from
      funext (aggregateContinuousGame_gameGrad N φ 1)]
  have hne : (nashEqSet G.gameGrad).Nonempty := by
    rw [show G.gameGrad = aggregateGrad (N := N) φ 1 from
      funext (aggregateContinuousGame_gameGrad N φ 1)]
    exact nonempty_nashEqSet_aggregateGrad φ one_pos
  have hlam : 0 < lam := by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    exact one_div_pos.mpr (mul_pos one_pos hN)
  have hβ : IsAdmissibleStepsize lam T₀ (2 / 3) :=
    isAdmissibleStepsize_max (b := 2 / 3) hlam (by norm_num) (by norm_num)
  have hM := isMartingaleNoiseModel_zero G.gameGrad (stepsize T₀ (2 / 3)) xInit ℱ (μ := μ)
  obtain ⟨-, -, C₃, hC₃_pos, -, -, -, -, hbd, -⟩ :=
    exists_pos_lastIter_piecewise_of_gameGrad G hv hne hβ hM
  exact ⟨C₃, hC₃_pos, hbd rfl⟩

/-- Compiling counterexample to the literal $t \ge 0$ quantifier in Theorem 3 for $b = 2/3$
(`\frac{C_3 \log(t + 1)}{(t + 1)^{1/3}}`) on the
Section II-A.1 two-player quadratic game `quadGrad twoPlayerQuadMatrix` with $\lambda = 1/2$,
$T_0 = 4$, and initial profile $x_0(\omega) = (1, 1) = \text{twoPlayerEigenvectorNegTwo} \notin
\mathcal{X}^*$: all standing assumptions hold, yet at $t = 0$ the RHS vanishes while the LHS is
strictly positive. -/
theorem not_exists_pos_lastIter_log_add_one_at_zero_twoPlayerQuadMatrix
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) :
    IsCocoerciveGameOp (1 / 2) (quadGrad twoPlayerQuadMatrix) ∧
    (nashEqSet (quadGrad twoPlayerQuadMatrix)).Nonempty ∧
    IsAdmissibleStepsize (1 / 2) 4 (2 / 3) ∧
    IsMartingaleNoiseModel (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3))
      (fun _ : Ω ↦ twoPlayerEigenvectorNegTwo) (0 : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) ℱ μ 0 ∧
    (¬ ∃ C₃ > 0, ∀ t : ℕ,
      ∫ ω, ‖quadGrad twoPlayerQuadMatrix
          (sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3))
            (fun _ : Ω ↦ twoPlayerEigenvectorNegTwo)
            (0 : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) t ω)‖ ^ 2 ∂μ ≤
        C₃ * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
  refine ⟨isCocoerciveGameOp_twoPlayerQuadMatrix, nonempty_nashEqSet_twoPlayerQuadMatrix,
    isAdmissibleStepsize_half_four_two_thirds,
    isMartingaleNoiseModel_zero _ _ twoPlayerEigenvectorNegTwo ℱ, ?_⟩
  rintro ⟨C₃, -, hbd⟩
  have h0 := hbd 0
  have hne0 : quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorNegTwo ≠ 0 := by
    rw [quadGrad_twoPlayerEigenvectorNegTwo]
    exact smul_ne_zero (by norm_num) twoPlayerEigenvectorNegTwo_ne_zero
  have hpos : 0 < ‖quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorNegTwo‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne0)
  simp only [sgdIter_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
    CharP.cast_eq_zero, zero_add, Real.log_one, mul_zero, zero_div] at h0
  linarith

/-- Compiling counterexample to the literal $t \ge 0$ quantifier in Lemma 5 for $b = 2/3$
(`\frac{\Gamma_7 \log(t + 1)}{(t + 1)^{1/3}}`)
on `quadGrad twoPlayerQuadMatrix` with $\lambda = 1/2$, $T_0 = 4$, and initial profile
$x_0(\omega) = (1, 1) = \text{twoPlayerEigenvectorNegTwo} \notin \mathcal{X}^*$: all standing
assumptions hold, yet at $t = 0$ the RHS vanishes while the LHS is strictly positive. -/
theorem not_exists_pos_modLastIter_log_add_one_at_zero_twoPlayerQuadMatrix
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) :
    IsCocoerciveGameOp (1 / 2) (quadGrad twoPlayerQuadMatrix) ∧
    (nashEqSet (quadGrad twoPlayerQuadMatrix)).Nonempty ∧
    IsAdmissibleStepsize (1 / 2) 4 (2 / 3) ∧
    IsMartingaleNoiseModel (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3))
      (fun _ : Ω ↦ twoPlayerEigenvectorNegTwo) (0 : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) ℱ μ 0 ∧
    (¬ ∃ Γ₇ > 0, ∀ t : ℕ,
      ∫ ω, ‖quadGrad twoPlayerQuadMatrix
          (modIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3))
            (fun _ : Ω ↦ twoPlayerEigenvectorNegTwo)
            (0 : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) t ω)‖ ^ 2 ∂μ ≤
        Γ₇ * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
  refine ⟨isCocoerciveGameOp_twoPlayerQuadMatrix, nonempty_nashEqSet_twoPlayerQuadMatrix,
    isAdmissibleStepsize_half_four_two_thirds,
    isMartingaleNoiseModel_zero _ _ twoPlayerEigenvectorNegTwo ℱ, ?_⟩
  rintro ⟨Γ₇, -, hbd⟩
  have h0 := hbd 0
  have hne0 : quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorNegTwo ≠ 0 := by
    rw [quadGrad_twoPlayerEigenvectorNegTwo]
    exact smul_ne_zero (by norm_num) twoPlayerEigenvectorNegTwo_ne_zero
  have hpos : 0 < ‖quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorNegTwo‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne0)
  simp only [modIter_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
    CharP.cast_eq_zero, zero_add, Real.log_one, mul_zero, zero_div] at h0
  linarith

private noncomputable def fairCoinBoolFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinBoolMeasure :
    IsProbabilityMeasure fairCoinBoolMeasure where
  measure_univ := by
    simp only [fairCoinBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private noncomputable def unitScaleRademacherNoise : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, true => (1 + ‖twoPlayerEigenvectorZero‖)⁻¹ • twoPlayerEigenvectorZero
  | 0, false => -((1 + ‖twoPlayerEigenvectorZero‖)⁻¹ • twoPlayerEigenvectorZero)
  | _ + 1, _ => 0

/-- Jointly satisfiable, non-degenerate stochastic intended-domain witness with strictly positive
noise scale $\sigma = 1 > 0$, non-zero martingale difference noise $M \neq 0$, and initial
profile $x_0 \notin \mathcal{X}^*$ on `quadGrad twoPlayerQuadMatrix`, simultaneously realizing
Theorems 1, 2, and 3. -/
theorem exists_nonzero_noise_twoPlayerQuadMatrix_convergence :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (x₀ : Bool → EuclideanSpace ℝ (Fin 2)) (M : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ ω, x₀ ω ∉ nashEqSet (quadGrad twoPlayerQuadMatrix)) ∧
      M ≠ 0 ∧
      IsCocoerciveGameOp (1 / 2) (quadGrad twoPlayerQuadMatrix) ∧
      (nashEqSet (quadGrad twoPlayerQuadMatrix)).Nonempty ∧
      IsAdmissibleStepsize (1 / 2) 4 (2 / 3) ∧
      IsMartingaleNoiseModel (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M ℱ μ 1 ∧
      (∀ᵐ ω ∂μ, ∃ xStar ∈ nashEqSet (quadGrad twoPlayerQuadMatrix),
        Tendsto (fun t ↦ sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M t ω)
          atTop (𝓝 xStar)) ∧
      (∃ C₁ > 0, ∀ t : ℕ,
        (1 / ((t : ℝ) + 1)) * (∑ i ∈ Finset.range (t + 1),
          ∫ ω, ‖quadGrad twoPlayerQuadMatrix
            (sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M i ω)‖ ^ 2 ∂μ) ≤
          C₁ / ((t : ℝ) + 1) ^ (1 - (2 / 3 : ℝ))) ∧
      (∃ C₃ > 0, ∀ t : ℕ,
        ∫ ω, ‖quadGrad twoPlayerQuadMatrix
            (sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3)) x₀ M t ω)‖ ^ 2 ∂μ ≤
          C₃ * Real.log ((t : ℝ) + 2) / ((t : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
  let : IsProbabilityMeasure fairCoinBoolMeasure := isProbabilityMeasure_fairCoinBoolMeasure
  let x₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ twoPlayerEigenvectorNegTwo
  have hx₀_out : ∀ ω, x₀ ω ∉ nashEqSet (quadGrad twoPlayerQuadMatrix) := fun _ hmem ↦ by
    rw [mem_nashEqSet_iff, quadGrad_twoPlayerEigenvectorNegTwo] at hmem
    exact smul_ne_zero (by norm_num) twoPlayerEigenvectorNegTwo_ne_zero hmem
  have hM_ne : unitScaleRademacherNoise ≠ 0 := by
    intro h0
    have htrue : unitScaleRademacherNoise 0 true = 0 := congrArg (fun f ↦ f 0 true) h0
    have hpos_inv : (1 + ‖twoPlayerEigenvectorZero‖)⁻¹ ≠ 0 :=
      inv_ne_zero (by linarith [norm_nonneg twoPlayerEigenvectorZero])
    exact smul_ne_zero hpos_inv twoPlayerEigenvectorZero_ne_zero htrue
  have hsm_top : ∀ f : Bool → EuclideanSpace ℝ (Fin 2), StronglyMeasurable[⊤] f := fun f ↦ by
    have hEq : f = fun b ↦ if b then f true else f false := by ext b; cases b <;> rfl
    rw [hEq]
    exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const
  have hMD : MeasureTheory.IsMartingaleDifference unitScaleRademacherNoise
      fairCoinBoolFiltration fairCoinBoolMeasure := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨fun n ↦ by cases n <;> exact hsm_top _, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change fairCoinBoolMeasure[unitScaleRademacherNoise 0 | ⊥] =ᵐ[fairCoinBoolMeasure] 0
      rw [condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [fairCoinBoolMeasure, integral_add_measure
          (Integrable.smul_measure Integrable.of_finite (by simp))
          (Integrable.smul_measure Integrable.of_finite (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp only [unitScaleRademacherNoise, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_neg,
        Pi.zero_apply]
      abel
    | succ k =>
      rw [show unitScaleRademacherNoise (k + 1) = 0 by ext ω i; rfl, condExp_zero]
  have hnorm_le_one_pt :
      ‖(1 + ‖twoPlayerEigenvectorZero‖)⁻¹ • twoPlayerEigenvectorZero‖ ≤ 1 := by
    have hden_pos : 0 < 1 + ‖twoPlayerEigenvectorZero‖ := by
      linarith [norm_nonneg twoPlayerEigenvectorZero]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_mul_le_one₀ hden_pos]
    linarith
  have hnorm_le_one : ‖(1 + ‖twoPlayerEigenvectorZero‖)⁻¹ • twoPlayerEigenvectorZero‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((1 + ‖twoPlayerEigenvectorZero‖)⁻¹ • twoPlayerEigenvectorZero)]
  have hM : IsMartingaleNoiseModel (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3))
      x₀ unitScaleRademacherNoise fairCoinBoolFiltration fairCoinBoolMeasure 1 := by
    refine ⟨zero_le_one, stronglyMeasurable_const, memLp_const twoPlayerEigenvectorNegTwo,
      hMD, fun t ↦ MemLp.of_bound
        (hsm_top (unitScaleRademacherNoise t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_), fun t ↦ ?_⟩
    · cases t with
      | zero => cases ω <;> simpa [unitScaleRademacherNoise] using hnorm_le_one_pt
      | succ k => simp [unitScaleRademacherNoise]
    cases t with
    | zero =>
      have hsq_const : (fun ω : Bool ↦ ‖unitScaleRademacherNoise 0 ω‖ ^ 2) =
          fun _ ↦ ‖(1 + ‖twoPlayerEigenvectorZero‖)⁻¹ • twoPlayerEigenvectorZero‖ ^ 2 := by
        ext ω
        cases ω <;> simp [unitScaleRademacherNoise]
      rw [hsq_const, condExp_const (fairCoinBoolFiltration.le 0)]
      exact ae_of_all _ fun ω ↦ by
        simp only [one_pow, one_mul]
        linarith [sq_nonneg ‖sgdIter (quadGrad twoPlayerQuadMatrix) (stepsize 4 (2 / 3))
          x₀ unitScaleRademacherNoise 0 ω‖]
    | succ k =>
      have hzero : (fun ω : Bool ↦ ‖unitScaleRademacherNoise (k + 1) ω‖ ^ 2) = 0 := by
        ext ω; simp [unitScaleRademacherNoise]
      rw [hzero, condExp_zero]
      exact ae_of_all _ fun ω ↦ by simp only [Pi.zero_apply, one_pow, one_mul]; positivity
  have hv := isCocoerciveGameOp_twoPlayerQuadMatrix
  have hne := nonempty_nashEqSet_twoPlayerQuadMatrix
  have hβ := isAdmissibleStepsize_half_four_two_thirds
  obtain ⟨has, hlast⟩ := ae_tendsto_infDist_twoPlayerQuadMatrix hM
  have havg := exists_pos_time_avg_integral_norm_v_sgdIter_sq_le hv hne hβ hM
  exact ⟨fairCoinBoolMeasure, fairCoinBoolFiltration, x₀, unitScaleRademacherNoise,
    isProbabilityMeasure_fairCoinBoolMeasure, hx₀_out, hM_ne, hv, hne, hβ, hM, has, havg, hlast⟩

end ConcreteWitnesses

end Papers.arxiv_2604_19065
