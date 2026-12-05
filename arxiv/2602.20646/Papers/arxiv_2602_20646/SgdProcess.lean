module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.PassFiltrations

/-!
# Multi-Step Perturbed SGD Stochastic Process Setup

This module formalizes the complete multi-step stochastic SGD process filtration `HasSgdProcess` of
`arXiv:2602.20646v1` (`main.tex:403, 448–454`), derives adaptedness (`measurable_pertSgdIter`)
and `L²` integrability (`integrable_sq_pertSgdIter`) of the perturbed SGD iterate sequence
`pertSgdIter`, and constructs `HasPassFiltrations` and `HasIterGradOracle` along the trajectory
under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2602_20646.HasSgdProcess`: multi-step causal filtration setup with i.i.d.
  samples `x t ~ dataDist` independent of history `ℱ t`.
* `Papers.arxiv_2602_20646.HasSgdProcess.measurable_pertSgdIter`: adaptedness of `w^(t)` to `ℱ t`.
* `Papers.arxiv_2602_20646.HasSgdProcess.toHasPassFiltrations`: promotes `HasSgdProcess` to
  `HasPassFiltrations` along `pertSgdIter`.
* `Papers.arxiv_2602_20646.HasSgdProcess.integrable_sq_pertSgdIter`: propagated `L²`
  integrability of every perturbed SGD iterate `w^(t)`.
* `Papers.arxiv_2602_20646.HasSgdProcess.toHasIterGradOracle`: derives `HasIterGradOracle` along
  `pertSgdIter` from `HasSmoothLoss`, `HasOperatorSmoothness`, and `HasStochasticOracle`.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory

/-! ### Complete SGD trajectory filtration and oracle bridge -/

/-- Full multi-step stochastic SGD filtration setup (`main.tex:403, 448–454`):
`ℱ t ≤ 𝒢 t 0 ≤ ⋯ ≤ 𝒢 t N ≤ ℋ t (toDual N) ≤ ⋯ ≤ ℋ t (toDual 0) ≤ ℱ (t + 1)`, with fresh
i.i.d.-from-`dataDist` sample `x t` independent of `ℱ t`. -/
structure HasSgdProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ)
    (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
    (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
    (δ : ℕ → Ω → ForwardPert N d_y)
    (ε : ℕ → Ω → BackwardPert N d_y) : Prop where
  /-- History embeds into start of forward pass: `ℱ t ≤ 𝒢 t 0`. -/
  le_𝒢₀ : ∀ t, ℱ t ≤ 𝒢 t 0
  /-- End of forward pass embeds into start of backward pass: `𝒢 t N ≤ ℋ t (toDual N)`. -/
  𝒢_last_le_ℋ : ∀ t, 𝒢 t (Fin.last N) ≤ ℋ t (OrderDual.toDual (Fin.last N))
  /-- End of iteration `t` embeds into next history σ-algebra: `ℋ t (toDual 0) ≤ ℱ (t + 1)`. -/
  ℋ_zero_le_ℱ : ∀ t, ℋ t (OrderDual.toDual 0) ≤ ℱ (t + 1)
  /-- Sample `x t` is revealed before forward perturbations (`𝒢 t 0`-measurable). -/
  x_meas : ∀ t, Measurable[𝒢 t 0] (x t)
  /-- Forward perturbation `δ_i` is revealed at `𝒢 t i.succ`. -/
  δ_meas : ∀ t (i : Fin N), Measurable[𝒢 t i.succ] (fun ω ↦ δ t ω i)
  /-- Backward perturbation `ε_i` is revealed at `ℋ t (toDual i.castSucc)`. -/
  ε_meas : ∀ t (i : Fin N), Measurable[ℋ t (OrderDual.toDual i.castSucc)] (fun ω ↦ ε t ω i)
  /-- Each sample `x t` has marginal law `dataDist`. -/
  x_law : ∀ t, Measure.map (x t) P = dataDist
  /-- Each sample `x t` is independent of the iteration history `ℱ t`. -/
  x_indep : ∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (x t) inferInstance) (ℱ t) P

namespace HasSgdProcess

section Setup
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))} {P : @Measure Ω mΩ}
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
  {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}

/-- The perturbed SGD trajectory `pertSgdIter` is adapted to `ℱ`. -/
theorem measurable_pertSgdIter (hp : HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (hreg : Continuous (regGrad net)) (γ : ℝ) (w₀ : WeightSpace N d_w) :
    ∀ t, Measurable[ℱ t] (pertSgdIter net γ x δ ε w₀ t) := by
  intro t
  induction t with
  | zero =>
    have h0 : pertSgdIter net γ x δ ε w₀ 0 = fun _ ↦ w₀ :=
      funext fun ω ↦ pertSgdIter_zero _ _ _ _ _ _ ω
    rw [h0]
    exact measurable_const
  | succ t ih =>
    have hstep_filt : HasPassFiltrations P ℱ 𝒢 ℋ x (fun s ω ↦
        if s = t then pertSgdIter net γ x δ ε w₀ t ω else w₀) δ ε :=
      { le_𝒢₀ := hp.le_𝒢₀
        𝒢_last_le_ℋ := hp.𝒢_last_le_ℋ
        ℋ_zero_le := fun s ↦ (hp.ℋ_zero_le_ℱ s).trans (ℱ.le (s + 1))
        x_meas := hp.x_meas
        w_meas := fun s ↦ by
          by_cases hs : s = t
          · subst hs
            simpa only [↓reduceIte] using ih
          · simpa only [hs, ↓reduceIte] using measurable_const
        δ_meas := hp.δ_meas
        ε_meas := hp.ε_meas }
    have hwg := hstep_filt.measurable_pertWeightGrad hc t
    simp only [↓reduceIte] at hwg
    have hwt : Measurable[ℋ t (OrderDual.toDual 0)] (pertSgdIter net γ x δ ε w₀ t) :=
      ih.mono ((hp.le_𝒢₀ t).trans (((𝒢 t).mono (Fin.zero_le (Fin.last N))).trans
        ((hp.𝒢_last_le_ℋ t).trans ((ℋ t).mono
          (OrderDual.toDual_le_toDual.mpr (Fin.zero_le _)))))) le_rfl
    have hrg : Measurable[ℋ t (OrderDual.toDual 0)]
        (fun ω ↦ regGrad net (pertSgdIter net γ x δ ε w₀ t ω)) :=
      hreg.measurable.comp hwt
    have hstep : Measurable[ℋ t (OrderDual.toDual 0)]
        (pertSgdIter net γ x δ ε w₀ (t + 1)) := by
      have hfun : pertSgdIter net γ x δ ε w₀ (t + 1) = fun ω ↦
          pertSgdIter net γ x δ ε w₀ t ω -
            γ • (pertWeightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) +
              regGrad net (pertSgdIter net γ x δ ε w₀ t ω)) :=
        funext fun ω ↦ by rw [pertSgdIter_succ, pertSgdStep_def]
      rw [hfun]
      exact hwt.sub ((hwg.add hrg).const_smul γ)
    exact hstep.mono (hp.ℋ_zero_le_ℱ t) le_rfl

/-- Promote `HasSgdProcess` with `w = pertSgdIter net γ x δ ε w₀` to `HasPassFiltrations`. -/
theorem toHasPassFiltrations (hp : HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (hreg : Continuous (regGrad net)) (γ : ℝ) (w₀ : WeightSpace N d_w) :
    HasPassFiltrations P ℱ 𝒢 ℋ x (pertSgdIter net γ x δ ε w₀) δ ε :=
  { le_𝒢₀ := hp.le_𝒢₀
    𝒢_last_le_ℋ := hp.𝒢_last_le_ℋ
    ℋ_zero_le := fun t ↦ (hp.ℋ_zero_le_ℱ t).trans (ℱ.le (t + 1))
    x_meas := hp.x_meas
    w_meas := hp.measurable_pertSgdIter hc hreg γ w₀
    δ_meas := hp.δ_meas
    ε_meas := hp.ε_meas }

/-- Propagated `L²` integrability of the iterates `pertSgdIter net γ x δ ε w₀ t`. -/
theorem integrable_sq_pertSgdIter [IsProbabilityMeasure P] [IsProbabilityMeasure dataDist]
    (hp : HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε)
    {net : OperatorChain N d_y d_w} {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
    (hs : HasSmoothLoss net dataDist L_dl)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (hor : HasStochasticOracle net dataDist σ) (γ : ℝ) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    ∀ t, Integrable (fun ω ↦ ‖pertSgdIter net γ x δ ε w₀ t ω‖ ^ 2) P := by
  have hreg := continuous_regGrad_of_oracle hs hop hdN hor
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one hreg γ w₀
  intro t
  induction t with
  | zero =>
    simpa only [pertSgdIter_zero] using integrable_const _
  | succ t ih =>
    have hwg := hfilt.integrable_sq_pertWeightGrad hop hdN (hδ2 t) (hε2 t)
    have hsm_next :
        AEStronglyMeasurable (fun ω ↦ ‖pertSgdIter net γ x δ ε w₀ (t + 1) ω‖ ^ 2) P :=
      (((hfilt.w_meas (t + 1)).mono (ℱ.le (t + 1)) le_rfl).stronglyMeasurable.norm.pow
        2).aestronglyMeasurable
    let C₁ := ‖gradient (populationLoss net dataDist) 0‖ + Real.sqrt N * C_df * constCv N C_df
    have hdom : Integrable (fun ω ↦ 3 * ‖pertSgdIter net γ x δ ε w₀ t ω‖ ^ 2 +
        3 * γ ^ 2 * ‖pertWeightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)
          (δ t ω) (ε t ω)‖ ^ 2 +
        3 * γ ^ 2 * (2 * C₁ ^ 2 + 2 * L_dl ^ 2 * ‖pertSgdIter net γ x δ ε w₀ t ω‖ ^ 2)) P :=
      ((ih.const_mul 3).add (hwg.const_mul (3 * γ ^ 2))).add
        (((integrable_const (2 * C₁ ^ 2)).add (ih.const_mul (2 * L_dl ^ 2))).const_mul (3 * γ ^ 2))
    refine hdom.mono' hsm_next ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), pertSgdIter_succ, pertSgdStep_def,
      sub_eq_add_neg, smul_add, neg_add, ← neg_smul, ← neg_smul, ← add_assoc]
    have h3 := norm_add_three_sq_le_three
      (pertSgdIter net γ x δ ε w₀ t ω)
      (-γ • pertWeightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω))
      (-γ • regGrad net (pertSgdIter net γ x δ ε w₀ t ω))
    have hrg := norm_regGrad_le_of_oracle hs hop hdN hor (pertSgdIter net γ x δ ε w₀ t ω)
    have hrg_sq : ‖regGrad net (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ≤
        2 * C₁ ^ 2 + 2 * L_dl ^ 2 * ‖pertSgdIter net γ x δ ε w₀ t ω‖ ^ 2 := by
      have hnonneg : 0 ≤ C₁ + L_dl * ‖pertSgdIter net γ x δ ε w₀ t ω‖ := by
        dsimp only [C₁]
        have hcv := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hop.c_df_pos.le)
          (constCv_pos N C_df).le
        exact add_nonneg (add_nonneg (norm_nonneg _) hcv)
          (mul_nonneg hs.l_dl_pos.le (norm_nonneg _))
      have hsq : ‖regGrad net (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ≤
          (C₁ + L_dl * ‖pertSgdIter net γ x δ ε w₀ t ω‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr (by dsimp only [C₁]; linarith)
      nlinarith [sq_nonneg (C₁ - L_dl * ‖pertSgdIter net γ x δ ε w₀ t ω‖)]
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs] at h3
    nlinarith [sq_nonneg γ]

/-- Derive `HasIterGradOracle` along `pertSgdIter` from `HasSgdProcess`, `HasSmoothLoss`,
`HasOperatorSmoothness`, and `HasStochasticOracle`. -/
theorem toHasIterGradOracle [IsProbabilityMeasure P] [IsProbabilityMeasure dataDist]
    (hp : HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε)
    {net : OperatorChain N d_y d_w} {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
    (hs : HasSmoothLoss net dataDist L_dl)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (hor : HasStochasticOracle net dataDist σ) (γ : ℝ) (w₀ : WeightSpace N d_w)
    (hδ2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    HasIterGradOracle net dataDist P ℱ x (pertSgdIter net γ x δ ε w₀) σ := by
  have hreg := continuous_regGrad_of_oracle hs hop hdN hor
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one hreg γ w₀
  have hw_meas := hfilt.w_meas
  have hw2 := hp.integrable_sq_pertSgdIter hs hop hdN hor γ w₀ hδ2 hε2
  have hstep := fun t ↦ hor.condExp_grad_and_sq_dev_of_indep (ℱ.le t) hs hop hdN
    ((hp.x_meas t).mono (hfilt.𝒢_le t 0) le_rfl)
    (hp.x_law t) (hp.x_indep t) (hw_meas t) (hw2 t)
  exact
    { sigma_pos := hor.sigma_pos
      integrable_grad := fun t ↦ (hstep t).1
      integrable_sq_dev := fun t ↦ (hstep t).2.1
      condExp_grad_eq := fun t ↦ (hstep t).2.2.1
      condExp_sq_dev_le := fun t ↦ (hstep t).2.2.2 }

end Setup

end HasSgdProcess

end Papers.arxiv_2602_20646
