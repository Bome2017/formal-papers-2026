module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Papers.arxiv_2605_26547.Defs
public import Papers.arxiv_2605_26547.HarmonicSums
public import Papers.arxiv_2605_26547.StitchedProductMartingale
public import Papers.arxiv_2605_26547.SubGaussianNoise
public import Papers.arxiv_2605_26547.TrajectoryEvents
public import Papers.arxiv_2605_26547.WeightedScan

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_26547.FutureAngles
import Papers.arxiv_2605_26547.StochasticAlgorithm

/-!
# Time-Uniform Product-Linear Bound and Combined Good Event

Formalizes the time-uniform signed product-linear martingale bound
(`\label{lem:product_linear_uniform}`, `\eqref{eq:A_k_subg}`, `\eqref{eq:cE_Y}`,
`\eqref{eq:product_linear_uniform_bound}`) and the combined time-uniform auxiliary control event
`\mathcal G_T`.

## Main declarations

* `Papers.arxiv_2605_26547.zoAPi`: actual suffix-product variance proxy `A_K^\Pi`.
* `Papers.arxiv_2605_26547.zoLinearConst`: product-linear constant `C_Y = C_st(C) * √C_sg`.
* `Papers.arxiv_2605_26547.zoEventY`, `Papers.arxiv_2605_26547.zoProductEnvEvent`,
  `Papers.arxiv_2605_26547.zoEventL`: product-linear, product-envelope, and implication events.
* `Papers.arxiv_2605_26547.measureReal_product_linear_uniform`: time-uniform signed
  product-linear concentration bound.
* `Papers.arxiv_2605_26547.zoTimeScanConst`, `Papers.arxiv_2605_26547.zoEnvConst`,
  `Papers.arxiv_2605_26547.zoProdEnvConst`, `Papers.arxiv_2605_26547.zoLogLogConst`,
  `Papers.arxiv_2605_26547.zoGoodEvent`: combined time-uniform good event `\mathcal G_T`.
* `Papers.arxiv_2605_26547.measureReal_zoGoodEvent_ge_one_sub` and
  `Papers.arxiv_2605_26547.measureReal_time_uniform_controls`: `1 - δ` probability bound for
  `\mathcal G_T`.

## Source correspondence

* `\eqref{eq:A_k_subg}`, `\eqref{eq:cE_Y}`, `\label{lem:product_linear_uniform}`
  (`zo_hp_stochastic_subgaussian_arxiv.tex:L1254-1351`, `L3422-3499`).
* `\label{lem:time_uniform_controls}`, `\eqref{eq:c_del}`
  (`zo_hp_stochastic_subgaussian_arxiv.tex:L1625-1686`, `L3699-3882`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Product-Linear Definitions (`\eqref{eq:A_k_subg}`, `\eqref{eq:cE_Y}`) -/

section ProductLinearDefs

/-- Actual suffix-product variance proxy `A_K^\Pi` from `\eqref{eq:A_k_subg}`:
`∑ k < K, (Π_{K,k} ^ 2 / T_k ^ 2) * (⟪gradient f (x_k), u_k⟫ ^ 2 / ‖u_k‖ ^ 2)`. -/
def zoAPi {Ω Ξ : Type*} {d : ℕ} (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (e₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω) ^ 2 / zoTk k T₀ ^ 2 *
      (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2605_26547.zoAPi`. -/
theorem zoAPi_def {Ω Ξ : Type*} {d : ℕ} (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (e₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) (ω : Ω) :
    zoAPi μ T₀ f u ξ F α x₀ e₀ K ω =
      ∑ k ∈ Finset.range K,
        (zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω) ^ 2 / zoTk k T₀ ^ 2 *
          (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) := by
  rfl

/-- Nonnegativity `0 ≤ zoAPi ... K ω`. -/
theorem zoAPi_nonneg {Ω Ξ : Type*} {d : ℕ} (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (e₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) (ω : Ω) :
    0 ≤ zoAPi μ T₀ f u ξ F α x₀ e₀ K ω := by
  rw [zoAPi_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Product-linear constant `C_Y = C_st * √C_sg` (`\eqref{eq:cE_Y}`, `L1336`). -/
def zoLinearConst (C_st : ℝ) : ℝ :=
  C_st * Real.sqrt zoSgConst

/-- Defining formula for `Papers.arxiv_2605_26547.zoLinearConst`. -/
theorem zoLinearConst_def (C_st : ℝ) :
    zoLinearConst C_st = C_st * Real.sqrt zoSgConst := by
  rfl

/-- Positivity `0 < zoLinearConst C_st` when `0 < C_st`. -/
theorem zoLinearConst_pos {C_st : ℝ} (hC : 0 < C_st) : 0 < zoLinearConst C_st := by
  rw [zoLinearConst_def]
  exact mul_pos hC (Real.sqrt_pos.mpr (by linarith [zoSgConst_ge_one]))

/-- Product-linear concentration event `\cE_{Y_K}^\Pi(\bar A_K)` (`\eqref{eq:cE_Y}`):
`∑ k < K, Y_{K,k}^\Pi ≤ C_Y * σ * √(Abar K * G)`. -/
def zoEventY {Ω Ξ : Type*} {d : ℕ} (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C_Y σ : ℝ) (Abar : ℕ → ℝ) (G : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω ≤
    C_Y * σ * Real.sqrt (Abar K * G)}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventY`. -/
@[simp, grind =]
theorem mem_zoEventY_iff {Ω Ξ : Type*} {d : ℕ} {μ T₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {e₀ : EuclideanSpace ℝ (Fin d)} {C_Y σ : ℝ} {Abar : ℕ → ℝ} {G : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventY μ T₀ f F α x₀ u ξ e₀ C_Y σ Abar G K ↔
      ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω ≤
        C_Y * σ * Real.sqrt (Abar K * G) := by
  rfl

/-- Product-envelope event `\mathcal P_T(C_P)` (`L1308-1313`):
`P_K^{-2} ≤ (T + T₀) ^ C_P` for every `1 ≤ K ≤ T`. -/
def zoProductEnvEvent {Ω Ξ : Type*} {d : ℕ} (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C_P : ℝ) (T : ℕ) : Set Ω :=
  {ω | ∀ K, 1 ≤ K → K ≤ T →
    (∏ t ∈ Finset.range K,
      (1 - 2 * (d : ℝ) / zoTk t T₀ *
        zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀))⁻¹ ^ 2 ≤
      ((T : ℝ) + T₀) ^ C_P}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoProductEnvEvent`. -/
@[grind =]
theorem mem_zoProductEnvEvent_iff {Ω Ξ : Type*} {d : ℕ} {μ T₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {e₀ : EuclideanSpace ℝ (Fin d)} {C_P : ℝ} {T : ℕ} {ω : Ω} :
    ω ∈ zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ C_P T ↔
      ∀ K, 1 ≤ K → K ≤ T →
        (∏ t ∈ Finset.range K,
          (1 - 2 * (d : ℝ) / zoTk t T₀ *
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀))⁻¹ ^ 2 ≤
          ((T : ℝ) + T₀) ^ C_P := by
  rfl

/-- Product-linear implication event `\mathcal L_K(\bar A_K)` (`L1666-1671`):
`\cE_{Y_K}^\Pi(\bar A_K) ∪ {A_K^\Pi > \bar A_K}`. -/
def zoEventL {Ω Ξ : Type*} {d : ℕ} (μ T₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (e₀ : EuclideanSpace ℝ (Fin d)) (C_Y σ : ℝ) (Abar : ℕ → ℝ) (G : ℝ) (K : ℕ) : Set Ω :=
  zoEventY μ T₀ f F α x₀ u ξ e₀ C_Y σ Abar G K ∪
    {ω | Abar K < zoAPi μ T₀ f u ξ F α x₀ e₀ K ω}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoEventL`. -/
@[simp, grind =]
theorem mem_zoEventL_iff {Ω Ξ : Type*} {d : ℕ} {μ T₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {e₀ : EuclideanSpace ℝ (Fin d)} {C_Y σ : ℝ} {Abar : ℕ → ℝ} {G : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ zoEventL μ T₀ f F α x₀ u ξ e₀ C_Y σ Abar G K ↔
      ω ∈ zoEventY μ T₀ f F α x₀ u ξ e₀ C_Y σ Abar G K ∨
        Abar K < zoAPi μ T₀ f u ξ F α x₀ e₀ K ω := by
  rfl

end ProductLinearDefs

/-! ### 2. Time-Uniform Signed Product-Linear Bound -/

section ProductLinearUniform

private def fdApprox' {d : ℕ} {Ξ : Type*} (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) (i : Fin d) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (F (x + (n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1) ξ - F x ξ)

private def stochGradMeasApprox' {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    EReal.toReal (Filter.liminf (fun n : ℕ ↦ (fdApprox' F x ξ i n : EReal)) atTop)

private lemma measurable_stochGradMeasApprox' {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ stochGradMeasApprox' F p.1 p.2) := by
  have hfun : Measurable (fun (p : EuclideanSpace ℝ (Fin d) × Ξ) (i : Fin d) ↦
      EReal.toReal (Filter.liminf (fun n : ℕ ↦ (fdApprox' F p.1 p.2 i n : EReal)) atTop)) := by
    refine measurable_pi_iff.mpr fun i ↦ Measurable.ereal_toReal (Measurable.liminf fun n ↦ ?_)
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
        F (p.1 + (n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1) p.2) :=
      hF.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦ F p.1 p.2) :=
      hF.comp (measurable_fst.prodMk measurable_snd)
    exact (measurable_const.mul (h1.sub h2)).coe_real_ereal
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hfun

private lemma stochGradMeasApprox'_eq_gradient {d : ℕ} {Ξ : Type*}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ξ : Ξ}
    (hdiff : Differentiable ℝ (fun y ↦ F y ξ)) :
    stochGradMeasApprox' F x ξ = gradient (fun y ↦ F y ξ) x := by
  ext i
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (x + s • EuclideanSpace.single i (1 : ℝ)) ξ)
      ⟪gradient (fun y ↦ F y ξ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ 0 := by
    have hg' : HasFDerivAt (fun y ↦ F y ξ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient (fun y ↦ F y ξ) x))
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using (hdiff x).hasGradientAt.hasFDerivAt
    simpa [Function.comp_def] using (hg'.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  have hinner : ⟪gradient (fun y ↦ F y ξ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      gradient (fun y ↦ F y ξ) x i := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
  rw [hinner] at hcomp
  have hseq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop), Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hlim : Tendsto (fun n : ℕ ↦ fdApprox' F x ξ i n)
      atTop (𝓝 (gradient (fun y ↦ F y ξ) x i)) := by
    simpa [fdApprox', Function.comp_def, smul_eq_mul, inv_inv] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp hseq
  dsimp [stochGradMeasApprox']
  change EReal.toReal (Filter.liminf (fun n : ℕ ↦ (fdApprox' F x ξ i n : EReal)) atTop) = _
  rw [(EReal.tendsto_coe.mpr hlim).liminf_eq, EReal.toReal_coe]

private def zoNoiseApprox' {Ω Ξ : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω) -
    stochGradMeasApprox' F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)

private lemma measurable_zoNoiseApprox' {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s)) (k : ℕ) :
    Measurable[zoPreDirFiltration u ξ (k + 1)] (zoNoiseApprox' f F μ T₀ α x₀ u ξ k) := by
  have hx := (stronglyAdapted_zoStochIter (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hF_meas hu_meas hξ_meas k).measurable.mono ((zoPreDirFiltration u ξ).mono (Nat.le_succ k))
    le_rfl
  have hg := (stronglyMeasurable_gradient_zoStochIter (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hL hf hF_meas hu_meas hξ_meas k).measurable.mono
    ((zoPreDirFiltration u ξ).mono (Nat.le_succ k)) le_rfl
  have hξk := measurable_xi_zoPostStepFiltration u hξ_meas k
  rw [zoPostStepFiltration_apply] at hξk
  exact continuous_sub.measurable.comp (hg.prodMk
    ((measurable_stochGradMeasApprox' hF_meas).comp (hx.prodMk hξk)))

private lemma ae_eq_zoNoiseApprox' {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {ν : Measure Ξ} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ T₀ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {ξ : ℕ → Ω → Ξ} {L : ℝ}
    (hF_smooth : HasStochasticSmoothness ν L F) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P) (k : ℕ) :
    zoNoiseApprox' f F μ T₀ α x₀ u ξ k =ᵐ[P]
      fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω) := by
  rw [hasStochasticSmoothness_iff] at hF_smooth
  have hqmp : MeasureTheory.QuasiMeasurePreserving (ξ k) P ν :=
    ⟨(hξ_meas k).aemeasurable, by rw [(hξ_law k).map_eq]⟩
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae hqmp
    (hF_smooth.mono fun _ h ↦ h.differentiable)] with ω hω
  dsimp [zoNoiseApprox']; rw [zoStochNoise_apply, stochGradMeasApprox'_eq_gradient hω]

private lemma finset_sup'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (g : ι → ℝ) :
    s.sup' hs (fun k ↦ c * g k) = c * s.sup' hs g := by
  refine le_antisymm (Finset.sup'_le hs _ fun k hk ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' g hk) hc
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hs g
    rw [hmax]
    exact Finset.le_sup' (fun j ↦ c * g j) hk

/-- Time-uniform signed product-linear concentration bound (`\label{lem:product_linear_uniform}`,
`\eqref{eq:product_linear_uniform_bound}`). -/
theorem measureReal_product_linear_uniform
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    {L μ α T₀ δ_lin C_P C_log G σ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (_hα : 0 < α)
    (hT₀ : T₀ = zoStochT0 d L μ)
    (hδ0 : 0 < δ_lin) (hδ1 : δ_lin < 1)
    (hCP : 0 ≤ C_P) (hClog : 0 ≤ C_log)
    (hG : 1 + Real.log (1 / δ_lin) ≤ G)
    {Abar : ℕ → ℝ} (hAbar : ∀ K, 1 ≤ K → K ≤ T → 0 < Abar K)
    (hG_log : ∀ K, 1 ≤ K → K ≤ T →
      Real.log (1 + Real.log (Real.exp 1 +
        (((T : ℝ) + T₀) ^ C_P *
          (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar) / Abar K)) ≤ C_log * G)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (_hsc : StrongConvexOn Set.univ μ f)
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hF_meas : Measurable (Function.uncurry F))
    {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    let C_Y := zoLinearConst (zoStitchedConst C_log)
    P.real (zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ C_P T ∩
      {ω | ∃ K, 1 ≤ K ∧ K ≤ T ∧ zoAPi μ T₀ f u ξ F α x₀ e₀ K ω ≤ Abar K ∧
        C_Y * σ * Real.sqrt (Abar K * G) <
          ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω}) ≤ δ_lin := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos (by omega : 1 ≤ d) hL hμ
  have hσ_pos : 0 < σ := hF_subg.sigma_pos
  let ℋ := zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL.le hf hF_meas hu_meas hξ_meas
  let q : ℕ → Ω → ℝ := fun t ω ↦
    1 - 2 * (d : ℝ) / zoTk t T₀ *
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    (1 / zoTk k T₀ *
      (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ / ‖u k ω‖ ^ 2)) • u k ω
  let v : ℕ → Ω → ℝ := fun k ω ↦ zoSgConst * ‖z k ω‖ ^ 2
  let ϑ : ℕ → Ω → ℝ := fun k ω ↦
    ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω), z k ω⟫_ℝ
  let ϑApprox : ℕ → Ω → ℝ := fun k ω ↦
    ⟪zoNoiseApprox' f F μ T₀ α x₀ u ξ k ω, z k ω⟫_ℝ
  have hq_meas : ∀ k < T, StronglyMeasurable[ℋ k] (q k) := fun k hk ↦ by
    have hζ := stronglyMeasurable_zoDirProj_zoAngleEnlargedFiltration (T := T) (u := u) (ξ := ξ)
      (f := f) (F := F) (L := L) (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) (e₀ := e₀)
      hL.le hf hF_meas hu_meas hξ_meas le_rfl hk
    exact stronglyMeasurable_const.sub (hζ.const_mul (2 * (d : ℝ) / zoTk k T₀))
  have hq_mem : ∀ k < T, ∀ ω, 0 < q k ω ∧ q k ω ≤ 1 := fun k _ ω ↦ by
    have hζ_nn : 0 ≤ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ k ω) (u k ω) e₀ :=
      zoDirProj_nonneg _ _ _ _
    have hζ_le : zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ k ω) (u k ω) e₀ ≤ 1 :=
      zoDirProj_le_one _ _ _ he₀
    have hT₀_ge : 32 * (d : ℝ) ≤ T₀ := by
      rw [hT₀, zoStochT0_def, mul_div_assoc]
      have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
      have _hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hTk_ge : 32 * (d : ℝ) ≤ zoTk k T₀ := by
      rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have _hd_pos : (0 : ℝ) < d := by positivity
    have hTk_pos : 0 < zoTk k T₀ := zoTk_pos k hT₀_pos
    have hcoef_nn : 0 ≤ 2 * (d : ℝ) / zoTk k T₀ := by positivity
    have hcoef_le : 2 * (d : ℝ) / zoTk k T₀ ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hTk_pos (by norm_num)]
      linarith
    dsimp only [q]
    refine ⟨?_, ?_⟩
    · have hprod : 2 * (d : ℝ) / zoTk k T₀ *
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ k ω) (u k ω) e₀ ≤ 1 / 16 := by
        nlinarith
      linarith
    · nlinarith
  have hz_meas : ∀ k < T, StronglyMeasurable[ℋ k] (z k) := fun k hk ↦ by
    have hx := stronglyMeasurable_zoStochIter_zoAngleEnlargedFiltration (T := T) (u := u) (ξ := ξ)
      (f := f) (F := F) (L := L) (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) (e₀ := e₀)
      hL.le hf hF_meas hu_meas hξ_meas k
    have hg : StronglyMeasurable[ℋ k]
        (fun ω ↦ gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω)) :=
      (hf.continuous_gradient hL.le).comp_stronglyMeasurable hx
    have hu_k := stronglyMeasurable_u_zoAngleEnlargedFiltration (T := T) (u := u) (ξ := ξ)
      (f := f) (F := F) (L := L) (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) (e₀ := e₀)
      hL.le hf hF_meas hu_meas hξ_meas hk
    have hsc_m : Measurable[ℋ k] (fun ω ↦ 1 / zoTk k T₀ *
        (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ / ‖u k ω‖ ^ 2)) := by
      let _ : MeasurableSpace Ω := ℋ k
      have hnum : Measurable (fun ω ↦ ⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ) :=
        continuous_inner.measurable.comp (hg.measurable.prodMk hu_k.measurable)
      have hden : Measurable (fun ω ↦ ‖u k ω‖ ^ 2) :=
        (continuous_norm.measurable.comp hu_k.measurable).pow_const 2
      exact measurable_const.mul (hnum.div hden)
    exact hsc_m.stronglyMeasurable.smul hu_k
  have hv_meas : ∀ k < T, StronglyMeasurable[ℋ k] (v k) := fun k hk ↦ by
    have hnorm := (continuous_norm.comp_stronglyMeasurable (hz_meas k hk)).pow 2
    exact hnorm.const_mul zoSgConst
  have hv_nonneg : ∀ k < T, ∀ ω, 0 ≤ v k ω := fun k _ ω ↦ by
    have hsg : 0 ≤ zoSgConst := by linarith [zoSgConst_ge_one]
    exact mul_nonneg hsg (sq_nonneg _)
  have hϑA_meas : ∀ k < T, StronglyMeasurable[ℋ (k + 1)] (ϑApprox k) := fun k hk ↦ by
    have he_post : Measurable[zoPostStepFiltration u ξ k]
        (zoNoiseApprox' f F μ T₀ α x₀ u ξ k) := by
      rw [zoPostStepFiltration_apply]
      exact measurable_zoNoiseApprox' hL.le hf hF_meas hu_meas hξ_meas k
    have he_ℋ : StronglyMeasurable[ℋ (k + 1)] (zoNoiseApprox' f F μ T₀ α x₀ u ξ k) :=
      he_post.stronglyMeasurable.mono
        (zoPostStepFiltration_le_zoAngleEnlargedFiltration_succ hL.le hf hF_meas hu_meas hξ_meas k)
    have hz_succ : StronglyMeasurable[ℋ (k + 1)] (z k) :=
      (hz_meas k hk).mono (ℋ.mono (Nat.le_succ k))
    exact continuous_inner.comp_stronglyMeasurable (he_ℋ.prodMk hz_succ)
  have hϑ_ae : ∀ k < T, ϑApprox k =ᵐ[P] ϑ k := fun k _ ↦ by
    filter_upwards [ae_eq_zoNoiseApprox' f F μ T₀ α x₀ u hF_smooth hξ_meas hξ_law k] with ω hω
    dsimp [ϑApprox, ϑ]
    rw [hω]
  have hϑA_exp : ∀ k < T, ∀ θ : Ω → ℝ, StronglyMeasurable[ℋ k] θ →
      Integrable (fun ω ↦ Real.exp (θ ω * ϑApprox k ω - θ ω ^ 2 * σ ^ 2 * v k ω)) P ∧
      P[fun ω ↦ Real.exp (θ ω * ϑApprox k ω - θ ω ^ 2 * σ ^ 2 * v k ω) | ℋ k] ≤ᵐ[P]
        fun _ ↦ 1 := by
    intro k hk θ hθ
    have hbase := condExp_exp_mul_inner_sub_le_zoAngleEnlargedFiltration hd he₀ hL.le hf hF_meas
      hF_smooth hF_unbiased hF_subg hu_meas hξ_meas hu_law hξ_law hindep T k hk hθ
      (hz_meas k hk)
    have hae_fun : (fun ω ↦ Real.exp (θ ω * ϑApprox k ω - θ ω ^ 2 * σ ^ 2 * v k ω)) =ᵐ[P]
        fun ω ↦ Real.exp (θ ω * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
          (ξ k ω), z k ω⟫_ℝ - zoSgConst * θ ω ^ 2 * σ ^ 2 * ‖z k ω‖ ^ 2) := by
      filter_upwards [hϑ_ae k hk] with ω hω
      dsimp only [v]
      rw [hω]
      congr 1
      dsimp only [ϑ]
      ring
    refine ⟨hbase.1.congr hae_fun.symm, ?_⟩
    exact (condExp_congr_ae hae_fun).le.trans hbase.2
  let Abar' : ℕ → ℝ := fun K ↦ zoSgConst * Abar K
  have hsg_pos : 0 < zoSgConst := by linarith [zoSgConst_ge_one]
  have hAbar' : ∀ K, 1 ≤ K → K ≤ T → 0 < Abar' K := fun K hK1 hKT ↦
    mul_pos hsg_pos (hAbar K hK1 hKT)
  have hG_log' : ∀ K, 1 ≤ K → K ≤ T →
      Real.log (1 + Real.log (Real.exp 1 +
        (((T : ℝ) + T₀) ^ C_P *
          (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar') / Abar' K)) ≤
        C_log * G := by
    intro K hK1 hKT
    have hsup : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar' =
        zoSgConst * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar :=
      finset_sup'_const_mul (Finset.Icc 1 T) (Finset.nonempty_Icc.mpr hT) hsg_pos.le Abar
    rw [hsup]
    have hdiv : ((T : ℝ) + T₀) ^ C_P *
        (zoSgConst * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar) /
        (zoSgConst * Abar K) =
        ((T : ℝ) + T₀) ^ C_P *
          (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K := by
      field_simp [hsg_pos.ne']
    rw [hdiv]
    exact hG_log K hK1 hKT
  have hmg := measureReal_stitched_product_mg hT hT₀_pos hCP hσ_pos hδ0 hδ1 hClog hG
    hq_meas hq_mem hv_meas hv_nonneg hϑA_meas hϑA_exp hAbar' hG_log'
    (zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ C_P T)
    (fun ω hω K hK1 hKT ↦ (mem_zoProductEnvEvent_iff.mp hω) K hK1 hKT)
  have hv_eq : ∀ k < T, ∀ ω,
      v k ω = zoSgConst / zoTk k T₀ ^ 2 *
        (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) := by
    intro k _ ω
    dsimp only [v, z]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hu0 : u k ω = 0
    · simp [hu0]
    · have hu2 : ‖u k ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
      field_simp [hu2]
  have hactual_eq : ∀ ω, ∀ K, 1 ≤ K → K ≤ T → ∀ k ∈ Finset.range K,
      zoProdPrefix q K ω / zoProdPrefix q (k + 1) ω =
        zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω := by
    intro ω K _ hKT k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hP_pos : 0 < zoProdPrefix q (k + 1) ω :=
      zoProdPrefix_pos (Nat.succ_le_of_lt (lt_of_lt_of_le hk_lt hKT))
        (fun t ht ω' ↦ (hq_mem t ht ω').1) ω
    have hsplit : zoProdPrefix q K ω =
        zoProdPrefix q (k + 1) ω * zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω := by
      rw [zoActualProd_def]
      change ∏ t ∈ Finset.range K, q t ω =
        (∏ t ∈ Finset.range (k + 1), q t ω) * ∏ t ∈ Finset.Ico (k + 1) K, q t ω
      exact (Finset.prod_range_mul_prod_Ico (fun t ↦ q t ω) (Nat.succ_le_of_lt hk_lt)).symm
    rw [hsplit, mul_div_cancel_left₀ _ hP_pos.ne']
  have hvar_eq : ∀ ω, ∀ K, 1 ≤ K → K ≤ T →
      zoStitchedVar q v K ω = zoSgConst * zoAPi μ T₀ f u ξ F α x₀ e₀ K ω := by
    intro ω K hK1 hKT
    rw [zoAPi_def]
    change zoProdPrefix q K ω ^ 2 * ∑ k ∈ Finset.range K, v k ω / zoProdPrefix q (k + 1) ω ^ 2 = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkT : k < T := lt_of_lt_of_le (Finset.mem_range.mp hk) hKT
    have hact := hactual_eq ω K hK1 hKT k hk
    calc zoProdPrefix q K ω ^ 2 * (v k ω / zoProdPrefix q (k + 1) ω ^ 2)
        = (zoProdPrefix q K ω / zoProdPrefix q (k + 1) ω) ^ 2 * v k ω := by ring
      _ = zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ^ 2 * v k ω := by rw [hact]
      _ = zoSgConst * (zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω ^ 2 / zoTk k T₀ ^ 2 *
            (⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ k ω), u k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)) := by
          rw [hv_eq k hkT ω]; ring
  have hsum_eq : ∀ ω, ∀ K, 1 ≤ K → K ≤ T →
      zoStitchedSum q ϑ K ω =
        ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω := by
    intro ω K hK1 hKT
    change zoProdPrefix q K ω * ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hact := hactual_eq ω K hK1 hKT k hk
    calc zoProdPrefix q K ω * (ϑ k ω / zoProdPrefix q (k + 1) ω)
        = (zoProdPrefix q K ω / zoProdPrefix q (k + 1) ω) * ϑ k ω := by ring
      _ = zoActualProd d μ T₀ f u ξ F α x₀ e₀ K k ω * ϑ k ω := by rw [hact]
      _ = zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω := by
          rw [zoTermY_def]
          dsimp only [ϑ, z]
          rw [real_inner_smul_right, real_inner_smul_right,
            real_inner_comm (u k ω) (zoStochNoise _ _ _ _)]
          ring
  have hae_all : ∀ᵐ ω ∂P, ∀ k < T, ϑApprox k ω = ϑ k ω :=
    ((Finset.eventually_all (I := Finset.range T)).mpr fun k hk ↦
      hϑ_ae k (Finset.mem_range.mp hk)).mono fun _ hω k hk ↦ hω k (Finset.mem_range.mpr hk)
  let BadTarget : Set Ω :=
    zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ C_P T ∩
      {ω | ∃ K, 1 ≤ K ∧ K ≤ T ∧ zoAPi μ T₀ f u ξ F α x₀ e₀ K ω ≤ Abar K ∧
        zoLinearConst (zoStitchedConst C_log) * σ * Real.sqrt (Abar K * G) <
          ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω}
  let BadStitched : Set Ω :=
    zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ C_P T ∩
      {ω | ∃ K, 1 ≤ K ∧ K ≤ T ∧ zoStitchedVar q v K ω ≤ Abar' K ∧
        zoStitchedConst C_log * σ * Real.sqrt (Abar' K * G) < zoStitchedSum q ϑApprox K ω}
  have hnull : P (BadTarget \ BadStitched) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_all)
    intro h_eq
    apply hω.2
    refine ⟨hω.1.1, ?_⟩
    rcases hω.1.2 with ⟨K, hK1, hKT, hAK, hSK⟩
    refine ⟨K, hK1, hKT, ?_, ?_⟩
    · rw [hvar_eq ω K hK1 hKT]
      exact mul_le_mul_of_nonneg_left hAK hsg_pos.le
    · have hsum_approx : zoStitchedSum q ϑApprox K ω = zoStitchedSum q ϑ K ω := by
        change zoProdPrefix q K ω * ∑ k ∈ Finset.range K, ϑApprox k ω / zoProdPrefix q (k + 1) ω =
          zoProdPrefix q K ω * ∑ k ∈ Finset.range K, ϑ k ω / zoProdPrefix q (k + 1) ω
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [h_eq k (lt_of_lt_of_le (Finset.mem_range.mp hk) hKT)]
      rw [hsum_approx, hsum_eq ω K hK1 hKT]
      have hconst : zoStitchedConst C_log * σ * Real.sqrt (Abar' K * G) =
          zoLinearConst (zoStitchedConst C_log) * σ * Real.sqrt (Abar K * G) := by
        dsimp only [Abar', zoLinearConst]
        rw [mul_assoc zoSgConst, Real.sqrt_mul hsg_pos.le]
        ring
      rwa [hconst]
  have hP_le : P BadTarget ≤ P BadStitched := by
    calc P BadTarget ≤ P (BadStitched ∪ (BadTarget \ BadStitched)) :=
          measure_mono (fun ω hω ↦ by
            by_cases h : ω ∈ BadStitched
            · exact Or.inl h
            · exact Or.inr ⟨hω, h⟩)
      _ ≤ P BadStitched + P (BadTarget \ BadStitched) := measure_union_le _ _
      _ = P BadStitched := by rw [hnull, add_zero]
  have hreal_le : P.real BadTarget ≤ P.real BadStitched := by
    rw [measureReal_def, measureReal_def]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hP_le
  exact hreal_le.trans hmg

end ProductLinearUniform

/-! ### 3. Time-Uniform Auxiliary Controls -/

section TimeUniformControls

/-- Universal weighted-scan constant `C` in `\label{lem:time_uniform_controls}`. -/
def zoTimeScanConst : ℝ :=
  6 * zoScanConst

/-- Defining formula for `Papers.arxiv_2605_26547.zoTimeScanConst`. -/
theorem zoTimeScanConst_def : zoTimeScanConst = 6 * zoScanConst := by
  rfl

/-- Lower bound `2 * zoScanConst ≤ zoTimeScanConst`. -/
theorem two_mul_zoScanConst_le_zoTimeScanConst : 2 * zoScanConst ≤ zoTimeScanConst := by
  rw [zoTimeScanConst_def]
  linarith [zoScanConst_pos]

/-- Positivity `0 < zoTimeScanConst`. -/
theorem zoTimeScanConst_pos : 0 < zoTimeScanConst := by
  rw [zoTimeScanConst_def]
  linarith [zoScanConst_pos]

/-- Universal deterministic variance-envelope constant `C_A` in `\eqref{eq:Abar_product_linear}`. -/
def zoEnvConst : ℝ :=
  512

/-- Defining formula for `Papers.arxiv_2605_26547.zoEnvConst`. -/
theorem zoEnvConst_def : zoEnvConst = 512 := by
  rfl

/-- Positivity `0 < zoEnvConst`. -/
theorem zoEnvConst_pos : 0 < zoEnvConst := by
  rw [zoEnvConst_def]
  norm_num

/-- Polynomial product-envelope exponent `C_P(C) = 17 * C` (`L3809`). -/
def zoProdEnvConst (C : ℝ) : ℝ :=
  17 * C

/-- Defining formula for `Papers.arxiv_2605_26547.zoProdEnvConst`. -/
theorem zoProdEnvConst_def (C : ℝ) : zoProdEnvConst C = 17 * C := by
  rfl

/-- Nonnegativity `0 ≤ zoProdEnvConst C` when `0 ≤ C`. -/
theorem zoProdEnvConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ zoProdEnvConst C := by
  rw [zoProdEnvConst_def]
  positivity

/-- Dyadic log-log growth constant `C_log` in `\label{lem:time_uniform_controls}` (`L3851`). -/
def zoLogLogConst (C_P : ℝ) : ℝ :=
  C_P + 5

/-- Defining formula for `Papers.arxiv_2605_26547.zoLogLogConst`. -/
theorem zoLogLogConst_def (C_P : ℝ) : zoLogLogConst C_P = C_P + 5 := by
  rfl

/-- Nonnegativity `0 ≤ zoLogLogConst C_P` when `0 ≤ C_P`. -/
theorem zoLogLogConst_nonneg {C_P : ℝ} (hCP : 0 ≤ C_P) : 0 ≤ zoLogLogConst C_P := by
  rw [zoLogLogConst_def]
  linarith

/-- Combined high-probability good event `\mathcal G_T`. -/
def zoGoodEvent {Ω Ξ : Type*} {d : ℕ} (T : ℕ) (L μ α T₀ δ Δ₀ σ C_abs : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x₀ e₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) : Set Ω :=
  let C := zoTimeScanConst
  let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
  let δ_star := Real.exp (-Γ)
  let C_Y := zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst C)))
  let Δbar : ℕ → ℝ :=
    fun k ↦ zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ / zoTk k T₀
  let Abar : ℕ → ℝ := zoABar zoEnvConst C_abs C T d T₀ Δ₀ L μ σ Γ
  {ω |
    (∀ K, 1 ≤ K → K ≤ T →
      ω ∈ zoEventRho f F μ T₀ α x₀ u ξ e₀ C Γ K ∧
        ∀ k < K, ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C Γ K k) ∧
    ω ∈ zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C Γ T ∧
    ω ∈ zoEventU T d u ∧
    ω ∈ zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T ∧
    (∀ K, 1 ≤ K → K ≤ T → ω ∈ zoEventL μ T₀ f F α x₀ u ξ e₀ C_Y σ Abar Γ K) ∧
    ω ∈ zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ_star T ∧
    ω ∈ zoEventAlpha L μ T₀ C Γ δ_star T u ∧
    (∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0) ∧
    (∀ t < T, HasLipschitzGradient L (fun y ↦ F y (ξ t ω)))}

/-- Membership characterization for `Papers.arxiv_2605_26547.zoGoodEvent`. -/
@[grind =]
theorem mem_zoGoodEvent_iff {Ω Ξ : Type*} {d : ℕ} {T : ℕ} {L μ α T₀ δ Δ₀ σ C_abs : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} {ω : Ω} :
    ω ∈ zoGoodEvent T L μ α T₀ δ Δ₀ σ C_abs f F x₀ e₀ u ξ ↔
      let C := zoTimeScanConst
      let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
      let δ_star := Real.exp (-Γ)
      let C_Y := zoLinearConst (zoStitchedConst (zoLogLogConst (zoProdEnvConst C)))
      let Δbar : ℕ → ℝ :=
        fun k ↦ zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ / zoTk k T₀
      let Abar : ℕ → ℝ := zoABar zoEnvConst C_abs C T d T₀ Δ₀ L μ σ Γ
      (∀ K, 1 ≤ K → K ≤ T →
        ω ∈ zoEventRho f F μ T₀ α x₀ u ξ e₀ C Γ K ∧
          ∀ k < K, ω ∈ zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C Γ K k) ∧
      ω ∈ zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C Γ T ∧
      ω ∈ zoEventU T d u ∧
      ω ∈ zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T ∧
      (∀ K, 1 ≤ K → K ≤ T → ω ∈ zoEventL μ T₀ f F α x₀ u ξ e₀ C_Y σ Abar Γ K) ∧
      ω ∈ zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ_star T ∧
      ω ∈ zoEventAlpha L μ T₀ C Γ δ_star T u ∧
      (∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0) ∧
      (∀ t < T, HasLipschitzGradient L (fun y ↦ F y (ξ t ω))) := by
  rfl

private lemma two_le_of_dim_cond {d T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ)) :
    2 ≤ d := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have harg : (2 : ℝ) ≤ 6 * (T : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hd_ge : (8 : ℝ) ≤ (d : ℝ) := by
    have hlog := Real.log_le_log (by norm_num) harg
    linarith
  by_contra! hd1
  have : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
  linarith

private lemma exp_neg_zoGamma_bounds {T d : ℕ} {T₀ Δ₀ L μ σ δ : ℝ}
    (hT₀ : 64 ≤ T₀) (hΔ₀ : 0 ≤ Δ₀) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.exp (-zoGamma T T₀ d Δ₀ L μ σ δ) ∧
      Real.exp (-zoGamma T T₀ d Δ₀ L μ σ δ) < 1 ∧
      Real.exp (-zoGamma T T₀ d Δ₀ L μ σ δ) ≤ δ / 6 := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hΓ1 : 1 ≤ zoGamma T T₀ d Δ₀ L μ σ δ :=
    one_le_zoGamma (T := T) hT₀_pos d hΔ₀ hL hμ hδ0 hδ1.le
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  have hlog_le : Real.log (6 / δ) ≤ zoGamma T T₀ d Δ₀ L μ σ δ := by
    have hlog6 : Real.log 6 ≤ Real.log (Real.exp 1 + T₀) :=
      Real.log_le_log (by norm_num) (by linarith [Real.one_le_exp zero_le_one])
    have hJ : 0 ≤ Real.log (zoJT T T₀) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
    have hS : 0 ≤ Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ)) := by
      have hS1 := exp_one_lt_zoSParam hT₀_pos d hΔ₀ hL hμ (σ := σ)
      have h2 : 1 < Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ) := by
        simpa only [Real.log_exp] using
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
      exact Real.log_nonneg h2.le
    rw [show (6 : ℝ) / δ = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity),
      zoGamma_def]
    linarith
  calc Real.exp (-zoGamma T T₀ d Δ₀ L μ σ δ)
      ≤ Real.exp (-Real.log (6 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
    _ = δ / 6 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma zoGammaScan_div_six_le_three_mul_zoGamma {T d : ℕ} {T₀ Δ₀ L μ σ δ : ℝ}
    (hT₀ : 0 < T₀) (hΔ₀ : 0 ≤ Δ₀) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    zoGammaScan T T₀ (δ / 6) ≤ 3 * zoGamma T T₀ d Δ₀ L μ σ δ := by
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hlogJ : 0 ≤ Real.log (zoJT T T₀) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
  have hlogT0 : 0 ≤ Real.log (Real.exp 1 + T₀) :=
    Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one])
  have hlogS : 0 ≤ Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ)) := by
    have hS1 := exp_one_lt_zoSParam hT₀ d hΔ₀ hL hμ (σ := σ)
    have h2 : 1 < Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ) := by
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
    exact Real.log_nonneg h2.le
  have hlog6 : Real.log 6 ≤ 2 := by
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) h6
  rw [zoGammaScan_def, zoGamma_def,
    show 1 / (δ / 6) = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  linarith

private lemma zoGammaScan_div_six_div_T0_le {T d : ℕ} (hT : 1 ≤ T)
    {L μ T₀ δ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hT₀ : T₀ = zoStochT0 d L μ)
    (hδ0 : 0 < δ) (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ)) (hd2 : 2 ≤ d) :
    zoGammaScan T T₀ (δ / 6) / T₀ ≤ (1 / 4) * zoLambda T T₀ := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hT₀_ge_32d : 32 * (d : ℝ) ≤ T₀ := by
    rw [hT₀, zoStochT0_def, mul_div_assoc]
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    nlinarith
  have hT₀_ge_64 : 64 ≤ T₀ := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hT₀_pos : 0 < T₀ := by linarith
  have hlam1 : 1 ≤ zoLambda T T₀ := by
    rw [zoLambda_def]
    have hexp : Real.exp 1 ≤ (T : ℝ) + T₀ := by
      linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) T]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlog6d : Real.log (6 / δ) / T₀ ≤ 1 / 512 := by
    have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have hle : Real.log (6 / δ) ≤ Real.log (6 * (T : ℝ) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hδ0.le)
    calc Real.log (6 / δ) / T₀ ≤ ((d : ℝ) / 16) / (32 * (d : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hT₀_ge_32d
      _ = 1 / 512 := by field_simp [hd_pos.ne']; ring
  have hlogJT : Real.log (zoJT T T₀) / T₀ ≤ (6 / 64) * zoLambda T T₀ := by
    have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have harg_ge1 : 1 ≤ (T : ℝ) * ((T : ℝ) + T₀) / T₀ :=
      (one_le_div hT₀_pos).mpr (by nlinarith)
    have harg_le : (T : ℝ) * ((T : ℝ) + T₀) / T₀ ≤ ((T : ℝ) + T₀) ^ 2 := by
      rw [div_le_iff₀ hT₀_pos]
      have : (T : ℝ) ≤ (T : ℝ) + T₀ := by linarith
      nlinarith
    have hlog_arg_le : Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) ≤ 2 * zoLambda T T₀ := by
      calc Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀)
          ≤ Real.log (((T : ℝ) + T₀) ^ 2) := Real.log_le_log (by positivity) harg_le
        _ = 2 * zoLambda T T₀ := by rw [Real.log_pow, zoLambda_def]; push_cast; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_le : Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2 ≤ 4 * zoLambda T T₀ :=
      (div_le_iff₀ hlog2_pos).mpr (by nlinarith)
    have hceil_lt := Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg harg_ge1) hlog2_pos.le)
    have hJT_le : (zoJT T T₀ : ℝ) ≤ 6 * zoLambda T T₀ := by
      rw [zoJT_def]; push_cast; linarith
    have hlogJT_le : Real.log (zoJT T T₀) ≤ 6 * zoLambda T T₀ :=
      (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (one_le_zoJT T T₀))).trans (by linarith)
    calc Real.log (zoJT T T₀) / T₀ ≤ (6 * zoLambda T T₀) / 64 :=
          div_le_div₀ (by positivity) hlogJT_le (by norm_num) hT₀_ge_64
      _ = (6 / 64) * zoLambda T T₀ := by ring
  have hlogT0 : Real.log (Real.exp 1 + T₀) / T₀ ≤ (2 / 64) * zoLambda T T₀ := by
    have heT0 : Real.exp 1 + T₀ ≤ 2 * T₀ := by linarith [Real.exp_one_lt_d9]
    have hlog_le : Real.log (Real.exp 1 + T₀) ≤ 1 + zoLambda T T₀ := by
      calc Real.log (Real.exp 1 + T₀) ≤ Real.log (2 * T₀) := Real.log_le_log (by positivity) heT0
        _ = Real.log 2 + Real.log T₀ := Real.log_mul (by norm_num) hT₀_pos.ne'
        _ ≤ 1 + zoLambda T T₀ := by
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have hT_le : Real.log T₀ ≤ zoLambda T T₀ := by
              rw [zoLambda_def]
              exact Real.log_le_log hT₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) T])
            linarith
    calc Real.log (Real.exp 1 + T₀) / T₀ ≤ (2 * zoLambda T T₀) / 64 :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) hT₀_ge_64
      _ = (2 / 64) * zoLambda T T₀ := by ring
  have h1_le : 1 / T₀ ≤ (1 / 64) * zoLambda T T₀ :=
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) hT₀_ge_64).trans (by nlinarith)
  have _h6_le : Real.log (6 / δ) / T₀ ≤ (1 / 512) * zoLambda T T₀ :=
    hlog6d.trans (by nlinarith)
  rw [zoGammaScan_def, show 1 / (δ / 6) = 6 / δ by ring,
    show (1 + Real.log (6 / δ) + Real.log (zoJT T T₀) + Real.log (Real.exp 1 + T₀)) / T₀ =
      1 / T₀ + Real.log (6 / δ) / T₀ + Real.log (zoJT T T₀) / T₀ +
        Real.log (Real.exp 1 + T₀) / T₀ by ring]
  linarith

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos h1x
  rw [show 1 - (1 - x)⁻¹ = -(x / (1 - x)) by field_simp [h1x.ne']; ring] at hlog
  have hdiv : x / (1 - x) ≤ 2 * x := (div_le_iff₀ h1x).mpr (by nlinarith)
  linarith

private lemma zoEventRhoPlus_subset_zoProductEnvEvent
    {Ω Ξ : Type*} {d T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L μ T₀ α δ : ℝ}
    {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (hμL : μ ≤ L) (hT₀ : T₀ = zoStochT0 d L μ)
    (hδ0 : 0 < δ) (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ)) (hd2 : 2 ≤ d)
    (he₀ : ‖e₀‖ = 1) :
    zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ (2 * zoScanConst) (zoGammaScan T T₀ (δ / 6)) T ⊆
      zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ (zoProdEnvConst zoTimeScanConst) T := by
  intro ω hω
  rw [mem_zoProductEnvEvent_iff]
  rw [mem_zoEventRhoPlus_iff] at hω
  intro K hK1 hKT
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos (by omega : 1 ≤ d) hL hμ
  have hT₀_gt : 1 < T₀ := hT₀ ▸ one_lt_zoStochT0 (by omega : 1 ≤ d) hμ hμL
  have hT₀_ge_32d : 32 * (d : ℝ) ≤ T₀ := by
    rw [hT₀, zoStochT0_def, mul_div_assoc]
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    have _hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  let q : ℕ → ℝ := fun t ↦
    1 - 2 * (d : ℝ) / zoTk t T₀ *
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀
  have hq_bounds (t : ℕ) :
      0 < q t ∧
        -Real.log (q t) ≤
          4 * (d : ℝ) * zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ := by
    have hζ_nn := zoDirProj_nonneg f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀
    have hζ_le := zoDirProj_le_one f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) he₀
    have hTk_ge : 32 * (d : ℝ) ≤ zoTk t T₀ := by
      rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hTk_pos : 0 < zoTk t T₀ := zoTk_pos t hT₀_pos
    let x := 2 * (d : ℝ) / zoTk t T₀ *
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀
    have hx_le : x ≤ 1 / 16 := by
      have hcoef : 2 * (d : ℝ) / zoTk t T₀ ≤ 1 / 16 :=
        (div_le_div_iff₀ hTk_pos (by norm_num)).mpr (by linarith)
      nlinarith
    have hneg := neg_log_one_sub_le_two_mul (by positivity : 0 ≤ x) (by linarith)
    refine ⟨by dsimp [q, x]; linarith, ?_⟩
    dsimp [q]
    exact hneg.trans_eq (by dsimp [x]; ring)
  have hlog_prod :
      -2 * Real.log (∏ t ∈ Finset.range K, q t) ≤
        8 * ((d : ℝ) * ∑ t ∈ Finset.range K,
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) := by
    rw [Real.log_prod (fun t _ ↦ (hq_bounds t).1.ne')]
    have hsum : ∑ t ∈ Finset.range K, (-Real.log (q t)) ≤
        ∑ t ∈ Finset.range K,
          4 * (d : ℝ) * zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ :=
      Finset.sum_le_sum fun t _ ↦ (hq_bounds t).2
    rw [Finset.sum_neg_distrib] at hsum
    have hsum_eq : ∑ t ∈ Finset.range K,
        4 * (d : ℝ) * zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ =
        4 * ((d : ℝ) * ∑ t ∈ Finset.range K,
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  have hGamma_div := zoGammaScan_div_six_div_T0_le hT hμ hμL hT₀ hδ0 hdim hd2
  have hprefix := hω K hK1 hKT
  have hCP_bound :
      -2 * Real.log (∏ t ∈ Finset.range K, q t) ≤
        zoProdEnvConst zoTimeScanConst * zoLambda T T₀ := by
    have hscan0 : 0 ≤ zoScanConst := zoScanConst_pos.le
    have hlam0 : 0 ≤ zoLambda T T₀ := (zoLambda_pos hT₀_gt).le
    have h1 : 8 * (2 * zoScanConst * zoLambda T T₀ +
        2 * zoScanConst * (zoGammaScan T T₀ (δ / 6) / T₀)) ≤
        20 * zoScanConst * zoLambda T T₀ := by nlinarith
    have h2 : 20 * zoScanConst * zoLambda T T₀ ≤
        zoProdEnvConst zoTimeScanConst * zoLambda T T₀ := by
      rw [zoProdEnvConst_def, zoTimeScanConst_def]; nlinarith
    linarith
  have hprod_pos : 0 < ∏ t ∈ Finset.range K, q t := Finset.prod_pos fun t _ ↦ (hq_bounds t).1
  have hTT0_pos : 0 < (T : ℝ) + T₀ := by positivity
  calc (∏ t ∈ Finset.range K, q t)⁻¹ ^ 2
      = (Real.exp (Real.log (∏ t ∈ Finset.range K, q t)))⁻¹ ^ 2 := by
        rw [Real.exp_log hprod_pos]
    _ = Real.exp (-2 * Real.log (∏ t ∈ Finset.range K, q t)) := by
        rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (zoProdEnvConst zoTimeScanConst * zoLambda T T₀) := Real.exp_le_exp.mpr hCP_bound
    _ = ((T : ℝ) + T₀) ^ zoProdEnvConst zoTimeScanConst := by
        rw [zoLambda_def, Real.rpow_def_of_pos hTT0_pos, mul_comm]

private lemma zoCalC_pos {C_abs C : ℝ} {T d : ℕ} {T₀ Δ₀ L μ σ Γ : ℝ}
    (hCabs : 0 < C_abs) (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σ) (hT₀ : 0 < T₀)
    (hlam : 0 < zoLambda T T₀) (hΓ : 0 < Γ) :
    0 < zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ := by
  have hcρ := zoCRho_pos C T₀ Γ
  have hcδ : 0 ≤ zoCDelta T T₀ Γ := by rw [zoCDelta_def]; positivity
  have hterm : 0 < C_abs * L * σ ^ 2 * zoCRho C T₀ Γ ^ 2 / μ ^ 2 *
      (1 + zoCDelta T T₀ Γ / T₀) := by positivity
  rw [zoCalC_def]
  exact hterm.trans_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma zoABar_pos {C_A C_abs C : ℝ} {T d : ℕ} {T₀ Δ₀ L μ σ Γ : ℝ}
    (hCA : 0 < C_A) (hCabs : 0 < C_abs) (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σ)
    (hT₀ : 0 < T₀) (hlam : 0 < zoLambda T T₀) (hΓ : 0 < Γ) (K : ℕ) :
    0 < zoABar C_A C_abs C T d T₀ Δ₀ L μ σ Γ K := by
  have hCalC := zoCalC_pos (C_abs := C_abs) (C := C) (T := T) (d := d) (Δ₀ := Δ₀)
    hCabs hL hμ hσ hT₀ hlam hΓ
  have hcρ := zoCRho_pos C T₀ Γ
  have hΘ : 0 < zoTheta T T₀ Γ := by rw [zoTheta_def]; positivity
  have hcδ : 0 ≤ zoCDelta T T₀ Γ := by rw [zoCDelta_def]; positivity
  have hTk := zoTk_pos K hT₀
  rw [zoABar_def]; positivity

private lemma log_log_add_le_zoGamma {T d : ℕ} (hT : 1 ≤ T)
    {T₀ Δ₀ L μ σ δ : ℝ} (hT₀_pos : 0 < T₀) (hT₀_ge_64 : 64 ≤ T₀)
    (hΔ₀ : 0 ≤ Δ₀) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (Real.log ((T : ℝ) + T₀)) ≤ zoGamma T T₀ d Δ₀ L μ σ δ := by
  let S : ℝ := (T : ℝ) + T₀
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hS_prod : S ≤ (Real.exp 1 * (T : ℝ)) * T₀ := by
    have h1 : S ≤ 2 * (T : ℝ) * T₀ := by dsimp [S]; nlinarith
    exact h1.trans (by nlinarith)
  have hlogS_sum : Real.log S ≤ (1 + Real.log (T : ℝ)) + Real.log T₀ := by
    calc Real.log S ≤ Real.log ((Real.exp 1 * (T : ℝ)) * T₀) :=
          Real.log_le_log hS_pos hS_prod
      _ = Real.log (Real.exp 1) + Real.log (T : ℝ) + Real.log T₀ := by
          rw [Real.log_mul (by positivity) hT₀_pos.ne',
            Real.log_mul (Real.exp_pos 1).ne' (by positivity)]
      _ = (1 + Real.log (T : ℝ)) + Real.log T₀ := by rw [Real.log_exp]
  have hu1 : 1 ≤ 1 + Real.log (T : ℝ) := by linarith [Real.log_nonneg hT1]
  have hv1 : 1 ≤ Real.log T₀ := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have huv : (1 + Real.log (T : ℝ)) + Real.log T₀ ≤
      2 * (1 + Real.log (T : ℝ)) * Real.log T₀ := by nlinarith
  have hlog_u : Real.log (1 + Real.log (T : ℝ)) ≤ Real.log (zoJT T T₀) := by
    refine Real.log_le_log (by linarith) ?_
    have hT_le : (T : ℝ) ≤ (T : ℝ) * ((T : ℝ) + T₀) / T₀ :=
      (le_div_iff₀ hT₀_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
    have hlog_le := Real.log_le_log (by positivity) hT_le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hdiv_ge : Real.log (T : ℝ) ≤
        Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by nlinarith [Real.log_nonneg hT1])
    have hceil_ge := Nat.le_ceil (Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2)
    rw [zoJT_def]; push_cast; linarith
  have hlog_v : Real.log (Real.log T₀) ≤ Real.log (Real.exp 1 + T₀) := by
    have hlt := Real.log_le_sub_one_of_pos hT₀_pos
    exact Real.log_le_log (by linarith) (by linarith [Real.exp_pos 1])
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_delta : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hlogS_param : 0 ≤ Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ)) := by
    have hS1 := exp_one_lt_zoSParam hT₀_pos d hΔ₀ hL hμ (σ := σ)
    have h2 : 1 < Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ) := by
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
    exact Real.log_nonneg h2.le
  have hlogS1 : 1 ≤ Real.log S := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by dsimp [S]; linarith [Real.exp_one_lt_d9, hT1])
  calc Real.log (Real.log S)
      ≤ Real.log (2 * (1 + Real.log (T : ℝ)) * Real.log T₀) :=
        Real.log_le_log (by linarith) (hlogS_sum.trans huv)
    _ = Real.log 2 + Real.log (1 + Real.log (T : ℝ)) + Real.log (Real.log T₀) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by linarith)]
    _ ≤ 1 + Real.log (zoJT T T₀) + Real.log (Real.exp 1 + T₀) := by linarith
    _ ≤ zoGamma T T₀ d Δ₀ L μ σ δ := by rw [zoGamma_def]; linarith

private lemma zoABar_sup_div_le {T d : ℕ} (hT : 1 ≤ T)
    {L μ T₀ Δ₀ σ δ C_abs C_P : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hT₀_pos : 0 < T₀) (hT₀_ge_64 : 64 ≤ T₀)
    (hlam : 0 < zoLambda T T₀) (hΓ_pos : 0 < zoGamma T T₀ d Δ₀ L μ σ δ)
    (hσ : 0 < σ) (hCabs : 0 < C_abs) {K : ℕ} (hKT : K ≤ T) :
    let C := zoTimeScanConst
    let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
    let Abar := zoABar zoEnvConst C_abs C T d T₀ Δ₀ L μ σ Γ
    ((T : ℝ) + T₀) ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K ≤
      ((T : ℝ) + T₀) ^ (C_P + 2) := by
  intro C Γ Abar
  let S : ℝ := (T : ℝ) + T₀
  have hS_ge : 64 ≤ S := by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hS_pos : 0 < S := by linarith
  let M : ℝ := zoEnvConst *
    (L * zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ * (zoCRho C T₀ Γ) ^ 2 *
      zoTheta T T₀ Γ * zoLambda T T₀) * (1 + zoCDelta T T₀ Γ / T₀)
  have hM_pos : 0 < M := by
    have hCalC := zoCalC_pos (C_abs := C_abs) (C := C) (T := T) (d := d) (Δ₀ := Δ₀)
      hCabs hL hμ hσ hT₀_pos hlam hΓ_pos
    have hcρ := zoCRho_pos C T₀ Γ
    have hΘ : 0 < zoTheta T T₀ Γ := by rw [zoTheta_def]; positivity
    have hcδ : 0 ≤ zoCDelta T T₀ Γ := by rw [zoCDelta_def]; positivity
    have hEA := zoEnvConst_pos
    dsimp [M]; positivity
  have hA_eq (k : ℕ) : Abar k = M / zoTk k T₀ ^ 2 := by dsimp [Abar, M]; rw [zoABar_def]; ring
  have hsup_le : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar ≤ M / T₀ ^ 2 := by
    refine Finset.sup'_le _ Abar fun k _ ↦ ?_
    rw [hA_eq k]
    exact div_le_div_of_nonneg_left hM_pos.le (by positivity)
      (pow_le_pow_left₀ hT₀_pos.le (by rw [zoTk_def]; linarith [Nat.cast_nonneg (α := ℝ) k]) 2)
  have hAK_ge : M / S ^ 2 ≤ Abar K := by
    rw [hA_eq K]
    refine div_le_div_of_nonneg_left hM_pos.le (pow_pos (zoTk_pos K hT₀_pos) 2) ?_
    have hTK_le : zoTk K T₀ ≤ S := by
      rw [zoTk_def]; dsimp [S]; linarith [show (K : ℝ) ≤ (T : ℝ) by exact_mod_cast hKT]
    exact pow_le_pow_left₀ (zoTk_pos K hT₀_pos).le hTK_le 2
  have hdiv_le : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K ≤
      (M / T₀ ^ 2) / (M / S ^ 2) :=
    div_le_div₀ (by positivity) hsup_le (div_pos hM_pos (by positivity)) hAK_ge
  have hMS_le : (M / T₀ ^ 2) / (M / S ^ 2) ≤ S ^ 2 := by
    rw [show (M / T₀ ^ 2) / (M / S ^ 2) = S ^ 2 / T₀ ^ 2 by field_simp [hM_pos.ne', hT₀_pos.ne']]
    exact div_le_self (by positivity) (by nlinarith)
  rw [mul_div_assoc]
  calc S ^ C_P * ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K)
      ≤ S ^ C_P * S ^ 2 := mul_le_mul_of_nonneg_left (hdiv_le.trans hMS_le)
          (Real.rpow_pos_of_pos hS_pos C_P).le
    _ = S ^ (C_P + 2) := by rw [← Real.rpow_natCast S 2, ← Real.rpow_add hS_pos]; norm_num

private lemma zoABar_loglog_bound {T d : ℕ} (hT : 1 ≤ T)
    {L μ T₀ Δ₀ σ δ C_abs C_P : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hT₀ : T₀ = zoStochT0 d L μ) (hd2 : 2 ≤ d)
    (hΔ₀ : 0 ≤ Δ₀) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hCabs : 0 < C_abs) (hCP : 0 ≤ C_P) :
    let C := zoTimeScanConst
    let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
    let Abar := zoABar zoEnvConst C_abs C T d T₀ Δ₀ L μ σ Γ
    ∀ K, 1 ≤ K → K ≤ T →
      Real.log (1 + Real.log (Real.exp 1 +
        (((T : ℝ) + T₀) ^ C_P *
          (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar) / Abar K)) ≤
        zoLogLogConst C_P * Γ := by
  intro C Γ Abar K hK1 hKT
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hd1 : 1 ≤ d := by omega
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos hd1 hL hμ
  have hT₀_gt : 1 < T₀ := hT₀ ▸ one_lt_zoStochT0 hd1 hμ hμL
  have hT₀_ge_64 : 64 ≤ T₀ := by
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    rw [hT₀, zoStochT0_def, mul_div_assoc]; nlinarith
  have hlam := zoLambda_pos (T := T) hT₀_gt
  have hΓ : 1 ≤ Γ := one_le_zoGamma (T := T) hT₀_pos d hΔ₀ hL.le hμ.le hδ0 hδ1.le
  have hΓ_pos : 0 < Γ := by linarith
  have hAK_pos := zoABar_pos (C_A := zoEnvConst) (C_abs := C_abs) (C := C) (T := T) (d := d)
    (Δ₀ := Δ₀) zoEnvConst_pos hCabs hL hμ hσ hT₀_pos hlam hΓ_pos K
  let S : ℝ := (T : ℝ) + T₀
  have hS_ge : 64 ≤ S := by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hS_pos : 0 < S := by linarith
  have hratio_le : S ^ C_P *
      (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K ≤ S ^ (C_P + 2) :=
    zoABar_sup_div_le hT hμ hL hT₀_pos hT₀_ge_64 hlam hΓ_pos hσ hCabs hKT
  have hinner_le : Real.exp 1 + S ^ (C_P + 2) ≤ S ^ (C_P + 3) := by
    have hS2 : Real.exp 1 ≤ S ^ 2 := by nlinarith [Real.exp_one_lt_d9]
    rw [← Real.rpow_natCast S 2] at hS2
    have he_le : Real.exp 1 ≤ S ^ (C_P + 2) :=
      hS2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith))
    have h2_le : 2 * S ^ (C_P + 2) ≤ S * S ^ (C_P + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hS_pos _).le
    have hmul_eq : S * S ^ (C_P + 2) = S ^ (C_P + 3) := by
      rw [show S * S ^ (C_P + 2) = S ^ (1 : ℝ) * S ^ (C_P + 2) by rw [Real.rpow_one],
        ← Real.rpow_add hS_pos]
      ring_nf
    linarith
  have hlog_S_ge : 1 ≤ Real.log S := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog1_le : 1 + Real.log (Real.exp 1 + S ^ (C_P + 2)) ≤ (C_P + 4) * Real.log S := by
    have h1 : Real.log (Real.exp 1 + S ^ (C_P + 2)) ≤ (C_P + 3) * Real.log S :=
      (Real.log_le_log (by positivity) hinner_le).trans_eq (Real.log_rpow hS_pos (C_P + 3))
    linarith
  have hloglogS : Real.log (Real.log S) ≤ Γ :=
    log_log_add_le_zoGamma hT hT₀_pos hT₀_ge_64 hΔ₀ hL.le hμ.le hδ0 hδ1
  have hlog_CP4 : Real.log (C_P + 4) ≤ (C_P + 4) * Γ :=
    (Real.log_le_sub_one_of_pos (show 0 < C_P + 4 by linarith)).trans (by nlinarith)
  have hdiv_nn : 0 ≤ (S ^ C_P *
      (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar) / Abar K :=
    div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hS_pos C_P).le
      (hAK_pos.le.trans (Finset.le_sup' Abar (Finset.mem_Icc.mpr ⟨hK1, hKT⟩)))) hAK_pos.le
  have hlhs_ge1 : 1 ≤ Real.log (Real.exp 1 +
      (S ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar) / Abar K) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hinner1 : Real.exp 1 +
      S ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K ≤
      Real.exp 1 + S ^ (C_P + 2) := add_le_add le_rfl hratio_le
  have hinner2 : Real.log (Real.exp 1 +
      S ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K) ≤
      Real.log (Real.exp 1 + S ^ (C_P + 2)) :=
    Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hdiv_nn) hinner1
  have hinner3 : 1 + Real.log (Real.exp 1 +
      S ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K) ≤
      (C_P + 4) * Real.log S := (add_le_add le_rfl hinner2).trans hlog1_le
  have hmain : Real.log (1 + Real.log (Real.exp 1 +
      S ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K)) ≤
      Real.log ((C_P + 4) * Real.log S) :=
    Real.log_le_log (by linarith) hinner3
  calc Real.log (1 + Real.log (Real.exp 1 +
        S ^ C_P * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) Abar / Abar K))
      ≤ Real.log ((C_P + 4) * Real.log S) := hmain
    _ = Real.log (C_P + 4) + Real.log (Real.log S) :=
        Real.log_mul (by linarith) (by linarith)
    _ ≤ (C_P + 4) * Γ + Γ := add_le_add hlog_CP4 hloglogS
    _ = zoLogLogConst C_P * Γ := by rw [zoLogLogConst_def]; ring

private lemma nullMeasurableSet_zoEventQ {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ} {d K : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α σ C Γ δ : ℝ} (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (hF_meas : Measurable (Function.uncurry F)) (hF_smooth : HasStochasticSmoothness ν L F)
    {x₀ : EuclideanSpace ℝ (Fin d)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P) :
    NullMeasurableSet (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ K) P := by
  let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ K k / zoTk k T₀ ^ 2
  let rhs : ℝ :=
    2 * σ ^ 2 / (d : ℝ) * ∑ k ∈ Finset.range K, w k +
      2 * σ ^ 2 * Real.log (1 / δ) *
        (if h : 1 ≤ K then
          (Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega)) w
         else 0)
  let S₀ : Set Ω := {ω | ∑ k ∈ Finset.range K, w k *
      (⟪u k ω, zoNoiseApprox' f F μ T₀ α x₀ u ξ k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) ≤ rhs}
  have hS₀_meas : MeasurableSet S₀ := by
    refine measurableSet_le (Finset.measurable_sum (Finset.range K) fun k _ ↦ ?_) measurable_const
    have he_m : Measurable (zoNoiseApprox' f F μ T₀ α x₀ u ξ k) :=
      (measurable_zoNoiseApprox' hL hf hF_meas hu_meas hξ_meas k).mono
        ((zoPreDirFiltration u ξ).le (k + 1)) le_rfl
    exact measurable_const.mul
      (((continuous_inner.measurable.comp ((hu_meas k).prodMk he_m)).pow_const 2).div
        ((continuous_norm.measurable.comp (hu_meas k)).pow_const 2))
  have hae : S₀ =ᵐ[P] zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ K := by
    filter_upwards [(Finset.eventually_all (I := Finset.range K)).mpr
      fun k _ ↦ ae_eq_zoNoiseApprox' f F μ T₀ α x₀ u hF_smooth hξ_meas hξ_law k] with ω hω
    have hsum : ∑ k ∈ Finset.range K, w k *
          (⟪u k ω, zoNoiseApprox' f F μ T₀ α x₀ u ξ k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) =
        ∑ k ∈ Finset.range K, w k *
          (⟪u k ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)⟫_ℝ ^ 2 /
            ‖u k ω‖ ^ 2) := Finset.sum_congr rfl fun k hk ↦ by rw [hω k hk]
    dsimp only [S₀, rhs, w]
    rw [Set.mem_ofPred_eq, mem_zoEventQ_iff, hsum]
  exact hS₀_meas.nullMeasurableSet.congr hae

private lemma measureReal_union_le' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A B : Set Ω) :
    P.real (A ∪ B) ≤ P.real A + P.real B := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr (measure_union_le A B)

private lemma measureReal_union8_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Set Ω) :
    P.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇ ∪ A₈) ≤
      P.real A₁ + P.real A₂ + P.real A₃ + P.real A₄ +
        P.real A₅ + P.real A₆ + P.real A₇ + P.real A₈ := by
  have h1 := measureReal_union_le' (P := P) (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇) A₈
  have h2 := measureReal_union_le' (P := P) (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆) A₇
  have h3 := measureReal_union_le' (P := P) (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) A₆
  have h4 := measureReal_union_le' (P := P) (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
  have h5 := measureReal_union_le' (P := P) (A₁ ∪ A₂ ∪ A₃) A₄
  have h6 := measureReal_union_le' (P := P) (A₁ ∪ A₂) A₃
  have h7 := measureReal_union_le' (P := P) A₁ A₂
  linarith

/-- Simultaneous `1 - δ` probability bound for `\mathcal G_T`. -/
theorem measureReal_zoGoodEvent_ge_one_sub
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d T : ℕ} (hT : 1 ≤ T)
    {L μ α T₀ δ Δ₀ σ C_abs : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hT₀ : T₀ = zoStochT0 d L μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hCabs : 0 < C_abs)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hF_meas : Measurable (Function.uncurry F))
    {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    (hx₀ : x₀ ≠ xStar) (he₀ : ‖e₀‖ = 1)
    (hΔ₀ : Δ₀ = f x₀ - f xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    1 - δ ≤ P.real (zoGoodEvent T L μ α T₀ δ Δ₀ σ C_abs f F x₀ e₀ u ξ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hd2 : 2 ≤ d := two_le_of_dim_cond hT hδ0 hδ1 hdim
  have hd1 : 1 ≤ d := by omega
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hT₀_pos : 0 < T₀ := hT₀ ▸ zoStochT0_pos hd1 hL hμ
  have hT₀_ge_64 : 64 ≤ T₀ := by
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    rw [hT₀, zoStochT0_def, mul_div_assoc]; nlinarith
  have hΔ₀_nn : 0 ≤ Δ₀ := hΔ₀ ▸ sub_nonneg.mpr (hxStar (Set.mem_univ x₀))
  have hσ_pos : 0 < σ := hF_subg.sigma_pos
  have hδ6_pos : 0 < δ / 6 := by positivity
  have hδ6_lt : δ / 6 < 1 := by linarith
  let C := zoTimeScanConst
  let C_scan := 2 * zoScanConst
  let Γ_scan := zoGammaScan T T₀ (δ / 6)
  let Γ := zoGamma T T₀ d Δ₀ L μ σ δ
  let δ_star := Real.exp (-Γ)
  have hδs_bd := exp_neg_zoGamma_bounds (T := T) (d := d) (T₀ := T₀) (Δ₀ := Δ₀)
    (L := L) (μ := μ) (σ := σ) (δ := δ) hT₀_ge_64 hΔ₀_nn hL.le hμ.le hδ0 hδ1
  let C_P := zoProdEnvConst C
  let C_log := zoLogLogConst C_P
  let C_Y := zoLinearConst (zoStitchedConst C_log)
  let Δbar : ℕ → ℝ :=
    fun k ↦ zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ * (d : ℝ) * zoTheta T T₀ Γ / zoTk k T₀
  let Abar : ℕ → ℝ := zoABar zoEnvConst C_abs C T d T₀ Δ₀ L μ σ Γ
  -- 1. Scan event E_scan
  let E_scan : Set Ω :=
    (⋂ K ∈ Finset.Icc 1 T,
      zoEventRho f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan K ∩
        ⋂ k ∈ Finset.range K, zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan K k) ∩
      zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan T
  have hE_scan_prob : 1 - δ / 6 ≤ P.real E_scan := by
    have hraw := measureReal_zoEventRho_joint (P := P) (x₀ := x₀) hd2 hT hL hμ hμL hα hf hsc
      hδ6_pos hδ6_lt (le_refl _) (le_refl _) he₀ hF_meas hu_meas hξ_meas hu_law hindep
    simpa only [← hT₀] using hraw
  have hE_scan_meas : MeasurableSet E_scan := by
    have hζ_m (t : ℕ) : Measurable
        (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) :=
      measurable_zoDirProj_zoStochIter hL.le hf hF_meas hu_meas hξ_meas t
    have hExp_m (s : Finset ℕ) (c : ℝ) : MeasurableSet {ω | Real.exp (-2 * (d : ℝ) * ∑ t ∈ s,
        zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀) ≤ c} :=
      measurableSet_le (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum s fun t _ ↦ (hζ_m t).div measurable_const))) measurable_const
    have hRho_m (K : ℕ) : MeasurableSet (zoEventRho f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan K) := by
      convert hExp_m (Finset.range K) (zoRho C_scan T₀ Γ_scan K) using 1
      ext ω; simp only [mem_zoEventRho_iff, Set.mem_ofPred_eq]
    have hSuf_m (K k : ℕ) :
        MeasurableSet (zoEventRhoSuffix f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan K k) := by
      convert hExp_m (Finset.Ico (k + 1) K) (zoRhoSuffix C_scan T₀ Γ_scan K k) using 1
      ext ω; simp only [mem_zoEventRhoSuffix_iff, Set.mem_ofPred_eq]
    have hPlus_m : MeasurableSet (zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan T) := by
      rw [show zoEventRhoPlus f F μ T₀ α x₀ u ξ e₀ C_scan Γ_scan T =
          ⋂ K ∈ Finset.Icc 1 T, {ω | (d : ℝ) * ∑ t ∈ Finset.range K,
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀ / zoTk t T₀ ≤
              C_scan * zoLambda T T₀ + C_scan * (Γ_scan / T₀)} by
        ext ω; simp [mem_zoEventRhoPlus_iff, Finset.mem_Icc]]
      exact Finset.measurableSet_biInter _ fun K _ ↦ measurableSet_le (measurable_const.mul
        (Finset.measurable_sum (Finset.range K) fun t _ ↦ (hζ_m t).div measurable_const))
        measurable_const
    exact (Finset.measurableSet_biInter _ fun K _ ↦
      (hRho_m K).inter (Finset.measurableSet_biInter _ fun k _ ↦ hSuf_m K k)).inter hPlus_m
  have hE_scan_compl : P.real E_scanᶜ ≤ δ / 6 := by
    rw [probReal_compl_eq_one_sub₀ hE_scan_meas.nullMeasurableSet]; linarith
  -- 2. Product-linear event
  have hu_indep : ProbabilityTheory.iIndepFun u P := hindep.precomp Sum.inl_injective
  have hGamma_le := zoGammaScan_div_six_le_three_mul_zoGamma
    (T := T) (d := d) (Δ₀ := Δ₀) (σ := σ) hT₀_pos hΔ₀_nn hL.le hμ.le hδ0 hδ1
  have hΓ1 : 1 ≤ Γ := one_le_zoGamma (T := T) hT₀_pos d hΔ₀_nn hL.le hμ.le hδ0 hδ1.le
  have hG_ge : 1 + Real.log (1 / (δ / 6)) ≤ Γ := by
    have hlog6 : Real.log 6 ≤ Real.log (Real.exp 1 + T₀) :=
      Real.log_le_log (by norm_num) (by linarith [Real.one_le_exp zero_le_one])
    have hJ : 0 ≤ Real.log (zoJT T T₀) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
    have hS : 0 ≤ Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ)) :=
      Real.log_nonneg (by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
          (by linarith [exp_one_lt_zoSParam hT₀_pos d hΔ₀_nn hL.le hμ.le (σ := σ), Real.exp_pos 1]))
    rw [show 1 / (δ / 6) = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    dsimp [Γ]; rw [zoGamma_def]; linarith
  have hlam_pos : 0 < zoLambda T T₀ := zoLambda_pos (by linarith : 1 < T₀)
  have hAbar_pos : ∀ K, 1 ≤ K → K ≤ T → 0 < Abar K := fun K _ _ ↦
    zoABar_pos (C_A := zoEnvConst) (C_abs := C_abs) (C := C) (T := T) (d := d) (Δ₀ := Δ₀)
      zoEnvConst_pos hCabs hL hμ hσ_pos hT₀_pos hlam_pos (by linarith) K
  have hCP_nn : 0 ≤ C_P := zoProdEnvConst_nonneg zoTimeScanConst_pos.le
  have hClog_nn : 0 ≤ C_log := zoLogLogConst_nonneg hCP_nn
  let BadProdLin : Set Ω :=
    zoProductEnvEvent μ T₀ f F α x₀ u ξ e₀ C_P T ∩
      {ω | ∃ K, 1 ≤ K ∧ K ≤ T ∧ zoAPi μ T₀ f u ξ F α x₀ e₀ K ω ≤ Abar K ∧
        C_Y * σ * Real.sqrt (Abar K * Γ) <
          ∑ k ∈ Finset.range K, zoTermY d μ T₀ f F α x₀ u ξ e₀ K k ω}
  have hBadProdLin_prob : P.real BadProdLin ≤ δ / 6 :=
    measureReal_product_linear_uniform hd2 hT hμ hμL hα hT₀ hδ6_pos hδ6_lt hCP_nn hClog_nn
      hG_ge hAbar_pos (zoABar_loglog_bound hT hμ hμL hT₀ hd2 hΔ₀_nn hσ_pos hδ0 hδ1 hCabs hCP_nn)
      hf hsc hF_smooth hF_unbiased hF_subg hF_meas he₀ hu_meas hξ_meas hu_law hξ_law hindep
  -- 3. Event U
  have hEU_prob : 1 - δ / 6 ≤ P.real (zoEventU T d u) :=
    measureReal_zoEventU_ge_one_sub hd1 hT hδ6_pos hδ6_lt
      (by rwa [show (T : ℝ) / (δ / 6) = 6 * (T : ℝ) / δ by ring]) hu_indep hu_law
  have hEU_meas : MeasurableSet (zoEventU T d u) := by
    rw [show zoEventU T d u = ⋂ t ∈ Finset.range T, {ω | (d : ℝ) / 2 ≤ ‖u t ω‖ ^ 2} by
      ext; simp [mem_zoEventU_iff]]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      measurableSet_le measurable_const ((continuous_norm.measurable.comp (hu_meas t)).pow_const 2)
  have hEU_compl : P.real (zoEventU T d u)ᶜ ≤ δ / 6 := by
    rw [probReal_compl_eq_one_sub₀ hEU_meas.nullMeasurableSet]; linarith
  -- 4. Event VHat
  have hΔbar_nn : ∀ k < T, 0 ≤ Δbar k := fun k _ ↦ by
    have hCalC : 0 ≤ zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ :=
      (zoCalC_pos (C_abs := C_abs) (C := C) (T := T) (d := d) (Δ₀ := Δ₀) (Γ := Γ)
        hCabs hL hμ hσ_pos hT₀_pos hlam_pos (by linarith)).le
    have hΘ : 0 ≤ zoTheta T T₀ Γ := by rw [zoTheta_def]; positivity
    have hTk := zoTk_pos k hT₀_pos
    dsimp [Δbar]; positivity
  have hEV_prob : 1 - δ_star ≤ P.real (zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T) :=
    measureReal_zoEventVHat_ge_one_sub hT hL.le hT₀_pos hδs_bd.1 hδs_bd.2.1 hf hF_meas
      hu_meas hξ_meas hu_law hindep he₀ hΔbar_nn
  have hEV_meas : MeasurableSet (zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T) := by
    let w : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ T k ^ 2 / zoTk k T₀ ^ 2 * Δbar k
    let rhs : ℝ := zoVarConst / 2 * (∑ k ∈ Finset.range T, w k +
      Real.sqrt ((∑ k ∈ Finset.range T, w k ^ 2) * Real.log (1 / δ_star)) +
      (if _h : 1 ≤ T then (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) w
       else 0) * Real.log (1 / δ_star))
    have heq : zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T = {ω | ∑ k ∈ Finset.range T,
        w k * ⟪u k ω, zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀⟫_ℝ ^ 2 ≤ rhs} := by
      ext ω; simp only [mem_zoEventVHat_iff, Set.mem_ofPred_eq, w, rhs]
    rw [heq]
    refine measurableSet_le (Finset.measurable_sum (Finset.range T) fun k _ ↦ ?_) measurable_const
    have ha_m : Measurable (fun ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ k ω) e₀) :=
      (stronglyMeasurable_zoUnitDir_zoStochIter hL.le hf hF_meas hu_meas hξ_meas
        stronglyMeasurable_const).measurable.mono ((zoPreDirFiltration u ξ).le k) le_rfl
    exact measurable_const.mul
      ((continuous_inner.measurable.comp ((hu_meas k).prodMk ha_m)).pow_const 2)
  have hEV_compl : P.real (zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T)ᶜ ≤ δ_star := by
    rw [probReal_compl_eq_one_sub₀ hEV_meas.nullMeasurableSet]; linarith
  -- 5. Event Q
  have hEQ_prob : 1 - δ_star ≤ P.real (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ_star T) :=
    measureReal_zoEventQ_ge_one_sub hd1 hT hL.le hT₀_pos hδs_bd.1 hδs_bd.2.1 hf hF_meas
      hF_smooth hF_subg hu_meas hξ_meas hξ_law hu_law hindep
  have hEQ_compl : P.real (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ_star T)ᶜ ≤ δ_star := by
    rw [probReal_compl_eq_one_sub₀
      (nullMeasurableSet_zoEventQ hL.le hf hF_meas hF_smooth hu_meas hξ_meas hξ_law)]
    linarith
  -- 6. Event Alpha
  have hEA_prob : 1 - δ_star ≤ P.real (zoEventAlpha L μ T₀ C Γ δ_star T u) :=
    measureReal_zoEventAlpha_ge_one_sub hd1 hT hL.le hμ hT₀_pos hδs_bd.1 hδs_bd.2.1
      hu_indep hu_law
  have hEA_meas : MeasurableSet (zoEventAlpha L μ T₀ C Γ δ_star T u) := by
    let c : ℕ → ℝ := fun k ↦ zoRhoSuffix C T₀ Γ T k *
      (((d : ℝ) * L ^ 2 / (2 * μ)) / zoTk k T₀ + (4 * (d : ℝ) ^ 2 * L ^ 3 / μ ^ 2) / zoTk k T₀ ^ 2)
    let rhs : ℝ := zoChiConst * (d : ℝ) * (∑ k ∈ Finset.range T, c k +
      Real.sqrt (Real.log (1 / δ_star) * ∑ k ∈ Finset.range T, c k ^ 2) +
      Real.log (1 / δ_star) * (if _h : 1 ≤ T then
        (Finset.range T).sup' (Finset.nonempty_range_iff.mpr (by omega)) c else 0))
    have heq : zoEventAlpha L μ T₀ C Γ δ_star T u =
        {ω | ∑ k ∈ Finset.range T, c k * ‖u k ω‖ ^ 2 ≤ rhs} := by
      ext ω; simp only [mem_zoEventAlpha_iff, Set.mem_ofPred_eq, c, rhs]
    rw [heq]
    exact measurableSet_le (Finset.measurable_sum (Finset.range T) fun k _ ↦
      measurable_const.mul ((continuous_norm.measurable.comp (hu_meas k)).pow_const 2))
      measurable_const
  have hEA_compl : P.real (zoEventAlpha L μ T₀ C Γ δ_star T u)ᶜ ≤ δ_star := by
    rw [probReal_compl_eq_one_sub₀ hEA_meas.nullMeasurableSet]; linarith
  -- 7. Null events
  let N_grad : Set Ω := {ω | ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0}ᶜ
  have hN_grad : P N_grad = 0 :=
    ae_iff.mp (ae_forall_le_gradient_zoStochIter_ne_zero hd2 hL hμ hα hT₀_pos hf hsc hxStar hx₀
      hu_meas hξ_meas hF_meas hu_law hindep T)
  let N_smooth : Set Ω := {ω | ∀ t < T, HasLipschitzGradient L (fun y ↦ F y (ξ t ω))}ᶜ
  have hN_smooth : P N_smooth = 0 := by
    have hae_each : ∀ t < T, ∀ᵐ ω ∂P, HasLipschitzGradient L (fun y ↦ F y (ξ t ω)) := fun t _ ↦ by
      have hqmp : MeasureTheory.QuasiMeasurePreserving (ξ t) P ν :=
        ⟨(hξ_meas t).aemeasurable, by rw [(hξ_law t).map_eq]⟩
      rw [hasStochasticSmoothness_iff] at hF_smooth
      exact hqmp.ae hF_smooth
    have hae_all : ∀ᵐ ω ∂P, ∀ t < T, HasLipschitzGradient L (fun y ↦ F y (ξ t ω)) := by
      have hae' := (Finset.eventually_all (I := Finset.range T)).mpr fun t ht ↦
        hae_each t (Finset.mem_range.mp ht)
      filter_upwards [hae'] with ω hω t ht
      exact hω t (Finset.mem_range.mpr ht)
    exact ae_iff.mp hae_all
  -- Combine all bad events
  let Bad : Set Ω :=
    E_scanᶜ ∪ BadProdLin ∪ (zoEventU T d u)ᶜ ∪
      (zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T)ᶜ ∪
      (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ_star T)ᶜ ∪
      (zoEventAlpha L μ T₀ C Γ δ_star T u)ᶜ ∪
      N_grad ∪ N_smooth
  have hBad_le : P.real Bad ≤ δ := by
    have hunion := measureReal_union8_le (P := P) E_scanᶜ BadProdLin (zoEventU T d u)ᶜ
      (zoEventVHat f F μ T₀ α x₀ u ξ e₀ C Γ Δbar δ_star T)ᶜ
      (zoEventQ f F μ T₀ α x₀ u ξ σ C Γ δ_star T)ᶜ
      (zoEventAlpha L μ T₀ C Γ δ_star T u)ᶜ N_grad N_smooth
    have hN1 : P.real N_grad = 0 := by rw [measureReal_def, hN_grad, ENNReal.toReal_zero]
    have hN2 : P.real N_smooth = 0 := by rw [measureReal_def, hN_smooth, ENNReal.toReal_zero]
    dsimp only [Bad]
    linarith [hδs_bd.2.2]
  have hGood_sub : Badᶜ ⊆ zoGoodEvent T L μ α T₀ δ Δ₀ σ C_abs f F x₀ e₀ u ξ := by
    intro ω hω
    simp only [Bad, Set.mem_compl_iff, Set.mem_union, not_or, not_not] at hω
    rcases hω with ⟨⟨⟨⟨⟨⟨⟨hscan, hprodlin⟩, hU⟩, hV⟩, hQ⟩, hA⟩, hgrad⟩, hsmooth⟩
    have hC_ge : C_scan ≤ C := two_mul_zoScanConst_le_zoTimeScanConst
    have hCG_le : C_scan * Γ_scan ≤ C * Γ :=
      (mul_le_mul_of_nonneg_left hGamma_le (by linarith [zoScanConst_pos])).trans_eq
        (by dsimp [C_scan, C]; rw [zoTimeScanConst_def]; ring)
    have hCG_div_le : 2 * C_scan / T₀ * Γ_scan ≤ 2 * C / T₀ * Γ := by
      rw [show 2 * C_scan / T₀ * Γ_scan = 2 / T₀ * (C_scan * Γ_scan) by ring,
        show 2 * C / T₀ * Γ = 2 / T₀ * (C * Γ) by ring]
      exact mul_le_mul_of_nonneg_left hCG_le (by positivity)
    rw [mem_zoGoodEvent_iff]
    refine ⟨?_, ?_, hU, hV, ?_, hQ, hA,
      by simpa [N_grad] using hgrad, by simpa [N_smooth] using hsmooth⟩
    · intro K hK1 hKT
      have hmem := Set.mem_iInter₂.mp hscan.1 K (Finset.mem_Icc.mpr ⟨hK1, hKT⟩)
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [mem_zoEventRho_iff]
        refine ((mem_zoEventRho_iff).mp hmem.1).trans ?_
        rw [zoRho_def, zoRho_def]; exact Real.exp_le_exp.mpr (by linarith)
      · have h1 := (mem_zoEventRhoSuffix_iff).mp
          (Set.mem_iInter₂.mp hmem.2 k (Finset.mem_range.mpr hk))
        rw [mem_zoEventRhoSuffix_iff]; refine h1.trans ?_
        rw [zoRhoSuffix_def, zoRhoSuffix_def]; exact Real.exp_le_exp.mpr (by linarith)
    · rw [mem_zoEventRhoPlus_iff]
      intro K hK1 hKT
      have h1 := ((mem_zoEventRhoPlus_iff).mp hscan.2) K hK1 hKT
      have hlam_mul : C_scan * zoLambda T T₀ ≤ C * zoLambda T T₀ :=
        mul_le_mul_of_nonneg_right hC_ge hlam_pos.le
      have hdiv_mul : C_scan * (Γ_scan / T₀) ≤ C * (Γ / T₀) := by
        rw [show C_scan * (Γ_scan / T₀) = (C_scan * Γ_scan) / T₀ by ring,
          show C * (Γ / T₀) = (C * Γ) / T₀ by ring]
        exact div_le_div_of_nonneg_right hCG_le hT₀_pos.le
      linarith
    · have hEnv := zoEventRhoPlus_subset_zoProductEnvEvent
        hT hμ hμL hT₀ hδ0 hdim hd2 he₀ hscan.2
      intro K hK1 hKT
      rw [mem_zoEventL_iff, mem_zoEventY_iff]
      by_cases hA : Abar K < zoAPi μ T₀ f u ξ F α x₀ e₀ K ω
      · exact Or.inr hA
      · refine Or.inl ?_
        by_contra! hY
        exact hprodlin ⟨hEnv, K, hK1, hKT, le_of_not_gt hA, hY⟩
  have hcompl_ge : 1 - P.real Bad ≤ P.real Badᶜ := by
    have huniv : P Set.univ ≤ P Bad + P Badᶜ :=
      (le_of_eq (by rw [Set.union_compl_self])).trans (measure_union_le Bad Badᶜ)
    have huniv_r : (1 : ℝ) ≤ P.real Bad + P.real Badᶜ := by
      rw [← probReal_univ (μ := P), measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr huniv
    linarith
  exact (by linarith : 1 - δ ≤ 1 - P.real Bad).trans
    (hcompl_ge.trans (measureReal_mono hGood_sub (measure_ne_top _ _)))

/-- Alias for `measureReal_zoGoodEvent_ge_one_sub`. -/
theorem measureReal_time_uniform_controls
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d T : ℕ} (hT : 1 ≤ T)
    {L μ α T₀ δ Δ₀ σ C_abs : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα : 0 < α)
    (hT₀ : T₀ = zoStochT0 d L μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hCabs : 0 < C_abs)
    (hdim : 16 * Real.log (6 * (T : ℝ) / δ) ≤ (d : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hF_meas : Measurable (Function.uncurry F))
    {x₀ xStar e₀ : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    (hx₀ : x₀ ≠ xStar) (he₀ : ‖e₀‖ = 1)
    (hΔ₀ : Δ₀ = f x₀ - f xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P) :
    1 - δ ≤ P.real (zoGoodEvent T L μ α T₀ δ Δ₀ σ C_abs f F x₀ e₀ u ξ) :=
  measureReal_zoGoodEvent_ge_one_sub hT hμ hμL hα hT₀ hδ0 hδ1 hCabs hdim hf hsc
    hF_smooth hF_unbiased hF_subg hF_meas hxStar hx₀ he₀ hΔ₀ hu_meas hξ_meas hu_law hξ_law hindep

end TimeUniformControls

end Papers.arxiv_2605_26547

end
