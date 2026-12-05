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

public import Papers.arxiv_2602_20646.StochasticSetup

/-!
# Causal Forward-Backward Pass Filtrations, Adaptedness, and Moment Propagation

This module formalizes the causal forward-backward filtration hierarchy
`ℱ^{(t)} ≤ 𝒢^{(t)}_0 ≤ ⋯ ≤ 𝒢^{(t)}_N ≤ ℋ^{(t)}_N ≤ ⋯ ≤ ℋ^{(t)}_0 ≤ mΩ` of `arXiv:2602.20646v1`
(`main.tex:403`), proves measurable adaptedness of exact, zero-backward-noise, and perturbed
forward-backward passes and gradients, and propagates `L²` and `L⁴` integrability across layers
under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2602_20646.HasPassFiltrations`: causal pass filtration structure (`main.tex:403`).
* `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_forwardPass`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_pertForwardPass`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_backwardPass`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_zeroEpsBackwardPass`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_pertBackwardPass`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_weightGrad`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.measurable_pertWeightGrad`: adaptedness of exact
  and perturbed forward/backward passes and weight gradients.
* `Papers.arxiv_2602_20646.HasPassFiltrations.integrable_sq_pertForwardPass_sub`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.integrable_pow_four_pertForwardPass_sub`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.integrable_sq_pertBackwardPass_sub`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.integrable_pow_four_zeroEpsBackwardPass_sub`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.integrable_sq_pertWeightGrad_sub`: propagated `L²`
  and `L⁴` integrability of pass errors and conditional expectations.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped InnerProductSpace

/-! ### Causal forward-backward filtrations (`main.tex:403`) -/

/-- Causal forward-backward filtration structure at each iteration `t`:
`ℱ t ≤ 𝒢 t 0 ≤ ⋯ ≤ 𝒢 t N ≤ ℋ t (toDual N) ≤ ⋯ ≤ ℋ t (toDual 0) ≤ mΩ`.
`x t` and `w t` are pre-perturbation (`𝒢 t 0`- and `ℱ t`-measurable); `δ t · i` is revealed at
`𝒢 t i.succ` (so `𝒢 t i.castSucc` is pre-`δ_i`), and `ε t · i` is revealed at
`ℋ t (toDual i.castSucc)` (so `ℋ t (toDual i.succ)` is pre-`ε_i`). -/
structure HasPassFiltrations {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ)
    (𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ)
    (ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
    (w : ℕ → Ω → WeightSpace N d_w)
    (δ : ℕ → Ω → ForwardPert N d_y)
    (ε : ℕ → Ω → BackwardPert N d_y) : Prop where
  /-- Iteration history embeds into the start of the forward pass: `ℱ t ≤ 𝒢 t 0`. -/
  le_𝒢₀ : ∀ t, ℱ t ≤ 𝒢 t 0
  /-- End of forward pass embeds into start of backward pass: `𝒢 t N ≤ ℋ t (toDual N)`. -/
  𝒢_last_le_ℋ : ∀ t, 𝒢 t (Fin.last N) ≤ ℋ t (OrderDual.toDual (Fin.last N))
  /-- End of backward pass lies in ambient σ-algebra: `ℋ t (toDual 0) ≤ mΩ`. -/
  ℋ_zero_le : ∀ t, ℋ t (OrderDual.toDual 0) ≤ mΩ
  /-- Sample `x t` is revealed before forward perturbations (`𝒢 t 0`-measurable). -/
  x_meas : ∀ t, Measurable[𝒢 t 0] (x t)
  /-- Iterate `w t` is history-measurable (`ℱ t`-measurable). -/
  w_meas : ∀ t, Measurable[ℱ t] (w t)
  /-- Forward perturbation `δ_i` is revealed at `𝒢 t i.succ` (`𝒢 t i.castSucc` is pre-`δ_i`). -/
  δ_meas : ∀ t (i : Fin N), Measurable[𝒢 t i.succ] (fun ω ↦ δ t ω i)
  /-- Backward perturbation `ε_i` is revealed at `ℋ t (toDual i.castSucc)`
  (`ℋ t (toDual i.succ)` is pre-`ε_i`). -/
  ε_meas : ∀ t (i : Fin N), Measurable[ℋ t (OrderDual.toDual i.castSucc)] (fun ω ↦ ε t ω i)

namespace HasPassFiltrations

section Helpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
  {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : ℕ → Ω → WeightSpace N d_w}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}

theorem ℱ_le (_hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) : ℱ t ≤ mΩ :=
  ℱ.le t

theorem 𝒢_le (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (k : Fin (N + 1)) :
    𝒢 t k ≤ mΩ :=
  ((𝒢 t).mono (Fin.le_last k)).trans ((hf.𝒢_last_le_ℋ t).trans
    (((ℋ t).mono (OrderDual.toDual_le_toDual.mpr (Fin.zero_le _))).trans (hf.ℋ_zero_le t)))

theorem ℋ_le (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (k : (Fin (N + 1))ᵒᵈ) :
    ℋ t k ≤ mΩ :=
  ((ℋ t).mono (OrderDual.toDual_le_toDual.mpr (Fin.zero_le _))).trans (hf.ℋ_zero_le t)

theorem ℱ_le_𝒢 (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (k : Fin (N + 1)) :
    ℱ t ≤ 𝒢 t k :=
  (hf.le_𝒢₀ t).trans ((𝒢 t).mono (Fin.zero_le k))

theorem ℱ_le_ℋ (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (k : (Fin (N + 1))ᵒᵈ) :
    ℱ t ≤ ℋ t k :=
  (hf.ℱ_le_𝒢 t (Fin.last N)).trans ((hf.𝒢_last_le_ℋ t).trans
    ((ℋ t).mono (OrderDual.toDual_le_toDual.mpr (Fin.le_last _))))

theorem 𝒢_le_ℋ (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (k : Fin (N + 1))
    (k' : (Fin (N + 1))ᵒᵈ) : 𝒢 t k ≤ ℋ t k' :=
  ((𝒢 t).mono (Fin.le_last k)).trans ((hf.𝒢_last_le_ℋ t).trans
    ((ℋ t).mono (OrderDual.toDual_le_toDual.mpr (Fin.le_last _))))

theorem stronglyMeasurable_x (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) :
    StronglyMeasurable[𝒢 t 0] (x t) :=
  (hf.x_meas t).stronglyMeasurable

theorem stronglyMeasurable_w (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) :
    StronglyMeasurable[ℱ t] (w t) :=
  (hf.w_meas t).stronglyMeasurable

theorem stronglyMeasurable_δ (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (i : Fin N) :
    StronglyMeasurable[𝒢 t i.succ] (fun ω ↦ δ t ω i) :=
  (hf.δ_meas t i).stronglyMeasurable

theorem stronglyMeasurable_ε (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) (t : ℕ) (i : Fin N) :
    StronglyMeasurable[ℋ t (OrderDual.toDual i.castSucc)] (fun ω ↦ ε t ω i) :=
  (hf.ε_meas t i).stronglyMeasurable

/-- Exact forward pass `y_k^{(t)}` is `𝒢 t 0`-measurable for every layer `k`. -/
theorem measurable_forwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, Continuous (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    Measurable[𝒢 t 0] (fun ω ↦ forwardPass net (x t ω) (w t ω) k) := by
  have hw₀ : Measurable[𝒢 t 0] (w t) := (hf.w_meas t).mono (hf.le_𝒢₀ t) le_rfl
  exact (continuous_forwardPass net hc k).measurable.comp ((hf.x_meas t).prodMk hw₀)

/-- Exact forward pass `y_k^{(t)}` is strongly `𝒢 t 0`-measurable. -/
theorem stronglyMeasurable_forwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, Continuous (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    StronglyMeasurable[𝒢 t 0] (fun ω ↦ forwardPass net (x t ω) (w t ω) k) :=
  (hf.measurable_forwardPass hc t k).stronglyMeasurable

/-- Perturbed forward pass `ỹ_k^{(t)}` is `𝒢 t k`-measurable for every layer `k`. -/
theorem measurable_pertForwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, Continuous (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    Measurable[𝒢 t k] (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) k) := by
  refine Fin.induction ?_ ?_ k
  · simp_rw [pertForwardPass_zero]
    exact hf.x_meas t
  · intro i ih
    have ih_succ : Measurable[𝒢 t i.succ]
        (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) :=
      ih.mono ((𝒢 t).mono i.castSucc_le_succ) le_rfl
    have hw_succ : Measurable[𝒢 t i.succ] (fun ω ↦ (w t ω).ofLp i) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp (hf.w_meas t)).mono
        (hf.ℱ_le_𝒢 t i.succ) le_rfl
    have hop_cont : Continuous (fun p :
        EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i)) ↦
        net.op i p.1 p.2) := by
      have h1 := (hc i).comp (continuous_mkJoint continuous_fst continuous_snd)
      simpa only [Function.comp_def, uncurryOp_apply, mkJoint_fst, mkJoint_snd] using h1
    have hop : Measurable[𝒢 t i.succ] (fun ω ↦
        net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i)) :=
      hop_cont.measurable.comp (ih_succ.prodMk hw_succ)
    simp_rw [pertForwardPass_succ]
    exact hop.add (hf.δ_meas t i)

/-- Perturbed forward pass `ỹ_k^{(t)}` is strongly `𝒢 t k`-measurable. -/
theorem stronglyMeasurable_pertForwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, Continuous (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    StronglyMeasurable[𝒢 t k] (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) k) :=
  (hf.measurable_pertForwardPass hc t k).stronglyMeasurable

/-- Exact backward pass `v_k^{(t)}` is `𝒢 t 0`-measurable for every layer `k`. -/
theorem measurable_backwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    Measurable[𝒢 t 0] (fun ω ↦ backwardPass net (x t ω) (w t ω) k) := by
  have hw₀ : Measurable[𝒢 t 0] (w t) := (hf.w_meas t).mono (hf.le_𝒢₀ t) le_rfl
  exact (continuous_backwardPass net hc k).measurable.comp ((hf.x_meas t).prodMk hw₀)

/-- Exact backward pass `v_k^{(t)}` is strongly `𝒢 t 0`-measurable. -/
theorem stronglyMeasurable_backwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    StronglyMeasurable[𝒢 t 0] (fun ω ↦ backwardPass net (x t ω) (w t ω) k) :=
  (hf.measurable_backwardPass hc t k).stronglyMeasurable

/-- Zero-backward-noise pass along perturbed activations `pertBackwardPass · δ 0 k` is
`𝒢 t (Fin.last N)`-measurable for every layer `k`. -/
theorem measurable_zeroEpsBackwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    Measurable[𝒢 t (Fin.last N)]
      (fun ω ↦ pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) k) := by
  refine Fin.reverseInduction ?_ ?_ k
  · simp_rw [pertBackwardPass_last]
    exact measurable_const
  · intro i ih
    have hy : Measurable[𝒢 t (Fin.last N)]
        (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) :=
      (hf.measurable_pertForwardPass (fun j ↦ (hc j).continuous) t i.castSucc).mono
        ((𝒢 t).mono (Fin.le_last _)) le_rfl
    have hw : Measurable[𝒢 t (Fin.last N)] (fun ω ↦ (w t ω).ofLp i) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp (hf.w_meas t)).mono
        (hf.ℱ_le_𝒢 t (Fin.last N)) le_rfl
    have heval_cont : Continuous (fun p :
        (EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i))) ×
          EuclideanSpace ℝ (Fin (d_y i.succ)) ↦
        (ContinuousLinearMap.adjoint (partialFDeriv₁ net i p.1.1 p.1.2)) p.2) := by
      have hadj : Continuous (fun q :
          EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i)) ↦
          ContinuousLinearMap.adjoint (partialFDeriv₁ net i q.1 q.2)) := by
        have h1 := ContinuousLinearMap.adjoint.continuous.comp
          ((continuous_partialFDeriv₁ net i (hc i)).comp
            (continuous_mkJoint continuous_fst continuous_snd))
        simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using h1
      exact (hadj.comp continuous_fst).clm_apply continuous_snd
    simp_rw [pertBackwardPass_castSucc, add_zero]
    exact heval_cont.measurable.comp ((hy.prodMk hw).prodMk ih)

/-- Zero-backward-noise pass along perturbed activations is strongly
`𝒢 t (Fin.last N)`-measurable. -/
theorem stronglyMeasurable_zeroEpsBackwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    StronglyMeasurable[𝒢 t (Fin.last N)]
      (fun ω ↦ pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) k) :=
  (hf.measurable_zeroEpsBackwardPass hc t k).stronglyMeasurable

/-- Perturbed backward pass `ṽ_k^{(t)}` is `ℋ t (toDual k)`-measurable for every layer `k`. -/
theorem measurable_pertBackwardPass (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (t : ℕ) (k : Fin (N + 1)) :
    Measurable[ℋ t (OrderDual.toDual k)]
      (fun ω ↦ pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) k) := by
  refine Fin.reverseInduction ?_ ?_ k
  · simp_rw [pertBackwardPass_last]
    exact measurable_const
  · intro i ih
    have hle : ℋ t (OrderDual.toDual i.succ) ≤ ℋ t (OrderDual.toDual i.castSucc) :=
      (ℋ t).mono (OrderDual.toDual_le_toDual.mpr i.castSucc_le_succ)
    have ih_le : Measurable[ℋ t (OrderDual.toDual i.castSucc)]
        (fun ω ↦ pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ) :=
      ih.mono hle le_rfl
    have hy : Measurable[ℋ t (OrderDual.toDual i.castSucc)]
        (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) :=
      (hf.measurable_pertForwardPass (fun j ↦ (hc j).continuous) t i.castSucc).mono
        (hf.𝒢_le_ℋ t i.castSucc _) le_rfl
    have hw : Measurable[ℋ t (OrderDual.toDual i.castSucc)] (fun ω ↦ (w t ω).ofLp i) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp (hf.w_meas t)).mono (hf.ℱ_le_ℋ t _) le_rfl
    have heval_cont : Continuous (fun p :
        (EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i))) ×
          EuclideanSpace ℝ (Fin (d_y i.succ)) ↦
        (ContinuousLinearMap.adjoint (partialFDeriv₁ net i p.1.1 p.1.2)) p.2) := by
      have hadj : Continuous (fun q :
          EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i)) ↦
          ContinuousLinearMap.adjoint (partialFDeriv₁ net i q.1 q.2)) := by
        have h1 := ContinuousLinearMap.adjoint.continuous.comp
          ((continuous_partialFDeriv₁ net i (hc i)).comp
            (continuous_mkJoint continuous_fst continuous_snd))
        simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using h1
      exact (hadj.comp continuous_fst).clm_apply continuous_snd
    have hprod : Measurable[ℋ t (OrderDual.toDual i.castSucc)] (fun ω ↦
        (ContinuousLinearMap.adjoint (partialFDeriv₁ net i
          (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i)))
          (pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ)) :=
      heval_cont.measurable.comp ((hy.prodMk hw).prodMk ih_le)
    simp_rw [pertBackwardPass_castSucc]
    exact hprod.add (hf.ε_meas t i)

/-- Exact weight gradient `u^{(t)}` is `𝒢 t 0`-measurable. -/
theorem measurable_weightGrad (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i)) (t : ℕ) :
    Measurable[𝒢 t 0] (fun ω ↦ weightGrad net (x t ω) (w t ω)) := by
  have hw₀ : Measurable[𝒢 t 0] (w t) := (hf.w_meas t).mono (hf.le_𝒢₀ t) le_rfl
  exact (continuous_weightGrad net hc).measurable.comp ((hf.x_meas t).prodMk hw₀)

/-- Exact weight gradient `u^{(t)}` is strongly `𝒢 t 0`-measurable. -/
theorem stronglyMeasurable_weightGrad (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i)) (t : ℕ) :
    StronglyMeasurable[𝒢 t 0] (fun ω ↦ weightGrad net (x t ω) (w t ω)) :=
  (hf.measurable_weightGrad hc t).stronglyMeasurable

/-- Perturbed weight gradient `ũ^{(t)}` is `ℋ t (toDual 0)`-measurable. -/
theorem measurable_pertWeightGrad (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i)) (t : ℕ) :
    Measurable[ℋ t (OrderDual.toDual 0)]
      (fun ω ↦ pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)) := by
  have hpi : Measurable[ℋ t (OrderDual.toDual 0)] (fun ω (i : Fin N) ↦
      (ContinuousLinearMap.adjoint (partialFDeriv₂ net i
        (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i)))
        (pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ)) := by
    rw [@measurable_pi_iff _ _ _ (ℋ t (OrderDual.toDual 0))]
    intro i
    have hy : Measurable[ℋ t (OrderDual.toDual 0)]
        (fun ω ↦ pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) :=
      (hf.measurable_pertForwardPass (fun j ↦ (hc j).continuous) t i.castSucc).mono
        (hf.𝒢_le_ℋ t i.castSucc _) le_rfl
    have hw : Measurable[ℋ t (OrderDual.toDual 0)] (fun ω ↦ (w t ω).ofLp i) :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp (hf.w_meas t)).mono (hf.ℱ_le_ℋ t _) le_rfl
    have hv : Measurable[ℋ t (OrderDual.toDual 0)]
        (fun ω ↦ pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ) :=
      (hf.measurable_pertBackwardPass hc t i.succ).mono
        ((ℋ t).mono (OrderDual.toDual_le_toDual.mpr (Fin.zero_le _))) le_rfl
    have heval_cont : Continuous (fun p :
        (EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i))) ×
          EuclideanSpace ℝ (Fin (d_y i.succ)) ↦
        (ContinuousLinearMap.adjoint (partialFDeriv₂ net i p.1.1 p.1.2)) p.2) := by
      have hadj : Continuous (fun q :
          EuclideanSpace ℝ (Fin (d_y i.castSucc)) × EuclideanSpace ℝ (Fin (d_w i)) ↦
          ContinuousLinearMap.adjoint (partialFDeriv₂ net i q.1 q.2)) := by
        have h1 := ContinuousLinearMap.adjoint.continuous.comp
          ((continuous_partialFDeriv₂ net i (hc i)).comp
            (continuous_mkJoint continuous_fst continuous_snd))
        simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using h1
      exact (hadj.comp continuous_fst).clm_apply continuous_snd
    exact heval_cont.measurable.comp ((hy.prodMk hw).prodMk hv)
  simp_rw [pertWeightGrad_def]
  exact (WithLp.measurable_toLp (p := 2)
    (X := (i : Fin N) → EuclideanSpace ℝ (Fin (d_w i)))).comp hpi

/-- Perturbed weight gradient `ũ^{(t)}` is strongly `ℋ t (toDual 0)`-measurable. -/
theorem stronglyMeasurable_pertWeightGrad (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i)) (t : ℕ) :
    StronglyMeasurable[ℋ t (OrderDual.toDual 0)]
      (fun ω ↦ pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)) :=
  (hf.measurable_pertWeightGrad hc t).stronglyMeasurable

end Helpers

/-! ### Moment integrability propagation for pass errors -/

section Integrability
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
  {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : ℕ → Ω → WeightSpace N d_w}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}

/-- Propagated `L²` integrability of `ỹ_k - y_k` for all intermediate layers `k < N`. -/
theorem integrable_sq_pertForwardPass_sub (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (k : Fin (N + 1)) (hk : (k : ℕ) < N) :
    Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) k -
      forwardPass net (x t ω) (w t ω) k‖ ^ 2) P := by
  induction hn : (k : ℕ) generalizing k with
  | zero =>
    have hk0 : k = 0 := Fin.ext hn
    subst hk0
    simp
  | succ m ih =>
    have hmN : m < N := by omega
    let i : Fin N := ⟨m, hmN⟩
    have hki : k = i.succ := Fin.ext (by simp [i, hn])
    subst hki
    have hprev : Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 2) P :=
      ih i.castSucc (by simp [i]; omega) (by simp [i])
    let r : Fin (N - 1) := ⟨m, by omega⟩
    have hr : fwdIdx r = i := Fin.ext (by simp [r, i])
    have hδr : Integrable (fun ω ↦ ‖δ t ω i‖ ^ 2) P := by
      have h := hδ2 r
      rwa [hr] at h
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.succ -
        forwardPass net (x t ω) (w t ω) i.succ‖ ^ 2) P := by
      have h1 := (hf.stronglyMeasurable_pertForwardPass (fun j ↦ (hop.contDiff_one j).continuous)
        t i.succ).mono (hf.𝒢_le t i.succ)
      have h2 := (hf.stronglyMeasurable_forwardPass (fun j ↦ (hop.contDiff_one j).continuous)
        t i.succ).mono (hf.𝒢_le t 0)
      exact ((h1.sub h2).norm.pow 2).aestronglyMeasurable
    refine ((hprev.const_mul (2 * L_f ^ 2)).add (hδr.const_mul 2)).mono' hsm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, pertForwardPass_succ, forwardPass_succ,
      show net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) +
          δ t ω i - net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i) =
        (net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) -
          net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i)) + δ t ω i by
        abel]
    have hsplit := norm_add_sq_le_two
      (net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) -
        net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i))
      (δ t ω i)
    have hlip := hop.lip_op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc)
      (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i)
    have hsq : ‖net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) -
        net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i)‖ ^ 2 ≤
        L_f ^ 2 * ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
          forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 2 := by
      calc _ ≤ (L_f * ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
          forwardPass net (x t ω) (w t ω) i.castSucc‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop.l_f_pos.le (norm_nonneg _))).mpr hlip
        _ = _ := mul_pow _ _ _
    linarith

/-- Propagated `L⁴` integrability of `ỹ_k - y_k` for all intermediate layers `k < N`. -/
theorem integrable_pow_four_pertForwardPass_sub (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (k : Fin (N + 1)) (hk : (k : ℕ) < N) :
    Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) k -
      forwardPass net (x t ω) (w t ω) k‖ ^ 4) P := by
  induction hn : (k : ℕ) generalizing k with
  | zero =>
    have hk0 : k = 0 := Fin.ext hn
    subst hk0
    simp
  | succ m ih =>
    have hmN : m < N := by omega
    let i : Fin N := ⟨m, hmN⟩
    have hki : k = i.succ := Fin.ext (by simp [i, hn])
    subst hki
    have hprev : Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4) P :=
      ih i.castSucc (by simp [i]; omega) (by simp [i])
    let r : Fin (N - 1) := ⟨m, by omega⟩
    have hr : fwdIdx r = i := Fin.ext (by simp [r, i])
    have hδr : Integrable (fun ω ↦ ‖δ t ω i‖ ^ 4) P := by
      have h := hδ4 r
      rwa [hr] at h
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.succ -
        forwardPass net (x t ω) (w t ω) i.succ‖ ^ 4) P := by
      have h1 := (hf.stronglyMeasurable_pertForwardPass (fun j ↦ (hop.contDiff_one j).continuous)
        t i.succ).mono (hf.𝒢_le t i.succ)
      have h2 := (hf.stronglyMeasurable_forwardPass (fun j ↦ (hop.contDiff_one j).continuous)
        t i.succ).mono (hf.𝒢_le t 0)
      exact ((h1.sub h2).norm.pow 4).aestronglyMeasurable
    refine ((hprev.const_mul (8 * L_f ^ 4)).add (hδr.const_mul 8)).mono' hsm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), Pi.add_apply, pertForwardPass_succ,
      forwardPass_succ,
      show net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) +
          δ t ω i - net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i) =
        (net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) -
          net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i)) + δ t ω i by
        abel]
    have hsplit := norm_add_pow_four_le_eight
      (net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) -
        net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i))
      (δ t ω i)
    have hlip := hop.lip_op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc)
      (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i)
    have hpow :
        ‖net.op i (pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc) ((w t ω).ofLp i) -
          net.op i (forwardPass net (x t ω) (w t ω) i.castSucc) ((w t ω).ofLp i)‖ ^ 4 ≤
        L_f ^ 4 * ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
          forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4 := by
      calc _ ≤ (L_f * ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
          forwardPass net (x t ω) (w t ω) i.castSucc‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 4
        _ = _ := mul_pow _ _ _
    linarith

/-- Uniform norm bound `‖v̂_k‖ ≤ C_v` for the zero-backward-noise pass along perturbed
activations. -/
theorem norm_zeroEpsBackwardPass_le {net : OperatorChain N d_y d_w}
    {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w) (δ₀ : ForwardPert N d_y)
    (k : Fin (N + 1)) :
    ‖pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) k‖ ≤ constCv N C_df := by
  have hpow : ∀ m : Fin (N + 1),
      ‖pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) m‖ ≤ C_df ^ (N - (m : ℕ)) := fun m ↦ by
    refine Fin.reverseInduction ?_ (fun i ih ↦ ?_) m
    · simp [norm_oneVec_eq_one hdN]
    · rw [pertBackwardPass_castSucc, add_zero]
      have hexp : N - (i.castSucc : ℕ) = (N - (i.succ : ℕ)) + 1 := by
        have hi := i.isLt; simp [Fin.val_succ]; omega
      calc ‖(ContinuousLinearMap.adjoint
              (partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i)))
              (pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) i.succ)‖
        _ ≤ ‖ContinuousLinearMap.adjoint
              (partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))‖ *
            ‖pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) i.succ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i)‖ *
            ‖pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) i.succ‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ C_df * C_df ^ (N - (i.succ : ℕ)) :=
            mul_le_mul (hop.opNorm_partialFDeriv₁_le i _ _) ih (norm_nonneg _) hop.c_df_pos.le
        _ = C_df ^ (N - (i.castSucc : ℕ)) := by rw [hexp, pow_succ']
  exact (hpow k).trans (pow_le_constCv hop.c_df_pos.le (Nat.sub_le N k))

/-- Propagated `L⁴` integrability of `v̂_k - v_k` (zero-backward-noise pass error) for all layers
`1 ≤ k ≤ N`. -/
theorem integrable_pow_four_zeroEpsBackwardPass_sub (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (k : Fin (N + 1)) (hk : 1 ≤ (k : ℕ)) :
    Integrable (fun ω ↦ ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) k -
      backwardPass net (x t ω) (w t ω) k‖ ^ 4) P := by
  induction hn : N - (k : ℕ) generalizing k with
  | zero =>
    have hk_last : k = Fin.last N := Fin.ext (by have := k.isLt; simp; omega)
    subst hk_last
    simp
  | succ m ih =>
    have hk_lt : (k : ℕ) < N := by have := k.isLt; omega
    obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = i.castSucc := ⟨⟨k, hk_lt⟩, Fin.ext rfl⟩
    have hsucc : Integrable (fun ω ↦
        ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ -
          backwardPass net (x t ω) (w t ω) i.succ‖ ^ 4) P := by
      refine ih i.succ (by simp) ?_
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at hn
      omega
    have hyi : Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4) P :=
      hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.castSucc hk_lt
    have hsm : AEStronglyMeasurable (fun ω ↦
        ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.castSucc -
          backwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4) P := by
      have h1 := (hf.stronglyMeasurable_zeroEpsBackwardPass hop.contDiff_one t i.castSucc).mono
        (hf.𝒢_le t (Fin.last N))
      have h2 := (hf.stronglyMeasurable_backwardPass hop.contDiff_one t i.castSucc).mono
        (hf.𝒢_le t 0)
      exact ((h1.sub h2).norm.pow 4).aestronglyMeasurable
    let Cv := constCv N C_df
    refine ((hsucc.const_mul (8 * C_df ^ 4)).add
      (hyi.const_mul (8 * Cv ^ 4 * L_df ^ 4))).mono' hsm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), Pi.add_apply,
      pertBackwardPass_castSucc, backwardPass_castSucc, add_zero]
    set yPert := pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc
    set yExact := forwardPass net (x t ω) (w t ω) i.castSucc
    set vZero := pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ
    set vExact := backwardPass net (x t ω) (w t ω) i.succ
    set A₁ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yPert ((w t ω).ofLp i))
    set A₀ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yExact ((w t ω).ofLp i))
    have hdecomp : A₁ vZero - A₀ vExact = A₁ (vZero - vExact) + (A₁ - A₀) vExact := by
      simp only [map_sub, sub_apply]; abel
    rw [hdecomp]
    have h8 := norm_add_pow_four_le_eight (A₁ (vZero - vExact)) ((A₁ - A₀) vExact)
    have hb1 : ‖A₁ (vZero - vExact)‖ ^ 4 ≤ C_df ^ 4 * ‖vZero - vExact‖ ^ 4 := by
      have hle : ‖A₁ (vZero - vExact)‖ ≤ C_df * ‖vZero - vExact‖ :=
        (A₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (by simpa only [A₁, LinearIsometryEquiv.norm_map] using
            hop.opNorm_partialFDeriv₁_le i yPert ((w t ω).ofLp i)) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 4).trans_eq (mul_pow _ _ _)
    have hb2 : ‖(A₁ - A₀) vExact‖ ^ 4 ≤ Cv ^ 4 * L_df ^ 4 * ‖yPert - yExact‖ ^ 4 := by
      have hsq := hop.norm_adjoint_partialFDeriv_blocks_sq_le i yPert yExact
        ((w t ω).ofLp i) vExact
      have h1 : ‖(A₁ - A₀) vExact‖ ^ 2 ≤ L_df ^ 2 * ‖vExact‖ ^ 2 * ‖yPert - yExact‖ ^ 2 :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans hsq
      have hv_sq : ‖vExact‖ ^ 2 ≤ Cv ^ 2 := hop.norm_backwardPass_sq_le hdN (x t ω) (w t ω) i.succ
      have h2 : ‖(A₁ - A₀) vExact‖ ^ 2 ≤ Cv ^ 2 * L_df ^ 2 * ‖yPert - yExact‖ ^ 2 := by
        calc ‖(A₁ - A₀) vExact‖ ^ 2 ≤ L_df ^ 2 * ‖vExact‖ ^ 2 * ‖yPert - yExact‖ ^ 2 := h1
          _ ≤ L_df ^ 2 * Cv ^ 2 * ‖yPert - yExact‖ ^ 2 := by gcongr
          _ = Cv ^ 2 * L_df ^ 2 * ‖yPert - yExact‖ ^ 2 := by ring
      have hpow := pow_le_pow_left₀ (sq_nonneg _) h2 2
      calc ‖(A₁ - A₀) vExact‖ ^ 4 = (‖(A₁ - A₀) vExact‖ ^ 2) ^ 2 := by ring
        _ ≤ (Cv ^ 2 * L_df ^ 2 * ‖yPert - yExact‖ ^ 2) ^ 2 := hpow
        _ = Cv ^ 4 * L_df ^ 4 * ‖yPert - yExact‖ ^ 4 := by ring
    linarith

/-- Propagated `L²` integrability of `ṽ_k - v_k` for all layers `1 ≤ k ≤ N`. -/
theorem integrable_sq_pertBackwardPass_sub (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (k : Fin (N + 1)) (hk : 1 ≤ (k : ℕ)) :
    Integrable (fun ω ↦ ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) k -
      backwardPass net (x t ω) (w t ω) k‖ ^ 2) P := by
  induction hn : N - (k : ℕ) generalizing k with
  | zero =>
    have hk_last : k = Fin.last N := Fin.ext (by have := k.isLt; simp; omega)
    subst hk_last
    simp
  | succ m ih =>
    have hk_lt : (k : ℕ) < N := by have := k.isLt; omega
    obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = i.castSucc := ⟨⟨k, hk_lt⟩, Fin.ext rfl⟩
    have hsucc : Integrable (fun ω ↦ ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ -
        backwardPass net (x t ω) (w t ω) i.succ‖ ^ 2) P := by
      refine ih i.succ (by simp) ?_
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at hn
      omega
    have hyi : Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 2) P :=
      hf.integrable_sq_pertForwardPass_sub hop hδ2 i.castSucc hk_lt
    have hi1 : 1 ≤ (i : ℕ) := by simpa only [Fin.val_castSucc] using hk
    have hiN : (i : ℕ) < N := i.isLt
    let r : Fin (N - 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hr : bwdIdx r = i := Fin.ext (by simp [r]; omega)
    have hεr : Integrable (fun ω ↦ ‖ε t ω i‖ ^ 2) P := by
      have h := hε2 r
      rwa [hr] at h
    have hsm : AEStronglyMeasurable (fun ω ↦
        ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.castSucc -
          backwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 2) P := by
      have h1 := (hf.measurable_pertBackwardPass hop.contDiff_one t i.castSucc).mono
        (hf.ℋ_le t _) le_rfl |>.stronglyMeasurable
      have h2 := (hf.stronglyMeasurable_backwardPass hop.contDiff_one t i.castSucc).mono
        (hf.𝒢_le t 0)
      exact ((h1.sub h2).norm.pow 2).aestronglyMeasurable
    let Cv := constCv N C_df
    refine (((hsucc.const_mul (3 * C_df ^ 2)).add (hyi.const_mul (3 * Cv ^ 2 * L_df ^ 2))).add
      (hεr.const_mul 3)).mono' hsm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.add_apply,
      pertBackwardPass_castSucc, backwardPass_castSucc]
    set yPert := pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc
    set yExact := forwardPass net (x t ω) (w t ω) i.castSucc
    set vPert := pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ
    set vExact := backwardPass net (x t ω) (w t ω) i.succ
    set A₁ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yPert ((w t ω).ofLp i))
    set A₀ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yExact ((w t ω).ofLp i))
    have hdecomp : (A₁ vPert + ε t ω i) - A₀ vExact =
        A₁ (vPert - vExact) + (A₁ - A₀) vExact + ε t ω i := by
      simp only [map_sub, sub_apply]; abel
    rw [hdecomp]
    have h3 := norm_add_three_sq_le_three (A₁ (vPert - vExact)) ((A₁ - A₀) vExact) (ε t ω i)
    have hb1 : ‖A₁ (vPert - vExact)‖ ^ 2 ≤ C_df ^ 2 * ‖vPert - vExact‖ ^ 2 := by
      have hle : ‖A₁ (vPert - vExact)‖ ≤ C_df * ‖vPert - vExact‖ :=
        (A₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (by simpa only [A₁, LinearIsometryEquiv.norm_map] using
            hop.opNorm_partialFDeriv₁_le i yPert ((w t ω).ofLp i)) (norm_nonneg _))
      calc ‖A₁ (vPert - vExact)‖ ^ 2 ≤ (C_df * ‖vPert - vExact‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop.c_df_pos.le (norm_nonneg _))).mpr hle
        _ = C_df ^ 2 * ‖vPert - vExact‖ ^ 2 := mul_pow _ _ _
    have hb2 : ‖(A₁ - A₀) vExact‖ ^ 2 ≤ Cv ^ 2 * L_df ^ 2 * ‖yPert - yExact‖ ^ 2 := by
      have hle := hop.norm_adjoint_partialFDeriv_blocks_sq_le i yPert yExact
        ((w t ω).ofLp i) vExact
      have h1 : ‖(A₁ - A₀) vExact‖ ^ 2 ≤ L_df ^ 2 * ‖vExact‖ ^ 2 * ‖yPert - yExact‖ ^ 2 :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans hle
      have hv_sq : ‖vExact‖ ^ 2 ≤ Cv ^ 2 := hop.norm_backwardPass_sq_le hdN (x t ω) (w t ω) i.succ
      have h2 : L_df ^ 2 * ‖vExact‖ ^ 2 * ‖yPert - yExact‖ ^ 2 ≤
          L_df ^ 2 * Cv ^ 2 * ‖yPert - yExact‖ ^ 2 := by gcongr
      nlinarith
    nlinarith

/-- Propagated `L²` integrability of `ũ^{(t)} - u^{(t)}`. -/
theorem integrable_sq_pertWeightGrad_sub (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω) (w t ω)‖ ^ 2) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω) (w t ω)‖ ^ 2) P := by
    have h1 := (hf.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono (hf.ℋ_le t _)
    have h2 := (hf.stronglyMeasurable_weightGrad hop.contDiff_one t).mono (hf.𝒢_le t 0)
    exact ((h1.sub h2).norm.pow 2).aestronglyMeasurable
  have hcoord : ∀ i : Fin N, Integrable (fun ω ↦
      ‖(pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)).ofLp i -
        (weightGrad net (x t ω) (w t ω)).ofLp i‖ ^ 2) P := fun i ↦ by
    have hsm_i : AEStronglyMeasurable (fun ω ↦
        ‖(pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)).ofLp i -
          (weightGrad net (x t ω) (w t ω)).ofLp i‖ ^ 2) P := by
      have h1 := (hf.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono (hf.ℋ_le t _)
      have h2 := (hf.stronglyMeasurable_weightGrad hop.contDiff_one t).mono (hf.𝒢_le t 0)
      exact (((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable (h1.sub h2)).norm.pow
        2).aestronglyMeasurable
    have hyi : Integrable (fun ω ↦ ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
        forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 2) P :=
      hf.integrable_sq_pertForwardPass_sub hop hδ2 i.castSucc i.isLt
    have hvi : Integrable (fun ω ↦
        ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ -
          backwardPass net (x t ω) (w t ω) i.succ‖ ^ 2) P :=
      hf.integrable_sq_pertBackwardPass_sub hop hdN hδ2 hε2 i.succ (by simp)
    refine ((hvi.const_mul (2 * C_df ^ 2)).add
      (hyi.const_mul (2 * constCv N C_df ^ 2 * L_df ^ 2))).mono' hsm_i ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, pertWeightGrad_apply, weightGrad_apply]
    set yPert := pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc
    set yExact := forwardPass net (x t ω) (w t ω) i.castSucc
    set vPert := pertBackwardPass net (x t ω) (w t ω) (δ t ω) (ε t ω) i.succ
    set vExact := backwardPass net (x t ω) (w t ω) i.succ
    set B₁ := ContinuousLinearMap.adjoint (partialFDeriv₂ net i yPert ((w t ω).ofLp i))
    set B₀ := ContinuousLinearMap.adjoint (partialFDeriv₂ net i yExact ((w t ω).ofLp i))
    have hdecomp : B₁ vPert - B₀ vExact = B₁ (vPert - vExact) + (B₁ - B₀) vExact := by
      simp only [map_sub, sub_apply]; abel
    rw [hdecomp]
    have h2 := norm_add_sq_le_two (B₁ (vPert - vExact)) ((B₁ - B₀) vExact)
    have hb1 : ‖B₁ (vPert - vExact)‖ ^ 2 ≤ C_df ^ 2 * ‖vPert - vExact‖ ^ 2 := by
      have hle : ‖B₁ (vPert - vExact)‖ ≤ C_df * ‖vPert - vExact‖ :=
        (B₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (by simpa only [B₁, LinearIsometryEquiv.norm_map] using
            hop.opNorm_partialFDeriv₂_le i yPert ((w t ω).ofLp i)) (norm_nonneg _))
      calc ‖B₁ (vPert - vExact)‖ ^ 2 ≤ (C_df * ‖vPert - vExact‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop.c_df_pos.le (norm_nonneg _))).mpr hle
        _ = C_df ^ 2 * ‖vPert - vExact‖ ^ 2 := mul_pow _ _ _
    have hb2 : ‖(B₁ - B₀) vExact‖ ^ 2 ≤ constCv N C_df ^ 2 * L_df ^ 2 * ‖yPert - yExact‖ ^ 2 := by
      have hle := hop.norm_adjoint_partialFDeriv_blocks_sq_le i yPert yExact
        ((w t ω).ofLp i) vExact
      have h1 : ‖(B₁ - B₀) vExact‖ ^ 2 ≤ L_df ^ 2 * ‖vExact‖ ^ 2 * ‖yPert - yExact‖ ^ 2 :=
        (le_add_of_nonneg_left (sq_nonneg _)).trans hle
      have hv_sq : ‖vExact‖ ^ 2 ≤ constCv N C_df ^ 2 :=
        hop.norm_backwardPass_sq_le hdN (x t ω) (w t ω) i.succ
      have h2' : L_df ^ 2 * ‖vExact‖ ^ 2 * ‖yPert - yExact‖ ^ 2 ≤
          L_df ^ 2 * constCv N C_df ^ 2 * ‖yPert - yExact‖ ^ 2 := by gcongr
      nlinarith
    linarith
  have hsum : Integrable (fun ω ↦ ∑ i : Fin N,
      ‖(pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)).ofLp i -
        (weightGrad net (x t ω) (w t ω)).ofLp i‖ ^ 2) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  refine hsum.mono' hsm ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_weightSpace_sq]
  exact le_rfl

/-- `L²` integrability of the perturbed weight gradient `ũ^{(t)}`. -/
theorem integrable_sq_pertWeightGrad (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)‖ ^ 2) P := by
  have hdiff := hf.integrable_sq_pertWeightGrad_sub hop hdN hδ2 hε2
  have hsm : AEStronglyMeasurable
      (fun ω ↦ ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω)‖ ^ 2) P :=
    (((hf.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono
      (hf.ℋ_le t _)).norm.pow 2).aestronglyMeasurable
  refine ((hdiff.const_mul 2).add
    (integrable_const (2 * (Real.sqrt N * C_df * constCv N C_df) ^ 2))).mono' hsm ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have h2 := norm_add_sq_le_two
    (pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) - weightGrad net (x t ω) (w t ω))
    (weightGrad net (x t ω) (w t ω))
  rw [sub_add_cancel] at h2
  have hw := hop.norm_weightGrad_le hdN (x t ω) (w t ω)
  have hnonneg : 0 ≤ Real.sqrt N * C_df * constCv N C_df :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hop.c_df_pos.le) (constCv_pos N C_df).le
  have hsq : ‖weightGrad net (x t ω) (w t ω)‖ ^ 2 ≤
      (Real.sqrt N * C_df * constCv N C_df) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hw
  linarith

/-- Conditional expectation `E_t[ũ^{(t)} - u^{(t)}]` is `L²`-integrable. -/
theorem integrable_sq_condExp_pertWeightGrad_sub (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
      weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2) P :=
  integrable_norm_condExp_sq (hf.ℱ_le t)
    (hf.integrable_sq_pertWeightGrad_sub hop hdN hδ2 hε2)

end Integrability

end HasPassFiltrations

end Papers.arxiv_2602_20646
